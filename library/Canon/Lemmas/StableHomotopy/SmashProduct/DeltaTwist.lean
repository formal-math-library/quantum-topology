import Canon.AlgebraicTopology.StableHomotopy.EquivariantThom
import Canon.Lemmas.StableHomotopy.SmashProduct.Basic
import Canon.Lemmas.StableHomotopy.SmashProduct.RoundSphere

/-!
# The twist by `σ - 1` is a smash product

The spheres of the representations `ℝⁿ ⊕ σ` form the suspension spectrum `S^σ` of the sphere of the
sign representation `σ` of `ℤ/2`. For every `ℤ/2`-spectrum `X` the twist `X^δ` is, in
`ho Sh_{ℤ/2}`, the smash product of `X` with `S^δ = S⁻¹ ∧ S^σ`.

## Main definitions

* `GSpectrum.signSpheres`: the spectrum `S^σ`.

## Main statements

* `GSpectrum.nonempty_iso_deltaTwist_smashProduct`
-/

open CategoryTheory GenLoop Matrix
open scoped unitInterval

noncomputable section

namespace GSpectrum

open SignThom

/-- The action of `ℤ/2` on the representation `ℝⁿ ⊕ σ`. -/
def signLast {n : ℕ} (g : ℤˣ) (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = Fin.last n then ((g : ℤ) : ℝ) * w i else w i

variable {n : ℕ}

theorem signLast_dotProduct (g : ℤˣ) (w : Fin (n + 1) → ℝ) :
    signLast g w ⬝ᵥ signLast g w = w ⬝ᵥ w :=
  Finset.sum_congr rfl fun i _ => by
    rcases Int.units_eq_one_or g with rfl | rfl <;> by_cases h : i = Fin.last n <;>
      simp [signLast, h]

theorem continuous_signLast :
    Continuous fun p : ℤˣ × (Fin (n + 1) → ℝ) => signLast p.1 p.2 := by
  refine continuous_prod_of_discrete_left.2 fun g => continuous_pi fun i => ?_
  by_cases h : i = Fin.last n
  · simp only [signLast, if_pos h]
    fun_prop
  · simp only [signLast, if_neg h]
    fun_prop

theorem signLast_one (w : Fin (n + 1) → ℝ) : signLast 1 w = w :=
  funext fun i => by simp [signLast]

theorem signLast_mul (g h : ℤˣ) (w : Fin (n + 1) → ℝ) :
    signLast (g * h) w = signLast g (signLast h w) :=
  funext fun i => by by_cases hi : i = Fin.last n <;> simp [signLast, hi, mul_assoc]

theorem signLast_vecCons (g : ℤˣ) (a : ℝ) (w : Fin (n + 1) → ℝ) :
    signLast g (vecCons a w) = vecCons a (signLast g w) :=
  funext (Fin.cases (by simp [signLast, Fin.ext_iff]) fun i => by
    simp [signLast, ← Fin.succ_last])

/-- The coordinate `2 t - 1` takes the reflection of the interval to the sign. -/
theorem signLast_signReflection (g : ℤˣ) (t : I) :
    (vecCons (2 * (signReflection g t : ℝ) - 1) 0 : Fin 1 → ℝ) =
      signLast g (vecCons (2 * (t : ℝ) - 1) 0) := by
  refine funext fun i => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp [signLast]
  · simp [signReflection_apply, signLast, Subsingleton.elim i 0]
    ring

/-- The suspension spectrum `S^σ` of the sphere of the sign representation `σ`: its `n`-th space is
the sphere of the representation `ℝⁿ ⊕ σ`. -/
def signSpheres : GSpectrum.{0} ℤˣ where
  toSequentialSpectrum := roundSpectrum
  act _ g := Quot.map (signLast g) fun _ _ h => by simpa only [signLast_dotProduct] using h
  act_one _ := Quot.ind fun w => congrArg SignThom.round (signLast_one w)
  act_mul _ g h := Quot.ind fun w => congrArg SignThom.round (signLast_mul g h w)
  continuous_act _ := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_round.comp continuous_signLast)
  act_base _ g := round_eq_round ((signLast_dotProduct g 1).symm ▸ one_le_one_dotProduct)
    one_le_one_dotProduct
  act_structMap _ g t := Quot.ind fun w => congrArg SignThom.round (signLast_vecCons g _ w)

variable (X : GSpectrum.{0} ℤˣ)

/-- The terms after the first of the sequence whose homotopy colimit is `X ∧ (S⁻¹ ∧ S^σ)`. -/
def deltaTerm (m : ℕ) : GSpectrum.{0} ℤˣ :=
  loop^[m + 1] (X.smashLevel signSpheres.desuspension (m + 1))

/-- The maps of the sequence. -/
def deltaTermMap (m : ℕ) : X.deltaTerm m ⟶ X.deltaTerm (m + 1) :=
  iterateLoopMap (m + 1) (X.smashLevelMap signSpheres.desuspension (m + 1))

theorem borelWeakEquivalences_deltaTermMap (m : ℕ) :
    borelWeakEquivalences ℤˣ (X.deltaTermMap m) :=
  borelWeakEquivalences_iterateLoopMap (m + 1)
    (X.toSequentialSpectrum.weakEquivalences_smashLoop_roundSpectrum m)

/-- The map that leaves out the first term of the sequence. -/
def smashDeltaHom : X.smashProduct signSpheres.desuspension ⟶ diagonal X.deltaTerm X.deltaTermMap :=
  diagonalMap (fun m => iterateLoopMap m (X.smashLevelMap signSpheres.desuspension m)) fun _ => rfl

theorem borelWeakEquivalences_smashDeltaHom : borelWeakEquivalences ℤˣ X.smashDeltaHom :=
  SequentialSpectrum.weakEquivalences_diagonalMap _ (fun _ => rfl) (fun _ _ _ h => h)
    fun _ _ z => ⟨z, rfl⟩

/-- The map from the twist `X^δ = Ω (X ∧ S^σ)` to the homotopy colimit. -/
def deltaTwistHom : X.deltaTwist ⟶ diagonal X.deltaTerm X.deltaTermMap :=
  loopMap (Hom.mk (X := X.smashSign) (Y := X.smashLevel signSpheres.desuspension 1)
    X.toSequentialSpectrum.smashCircle fun _ g => Quot.ind fun r => congrArg (Quot.mk _)
      (Prod.ext rfl (congrArg SignThom.round (signLast_signReflection g r.2)))) ≫
        toDiagonal X.deltaTermMap

theorem borelWeakEquivalences_deltaTwistHom : borelWeakEquivalences ℤˣ X.deltaTwistHom :=
  SequentialSpectrum.weakEquivalences.comp_mem _ _
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      X.toSequentialSpectrum.weakEquivalences_smashCircle)
    (SequentialSpectrum.weakEquivalences_toDiagonal X.borelWeakEquivalences_deltaTermMap)

/-- In `ho Sh_{ℤ/2}` the twist `X^δ` of a `ℤ/2`-spectrum `X` is the smash product of `X` with
`S^δ = S⁻¹ ∧ S^σ`. -/
theorem nonempty_iso_deltaTwist_smashProduct :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj X.deltaTwist ≅
      (toBorelHomotopyCategory ℤˣ).obj (X.smashProduct signSpheres.desuspension)) := by
  have := (borelWeakEquivalences ℤˣ).Q_inverts _ X.borelWeakEquivalences_deltaTwistHom
  have := (borelWeakEquivalences ℤˣ).Q_inverts _ X.borelWeakEquivalences_smashDeltaHom
  exact ⟨asIso ((borelWeakEquivalences ℤˣ).Q.map X.deltaTwistHom) ≪≫
    (asIso ((borelWeakEquivalences ℤˣ).Q.map X.smashDeltaHom)).symm⟩

end GSpectrum
