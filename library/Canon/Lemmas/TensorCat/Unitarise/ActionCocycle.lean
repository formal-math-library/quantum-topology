/-
Cocycles of an action of a fusion category are coboundaries.
-/
import Canon.Lemmas.Ocneanu.Weights
import Canon.Lemmas.TensorCat.Unitarise.ActionTrace
import Canon.Lemmas.TensorCat.Unitarise.EndCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cocycles of an action of a fusion category

A natural family `n c m` of endomorphisms of `c ⊙ m` with
`n (c ⊗ d) m ≫ α = α ≫ c ⊴ n d m + α ≫ n c (d ⊙ m)` is a first-order change of the module
structure of the identity functor. When a fusion category over `ℂ` acts, such a family is the
coboundary `c ⊴ η m - η (c ⊙ m)` of a natural family `η m`: this is the vanishing that makes the
group of module auto-equivalences finite. In a C*-category it follows that a positive
multiplicative cocycle `t` is a positive coboundary, `t c m ≫ u (c ⊙ m) = c ⊴ u m`.

## Main results

* `TensorCat.exists_natEnd_of_actionCocycle`: additive cocycles are coboundaries.
* `TensorCat.exists_positive_primitive_of_actionCocycle`: positive cocycles are positive
  coboundaries.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder Pointwise

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [ActionLinear ℂ C M]

/-- **Additive cocycles of an action of a fusion category are coboundaries.** -/
theorem exists_natEnd_of_actionCocycle (n : ∀ (c : C) (m : M), c ⊙ₗ m ⟶ c ⊙ₗ m)
    (nat : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      (f ⊙ₗₘ g) ≫ n c' m' = n c m ≫ (f ⊙ₗₘ g))
    (coc : ∀ (c d : C) (m : M), n (c ⊗ d) m ≫ (αₗ c d m).hom =
      (αₗ c d m).hom ≫ c ⊴ₗ n d m + (αₗ c d m).hom ≫ n c (d ⊙ₗ m)) :
    ∃ η : ∀ m : M, m ⟶ m, (∀ {m m' : M} (g : m ⟶ m'), g ≫ η m' = η m ≫ g) ∧
      ∀ (c : C) (m : M), n c m = c ⊴ₗ η m - η (c ⊙ₗ m) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  obtain ⟨d, hd⟩ := Ocneanu.exists_averagingData ℂ C
  -- the average of the identities is a non-zero scalar
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  obtain ⟨a, ha⟩ := exists_smul_id_eq hu (d.zeta (𝟙_ C))
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h0 : d.zeta (𝟙_ C) = 0 := by rw [← ha, zero_smul]
    have h1 : 𝟙 (𝟙_ C) = 0 := by
      have h2 := IsIso.hom_inv_id (d.zeta (𝟙_ C))
      exact (h2.symm.trans (congrArg (· ≫ inv (d.zeta (𝟙_ C))) h0)).trans Limits.zero_comp
    refine one_ne_zero (α := ℂ) (hu.1 ?_)
    rw [map_one, map_zero]
    exact h1
  have hid : ∀ m : M, d.actionAvg (fun U => 𝟙 (U ⊙ₗ m)) = a • 𝟙 m := by
    intro m
    rw [d.actionAvg_id_eq_zeta, ← ha, ActionLinear.smul_actionHomLeft, id_actionHomLeft,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  have key : ∀ (c : C) (m : M), c ⊴ₗ d.actionAvg (fun U => n U m) =
      a • n c m + d.actionAvg (fun U => n U (c ⊙ₗ m)) := by
    intro c m
    rw [← d.actionAvg_slide c (fun U => n U m) (fun {U U'} g => by
      simpa only [actionHom_id] using nat g (𝟙 m))]
    have h1 : (fun U => (αₗ U c m).inv ≫ n (U ⊗ c) m ≫ (αₗ U c m).hom) =
        fun U => 𝟙 (U ⊙ₗ c ⊙ₗ m) ≫ U ⊴ₗ n c m + n U (c ⊙ₗ m) := by
      funext U
      rw [coc U c m, Preadditive.comp_add, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
        Category.id_comp]
    rw [h1, d.actionAvg_add, d.actionAvg_comp_right, hid, Linear.smul_comp, Category.id_comp]
  refine ⟨fun m => a⁻¹ • d.actionAvg (fun U => n U m), fun {m m'} g => ?_, fun c m => ?_⟩
  · rw [Linear.comp_smul, Linear.smul_comp, ← d.actionAvg_comp_left, ← d.actionAvg_comp_right]
    congr 2
    funext U
    simpa only [id_actionHom] using nat (𝟙 U) g
  · rw [ActionLinear.actionHomRight_smul, key, smul_add, smul_smul, inv_mul_cancel₀ ha0,
      one_smul, add_sub_cancel_right]

/-- Acting by an object, as a homomorphism of algebras: `k ↦ c ⊴ k`. -/
def End.actionRightAlgHom (c : C) (m : M) : End m →ₐ[ℂ] End (c ⊙ₗ m) where
  toFun k := c ⊴ₗ k
  map_one' := actionHomRight_id c m
  map_mul' k k' := actionHomRight_comp c k' k
  map_zero' := ActionLinear.actionHomRight_zero ℂ c m m
  map_add' k k' := ActionLinear.actionHomRight_add (k := ℂ) c k k'
  commutes' r := by
    change c ⊴ₗ (r • 𝟙 m) = r • 𝟙 (c ⊙ₗ m)
    rw [ActionLinear.actionHomRight_smul, actionHomRight_id]

/-- The real logarithm, as a function on the complex numbers through the real part. -/
private noncomputable def lg (z : ℂ) : ℂ := (Real.log z.re : ℂ)

/-- The real exponential, as a function on the complex numbers through the real part. -/
private noncomputable def ex (z : ℂ) : ℂ := (Real.exp z.re : ℂ)

/-- The logarithm turns products of positive real numbers into sums. -/
private theorem lg_mul {x y : ℂ} (hx : x ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0)
    (hy : y ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0) : lg (x * y) = lg x + lg y := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  simp only [lg, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_add]
  rw [Real.log_mul (ne_of_gt hr) (ne_of_gt hs)]

/-- The exponential turns sums into products. -/
private theorem ex_add (x y : ℂ) : ex (x + y) = ex x * ex y := by
  simp only [ex, Complex.add_re, Real.exp_add, Complex.ofReal_mul]

variable [IsLocallyFinite ℂ M] [IsSemisimple M] [DaggerCategory M] [IsCStarCat M]

open DaggerCategory in
/-- **Positive cocycles of an action are coboundaries.** Let a fusion category act on a
C*-category `M`, the action of an object commuting with the daggers. A natural family `t c m` of
self-adjoint automorphisms of the `c ⊙ m`, positive on the morphisms out of simple objects, with
`t (c ⊗ d) m ≫ α = α ≫ c ⊴ t d m ≫ t c (d ⊙ m)`, is of the form `t c m ≫ u (c ⊙ m) = c ⊴ u m`
for a natural family `u m` of positive self-adjoint automorphisms. -/
theorem exists_positive_primitive_of_actionCocycle
    (hdag : ∀ (c : C) {m m' : M} (g : m ⟶ m'), dagger (c ⊴ₗ g) = c ⊴ₗ dagger g)
    (t : ∀ (c : C) (m : M), c ⊙ₗ m ⟶ c ⊙ₗ m)
    (nat : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      (f ⊙ₗₘ g) ≫ t c' m' = t c m ≫ (f ⊙ₗₘ g))
    (sa : ∀ (c : C) (m : M), dagger (t c m) = t c m) (iso : ∀ (c : C) (m : M), IsIso (t c m))
    (pos : ∀ (c : C) (m S : M) [Simple S] (g : S ⟶ c ⊙ₗ m),
      ∃ r : ℝ, 0 ≤ r ∧ g ≫ t c m ≫ dagger g = (r : ℂ) • 𝟙 S)
    (coc : ∀ (c d : C) (m : M), t (c ⊗ d) m ≫ (αₗ c d m).hom =
      (αₗ c d m).hom ≫ c ⊴ₗ t d m ≫ t c (d ⊙ₗ m)) :
    ∃ u : ∀ m : M, m ⟶ m, (∀ {m m' : M} (g : m ⟶ m'), g ≫ u m' = u m ≫ g) ∧
      (∀ m : M, IsIso (u m)) ∧ (∀ m : M, dagger (u m) = u m) ∧
      (∀ (m S : M) [Simple S] (g : S ⟶ m),
        ∃ r : ℝ, 0 ≤ r ∧ g ≫ u m ≫ dagger g = (r : ℂ) • 𝟙 S) ∧
      ∀ (c : C) (m : M), t c m ≫ u (c ⊙ₗ m) = c ⊴ₗ u m := by
  have htE : ∀ (c : C) (m : M),
      HasEigenvalues (A := End (c ⊙ₗ m)) (t c m) (((↑) : ℝ → ℂ) '' Set.Ioi 0) := fun c m =>
    have := iso c m
    hasEigenvalues_of_isIso_of_forall_simple (t c m) (sa c m) fun S _ w => pos c m S w
  let ℓ : ∀ (c : C) (m : M), c ⊙ₗ m ⟶ c ⊙ₗ m := fun c m =>
    fcalc (A := End (c ⊙ₗ m)) lg (t c m)
  -- the logarithm is an additive cocycle
  have hℓc : ∀ (c d : C) (m : M), ℓ (c ⊗ d) m ≫ (αₗ c d m).hom =
      (αₗ c d m).hom ≫ c ⊴ₗ ℓ d m + (αₗ c d m).hom ≫ ℓ c (d ⊙ₗ m) := by
    intro c d m
    let e := (αₗ c d m).symm
    let b₁ : End (c ⊙ₗ d ⊙ₗ m) := End.actionRightAlgHom c (d ⊙ₗ m) (t d m)
    let b₂ : End (c ⊙ₗ d ⊙ₗ m) := t c (d ⊙ₗ m)
    have hb₁ : HasEigenvalues b₁ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := (htE d m).map _
    have hb₂ : HasEigenvalues b₂ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := htE c (d ⊙ₗ m)
    have hcb : Commute b₂ b₁ := by
      change c ⊴ₗ t d m ≫ t c (d ⊙ₗ m) = t c (d ⊙ₗ m) ≫ c ⊴ₗ t d m
      simpa only [id_actionHom] using nat (𝟙 c) (t d m)
    have hab : End.conjAlgHom (αₗ c d m) (t (c ⊗ d) m) = b₂ * b₁ := by
      change (αₗ c d m).inv ≫ t (c ⊗ d) m ≫ (αₗ c d m).hom = c ⊴ₗ t d m ≫ t c (d ⊙ₗ m)
      rw [coc, Iso.inv_hom_id_assoc]
    have h1 := (htE (c ⊗ d) m).fcalc_map (End.conjAlgHom (αₗ c d m)) lg
    rw [hab, hb₂.fcalc_mul hb₁ hcb (fun x hx y hy => lg_mul hx hy),
      (htE d m).fcalc_map (End.actionRightAlgHom c (d ⊙ₗ m))] at h1
    have h2 : ℓ c (d ⊙ₗ m) + c ⊴ₗ ℓ d m =
        (αₗ c d m).inv ≫ ℓ (c ⊗ d) m ≫ (αₗ c d m).hom := h1
    rw [← Preadditive.comp_add, add_comm, h2, Iso.hom_inv_id_assoc]
  have hℓsa : ∀ (c : C) (m : M), dagger (ℓ c m) = ℓ c m :=
    fun c m => dagger_fcalc (t c m) (sa c m) fun r => Complex.conj_ofReal _
  obtain ⟨η, hηn, hη⟩ := exists_natEnd_of_actionCocycle ℓ
    (fun f g => comp_fcalc_eq_fcalc_comp (f ⊙ₗₘ g) (htE _ _) (htE _ _) (nat f g) lg) hℓc
  -- its self-adjoint part is a primitive
  let θ : ∀ m : M, m ⟶ m := fun m => (2⁻¹ : ℂ) • (η m + dagger (η m))
  have hθn : ∀ {m m' : M} (g : m ⟶ m'), g ≫ θ m' = θ m ≫ g := by
    intro m m' g
    have h1 : g ≫ dagger (η m') = dagger (η m) ≫ g := by
      have := congrArg dagger (hηn (dagger g))
      rw [dagger_comp, dagger_comp, dagger_dagger] at this
      exact this.symm
    simp only [θ, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add,
      Preadditive.add_comp, hηn g, h1]
  have hθsa : ∀ m : M, dagger (θ m) = θ m := by
    intro m
    change dagger ((2⁻¹ : ℂ) • (η m + dagger (η m))) = (2⁻¹ : ℂ) • (η m + dagger (η m))
    rw [dagger_smul, map_add, dagger_dagger, add_comm, map_inv₀, map_ofNat]
  have hθ : ∀ (c : C) (m : M), ℓ c m = c ⊴ₗ θ m - θ (c ⊙ₗ m) := by
    intro c m
    have h2 : ℓ c m = c ⊴ₗ dagger (η m) - dagger (η (c ⊙ₗ m)) := by
      have := congrArg dagger (hη c m)
      rwa [hℓsa, map_sub, hdag] at this
    simp only [θ, ActionLinear.actionHomRight_smul, ActionLinear.actionHomRight_add (k := ℂ),
      ← smul_sub]
    have h3 : ℓ c m + ℓ c m = c ⊴ₗ η m + c ⊴ₗ dagger (η m) -
        (η (c ⊙ₗ m) + dagger (η (c ⊙ₗ m))) := by
      rw [add_sub_add_comm, ← hη, ← h2]
    rw [← h3, ← two_smul ℂ (ℓ c m), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  -- the exponential of the primitive
  have hθE : ∀ m : M, HasEigenvalues (A := End m) (θ m) (Set.range ((↑) : ℝ → ℂ)) :=
    fun m => hasEigenvalues_of_dagger_eq_self (θ m) (hθsa m)
  let u : ∀ m : M, m ⟶ m := fun m => fcalc (A := End m) ex (θ m)
  have hpos : ∀ r : ℝ, ∃ x : ℝ, 0 < x ∧ ex r = x := fun r => ⟨_, Real.exp_pos _, rfl⟩
  refine ⟨u, fun g => comp_fcalc_eq_fcalc_comp g (hθE _) (hθE _) (hθn g) ex,
    fun m => isIso_fcalc (θ m) (hθsa m) hpos,
    fun m => dagger_fcalc (θ m) (hθsa m) fun r => Complex.conj_ofReal _,
    fun m S _ w => exists_comp_fcalc_comp_dagger (θ m) (hθsa m) hpos S w, fun c m => ?_⟩
  let T : End (c ⊙ₗ m) := t c m
  let p : End (c ⊙ₗ m) := θ (c ⊙ₗ m)
  let q : End (c ⊙ₗ m) := End.actionRightAlgHom c m (θ m)
  have hp : HasEigenvalues p (Set.range ((↑) : ℝ → ℂ)) := hθE (c ⊙ₗ m)
  have hT : HasEigenvalues T (((↑) : ℝ → ℂ) '' Set.Ioi 0) := htE c m
  have hℓE : HasEigenvalues (fcalc lg T) (Set.range ((↑) : ℝ → ℂ)) :=
    hasEigenvalues_of_dagger_eq_self (ℓ c m) (hℓsa c m)
  have hcomm : Commute p (fcalc lg T) := by
    change ℓ c m ≫ θ (c ⊙ₗ m) = θ (c ⊙ₗ m) ≫ ℓ c m
    exact hθn (ℓ c m)
  have hsum : p + fcalc lg T = q := by
    change θ (c ⊙ₗ m) + ℓ c m = c ⊴ₗ θ m
    rw [hθ, add_sub_cancel]
  have hexlg : fcalc ex (fcalc lg T) = T := by
    rw [hT.fcalc_fcalc ex lg, hT.fcalc_congr (ψ := fun x => x), hT.fcalc_id]
    rintro x ⟨r, hr, rfl⟩
    simp [ex, lg, Real.exp_log hr]
  have h5 := hp.fcalc_add hℓE hcomm (fun x _ y _ => ex_add x y)
  rw [hsum, hexlg] at h5
  have h6 : fcalc ex q = End.actionRightAlgHom c m (fcalc ex (θ m : End m)) :=
    (hθE m).fcalc_map _ ex
  rw [h6] at h5
  exact h5.symm

end TensorCat
