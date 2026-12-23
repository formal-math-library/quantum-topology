import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalSquare
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PairEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.DeformationUnique
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The formal monodromy and a braiding of the deformations

Let the exchanged twist of `F` satisfy the cocycle identity against the KZ associator and carry
`exp (ℏt/2)` to the exchanged `R`, and suppose that on the square of the deformation of `V` through
a trivialisation a braiding is conjugated by the
exchanged twist to the exchange after `exp (ℏt/2)`. Then on every deformation `W` of `V` the formal
monodromy is isomorphic to the representation of that braiding on the tensor power of `W`.

## Main results

* `Canon.FiniteType.KZ.squareAction_eq_adicEval`: series act on the square of `V⟦ℏ⟧` by values.
* `Canon.FiniteType.KZ.exists_intertwiner_deformation`: the isomorphism.
-/

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower

noncomputable section

namespace Canon.FiniteType.KZ

open EnvelopingPower WeightRepresentation QuantumGroup

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {n : ℕ}

variable (V) in
/-- The action of a series in two legs on the square of `V⟦ℏ⟧`. -/
def squareAction (u : PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2)) :
    Module.End (PowerSeries ℂ)
      ((PowerSeries ℂ ⊗[ℂ] V) ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] V)) :=
  (distribBaseChange ℂ (PowerSeries ℂ) V V).conj (seriesEnd ℂ _
    (PowerSeries.map (twoPlaceAction (D.lieAlgebra ℂ) V).toRingHom u))

/-- The exchange of the factors of the square of `V⟦ℏ⟧` is the extension of that of `V ⊗ V`. -/
theorem conj_seriesEnd_C_comm :
    (distribBaseChange ℂ (PowerSeries ℂ) V V).conj (seriesEnd ℂ _
        (PowerSeries.C (TensorProduct.comm ℂ V V).toLinearMap)) =
      (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
        (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (distribBaseChange ℂ (PowerSeries ℂ) V V).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  refine LinearMap.congr_fun (f := (distribBaseChange ℂ (PowerSeries ℂ) V V).toLinearMap ∘ₗ
    seriesEnd ℂ _ (PowerSeries.C (TensorProduct.comm ℂ V V).toLinearMap))
    (g := (TensorProduct.comm (PowerSeries ℂ) _ _).toLinearMap ∘ₗ
      (distribBaseChange ℂ (PowerSeries ℂ) V V).toLinearMap)
    (TensorProduct.AlgebraTensorModule.curry_injective
      (LinearMap.ext_ring (TensorProduct.ext' fun v w => ?_))) y
  simp [seriesEnd_C]

/-- An endomorphism that the action of a series conjugates to the exchange after `exp (ℏt/2)` is
the exchange after the series to which it carries that exponential. -/
theorem eq_conj_seriesEnd_squareSeries
    {G S E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    (hS : S * G = legUnit ![some 1, some 0] G * E)
    {c : Module.End (PowerSeries ℂ)
      ((PowerSeries ℂ ⊗[ℂ] V) ⊗[PowerSeries ℂ] (PowerSeries ℂ ⊗[ℂ] V))}
    (hc : c ∘ₗ squareAction V G.val = squareAction V G.val ∘ₗ
      (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
        (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val) :
    c = (distribBaseChange ℂ (PowerSeries ℂ) V V).conj
      (seriesEnd ℂ _ (squareSeries V S.val)) := by
  set ι := PowerSeries.map (twoPlaceAction (D.lieAlgebra ℂ) V).toRingHom
  set δ := distribBaseChange ℂ (PowerSeries ℂ) V V
  have hsq : squareSeries V E.val =
      PowerSeries.C (TensorProduct.comm ℂ V V).toLinearMap * ι E.val :=
    PowerSeries.ext fun m => by simp [ι, squareSeries, PowerSeries.coeff_C_mul]
  have hmul : ∀ x y, δ.conj (seriesEnd ℂ _ (x * y)) =
      δ.conj (seriesEnd ℂ _ x) ∘ₗ δ.conj (seriesEnd ℂ _ y) := fun x y => by
    rw [map_mul (seriesEnd ℂ _), Module.End.mul_eq_comp, LinearEquiv.conj_comp]
  have hone : δ.conj (seriesEnd ℂ _ (ι G.val)) ∘ₗ δ.conj (seriesEnd ℂ _ (ι G⁻¹.val)) =
      LinearMap.id := by
    rw [← hmul, ← map_mul, Units.mul_inv, map_one, map_one, Module.End.one_eq_id,
      LinearEquiv.conj_id]
  simp only [squareAction] at hc
  rw [← conj_seriesEnd_C_comm, ← hmul, ← hmul, ← hsq, ← squareSeries_mul hS, hmul] at hc
  rw [← LinearMap.comp_id c, ← hone, ← LinearMap.comp_assoc, hc, LinearMap.comp_assoc, hone,
    LinearMap.comp_id]

/-- On the square of the extension of `V` a series in two legs acts by the value of the action
of two legs. -/
theorem squareAction_eq_adicEval (hD : D.IsFiniteType)
    (u : PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2)) :
    squareAction V u = adicEval (pairEnvAction ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ))
      ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ))) u := by
  refine (adicEval_eq_seriesEnd hD _ (fun x => ⟨?_, ?_⟩) u).symm
  · rw [(pairEnvAction_leg _ _ x).1, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  · rw [(pairEnvAction_leg _ _ x).2, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl

/-- The formal monodromy is isomorphic to the representation of a braiding on the tensor power of
a deformation `W` of `V`, if on the deformation through a trivialisation the exchanged twist
conjugates the braiding to the exchange after `exp (ℏt/2)`. -/
theorem exists_intertwiner_deformation (hD : D.IsFiniteType)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : IsQuasitriangularTensor t)
    {ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}
    (hρ : IsFormalMonodromy t ρ) {d : I → ℂˣ}
    (τ : FormalQuantumGroup.EnvelopingTrivialisation D d)
    (hq : ∀ i, formalExp (1 / 2 : ℂ) ^ D.d i = FormalQuantumGroup.q d i)
    {F R E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    (hE : E.val = halfExp t) (hΦ : Φ.val = associatorAt t kzSeries)
    (hG : legUnit ![some 0, some 1, none] (legUnit ![some 1, some 0] F) *
        legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] F) =
      legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] F) *
        legUnit ![some 0, some 1, some 1] (legUnit ![some 1, some 0] F) * Φ)
    (hS : legUnit ![some 1, some 0] R * legUnit ![some 1, some 0] F =
      legUnit ![some 1, some 0] (legUnit ![some 1, some 0] F) * E)
    {b : BraidedCategory (WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ)))}
    (hb : (b.braiding (formalDeformation V τ hD hq) (formalDeformation V τ hD hq)).hom.toLinearMap
        ∘ₗ squareAction V (legUnit ![some 1, some 0] F).val =
      squareAction V (legUnit ![some 1, some 0] F).val ∘ₗ
        (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
          (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val)
    {W : WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ))}
    (hW : IsQuantumDeformation V W) :
    ∃ e : (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) ≃ₗ[PowerSeries ℂ]
        ⨂[PowerSeries ℂ] _ : Fin n, W.space,
      ∀ (i : Fin (n - 1)) (p p' : Fin n) (h : p ≠ p'), (p : ℕ) = i → (p' : ℕ) = i + 1 →
        e.toLinearMap ∘ₗ (ρ (BraidGroup.σ i) :
            Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) =
          pairMap (b.braiding W W).hom.toLinearMap h ∘ₗ e.toLinearMap := by
  have hb₀ := eq_conj_seriesEnd_squareSeries (V := V) hS hb
  obtain ⟨φ⟩ := (isQuantumDeformation_formalDeformation τ hD hq (fun m hm =>
    formalExp_pow_ne_one (by norm_num) m (Nat.pos_of_ne_zero hm))
      (constantCoeff_formalExp _)).nonempty_iso hW
  let f : (PowerSeries ℂ ⊗[ℂ] V) ≃ₗ[PowerSeries ℂ] W.space :=
    LinearEquiv.ofLinearMap φ.hom.toLinearMap φ.inv.toLinearMap
      (congrArg (·.toLinearMap) φ.inv_hom_id) (congrArg (·.toLinearMap) φ.hom_inv_id)
  refine exists_intertwiner ht hρ hΦ hE hG hS f (b.braiding W W).hom.toLinearMap ?_
  rw [← hb₀]
  exact (congrArg (·.toLinearMap) (BraidedCategory.braiding_naturality φ.hom φ.hom)).symm

end Canon.FiniteType.KZ

end
