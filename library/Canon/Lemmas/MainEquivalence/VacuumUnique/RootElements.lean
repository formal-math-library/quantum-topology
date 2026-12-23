import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Groups.RootLifts

/-!
# Root elements along an isogeny

Root homomorphisms of two groups agree along a homomorphism, up to a constant, if their tangent
vectors do.  So an isogeny takes the root elements of a root to those of the root with which it is
matched, up to a constant.

## Main results

* `HopfAlgebra.IsRootHom.comp_eq`: root homomorphisms with proportional tangent vectors.
* `MainEquivalence.IsIsogeny.exists_comap_x`: root elements along an isogeny.
-/

noncomputable section

open Polynomial

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'} {X X' : Type*} [AddCommGroup X]
  [AddCommGroup X']

omit [CharZero k] in
/-- A root homomorphism has a tangent vector, which is not zero. -/
theorem IsRootHom.exists_toForm_eq {T : H →ₐc[k] AddMonoidAlgebra k X} {α : X} {u : H →ₐ[k] k[X]}
    (hu : IsRootHom (T : H →ₐ[k] AddMonoidAlgebra k X) α u) : ∃ ξ : PointDerivation k H, ξ ≠ 0 ∧
      ∀ a, PointDerivation.toForm k H ξ a = (u a).coeff 1 := by
  let ξ : PointDerivation k H := PointDerivation.mk (lcoeff k 1 ∘ₗ u.toLinearMap) fun a b => by
    simp [mul_coeff_one, hu.coeff_zero]
  have hξ a : PointDerivation.toForm k H ξ a = (u a).coeff 1 := rfl
  refine ⟨ξ, fun h => ?_, hξ⟩
  obtain ⟨a, ha⟩ := hu.1 .X
  have := hξ a
  rw [h, ha, coeff_X_one] at this
  simp at this

/-- Root homomorphisms with proportional tangent vectors agree up to a constant. -/
theorem IsRootHom.comp_eq {T : H →ₐc[k] AddMonoidAlgebra k X} {α : X} {u : H →ₐ[k] k[X]}
    (hu : IsRootHom (T : H →ₐ[k] AddMonoidAlgebra k X) α u)
    {T' : H' →ₐc[k] AddMonoidAlgebra k X'} {α' : X'} {u' : H' →ₐ[k] k[X]}
    (hu' : IsRootHom (T' : H' →ₐ[k] AddMonoidAlgebra k X') α' u') {ξ : PointDerivation k H}
    (hξ : ∀ a, PointDerivation.toForm k H ξ a = (u a).coeff 1) {ξ' : PointDerivation k H'}
    (hξ' : ∀ a, PointDerivation.toForm k H' ξ' a = (u' a).coeff 1) {c : k}
    (h : PointDerivation.map φ ξ' = c • ξ) :
    u'.comp (φ : H →ₐ[k] H') = (aeval (C c * .X)).comp u := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hc (p : k[X]) (n : ℕ) : (aeval (C c * .X : k[X]) p).coeff n = p.coeff n * c ^ n :=
    comp_C_mul_X_coeff
  refine AlgHom.ext fun a => Polynomial.ext fun n => ?_
  change (u' (φ a)).coeff n = (aeval (C c * .X : k[X]) (u a)).coeff n
  induction n generalizing a with
  | zero =>
    rw [hc, hu.coeff_zero, hu'.coeff_zero]
    simp
  | succ n ih =>
    have h₁ := congrArg (coeff · n) (hu'.apply_invariantDerivation hξ' (φ a))
    have h₂ : invariantDerivation k H (c • ξ) a = c • invariantDerivation k H ξ a := by
      rw [invariantDerivation_apply, invariantDerivation_apply, map_smul, WithConv.toConv_smul,
        map_smul]
      rfl
    have h₃ := congrArg (coeff · n) (hu.apply_invariantDerivation hξ a)
    simp only [coeff_derivative] at h₁ h₃
    rw [invariantDerivation_map, ih, h, h₂, hc, map_smul, coeff_smul, h₃] at h₁
    refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) (h₁.symm.trans ?_)
    rw [hc, smul_eq_mul]
    ring

end HopfAlgebra

namespace MainEquivalence.IsIsogeny

open HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]

/-- **Root elements along an isogeny** are root elements, up to a constant. -/
theorem exists_comap_x (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)
    {ι₁ ι₂ Y₁ Y₂ : Type u} [AddCommGroup Y₁] [AddCommGroup Y₂] {D₁ : CellDatum k H₁ ι₁ X₁ Y₁}
    {D₂ : CellDatum k H₂ ι₂ X₂ Y₂} (hD₁ : D₁.torus = P₁.torus) (hD₂ : D₂.torus = P₂.torus)
    {i : ι₁} {j : ι₂} (hij : f (D₂.P.root j) = D₁.P.root i) :
    ∃ c : k, c ≠ 0 ∧ ∀ {R : Type u} [CommRing R] [Algebra k R] (r : R),
      Points.comap φ (D₁.x i r) = D₂.x j (c • r) := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  obtain ⟨ξ₁, hn₁, hξ₁⟩ := (D₁.isRootHom i).exists_toForm_eq
  obtain ⟨ξ₂, hn₂, hξ₂⟩ := (D₂.isRootHom j).exists_toForm_eq
  have hm₁ : PointDerivation.map φ ξ₁ ∈ P₂.weightSpace (D₂.P.root j) := by
    refine h.map_mem_weightSpace (P₁.mem_weightSpace_iff_forall_lie.2 fun l => ?_)
    rw [hij, ← hD₁]
    exact (D₁.isRootHom i).lie_torusLie hξ₁ l
  have hm₂ : ξ₂ ∈ P₂.weightSpace (D₂.P.root j) :=
    P₂.mem_weightSpace_iff_forall_lie.2 fun l => by
      rw [← hD₂]
      exact (D₂.isRootHom j).lie_torusLie hξ₂ l
  have hr : D₂.P.root j ∈ P₂.roots := by
    refine ⟨fun h0 => ?_, fun h0 => hn₂ ((Submodule.eq_bot_iff _).1 h0 _ hm₂)⟩
    have h2 := D₂.P.root_coroot'_eq_pairing j j
    rw [h0, map_zero, RootPairing.pairing_same] at h2
    omega
  obtain ⟨ι, -, R, b, F, -, -, -, hR, -⟩ := exists_decomposition h₂ P₂
  obtain ⟨m, hm⟩ := hR.range_root.symm ▸ hr
  have hs {ξ} (hξ : ξ ∈ P₂.weightSpace (D₂.P.root j)) : ∃ c : k, c • F.rootVec m = ξ :=
    Submodule.mem_span_singleton.1 ((F.weightSpace_root m).le
      (mem_weightSpace_adjointComodule_iff.2 (hm ▸ P₂.mem_weightSpace_iff_forall_lie.1 hξ)))
  obtain ⟨c₁, e₁⟩ := hs hm₁
  obtain ⟨c₂, e₂⟩ := hs hm₂
  have hc₁ : c₁ ≠ 0 := fun h0 => hn₁ (h.injective_map h₁ (by rw [← e₁, h0, zero_smul, map_zero]))
  have hc₂ : c₂ ≠ 0 := fun h0 => hn₂ (by rw [← e₂, h0, zero_smul])
  have key := (D₂.isRootHom j).comp_eq (D₁.isRootHom i) hξ₂ hξ₁ (φ := φ) (c := c₁ * c₂⁻¹) (by
    rw [← e₁, ← e₂, smul_smul, inv_mul_cancel_right₀ hc₂])
  refine ⟨c₁ * c₂⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₂), fun {R} _ _ r => Units.ext
    (WithConv.ext (AlgHom.ext fun a => ?_))⟩
  refine (congrArg (aeval r) (AlgHom.congr_fun key a)).trans ?_
  change aeval r (aeval _ _) = aeval _ _
  rw [← aeval_algHom_apply]
  congr 1
  simp [Algebra.smul_def]

end MainEquivalence.IsIsogeny

end
