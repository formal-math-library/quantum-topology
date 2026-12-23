import Canon.Lemmas.MainEquivalence.Groups.ProductFactors
import Canon.Lemmas.MainEquivalence.VacuumUnique.RootElements

/-!
# Root elements along a projection of pinned groups

The projection of a pinned group to a factor maps the root elements of the roots of the factor to
its root elements, up to a constant, and all others to one.

## Main results

* `MainEquivalence.IsFactor.exists_comap_x`: the roots of the factor.
* `MainEquivalence.IsFactor.comap_x_eq_one`: the other roots.
-/

noncomputable section

open Coalgebra HopfAlgebra Polynomial

universe u

namespace MainEquivalence.IsFactor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' X X' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X'] {P : Pinning k H X}
  {P' : Pinning k H' X'} {φ : H' →ₐc[k] H} {f : X' →+ X} {g : X →+ X'} (h : IsFactor P P' φ f g)
  [Algebra.FiniteType k H] {ι ι' Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y']
  {D : CellDatum k H ι X Y} {D' : CellDatum k H' ι' X' Y'} (hD : D.torus = P.torus)

include h hD

/-- **The root elements of the roots of a factor** map to its root elements, up to a constant. -/
theorem exists_comap_x [ConnectedSpace (PrimeSpectrum H')] (h' : IsReductive k H')
    (hD' : D'.torus = P'.torus) {i : ι} {j : ι'} (hij : f (D'.P.root j) = D.P.root i) :
    ∃ c : k, c ≠ 0 ∧ ∀ {R : Type u} [CommRing R] [Algebra k R] (r : R),
      Points.comap φ (D.x i r) = D'.x j (c • r) := by
  have : Algebra.Smooth k H' := h'.1
  obtain ⟨ξ₁, hn₁, hξ₁⟩ := (D.isRootHom i).exists_toForm_eq
  obtain ⟨ξ₂, hn₂, hξ₂⟩ := (D'.isRootHom j).exists_toForm_eq
  have hw : ξ₁ ∈ P.weightSpace (f (D'.P.root j)) :=
    P.mem_weightSpace_iff_forall_lie.2 fun l => by
      rw [hij, ← hD]
      exact (D.isRootHom i).lie_torusLie hξ₁ l
  have hm₁ : PointDerivation.map φ ξ₁ ∈ P'.weightSpace (D'.P.root j) := h.map_mem_weightSpace hw
  have hm₂ : ξ₂ ∈ P'.weightSpace (D'.P.root j) :=
    P'.mem_weightSpace_iff_forall_lie.2 fun l => by
      rw [← hD']
      exact (D'.isRootHom j).lie_torusLie hξ₂ l
  have hr : D'.P.root j ∈ P'.roots := by
    refine ⟨fun h0 => ?_, fun h0 => hn₂ ((Submodule.eq_bot_iff _).1 h0 _ hm₂)⟩
    have h2 := D'.P.root_coroot'_eq_pairing j j
    rw [h0, map_zero, RootPairing.pairing_same] at h2
    omega
  obtain ⟨κ, -, R, b, F, -, -, -, hR, -⟩ := exists_decomposition h' P'
  obtain ⟨m, hm⟩ := hR.range_root.symm ▸ hr
  have hs {ξ} (hξ : ξ ∈ P'.weightSpace (D'.P.root j)) : ∃ c : k, c • F.rootVec m = ξ :=
    Submodule.mem_span_singleton.1 ((F.weightSpace_root m).le
      (mem_weightSpace_adjointComodule_iff.2 (hm ▸ P'.mem_weightSpace_iff_forall_lie.1 hξ)))
  obtain ⟨c₁, e₁⟩ := hs hm₁
  obtain ⟨c₂, e₂⟩ := hs hm₂
  have hc₁ : c₁ ≠ 0 := fun h0 => hn₁ (h.eq_zero_of_map _ hr.1 _ hw (by rw [← e₁, h0, zero_smul]))
  have hc₂ : c₂ ≠ 0 := fun h0 => hn₂ (by rw [← e₂, h0, zero_smul])
  have key := (D'.isRootHom j).comp_eq (D.isRootHom i) hξ₂ hξ₁ (φ := φ) (c := c₁ * c₂⁻¹) (by
    rw [← e₁, ← e₂, smul_smul, inv_mul_cancel_right₀ hc₂])
  refine ⟨c₁ * c₂⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₂), fun {R} _ _ r => Units.ext
    (WithConv.ext (AlgHom.ext fun a => ?_))⟩
  refine (congrArg (aeval r) (AlgHom.congr_fun key a)).trans ?_
  change aeval r (aeval _ _) = aeval _ _
  rw [← aeval_algHom_apply]
  congr 1
  simp [Algebra.smul_def]

/-- **The root elements of the other roots** map to one. -/
theorem comap_x_eq_one {i : ι} (hi : D.P.root i ∉ Set.range f) {R : Type u} [CommRing R]
    [Algebra k R] (r : R) : Points.comap φ (D.x i r) = 1 := by
  obtain ⟨ξ, hn, hξ⟩ := (D.isRootHom i).exists_toForm_eq
  have hw : ξ ∈ P.weightSpace (D.P.root i) := P.mem_weightSpace_iff_forall_lie.2 fun l => by
    rw [← hD]
    exact (D.isRootHom i).lie_torusLie hξ l
  have hr : D.P.root i ∈ P.roots :=
    ⟨fun h0 => hi (h0 ▸ ⟨0, map_zero f⟩), fun h0 => hn ((Submodule.eq_bot_iff _).1 h0 _ hw)⟩
  have h0 := h.map_eq_zero _ hr hi ξ hw
  have key (a : H') : D.root i (φ a) = C (counit (R := k) a) := Polynomial.ext fun n => by
    cases n with
    | zero =>
      rw [(D.isRootHom i).coeff_zero, coeff_C_zero]
      exact CoalgHomClass.counit_comp_apply φ a
    | succ n =>
      have h₁ := congrArg (coeff · n) ((D.isRootHom i).apply_invariantDerivation hξ (φ a))
      simp only [coeff_derivative] at h₁
      rw [invariantDerivation_map, h0] at h₁
      rw [coeff_C_succ]
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) (h₁.symm.trans ?_)
      simp [invariantDerivation_apply]
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  refine (congrArg (aeval r) (key a)).trans ?_
  rw [aeval_C]
  rfl

end MainEquivalence.IsFactor

end
