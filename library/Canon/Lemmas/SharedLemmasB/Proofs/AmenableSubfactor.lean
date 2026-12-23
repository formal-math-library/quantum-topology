/-
Amenable subfactors: by the principal graph of bimodules and by that of a Jones tower.
-/
import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Lemmas.SharedLemmasB.Proofs.PointedGraph
import Canon.Lemmas.SharedLemmasB.Proofs.SubfactorModels
import Canon.Lemmas.Subfactor.FiniteIndexExpectation
import Canon.Subfactor.ADE.Proofs.Shapes
import Canon.Subfactor.Amenable
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# Amenable subfactors by bimodules and by Jones towers

An inclusion `N ≤ M` of factors of type II₁ on a Hilbert space has copies `P ⊆ M'` in which `M'`
is an algebra with a trace and no Hilbert space is given. The inclusion is amenable when the
squared norm of its principal graph is its index. For `N ≤ M` the vertices of this graph are
bimodules, for `P` they are classes of projections in the relative commutants of a Jones tower.
A copy that preserves the traces is amenable exactly when the inclusion is.

## Main results

* `SharedLemmasB.isPimsnerPopaBasis_iff_copy`: the two inclusions have the same finite bases.
* `SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex`: their indices are both finite or both not.
* `SharedLemmasB.isAmenable_iff_copy`: they are both amenable or both not.
-/

namespace SharedLemmasB

open Subfactor VonNeumannAlgebra
open Canon.FiniteVonNeumannAlgebra (tr tr_one)

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {M' : Type v} [CStarAlgebra M']
  [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
  {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra} {P : Canon.Subfactor M'}

/-- An isomorphism that preserves the traces carries the finite Pimsner–Popa bases of `M'` over `P`
to those of `M` over `N`. -/
theorem isPimsnerPopaBasis_iff_copy (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x)) (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P)
    (B : Finset M') :
    IsPimsnerPopaBasis N M τ (traceExpectation N τ) (fun b : B => (θ b : H →L[ℂ] H)) ↔
      P.IsPimsnerPopaBasis B := by
  have key (x : M') : (θ (∑ b ∈ B, b * (P.condExp (star b * x) : M')) : H →L[ℂ] H) =
      ∑ b : B, (θ b : H →L[ℂ] H) * traceExpectation N τ (star (θ b : H →L[ℂ] H) * θ x) := by
    rw [← Finset.sum_coe_sort, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, MulMemClass.coe_mul, SubfactorModels.coe_condExp hNM hτ θ hθ hP, map_mul,
      map_star, MulMemClass.coe_mul, StarMemClass.coe_star]
  rw [P.isPimsnerPopaBasis_iff]
  refine ⟨fun h x => θ.injective (Subtype.ext ((key x).trans (h.isQuasiBasis.2 _ (θ x).2))),
    fun h => IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor ⟨fun b => (θ b).2, fun x hx => ?_⟩
      hN hM ⟨hτ.isFaithfulTracialState, hτ.isExpectation_traceExpectation hNM,
        fun _ hx => hτ.traceExpectation_trace hNM hx⟩⟩
  obtain ⟨y, hy⟩ := θ.surjective ⟨x, hx⟩
  obtain rfl : (θ y : H →L[ℂ] H) = x := congrArg Subtype.val hy
  rw [← key, h]

/-- An inclusion of factors of type II₁ has finite index exactly when a copy of it has. -/
theorem jonesIndex_ne_top_iff_hasFiniteIndex (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) : jonesIndex N M ≠ ⊤ ↔ P.HasFiniteIndex := by
  refine ⟨fun h => hasFiniteIndex_other_of_starAlgEquiv hM.1 hNM hτ h θ hθ P hP, fun h => ?_⟩
  obtain ⟨B, hB⟩ := P.exists_isPimsnerPopaBasis h
  exact ((isPimsnerPopaBasis_iff_copy hN hM hNM hτ hθ hP B).2 hB).jonesIndex_ne_top

/-- For an inclusion of finite index and a copy of it with a Jones tower, the indices agree and the
principal graphs have the same norm. -/
theorem jonesIndex_eq_and_graphNorm_eq (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (T : P.JonesTower) {V : Type w}
    {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) :
    jonesIndex N M = P.index ∧ Γ.graphNorm = T.principalGraph.graphNorm := by
  obtain ⟨U, e, hU, he, hJ⟩ := exists_isJonesTower_union hN hM hNM hτ hΓ.2.2.2.1 θ hθ P hP T
  have h1 : T.unionTr (e 1) = ((P.index.toReal⁻¹ : ℝ) : ℂ) := by
    have h := T.tr_incl_mul_proj 0 1
    rwa [map_one, one_mul, tr_one, mul_one, ← T.unionTr_toUnion (0 + 2), ← he 0] at h
  refine ⟨?_, ?_⟩
  · rw [hJ.jonesIndex_eq, h1, Complex.ofReal_re, inv_inv, ENNReal.ofReal_toReal T.hasFiniteIndex]
  · rw [graphNorm_principalGraph_eq_principalGraphOfTower T hU he hJ]
    exact graphNorm_eq_of_isomorphic
      ((SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hJ Γ).1 hΓ)

/-- **Amenability in the two settings.** An inclusion of factors of type II₁ is amenable exactly
when a copy of it that preserves the traces is amenable. -/
theorem isAmenable_iff_copy (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) (hθ : ∀ x, tr x = τ (θ x))
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) : IsAmenable N M ↔ P.IsAmenable := by
  constructor
  · rintro ⟨-, -, -, hfin, V, Γ, hΓ, h⟩
    have hf := (jonesIndex_ne_top_iff_hasFiniteIndex hN hM hNM hτ hθ hP).1 hfin
    obtain ⟨T⟩ := P.nonempty_jonesTower hf
    obtain ⟨h1, h2⟩ := jonesIndex_eq_and_graphNorm_eq hN hM hNM hτ hθ hP T
      (Γ := Γ) ⟨hN, hM, hNM, hfin, hΓ⟩
    exact ⟨hf, T, by rw [← h1, ← h2, h]⟩
  · rintro ⟨hf, T, h⟩
    have hfin := (jonesIndex_ne_top_iff_hasFiniteIndex hN hM hNM hτ hθ hP).2 hf
    obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM hfin
    obtain ⟨h1, h2⟩ := jonesIndex_eq_and_graphNorm_eq hN hM hNM hτ hθ hP T hΓ
    exact ⟨hN, hM, hNM, hfin, V, Γ, hΓ.2.2.2.2, by rw [h1, h2, h]⟩

end SharedLemmasB
