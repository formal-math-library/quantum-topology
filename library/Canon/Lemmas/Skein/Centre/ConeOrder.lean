/-
The key of the cone of a pants pattern in a linearly ordered group, and the least degree of an
isotopy class on the triangular cone.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeMinimal

/-!
# The ordered key and the least degree on the cone of a pants pattern

The leading-term criteria for the skein algebra of a closed surface triangulated along a pants
pattern `Q` (`Skein.SkeinAlgebra.center_le_map_of_leading_isNormalCurve` and its companions) ask
for a key with values in a linearly ordered group and for a degree which is least, in every
isotopy class, on the curves of the triangular cone.  This file puts the key and the degree of
`Canon.Lemmas.Skein.ClosedDomain.ConeInstance` in this form.

## Main definitions and results

* `Surface.PantsPattern.lexConeKey`: the key `Surface.PantsPattern.coneKey` as a function on a
  finite linearly ordered index set, with the lexicographic order; it is additive
  (`Surface.PantsPattern.lexConeKey_add`) and takes the same value on two edge numbers exactly
  when their keys agree (`Surface.PantsPattern.lexConeKey_eq_iff`).
* `Surface.IdealTriangulation.IsNormalCurve.coneDegree_le_of_triangularCone`: a subset in
  normal position with edge numbers in the triangular cone has the least degree among the
  subsets in normal position which are isotopic to it in the closed surface.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum

noncomputable section

namespace Surface

namespace PantsPattern

variable {P Γ : Type*} [Fintype P] [Fintype Γ] (Q : PantsPattern P Γ)

/-- The key of edge numbers of a pants pattern as an element of a linearly ordered group: the
function `Surface.PantsPattern.coneKey`, its finite index set numbered, with the lexicographic
order. -/
def lexConeKey (k : Γ ⊕ P × Fin 3 × Bool → ℤ) :
    Lex (Fin (Fintype.card (Γ ⊕ (P × Fin 3) × (P × Fin 3))) → ℤ) :=
  toLex fun i => Q.coneKey k ((Fintype.equivFin (Γ ⊕ (P × Fin 3) × (P × Fin 3))).symm i)

/-- Two edge numbers have the same ordered key exactly when they have the same key. -/
theorem lexConeKey_eq_iff {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} :
    Q.lexConeKey k = Q.lexConeKey k' ↔ Q.coneKey k = Q.coneKey k' := by
  constructor
  · intro h
    funext q
    have h1 := congrFun (toLex.injective h)
      (Fintype.equivFin (Γ ⊕ (P × Fin 3) × (P × Fin 3)) q)
    simpa using h1
  · intro h
    simp only [lexConeKey, h]

/-- The ordered key is additive. -/
theorem lexConeKey_add (k k' : Γ ⊕ P × Fin 3 × Bool → ℤ) :
    Q.lexConeKey (k + k') = Q.lexConeKey k + Q.lexConeKey k' := by
  simp only [lexConeKey, Q.coneKey_add]
  rfl

end PantsPattern

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {P Γ : Type*} [Fintype P]
  [Fintype Γ] {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ}

/-- **The triangular cone has the least degree in every isotopy class.**  Let the connected
surface `S` without boundary be triangulated by a pants pattern `Q` such that every pants curve
has a non-zero value under integers on the curves which add up to zero around every pair of
pants, and let `lam` be the smooth ideal triangulation of the complement of the vertices.  If
`C` is in normal position with edge numbers `k` in the triangular cone and `C'` is in normal
position with edge numbers `k'`, and the two are isotopic in `S`, then the degree of `k` is at
most the degree of `k'`. -/
theorem IsNormalCurve.coneDegree_le_of_triangularCone [ConnectedSpace S]
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (hω : ∀ i, ∃ v : Γ → ℤ, v i ≠ 0 ∧
      ∀ p, v (Q.curve p 0) + v (Q.curve p 1) + v (Q.curve p 2) = 0)
    {C C' : Set U} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} (hC : lam.IsNormalCurve C k)
    (hk : k ∈ Q.triangularConeVectors) (hC' : lam.IsNormalCurve C' k')
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C')) :
    PantsPattern.coneDegree k ≤ PantsPattern.coneDegree k' := by
  obtain ⟨h1, h2⟩ := hC.apply_inl_le_and_sum_le_of_triangularCone hST hQ hω hk hC' hiso
  have hnn : ∀ c, 0 ≤ k (inl c) := fun c => (hk.2.1 c).le
  have hs : ∑ c, k (inl c) ≤ ∑ c, k' (inl c) := Finset.sum_le_sum fun c _ => h1 c
  have hs0 : 0 ≤ ∑ c, k (inl c) := Finset.sum_nonneg fun c _ => hnn c
  rw [PantsPattern.coneDegree, PantsPattern.coneDegree, Prod.Lex.toLex_le_toLex]
  by_cases h5 : ∑ c, k (inl c) = ∑ c, k' (inl c)
  · right
    refine ⟨by rw [h5], ?_⟩
    have h6 : ∀ c, k (inl c) = k' (inl c) := by
      have := (Finset.sum_eq_sum_iff_of_le fun c _ => h1 c).1 h5
      exact fun c => this c (Finset.mem_univ c)
    have h7 := h2 h6
    change (∑ e, k e).toNat ≤ (∑ e, k' e).toNat
    omega
  · left
    change (∑ c, k (inl c)).toNat < (∑ c, k' (inl c)).toNat
    omega

end IdealTriangulation

end Surface
