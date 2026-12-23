/-
The normalised propagator of the members of an alternating sum.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.FamilyPieces
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.MemberNodeForms
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.MemberNormalForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Normalised
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.MemberTubes
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.NodeComponents
import Canon.Manifold3.RationalHomologySphere

/-!
# The normalised propagator of the members

The solid tori of all members of an alternating sum of Y-graphs are one tube, each component is
at a leaf or at a slot of a node, and the node forms are prescribed at the latter.  The normalised
propagator of this tube is in normal form for every subfamily, and where the propagator was a sum
of products of leaf forms at pairs of two members, its changed forms are the sums of the products
of the changed leaf forms.

## Main definitions and results

* `Manifold3.KKT.leafComponent`, `Manifold3.KKT.nodeComponent`, `Manifold3.KKT.memberSign`.
* `Manifold3.KKT.changedForm_eq_product`: the changed form of a sum of products.
* `Manifold3.KKT.exists_tubeNormalForm_members`: the normal form of a subfamily.
* `Manifold3.KKT.exists_memberData`: **the data**.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Clasper
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold Node

/-- Three-space. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
  {S : Fin k → GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U O : Fin k → Set M.carrier}
  {e : 𝔼 → M.carrier} {r : ℝ} {τ : (p : M.carrier) → 𝔼 ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The component at the leaf of a slot. -/
def leafComponent
    (ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool) (l : ∀ i, Fin 3 → Fin (S i).numLeaves) (a : Fin k × Fin 3) :
    memberCores S :=
  ⟨a.1, ends a.1 (Sum.inl (l a.1 a.2))⟩

/-- The component at the node of a slot. -/
def nodeComponent
    (ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool) (v : ∀ i, Fin (S i).numNodes) (a : Fin k × Fin 3) :
    memberCores S :=
  ⟨a.1, ends a.1 (Sum.inr (Sum.inr (v a.1, a.2)))⟩

/-- The sign of the edge at a slot. -/
def memberSign (twist : ∀ i, Fin (S i).numEdges → Bool)
    (ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool) (l : ∀ i, Fin 3 → Fin (S i).numLeaves) (a : Fin k × Fin 3) : ℝ :=
  if twist a.1 (ends a.1 (Sum.inl (l a.1 a.2))).1 then 1 else -1

/-- The sign squares to one. -/
theorem memberSign_mul_self (twist : ∀ i, Fin (S i).numEdges → Bool)
    (ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool) (l : ∀ i, Fin 3 → Fin (S i).numLeaves) (a : Fin k × Fin 3) :
    memberSign twist ends l a * memberSign twist ends l a = 1 := by
  unfold memberSign
  split_ifs <;> norm_num

/-- **The changed form of a sum of products.**  At a pair of points of two members at which a
two-form is a sum of products of leaf forms, the forms along the leaves of either are the
combinations of the leaf forms of the other, and the node forms of all others vanish, the changed
form is the sum of the products of the changed leaf forms. -/
theorem changedForm_eq_product {N : Type*} [TopologicalSpace N] [ChartedSpace 𝔼 N]
    (η : (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (σ : Fin k × Fin 3 → ℝ) (K : Fin k × Fin 3 → Fin k × Fin 3 → ℝ)
    (φ ψ : Fin k × Fin 3 → (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {i j : Fin k}
    {x y : N} (c : Fin 3 → Fin 3 → ℝ) (α β : Fin 3 → 𝔼 →ₗ[ℝ] ℝ) (A B : 𝔼 × 𝔼)
    (hη : η (x, y) ![A, B] = ∑ p, ∑ q, c p q * (α p A.1 * β q B.2 - α p B.1 * β q A.2))
    (hψy : ∀ p (u : 𝔼), ψ (i, p) y ![u] = ∑ q, c p q * β q u)
    (hψx : ∀ q (u : 𝔼), ψ (j, q) x ![u] = ∑ p, c p q * α p u)
    (hK : ∀ p q, K (i, p) (j, q) = c p q)
    (hφx : ∀ i' p, i' ≠ i → φ (i', p) x = 0) (hφy : ∀ i' p, i' ≠ j → φ (i', p) y = 0) :
    changedForm η σ K φ ψ (x, y) ![A, B] =
      ∑ p, ∑ q, c p q *
        ((α p A.1 - σ (i, p) * φ (i, p) x ![A.1]) * (β q B.2 - σ (j, q) * φ (j, q) y ![B.2]) -
          (α p B.1 - σ (i, p) * φ (i, p) x ![B.1]) *
            (β q A.2 - σ (j, q) * φ (j, q) y ![A.2])) := by
  classical
  have hw : ∀ μ ν : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      crossWedge μ ν (x, y) ![A, B] =
        μ x ![A.1] * ν y ![B.2] - μ x ![B.1] * ν y ![A.2] := fun μ ν =>
    crossWedge_apply (x, y) ![A, B]
  have hl : ∀ i' p, i' ≠ i → ∀ u : 𝔼, φ (i', p) x ![u] = 0 := fun i' p h u => by
    rw [hφx i' p h]; rfl
  have hr : ∀ i' p, i' ≠ j → ∀ u : 𝔼, φ (i', p) y ![u] = 0 := fun i' p h u => by
    rw [hφy i' p h]; rfl
  refine (changedForm_apply (η := η) (x, y) ![A, B]).trans ?_
  simp only [hw, hη, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (fun i' _ hi => by simp [hl i' _ hi]) (by simp),
    Finset.sum_eq_single j (fun i' _ hj => by simp [hr i' _ hj]) (by simp),
    Finset.sum_eq_single i (fun i' _ hi => by simp [hl i' _ hi]) (by simp),
    Finset.sum_congr rfl fun p _ =>
      Finset.sum_eq_single j (fun i' _ hj => by simp [hr i' _ hj]) (by simp)]
  simp only [hψx, hψy, hK, Fin.sum_univ_three]
  ring

/-- **Shaped over a second member**: where a two-form is a sum of products of one-forms of which
those at the first point restrict to multiples of the angle on a solid torus, it is shaped along
this solid torus. -/
theorem exists_isTubeShaped_of_product {N : Type*} [TopologicalSpace N] [ChartedSpace 𝔼 N] {n : ℕ}
    {L : Knot.Link (𝓡 3) N n} (T : Knot.Tube L) (d : Fin n) {ρ : ℝ} (hρ : 0 < ρ) {Y : Set N}
    (η : (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Fin 3 → Fin 3 → ℝ) (δ : Fin 3 → ℝ) (α β : Fin 3 → N → 𝔼 →ₗ[ℝ] ℝ)
    (hη : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < ρ → ∀ y ∈ Y, ∀ A B : 𝔼 × 𝔼, η (T d (θ, w), y) ![A, B] =
      ∑ p, ∑ q, c p q * (α p (T d (θ, w)) A.1 * β q y B.2 - α p (T d (θ, w)) B.1 * β q y A.2))
    (hα : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < ρ → ∀ p (u : ℝ × ℂ),
      α p (T d (θ, w)) (T.deriv d (θ, w) u) = δ p / (2 * Real.pi) * u.1) :
    ∃ χ : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, T.IsTubeShaped d ρ Y η χ := by
  refine ⟨fun y => ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼 ℝ 0
    (∑ p, ∑ q, (δ p * c p q) • LinearMap.toContinuousLinearMap (β q y)),
    fun θ w hw y hy u v => ?_⟩
  rw [hη θ w hw y hy, hη 0 0 (by simpa using hρ) y hy]
  simp only [hα θ w hw, map_zero, zero_mul, sub_zero, mul_zero, Finset.sum_const_zero, add_zero]
  show _ = u.1.1 / (2 * Real.pi) *
      (∑ p, ∑ q, (δ p * c p q) • LinearMap.toContinuousLinearMap (β q y)) v.2 -
    v.1.1 / (2 * Real.pi) *
      (∑ p, ∑ q, (δ p * c p q) • LinearMap.toContinuousLinearMap (β q y)) u.2
  simp [Fin.sum_univ_three]
  ring

/-- **The form of a shape on a sum of products**: the combination of the one-forms at the second
point by the multiples of the angle of those at the first. -/
theorem eq_of_isTubeShaped_product {N : Type*} [TopologicalSpace N] [ChartedSpace 𝔼 N] {n : ℕ}
    {L : Knot.Link (𝓡 3) N n} {T : Knot.Tube L} {d : Fin n} {ρ : ℝ} {Y : Set N}
    {η : (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {ψ : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hρ : 0 < ρ)
    (hs : T.IsTubeShaped d ρ Y η ψ) {y : N} (hy : y ∈ Y) (c : Fin 3 → Fin 3 → ℝ) (δ : Fin 3 → ℝ)
    (α β : Fin 3 → 𝔼 →ₗ[ℝ] ℝ)
    (hη : ∀ A B : 𝔼 × 𝔼, η (T d (0, 0), y) ![A, B] =
      ∑ p, ∑ q, c p q * (α p A.1 * β q B.2 - α p B.1 * β q A.2))
    (hα : ∀ p, α p (T.deriv d (0, 0) (1, 0)) = δ p / (2 * Real.pi)) (u : 𝔼) :
    ψ y ![u] = ∑ p, ∑ q, δ p * (c p q * β q u) := by
  have h1 := hs 0 0 (by simpa using hρ) y hy ((1, 0), 0) (0, u)
  rw [hη, hη] at h1
  simp [hα, Fin.sum_univ_three] at h1 ⊢
  field_simp at h1
  linarith [h1]

/-- **The number of a shape on a sum of products**. -/
theorem eq_of_isPairShaped_product {N : Type*} [TopologicalSpace N] [ChartedSpace 𝔼 N] {n : ℕ}
    {L : Knot.Link (𝓡 3) N n} {T : Knot.Tube L} {d d' : Fin n} {ρ k₀ : ℝ}
    {η : (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} (hρ : 0 < ρ)
    (hs : T.IsPairShaped d d' ρ η k₀) (c : Fin 3 → Fin 3 → ℝ) (δ δ' : Fin 3 → ℝ)
    (α β : Fin 3 → 𝔼 →ₗ[ℝ] ℝ)
    (hη : ∀ A B : 𝔼 × 𝔼, η (T d (0, 0), T d' (0, 0)) ![A, B] =
      ∑ p, ∑ q, c p q * (α p A.1 * β q B.2 - α p B.1 * β q A.2))
    (hα : ∀ p, α p (T.deriv d (0, 0) (1, 0)) = δ p / (2 * Real.pi))
    (hβ : ∀ q, β q (T.deriv d' (0, 0) (1, 0)) = δ' q / (2 * Real.pi)) :
    k₀ = ∑ p, ∑ q, δ p * δ' q * c p q := by
  have h1 := hs (0, 0) (0, 0) (by simpa using hρ) (by simpa using hρ) ((1, 0), 0) (0, (1, 0))
  rw [hη] at h1
  simp [hα, hβ, Fin.sum_univ_three] at h1 ⊢
  field_simp at h1
  linarith [h1]

variable {ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool}
  {twist : ∀ i, Fin (S i).numEdges → Bool}
  {χ : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes →
    ℝ × ℂ → M.carrier}
  {v : ∀ i, Fin (S i).numNodes} {l : ∀ i, Fin 3 → Fin (S i).numLeaves}

/-- The other place on the edge of a slot is its leaf. -/
theorem ne_and_edge_eq_iff_leaf
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1) (i : Fin k)
    (p : Fin 3) (x : Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3) :
    (x ≠ Sum.inr (Sum.inr (v i, p)) ∧
      (ends i x).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1) ↔ x = Sum.inl (l i p) := by
  have h1 := (ne_and_edge_eq_iff (ends i) (x := Sum.inl (l i p))
    (y := Sum.inr (Sum.inr (v i, p)))).1 ⟨by simp, hl i p⟩
  rw [ne_and_edge_eq_iff (ends i), ← h1]

/-- The components at the leaves of different slots differ. -/
theorem injective_leafComponent
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1) :
    Injective (leafComponent ends l) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h'
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
  simp only [heq_eq_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at h''
  have h1 := (ne_and_edge_eq_iff (ends i)).1
    ((ne_and_edge_eq_iff_leaf hl i p _).2 (congrArg Sum.inl h''.symm))
  have h2 := (ne_and_edge_eq_iff (ends i)).1 ((ne_and_edge_eq_iff_leaf hl i q _).2 rfl)
  have := congrArg (partnerPlace (ends i)) (h1.symm.trans h2)
  simp only [partnerPlace_partnerPlace, Sum.inr.injEq, Prod.mk.injEq, true_and] at this
  rw [this]

/-- The components at different slots differ. -/
theorem injective_nodeComponent : Injective (nodeComponent ends v) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h'
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
  simp only [heq_eq_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Prod.mk.injEq] at h''
  rw [h''.2]

/-- A component at a leaf is not at a slot of a node. -/
theorem leafComponent_ne_nodeComponent (b b' : Fin k × Fin 3) :
    leafComponent ends l b ≠ nodeComponent ends v b' := by
  obtain ⟨i, p⟩ := b
  obtain ⟨j, q⟩ := b'
  intro h'
  obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
  simp at h''

/-- Every component is at a leaf or at a slot of the node. -/
theorem exists_eq_component
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    (hY : ∀ i, (S i).IsYGraph)
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1)
    (c : memberCores S) :
    ∃ p, c = leafComponent ends l (c.1, p) ∨ c = nodeComponent ends v (c.1, p) := by
  obtain ⟨i, y⟩ := c
  obtain ⟨x, rfl⟩ : ∃ x, ends i x = y := ⟨_, (ends i).apply_symm_apply y⟩
  obtain ⟨v', l', hl', hx⟩ := Node.exists_node_leaves (hχ i) (hY i)
  have hnode : v' = v i :=
    Fin.ext (by have := v'.2; have := (v i).2; have := (hY i).1; omega)
  subst hnode
  obtain ⟨p, hp⟩ := hx x
  have hl'' : l' p = l i p :=
    Sum.inl_injective ((ne_and_edge_eq_iff_leaf hl i p _).1 ⟨by simp, hl' p⟩)
  rcases hp with rfl | rfl
  · exact ⟨p, Or.inl (by rw [hl'']; rfl)⟩
  · exact ⟨p, Or.inr rfl⟩

variable {φ : Fin k → Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {a : ℝ}

/-- The values of the node forms on all solid tori. -/
theorem hasTubeValues_nodeForm (P : GluedFamily κ O)
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1)
    (ha1 : a ≤ 1) (hφ0 : ∀ i p, ∀ y ∉ P.support i, φ i p y = 0)
    (hφval : ∀ i p x t (w : ℂ), ‖w‖ < a → (w ≠ 0 ∨ x ≠ Sum.inr (Sum.inr (v i, p))) → ∀ u : ℝ × ℂ,
      φ i p (κ i (ends i x) (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u] =
        (if x = Sum.inr (Sum.inr (v i, p)) then 1 else 0) / (2 * Real.pi) * (u.2 / w).im +
          (if x ≠ Sum.inr (Sum.inr (v i, p)) ∧
              (ends i x).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1 then
            (if twist i (ends i x).1 then 1 else -1) else 0) / (2 * Real.pi) * u.1)
    (b : Fin k × Fin 3) (c : memberCores S) :
    HasTubeValues (memberTubes κ c) a (φ b.1 b.2) (if c = nodeComponent ends v b then 1 else 0)
      (if c = leafComponent ends l b then memberSign twist ends l b else 0) := by
  obtain ⟨i, p⟩ := b
  obtain ⟨i', y⟩ := c
  intro t w hw hwa u
  obtain ⟨x, rfl⟩ : ∃ x, ends i' x = y := ⟨_, (ends i').apply_symm_apply y⟩
  by_cases hi : i' = i
  · subst hi
    refine (hφval i' p x t w hwa (Or.inl hw) u).trans ?_
    simp only [leafComponent, nodeComponent, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      EmbeddingLike.apply_eq_iff_eq, memberSign, ne_and_edge_eq_iff_leaf hl i' p]
    by_cases hx : x = Sum.inl (l i' p)
    · subst hx; rfl
    · simp [hx]
  · have hm : memberTubes κ ⟨i', ends i' x⟩ (t, w) ∈ O i' :=
      P.support_subset _ (P.tube_mem ⟨i', ends i' x⟩ t w (hwa.le.trans ha1))
    rw [hφ0 i p _ fun hc => Set.disjoint_left.1 (P.disjoint_nbhd (Ne.symm hi))
      (P.support_subset _ hc) hm]
    simp [leafComponent, nodeComponent, hi]

/-- **The normal form of a subfamily.**  A split propagator shaped along the solid tori of all
members, with the node forms along the components at the slots, is in normal form for every
subfamily. -/
theorem exists_tubeNormalForm_members (P : GluedFamily κ O)
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    (hY : ∀ i, (S i).IsYGraph)
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1)
    (heK : ∀ i w, e w ∉ P.support i)
    {S₀ β : (p : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {G : M.carrier × M.carrier → 𝔼} {N : Set (M.carrier × M.carrier)}
    (h : SplitPropagator M.orientation e r τ S₀ β G N) (ha : 0 < a) (ha1 : a ≤ 1)
    {n : ℕ} (eq : Fin n ≃ memberCores S) {L : Knot.Link (𝓡 3) M.carrier n} (T : Knot.Tube L)
    (hTe : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = memberTubes κ (eq j) (t, w))
    (hφv : ∀ b c, HasTubeValues (memberTubes κ c) a (φ b.1 b.2)
      (if c = nodeComponent ends v b then 1 else 0)
      (if c = leafComponent ends l b then memberSign twist ends l b else 0))
    (ψ : Fin n → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (kn : Fin n → Fin n → ℝ)
    (hψs : ∀ i, IsSmoothFormOn (𝓡 3) (range (L i))ᶜ (ψ i))
    (hψd : ∀ i, ∀ x ∈ (range (L i))ᶜ, extDeriv (𝓡 3) (ψ i) x = 0)
    (hψN : ∀ b, ∀ x ∈ (range (L (eq.symm (nodeComponent ends v b))))ᶜ,
      ψ (eq.symm (nodeComponent ends v b)) x = φ b.1 b.2 x)
    (hksymm : ∀ i j, kn i j = kn j i)
    (hkN : ∀ b d, kn (eq.symm (nodeComponent ends v b)) d =
      if eq d = leafComponent ends l b then memberSign twist ends l b else 0)
    (hvals : ∀ i j, HasTubeValues (T j) (a / 2) (ψ i) (if j = i then 1 else 0) (kn i j))
    (hshape : ∀ i, T.IsTubeShaped i (a / 2)
      ((T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) a))ᶜ \ {e 0}) (S₀ + β) (ψ i))
    (hpair : ∀ i j, i ≠ j → T.IsPairShaped i j (a / 2) (S₀ + β) (kn i j))
    (hφs : ∀ b, IsSmoothFormOn (𝓡 3) (range (L (eq.symm (nodeComponent ends v b))))ᶜ (φ b.1 b.2))
    (hφd : ∀ b, ∀ x ∈ (range (L (eq.symm (nodeComponent ends v b))))ᶜ,
      extDeriv (𝓡 3) (φ b.1 b.2) x = 0)
    (s : Finset (Fin k)) :
    ∃ mφ lφ mψ lψ γ b,
      TubeNormalForm (memberTubes κ) (memberSet S s) (e 0) (a / 2) (S₀ + β)
        (fun c : s × Fin 3 => memberSign twist ends l (c.1, c.2))
        (fun c d : s × Fin 3 =>
          kn (eq.symm (leafComponent ends l (c.1, c.2))) (eq.symm (leafComponent ends l (d.1, d.2))))
        (fun c : s × Fin 3 => φ c.1 c.2)
        (fun c : s × Fin 3 => ψ (eq.symm (leafComponent ends l (c.1, c.2))))
        mφ lφ mψ lψ γ b := by
  classical
  have hTκ : ∀ c t (w : ℂ), ‖w‖ ≤ 1 → T (eq.symm c) (t, w) = memberTubes κ c (t, w) :=
    fun c t w hw => by rw [hTe _ t w hw, Equiv.apply_symm_apply]
  have hderiv : ∀ c t (w : ℂ), ‖w‖ < 1 →
      tubeDeriv (memberTubes κ c) (t, w) = T.deriv (eq.symm c) (t, w) := fun c t w hw =>
    TubeNormalForm.tubeDeriv_eq_of_eqOn (κ := memberTubes κ) (c := c)
      (fun t w hw => hTκ c t w hw.le) hw
  have hmem : ∀ (b : s × Fin 3), leafComponent ends l (b.1, b.2) ∈ memberSet S s ∧
      nodeComponent ends v (b.1, b.2) ∈ memberSet S s := fun b => ⟨b.1.2, b.1.2⟩
  have hinj : ∀ {F : Fin k × Fin 3 → memberCores S}, Injective F →
      Injective fun b : s × Fin 3 => F (b.1, b.2) := fun hF =>
    hF.comp (Injective.prodMap Subtype.val_injective injective_id)
  have hsub : ∀ c ∈ memberSet S s, finiteComplement (memberTubes κ) (memberSet S s) (e 0) ⊆
      (range (L (eq.symm c)))ᶜ := by
    rintro c hc y hy ⟨t, rfl⟩
    exact hy (Or.inl (mem_coresOn.2 ⟨c, hc, t, by rw [← T.core, hTκ c t 0 (by simp)]⟩))
  have hL := injective_leafComponent hl
  have hη : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (finitePairs e) (S₀ + β) :=
    h.smoothOn_singular.add (h.smooth.isSmoothFormOn _)
  refine ⟨_, _, _, _, fun c => ψ (eq.symm c), _, TubeNormalForm.of_shaped
    (T := T) (j := ⇑eq.symm) (L := fun b : s × Fin 3 => leafComponent ends l (b.1, b.2))
    (K := fun b : s × Fin 3 => nodeComponent ends v (b.1, b.2)) (hinj hL)
    (hinj injective_nodeComponent) (fun b b' => leafComponent_ne_nodeComponent _ _) ?_
    (half_pos ha) (fun b => memberSign_mul_self twist ends l _) (fun b b' => hksymm _ _) hη
    (fun q hq => by
      rw [h.smoothOn_singular.extDeriv_add (h.smooth.isSmoothFormOn _) hq,
        h.extDeriv_smooth q hq, add_neg_cancel])
    (fun q _ => by
      rw [Manifold.pullback_add, h.swap_singular, h.swap_smooth, ← neg_add]
      rfl)
    (fun c _ t w hw => hTκ c t w (by linarith))
    (fun c _ t ht => heK _ 0 (ht ▸ P.tube_mem c t 0 (by simp)))
    (fun b => (hφs _).mono (hsub _ (hmem b).2))
    (fun b => (hψs _).mono (hsub _ (hmem b).1))
    (fun b x hx => hφd _ x (hsub _ (hmem b).2 hx))
    (fun b x hx => hψd _ x (hsub _ (hmem b).1 hx))
    (fun b c _ t w hw hwa u => hφv (b.1, b.2) c t w hw (hwa.trans (half_lt_self ha)) u)
    ?_ ?_ _ (fun b y _ => rfl)
    (fun b y hy => hψN _ y (hsub _ (hmem b).2 hy.1))
    (fun c hc => (hshape (eq.symm c)).mono le_rfl fun y hy => ⟨?_, fun he => hy.1 (Or.inr he)⟩)
    fun c _ d _ hcd => ⟨_, hpair _ _ (eq.symm.injective.ne hcd)⟩⟩
  · intro c
    refine ⟨fun hi => ?_, ?_⟩
    · obtain ⟨p, hp | hp⟩ := exists_eq_component hχ hY hl c
      · exact Or.inl ⟨(⟨c.1, hi⟩, p), hp.symm⟩
      · exact Or.inr ⟨(⟨c.1, hi⟩, p), hp.symm⟩
    · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
      · exact hb ▸ (hmem b).1
      · exact hb ▸ (hmem b).2
  · intro b b' t w hw hwa u
    rw [hderiv _ t w (by linarith), ← hTκ _ t w (by linarith), Knot.Tube.deriv_eq_tubeDeriv]
    refine (hvals _ _ t w hw hwa u).trans ?_
    simp only [eq.symm.injective.eq_iff, (hinj hL).eq_iff]
  · intro b b' t w hw hwa u
    rw [hderiv _ t w (by linarith), ← hTκ _ t w (by linarith), Knot.Tube.deriv_eq_tubeDeriv]
    refine (hvals (eq.symm (leafComponent ends l (b.1, b.2))) _ t w hw hwa u).trans ?_
    rw [hksymm, hkN, eq.apply_symm_apply]
    simp only [eq.symm.injective.eq_iff, fun x y => Ne.symm (leafComponent_ne_nodeComponent
      (ends := ends) (l := l) (v := v) x y), if_false, (hinj hL).eq_iff]
    rcases eq_or_ne b b' with rfl | hne
    · simp
    · simp [hne, hne.symm]
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    refine hy.2 ⟨q, ?_, (hTκ c q.1 q.2 ?_).symm⟩
    · show ‖q.2‖ ≤ 2 * (a / 2)
      linarith [mem_closedBall_zero_iff.1 hq]
    · linarith [mem_closedBall_zero_iff.1 hq]

/-- The node form less a differential of a function supported in the support vanishes off the
support. -/
theorem nodeForm_eq_zero (P : GluedFamily κ O)
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    (hPK : ∀ i, P.support i = atlasSupport (χ i)) {f : Fin k → Fin 3 → M.carrier → ℝ}
    (hf0 : ∀ i p y, y ∉ P.support i → f i p y = 0)
    (hφ : ∀ i p x, φ i p x = angularForm (𝓡 3) (nodeWinding (χ i) (v i) p) x -
      extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) x)
    (i : Fin k) (p : Fin 3) {y : M.carrier} (hy : y ∉ P.support i) : φ i p y = 0 := by
  have hfe : ∀ z ∈ (P.support i)ᶜ, zeroForm (𝓡 3) (f i p) z = 0 := fun z hz =>
    ContinuousAlternatingMap.ext fun u => (hf0 i p z hz).trans rfl
  rw [hφ, angularForm_nodeWinding_eq_zero (hχ i) (v i) p fun hc => hy ((hPK i).symm ▸
    Or.inr (mem_iUnion.2 ⟨(v i, p), hc⟩)), zero_sub, neg_eq_zero,
    extDeriv_congr_of_eqOn (η' := 0) (P.isCompact_support i).isClosed.isOpen_compl hfe hy]
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [← zero_smul ℝ (0 : (q : M.carrier) → TangentSpace (𝓡 3) q [⋀^Fin 0]→L[ℝ] ℝ),
    Manifold.extDeriv_smul, zero_smul]
  rfl

/-- The node form less a differential is smooth and closed off the core of its slot. -/
theorem isSmoothFormOn_closed_nodeForm_sub
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    {f : Fin k → Fin 3 → M.carrier → ℝ}
    (hf : ∀ i p, ∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (f i p) y)
    (hφ : ∀ i p x, φ i p x = angularForm (𝓡 3) (nodeWinding (χ i) (v i) p) x -
      extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) x)
    (i : Fin k) (p : Fin 3) : IsSmoothFormOn (𝓡 3) (nodeCore (χ i) (v i) p)ᶜ (φ i p) ∧
      ∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, extDeriv (𝓡 3) (φ i p) y = 0 := by
  obtain ⟨h1, h2⟩ := Node.isSmoothFormOn_closed_nodeForm (hχ i) (v i) p
  have hU' : IsOpen (nodeCore (χ i) (v i) p)ᶜ := (isClosed_nodeCore (hχ i) (v i) p).isOpen_compl
  have h3 := isSmoothFormOn_zeroForm (hf i p)
  have h4 := h3.extDeriv hU'
  rw [show φ i p = angularForm (𝓡 3) (nodeWinding (χ i) (v i) p) -
    extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) from funext (hφ i p)]
  exact ⟨h1.sub h4, fun y hy => by
    rw [h1.extDeriv_sub h4 hy, h2 y hy, extDeriv_extDeriv_apply hU' h3 hy, sub_zero]⟩

/-- The leaf forms on the solid tori of the tube. -/
theorem leafForm_deriv_eq {n : ℕ} (eq : Fin n ≃ memberCores S) {L : Knot.Link (𝓡 3) M.carrier n}
    (T : Knot.Tube L) (hTe : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = memberTubes κ (eq j) (t, w))
    (ha1 : 2 * a < 1) {θ : Fin k → Fin 3 → M.carrier → 𝔼 →ₗ[ℝ] ℝ}
    (hθ : ∀ i p x t (w : ℂ), ‖w‖ ≤ 2 * a → ∀ u : ℝ × ℂ,
      θ i p (κ i (ends i x) (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u) =
        (if x = Sum.inl (l i p) then 1 else 0) / (2 * Real.pi) * u.1)
    (d : Fin n) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2 * a) (p : Fin 3) (u : ℝ × ℂ) :
    θ (eq d).1 p (T d (t, w)) (T.deriv d (t, w) u) =
      (if eq d = leafComponent ends l ((eq d).1, p) then 1 else 0) / (2 * Real.pi) * u.1 := by
  have hw1 : ‖w‖ < 1 := by linarith
  obtain ⟨z, rfl⟩ : ∃ z, eq.symm z = d := ⟨eq d, eq.symm_apply_apply d⟩
  have hT : ∀ t (w : ℂ), ‖w‖ < 1 → T (eq.symm z) (t, w) = memberTubes κ z (t, w) :=
    fun t w hw => by rw [hTe _ t w hw.le, Equiv.apply_symm_apply]
  rw [← TubeNormalForm.tubeDeriv_eq_of_eqOn (κ := memberTubes κ) (c := z) hT hw1, hT t w hw1,
    eq.apply_symm_apply]
  obtain ⟨i', yy⟩ := z
  obtain ⟨x', rfl⟩ : ∃ x', ends i' x' = yy := ⟨_, (ends i').apply_symm_apply yy⟩
  refine (hθ i' p x' t w hw u).trans ?_
  simp [leafComponent]

/-- **The changed forms at pairs of two members.**  Where a shaped form is a sum of products of
leaf forms at pairs of two members, its changed form is the sum of products of the changed leaf
forms. -/
theorem changedForm_eq_of_leafForms (P : GluedFamily κ O) (heO : ∀ i, e 0 ∉ O i)
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1)
    (ha : 0 < a) (ha1 : 2 * a < 1) (hφ0 : ∀ i p, ∀ y ∉ P.support i, φ i p y = 0)
    {n : ℕ} (eq : Fin n ≃ memberCores S) {L : Knot.Link (𝓡 3) M.carrier n} (T : Knot.Tube L)
    (hTe : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = memberTubes κ (eq j) (t, w))
    {η : (p : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {ψ : Fin n → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {kn : Fin n → Fin n → ℝ}
    (hksymm : ∀ i j, kn i j = kn j i)
    (hshape : ∀ i, T.IsTubeShaped i (a / 2)
      ((T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) a))ᶜ \ {e 0}) η (ψ i))
    (hpair : ∀ i j, i ≠ j → T.IsPairShaped i j (a / 2) η (kn i j))
    {c : Fin k → Fin 3 → Fin k → Fin 3 → ℝ} {θ : Fin k → Fin 3 → M.carrier → 𝔼 →ₗ[ℝ] ℝ}
    (hθ : ∀ i p x t (w : ℂ), ‖w‖ ≤ 2 * a → ∀ u : ℝ × ℂ,
      θ i p (κ i (ends i x) (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u) =
        (if x = Sum.inl (l i p) then 1 else 0) / (2 * Real.pi) * u.1)
    (hnf : ∀ i j, i ≠ j → ∀ x ∈ O i, ∀ y ∈ O j, ∀ A B : 𝔼 × 𝔼, η (x, y) ![A, B] =
      ∑ p, ∑ q, c i p j q * (θ i p x A.1 * θ j q y B.2 - θ i p x B.1 * θ j q y A.2))
    {i j : Fin k} (hij : i ≠ j) {x : M.carrier} (hx : x ∈ O i) {y : M.carrier} (hy : y ∈ O j)
    (σ : Fin k × Fin 3 → ℝ) (A B : 𝔼 × 𝔼) :
    changedForm η σ
        (fun b b' => kn (eq.symm (leafComponent ends l b)) (eq.symm (leafComponent ends l b')))
        (fun b => φ b.1 b.2) (fun b => ψ (eq.symm (leafComponent ends l b))) (x, y) ![A, B] =
      ∑ p, ∑ q, c i p j q *
        ((θ i p x A.1 - σ (i, p) * φ i p x ![A.1]) * (θ j q y B.2 - σ (j, q) * φ j q y ![B.2]) -
          (θ i p x B.1 - σ (i, p) * φ i p x ![B.1]) *
            (θ j q y A.2 - σ (j, q) * φ j q y ![A.2])) := by
  classical
  have hLCi := injective_leafComponent hl
  have hTmem : ∀ i₀ p₀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      T (eq.symm (leafComponent ends l (i₀, p₀))) (t, w) ∈ O i₀ := fun i₀ p₀ t w hw => by
    rw [hTe _ t w hw, eq.apply_symm_apply]
    exact P.support_subset _ (P.tube_mem (leafComponent ends l (i₀, p₀)) t w hw)
  have hθ0 : ∀ i₀ p₀ p', θ i₀ p' (T (eq.symm (leafComponent ends l (i₀, p₀))) (0, 0))
      (T.deriv (eq.symm (leafComponent ends l (i₀, p₀))) (0, 0) (1, 0)) =
        (if p₀ = p' then 1 else 0) / (2 * Real.pi) := fun i₀ p₀ p' => by
    have := leafForm_deriv_eq eq T hTe ha1 hθ (eq.symm (leafComponent ends l (i₀, p₀))) 0
      (w := 0) (by simp [ha.le]) p' (1, 0)
    rw [eq.apply_symm_apply] at this
    simp only [show (leafComponent ends l (i₀, p₀)).1 = i₀ from rfl, hLCi.eq_iff, Prod.mk.injEq,
      true_and, mul_one] at this
    exact this
  have hψO : ∀ i' j', i' ≠ j' → ∀ y' ∈ O j', ∀ p (u : 𝔼),
      ψ (eq.symm (leafComponent ends l (i', p))) y' ![u] = ∑ q, c i' p j' q * θ j' q y' u := by
    intro i' j' hne y' hy' p u
    have hyB : y' ∈ (T (eq.symm (leafComponent ends l (i', p))) ''
        (univ ×ˢ Metric.closedBall (0 : ℂ) a))ᶜ \ {e 0} := by
      refine ⟨?_, fun he => heO j' (he ▸ hy')⟩
      rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact Set.disjoint_left.1 (P.disjoint_nbhd hne)
        (hTmem i' p t w (by linarith [mem_closedBall_zero_iff.1 hw])) hy'
    refine (eq_of_isTubeShaped_product (half_pos ha) (hshape _) hyB (fun p q => c i' p j' q)
      (fun p' => if p = p' then 1 else 0) _ (fun q => θ j' q y')
      (hnf i' j' hne _ (hTmem i' p 0 0 (by simp)) y' hy') (hθ0 i' p) u).trans ?_
    simp
  have hK : ∀ i' j', i' ≠ j' → ∀ p q, kn (eq.symm (leafComponent ends l (i', p)))
      (eq.symm (leafComponent ends l (j', q))) = c i' p j' q := by
    intro i' j' hne p q
    refine (eq_of_isPairShaped_product (half_pos ha)
      (hpair _ _ (eq.symm.injective.ne fun h' => hne (congrArg Sigma.fst h')))
      (fun p q => c i' p j' q) (fun p' => if p = p' then 1 else 0)
      (fun q' => if q = q' then 1 else 0) _ _
      (hnf i' j' hne _ (hTmem i' p 0 0 (by simp)) _ (hTmem j' q 0 0 (by simp))) (hθ0 i' p)
      (hθ0 j' q)).trans ?_
    simp
  have hoff : ∀ {i' j'}, i' ≠ j' → ∀ {z}, z ∈ O j' → z ∉ P.support i' := fun hne z hz hz' =>
    Set.disjoint_left.1 (P.disjoint_nbhd hne) (P.support_subset _ hz') hz
  refine changedForm_eq_product η σ _ (fun b => φ b.1 b.2) _ (fun p q => c i p j q)
    (fun p => θ i p x) (fun q => θ j q y) A B (hnf i j hij x hx y hy A B)
    (hψO i j hij y hy) (fun q u => ?_) (hK i j hij)
    (fun i' p hi => hφ0 i' p x (hoff hi hx)) fun i' p hi => hφ0 i' p y (hoff hi hy)
  rw [hψO j i hij.symm x hx q u]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hK i j hij p q, ← hK j i hij.symm q p, hksymm]

/-- The normalised propagator of the tube of the members. -/
theorem exists_normalised_members (P : GluedFamily κ O) [PathConnectedSpace M.carrier]
    [LocallyPathConnectedSpace M.carrier]
    [Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier))]
    (heK : ∀ i w, e w ∉ P.support i) (heO : ∀ i, e 0 ∉ O i)
    {S₀ β : (p : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {G : M.carrier × M.carrier → 𝔼} {N : Set (M.carrier × M.carrier)}
    (h : SplitPropagator M.orientation e r τ S₀ β G N) (ha : 0 < a) (ha1 : 2 * a < 1)
    {n : ℕ} (eq : Fin n ≃ memberCores S) {L : Knot.Link (𝓡 3) M.carrier n} (T : Knot.Tube L)
    (hTe : ∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = memberTubes κ (eq j) (t, w))
    (hTor : ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves M.orientation (T j))
    (hφv : ∀ b c, HasTubeValues (memberTubes κ c) a (φ b.1 b.2)
      (if c = nodeComponent ends v b then 1 else 0)
      (if c = leafComponent ends l b then memberSign twist ends l b else 0))
    (hφs : ∀ b, IsSmoothFormOn (𝓡 3) (range (L (eq.symm (nodeComponent ends v b))))ᶜ (φ b.1 b.2))
    (hφd : ∀ b, ∀ x ∈ (range (L (eq.symm (nodeComponent ends v b))))ᶜ,
      extDeriv (𝓡 3) (φ b.1 b.2) x = 0) :
    ∃ (β' : (p : M.carrier × M.carrier) →
        TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
      (ψ : Fin n → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (kn : Fin n → Fin n → ℝ),
      SplitPropagator M.orientation e r τ S₀ β' G N ∧
      (∀ i, IsSmoothFormOn (𝓡 3) (range (L i))ᶜ (ψ i)) ∧
      (∀ i, ∀ x ∈ (range (L i))ᶜ, extDeriv (𝓡 3) (ψ i) x = 0) ∧
      (∀ b, ∀ x ∈ (range (L (eq.symm (nodeComponent ends v b))))ᶜ,
        ψ (eq.symm (nodeComponent ends v b)) x = φ b.1 b.2 x) ∧
      (∀ i j, kn i j = kn j i) ∧
      (∀ b d, kn (eq.symm (nodeComponent ends v b)) d =
        if eq d = leafComponent ends l b then memberSign twist ends l b else 0) ∧
      (∀ i j, HasTubeValues (T j) (a / 2) (ψ i) (if j = i then 1 else 0) (kn i j)) ∧
      (∀ i, T.IsTubeShaped i (a / 2) ((T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) a))ᶜ \ {e 0})
        (S₀ + β') (ψ i)) ∧
      (∀ i j, i ≠ j → T.IsPairShaped i j (a / 2) (S₀ + β') (kn i j)) ∧
      ∀ i j, i ≠ j →
        (∀ d, (eq d).1 = i → ∃ χ, T.IsTubeShaped d a (O j) (S₀ + β) χ) →
        (∀ d, (eq d).1 = j → ∃ χ, T.IsTubeShaped d a (O i) (S₀ + β) χ) →
        (∀ i₀ p j', i₀ ≠ j' → ∀ g : M.carrier → ℝ, g (e 0) = 0 →
          (∀ y ∈ (range (L (eq.symm (nodeComponent ends v (i₀, p)))))ᶜ,
            ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) →
          (∀ y ∈ (range (L (eq.symm (nodeComponent ends v (i₀, p)))))ᶜ, y ≠ e 0 →
            extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y =
              coreForm (S₀ + β) (L (eq.symm (nodeComponent ends v (i₀, p)))) y - φ i₀ p y) →
          ∀ y ∈ O j', g y = 0) →
        ∀ q ∈ O i ×ˢ O j, β' q = β q := by
  classical
  have hTκ : ∀ c t (w : ℂ), ‖w‖ ≤ 1 → T (eq.symm c) (t, w) = memberTubes κ c (t, w) :=
    fun c t w hw => by rw [hTe _ t w hw, Equiv.apply_symm_apply]
  have hTK : ∀ j t (w : ℂ), ‖w‖ ≤ 1 → T j (t, w) ∈ P.support (eq j).1 := fun j t w hw => by
    rw [hTe j t w hw]
    exact P.tube_mem _ t w hw
  set φn : Fin n → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun c => if hc : ∃ b, eq c = nodeComponent ends v b then φ hc.choose.1 hc.choose.2 else 0
  set ln : Fin n → Fin n → ℝ := fun c d =>
    if hc : ∃ b, eq c = nodeComponent ends v b then
      (if eq d = leafComponent ends l hc.choose then memberSign twist ends l hc.choose else 0) else 0
  have hchoose : ∀ b, ∀ hc : ∃ b', eq (eq.symm (nodeComponent ends v b)) = nodeComponent ends v b',
      hc.choose = b := fun b hc =>
    (injective_nodeComponent ((eq.apply_symm_apply _).symm.trans hc.choose_spec)).symm
  have hφn : ∀ b, φn (eq.symm (nodeComponent ends v b)) = φ b.1 b.2 := fun b => by
    have hc : ∃ b', eq (eq.symm (nodeComponent ends v b)) = nodeComponent ends v b' :=
      ⟨b, eq.apply_symm_apply _⟩
    simp only [φn, dif_pos hc, hchoose b hc]
  have hln : ∀ b d, ln (eq.symm (nodeComponent ends v b)) d =
      if eq d = leafComponent ends l b then memberSign twist ends l b else 0 := fun b d => by
    have hc : ∃ b', eq (eq.symm (nodeComponent ends v b)) = nodeComponent ends v b' :=
      ⟨b, eq.apply_symm_apply _⟩
    simp only [ln, dif_pos hc, hchoose b hc]
  obtain ⟨β', ψn, kn, h', hψs, hψd, hψJ, hksymm, hkl, hvals, hshape, hpair, hsame⟩ :=
    SplitPropagator.exists_normalised (T := T) (J := {c | ∃ b, eq c = nodeComponent ends v b})
      (φ := φn) (l := ln) (m := fun c => (eq c).1) (O := O) h
      (fun j θ w hw ⟨z, _, hz⟩ => heK _ z (hz ▸ hTK j θ w hw.le))
      (fun hmem => by
        obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, hj⟩ := mem_iUnion.1 hmem
        exact heK _ 0 (hj ▸ hTK j t w (by simpa using hw)))
      hTor ha ha1
      (fun c ⟨b, hb⟩ => by rw [eq.eq_symm_apply.2 hb, hφn]; exact hφs b)
      (fun c ⟨b, hb⟩ => by rw [eq.eq_symm_apply.2 hb, hφn]; exact hφd b)
      (fun c ⟨b, hb⟩ d => by
        obtain rfl := eq.eq_symm_apply.2 hb
        intro t w hw hwa u
        have hw1 : ‖w‖ < 1 := by linarith
        have := hφv b (eq d) t w hw hwa u
        rw [TubeNormalForm.tubeDeriv_eq_of_eqOn (T := T) (j := d) (κ := memberTubes κ) (c := eq d)
          (fun t w hw => hTe d t w hw.le) hw1, ← hTe d t w hw1.le] at this
        rw [hφn, hln, ← Knot.Tube.deriv_eq_tubeDeriv]
        refine this.trans ?_
        simp only [eq.eq_symm_apply])
      P.isOpen_nbhd P.disjoint_nbhd (fun c => by
        rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
        exact P.support_subset _ (hTK c t w (by simpa using hw))) heO
  refine ⟨β', ψn, kn, h', hψs, hψd,
    fun b x hx => by rw [hψJ _ ⟨b, eq.apply_symm_apply _⟩ x hx, hφn], hksymm,
    fun b d => by rw [hkl _ ⟨b, eq.apply_symm_apply _⟩, hln], hvals, hshape, hpair,
    fun i j hij hi hj hg => hsame i j hij hi hj ?_⟩
  rintro d ⟨⟨i₀, p⟩, hb⟩ i' j' hcase hm g hg0 hgs hgd
  obtain rfl := eq.eq_symm_apply.2 hb
  have hi₀ : i₀ = i' := by rw [← hm, eq.apply_symm_apply]; rfl
  subst hi₀
  have hne : i₀ ≠ j' := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2 ▸ hij
    · exact h1 ▸ h2 ▸ hij.symm
  exact hg i₀ p j' hne g hg0 hgs fun z hz hze => by rw [hgd z hz hze, hφn]

/-- **The data of the members.** -/
theorem exists_memberData
    (hrat : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hOU : ∀ i, O i ⊆ U i)
    (P : GluedFamily κ O)
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    (hUχ : ∀ i, U i = ⋃ c, χ i c '' chartDomain c)
    (hκ : ∀ i x t (w : ℂ), ‖w‖ ≤ 1 →
      κ i (ends i x) (t, w) = χ i (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hPK : ∀ i, P.support i = atlasSupport (χ i)) (hY : ∀ i, (S i).IsYGraph)
    (hl : ∀ i p, (ends i (Sum.inl (l i p))).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1)
    (heU : ∀ i, e 0 ∉ U i) (heK : ∀ i w, e w ∉ P.support i)
    {S₀ β : (p : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {G : M.carrier × M.carrier → 𝔼} {N : Set (M.carrier × M.carrier)}
    (h : SplitPropagator M.orientation e r τ S₀ β G N)
    (ha : 0 < a) (ha1 : 2 * a < 1) (f : Fin k → Fin 3 → M.carrier → ℝ)
    (hf : ∀ i p, ∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (f i p) y)
    (hf0 : ∀ i p y, y ∉ P.support i → f i p y = 0)
    (hφ : ∀ i p x, φ i p x = angularForm (𝓡 3) (nodeWinding (χ i) (v i) p) x -
      extDeriv (𝓡 3) (zeroForm (𝓡 3) (f i p)) x)
    (hφval : ∀ i p x t (w : ℂ), ‖w‖ < a → (w ≠ 0 ∨ x ≠ Sum.inr (Sum.inr (v i, p))) → ∀ u : ℝ × ℂ,
      φ i p (κ i (ends i x) (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u] =
        (if x = Sum.inr (Sum.inr (v i, p)) then 1 else 0) / (2 * Real.pi) * (u.2 / w).im +
          (if x ≠ Sum.inr (Sum.inr (v i, p)) ∧
              (ends i x).1 = (ends i (Sum.inr (Sum.inr (v i, p)))).1 then
            (if twist i (ends i x).1 then 1 else -1) else 0) / (2 * Real.pi) * u.1) :
    ∃ (β' : (p : M.carrier × M.carrier) →
        TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
      (ψ : Fin k × Fin 3 → (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (K : Fin k × Fin 3 → Fin k × Fin 3 → ℝ),
      SplitPropagator M.orientation e r τ S₀ β' G N ∧ (∀ a b, K a b = K b a) ∧
      (∀ b, ∀ y, y ∉ coresOn (memberTubes κ) {leafComponent ends l b} →
        IsSmoothFormOn (𝓡 3) {y} (ψ b) ∧ extDeriv (𝓡 3) (ψ b) y = 0) ∧
      (∀ i p, ∀ y ∉ P.support i, φ i p y = 0) ∧
      (∀ i p, ∀ y, y ∉ coresOn (memberTubes κ) {nodeComponent ends v (i, p)} →
        IsSmoothFormOn (𝓡 3) {y} (φ i p) ∧ extDeriv (𝓡 3) (φ i p) y = 0) ∧
      (∀ s : Finset (Fin k), ∃ mφ lφ mψ lψ γ b,
        TubeNormalForm (memberTubes κ) (memberSet S s) (e 0) (a / 2) (S₀ + β')
          (fun c : s × Fin 3 => memberSign twist ends l (c.1, c.2))
          (fun c d : s × Fin 3 => K (c.1, c.2) (d.1, d.2))
          (fun c : s × Fin 3 => φ c.1 c.2) (fun c : s × Fin 3 => ψ (c.1, c.2))
          mφ lφ mψ lψ γ b) ∧
      ∀ (c : Fin k → Fin 3 → Fin k → Fin 3 → ℝ)
        (θ : Fin k → Fin 3 → M.carrier → 𝔼 →ₗ[ℝ] ℝ),
        (∀ i p x t (w : ℂ), ‖w‖ ≤ 2 * a → ∀ u : ℝ × ℂ,
          θ i p (κ i (ends i x) (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ i (ends i x)) (t, w) u) =
            (if x = Sum.inl (l i p) then 1 else 0) / (2 * Real.pi) * u.1) →
        (∀ i j, i ≠ j → ∀ x ∈ O i, ∀ y ∈ O j, ∀ A B : 𝔼 × 𝔼, (S₀ + β) (x, y) ![A, B] =
          ∑ p, ∑ q, c i p j q * (θ i p x A.1 * θ j q y B.2 - θ i p x B.1 * θ j q y A.2)) →
        (∀ i j, i ≠ j → ∀ p, ∀ g : M.carrier → ℝ, g (e 0) = 0 →
          (∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) →
          (∀ y ∈ (nodeCore (χ i) (v i) p)ᶜ, y ≠ e 0 → extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y =
            coreForm (S₀ + β) (fun t => κ i (ends i (Sum.inr (Sum.inr (v i, p)))) (t, 0)) y -
              φ i p y) → ∀ y ∈ O j, g y = 0) →
        ∀ i j, i ≠ j → ∀ x ∈ O i, ∀ y ∈ O j, ∀ (σ : Fin k × Fin 3 → ℝ) (A B : 𝔼 × 𝔼),
          changedForm (S₀ + β') σ K (fun c => φ c.1 c.2) ψ (x, y) ![A, B] =
          ∑ p, ∑ q, c i p j q *
            ((θ i p x A.1 - σ (i, p) * φ i p x ![A.1]) *
              (θ j q y B.2 - σ (j, q) * φ j q y ![B.2]) -
            (θ i p x B.1 - σ (i, p) * φ i p x ![B.1]) *
              (θ j q y A.2 - σ (j, q) * φ j q y ![A.2])) := by
  classical
  obtain ⟨-, -, -, -, hconn, hfin⟩ := hrat
  have : LocallyPathConnectedSpace M.carrier := ChartedSpace.locallyPathConnectedSpace 𝔼 M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 hconn
  obtain ⟨n, eq, L, T, hTe, hTU, hTor⟩ := exists_memberTube (U := U)
    (fun i => ⟨ends i, twist i, χ i, hχ i, hUχ i, hκ i⟩) hU
  have hTκ : ∀ c t (w : ℂ), ‖w‖ ≤ 1 → T (eq.symm c) (t, w) = memberTubes κ c (t, w) :=
    fun c t w hw => by rw [hTe _ t w hw, Equiv.apply_symm_apply]
  have hLκ : ∀ c, (L (eq.symm c) : ℝ → M.carrier) = fun t => memberTubes κ c (t, 0) := fun c =>
    funext fun t => by rw [← T.core, hTκ c t 0 (by simp)]
  have hcore : ∀ c y, y ∉ coresOn (memberTubes κ) {c} ↔ y ∈ (range (L (eq.symm c)))ᶜ := fun c y => by
    simp [mem_coresOn, hLκ c]
  have hncore : ∀ i p, nodeCore (χ i) (v i) p =
      range (L (eq.symm (nodeComponent ends v (i, p)))) := fun i p => by
    rw [hLκ]
    exact congrArg range (funext fun t => (hκ i (Sum.inr (Sum.inr (v i, p))) t 0 (by simp)).symm)
  have heO : ∀ i, e 0 ∉ O i := fun i hc => heU i (hOU i hc)
  have hφ0 : ∀ i p, ∀ y ∉ P.support i, φ i p y = 0 := fun i p y hy =>
    nodeForm_eq_zero P hχ hPK hf0 hφ i p hy
  have hφs : ∀ b, IsSmoothFormOn (𝓡 3) (range (L (eq.symm (nodeComponent ends v b))))ᶜ
      (φ b.1 b.2) := fun b =>
    hncore b.1 b.2 ▸ (isSmoothFormOn_closed_nodeForm_sub hχ hf hφ b.1 b.2).1
  have hφd : ∀ b, ∀ x ∈ (range (L (eq.symm (nodeComponent ends v b))))ᶜ,
      extDeriv (𝓡 3) (φ b.1 b.2) x = 0 := fun b =>
    hncore b.1 b.2 ▸ (isSmoothFormOn_closed_nodeForm_sub hχ hf hφ b.1 b.2).2
  have hφv := hasTubeValues_nodeForm P hl (by linarith) hφ0 hφval
  obtain ⟨β', ψ, kn, h', hψs, hψd, hψN, hksymm, hkN, hvals, hshape, hpair, hsame⟩ :=
    exists_normalised_members P heK heO h ha ha1 eq T hTe hTor hφv hφs hφd
  refine ⟨β', fun b => ψ (eq.symm (leafComponent ends l b)),
    fun b b' => kn (eq.symm (leafComponent ends l b)) (eq.symm (leafComponent ends l b')), h',
    fun _ _ => hksymm _ _,
    fun b y hy => ⟨(hψs _).mono (singleton_subset_iff.2 ((hcore _ y).1 hy)),
      hψd _ y ((hcore _ y).1 hy)⟩, hφ0,
    fun i p y hy => ⟨(hφs (i, p)).mono (singleton_subset_iff.2 ((hcore _ y).1 hy)),
      hφd (i, p) y ((hcore _ y).1 hy)⟩,
    exists_tubeNormalForm_members P hχ hY hl heK h' ha (by linarith) eq T hTe hφv ψ kn hψs hψd hψN
      hksymm hkN hvals hshape hpair hφs hφd, ?_⟩
  intro c θ hθ hnf hg i j hij x hx y hy σ A B
  have hS : ∀ i' j', i' ≠ j' → ∀ d, (eq d).1 = i' →
      ∃ χ', T.IsTubeShaped d a (O j') (S₀ + β) χ' := by
    intro i' j' hne d hd
    subst hd
    refine exists_isTubeShaped_of_product T d ha _ _ _ (θ _) (θ j')
      (fun t w hw y hy A B => hnf _ j' hne _ ?_ y hy A B)
      fun t w hw p u => leafForm_deriv_eq eq T hTe ha1 hθ d t (by linarith) p u
    rw [hTe d t w (by linarith)]
    exact P.support_subset _ (P.tube_mem _ t w (by linarith))
  have hg' : ∀ i₀ p j', i₀ ≠ j' → ∀ g : M.carrier → ℝ, g (e 0) = 0 →
      (∀ y ∈ (range (L (eq.symm (nodeComponent ends v (i₀, p)))))ᶜ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) →
      (∀ y ∈ (range (L (eq.symm (nodeComponent ends v (i₀, p)))))ᶜ, y ≠ e 0 →
        extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y =
          coreForm (S₀ + β) (L (eq.symm (nodeComponent ends v (i₀, p)))) y - φ i₀ p y) →
      ∀ y ∈ O j', g y = 0 := fun i₀ p j' hne g hg0 hgs hgd =>
    hg i₀ j' hne p g hg0 (fun z hz => hgs z (hncore i₀ p ▸ hz)) fun z hz hze => by
      rw [hgd z (hncore i₀ p ▸ hz) hze, hLκ]
      rfl
  have hnf' : ∀ i' j', i' ≠ j' → ∀ x' ∈ O i', ∀ y' ∈ O j', ∀ A B : 𝔼 × 𝔼,
      (S₀ + β') (x', y') ![A, B] = ∑ p, ∑ q, c i' p j' q *
        (θ i' p x' A.1 * θ j' q y' B.2 - θ i' p x' B.1 * θ j' q y' A.2) := by
    intro i' j' hne x' hx' y' hy' A B
    rw [Pi.add_apply, hsame i' j' hne (hS i' j' hne) (hS j' i' hne.symm) hg' (x', y') ⟨hx', hy'⟩,
      ← Pi.add_apply]
    exact hnf i' j' hne x' hx' y' hy' A B
  exact changedForm_eq_of_leafForms P heO hl ha ha1 hφ0 eq T hTe hksymm hshape hpair hθ hnf' hij
    hx hy σ A B

end Manifold3.KKT

end
