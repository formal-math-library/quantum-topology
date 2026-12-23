/-
Disjoint unions of balls in a closed 3-manifold.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Filling
import Canon.NormalSurfaces.BallJoins.Proofs.Manifold

/-!
# Finite disjoint unions of balls

A set that is the union of finitely many disjoint balls stays one when a ball is attached along a
disc of its sphere, and when a ball is attached along two such discs that no connected part of the
set joins.

## Main definitions and results

* `NormalSurfaces.IsBallUnion`: a finite disjoint union of balls.
* `NormalSurfaces.IsBallUnion.union_disc`: attaching along one disc.
* `NormalSurfaces.IsBallUnion.union_two_discs`: attaching along two discs.
* `NormalSurfaces.IsBallUnion.exists_isBallPair`: a connected union is one ball.
-/

open Set Topology BallCut

namespace NormalSurfaces

variable {M : Type*} [TopologicalSpace M]

/-- A finite disjoint union of balls. -/
def IsBallUnion (S : Set M) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (B : ι → Set M), Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i, ∃ T, IsBallPair (EuclideanSpace ℝ (Fin 3)) (B i) T) ∧ ⋃ i, B i = S

/-- The empty set is a union of balls. -/
theorem isBallUnion_empty : IsBallUnion (∅ : Set M) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, iUnion_of_empty _⟩

/-- A homeomorphism carries unions of balls to unions of balls. -/
theorem IsBallUnion.image {M' : Type*} [TopologicalSpace M'] {S : Set M} (h : IsBallUnion S)
    (e : M ≃ₜ M') : IsBallUnion (e '' S) := by
  obtain ⟨ι, hι, B, hd, hB, rfl⟩ := h
  refine ⟨ι, hι, fun i => e '' B i, fun i j hij => (disjoint_image_iff e.injective).2 (hd hij),
    fun i => ?_, image_iUnion.symm⟩
  obtain ⟨T, hT⟩ := hB i
  exact ⟨_, hT.image e⟩

/-- **A connected union of balls is a ball.** -/
theorem IsBallUnion.exists_isBallPair [T2Space M] {S : Set M} (h : IsBallUnion S)
    (hS : IsConnected S) : ∃ T, IsBallPair (EuclideanSpace ℝ (Fin 3)) S T := by
  obtain ⟨ι, _, B, hd, hB, rfl⟩ := h
  obtain ⟨i, hi⟩ := exists_subset_of_isConnected_of_subset_iUnion
    (fun j => (hB j).choose_spec.isClosed) hd hS subset_rfl
  rw [subset_antisymm hi (subset_iUnion B i)]
  exact hB i

/-- A disjoint ball can be added. -/
theorem IsBallUnion.union_disjoint {S B R : Set M} (h : IsBallUnion S)
    (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
    (hd : Disjoint S B) : IsBallUnion (S ∪ B) := by
  obtain ⟨ι, _, K, hK, hKb, rfl⟩ := h
  refine ⟨Option ι, inferInstance, fun i => i.elim B K, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) hij
    exacts [absurd rfl hij, (hd.mono_left (subset_iUnion K j)).symm,
      hd.mono_left (subset_iUnion K i), hK fun e => hij (congrArg some e)]
  · rintro (_ | i)
    exacts [⟨R, hB⟩, hKb i]
  · ext x
    simp only [mem_iUnion, mem_union, Option.exists, Option.elim]
    exact or_comm

/-- **A ball attached along a disc of its sphere keeps a union of balls.** -/
theorem IsBallUnion.union_disc (hM : TopManifold.IsClosedManifold 3 M) {S B R D C : Set M}
    (h : IsBallUnion S) (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
        (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C) (hint : S ∩ B = D)
    (hDR : D ⊆ R) : IsBallUnion (S ∪ B) := by
  have : T2Space M := hM.2.1
  classical
  obtain ⟨ι, _, K, hK, hKb, rfl⟩ := h
  obtain ⟨k, hk⟩ := exists_subset_of_isConnected_of_subset_iUnion
    (fun j => (hKb j).choose_spec.isClosed) hK hD.isConnected (hint ▸ inter_subset_left)
  have hkB : K k ∩ B = D := subset_antisymm
    (hint ▸ inter_subset_inter_left B (subset_iUnion K k))
    (subset_inter hk (hint ▸ inter_subset_right))
  have hoff : ∀ j, j ≠ k → Disjoint (K j) B := fun j hj => disjoint_left.2 fun x hxj hxB =>
    disjoint_left.1 (hK hj) hxj (hk (hint.subset ⟨mem_iUnion.2 ⟨j, hxj⟩, hxB⟩))
  refine ⟨ι, inferInstance, Function.update K k (K k ∪ B), fun i j hij => ?_, fun i => ?_, ?_⟩
  · show Disjoint (Function.update K k (K k ∪ B) i) (Function.update K k (K k ∪ B) j)
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, Function.update_of_ne hij.symm]
      exact (hK hij).union_left (hoff j hij.symm).symm
    · rw [Function.update_of_ne hi]
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self]
        exact (hK hij).union_right (hoff i hi)
      · rw [Function.update_of_ne hj]
        exact hK hij
  · by_cases hi : i = k
    · subst hi
      rw [Function.update_self]
      exact ⟨_, isBallPair_union_manifold hM (hKb i).choose_spec hB hD hkB hDR⟩
    · rw [Function.update_of_ne hi]
      exact hKb i
  · ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self] at hi
        exact hi.imp_left fun h => ⟨i, h⟩
      · rw [Function.update_of_ne hik] at hi
        exact .inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | hx)
      · refine ⟨i, ?_⟩
        by_cases hik : i = k
        · subst hik
          rw [Function.update_self]
          exact .inl hi
        · rwa [Function.update_of_ne hik]
      · exact ⟨k, by rw [Function.update_self]; exact .inr hx⟩

/-- **A ball attached along two discs of its sphere keeps a union of balls**, when no connected
part of the union meets both discs. -/
theorem IsBallUnion.union_two_discs (hM : TopManifold.IsClosedManifold 3 M)
    {S B R D D' C C' : Set M} (h : IsBallUnion S) (hB : IsBallPair (EuclideanSpace ℝ (Fin 3)) B R)
    (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
        (hD' : IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C') (hint : S ∩ B = D ∪ D')
    (hDD : Disjoint D D') (hDR : D ⊆ R) (hDR' : D' ⊆ R)
    (hsep : ∀ K, IsConnected K → K ⊆ S → (K ∩ D).Nonempty → ¬ (K ∩ D').Nonempty) :
    IsBallUnion (S ∪ B) := by
  have : T2Space M := hM.2.1
  classical
  obtain ⟨ι, _, K, hK, hKb, rfl⟩ := h
  have hcl := fun j => (hKb j).choose_spec.isClosed
  obtain ⟨k, hk⟩ := exists_subset_of_isConnected_of_subset_iUnion hcl hK hD.isConnected
    ((subset_union_left.trans hint.superset).trans inter_subset_left)
  -- split off the ball that carries the first disc
  let S₁ : Set M := ⋃ j : {j // j ≠ k}, K j
  have hsplit : (⋃ j, K j) = S₁ ∪ K k := by
    ext x
    simp only [S₁, mem_iUnion, mem_union, Subtype.exists, exists_prop]
    exact ⟨fun ⟨j, hj⟩ => (em (j = k)).elim (fun e => .inr (e ▸ hj)) fun e => .inl ⟨j, e, hj⟩,
      fun h => h.elim (fun ⟨j, _, hj⟩ => ⟨j, hj⟩) fun h => ⟨k, h⟩⟩
  have hS₁ : IsBallUnion S₁ := ⟨{j // j ≠ k}, inferInstance, fun j => K j,
    fun i j hij => hK fun e => hij (Subtype.ext e), fun j => hKb j, rfl⟩
  obtain ⟨T, hT⟩ := hKb k
  have hkB : K k ∩ B = D := by
    refine subset_antisymm (fun x hx => ?_) (subset_inter hk fun x hx => ?_)
    · exact (hint.subset ⟨mem_iUnion.2 ⟨k, hx.1⟩, hx.2⟩).resolve_right fun hx' =>
        hsep (K k) hT.isConnected (subset_iUnion K k)
          ⟨_, hk hD.isConnected.nonempty.some_mem, hD.isConnected.nonempty.some_mem⟩
          ⟨x, hx.1, hx'⟩
    · exact (hint.superset (.inl hx)).2
  have hKB := isBallPair_union_manifold hM hT hB hD hkB hDR
  have hdisj : Disjoint S₁ (K k) := disjoint_iUnion_left.2 fun j => hK j.2
  have hint₁ : S₁ ∩ (K k ∪ B) = D' := by
    rw [inter_union_distrib_left, hdisj.inter_eq, empty_union]
    refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
    · refine (hint.subset ⟨hsplit.superset (.inl hx.1), hx.2⟩).resolve_left fun hx' => ?_
      exact disjoint_left.1 hdisj hx.1 (hk hx')
    · have hx' := hint.superset (Or.inr hx)
      refine ⟨(hsplit.subset hx'.1).resolve_right fun hxk => ?_, hx'.2⟩
      exact disjoint_left.1 hDD (hkB.subset ⟨hxk, hx'.2⟩) hx
  have hD'R : D' ⊆ frontier (K k ∪ B) := fun x hx => by
    have hx' := hint₁.superset hx
    refine ⟨subset_closure hx'.2, fun hxi => ?_⟩
    obtain ⟨hxB, hxnk⟩ : x ∈ B ∧ x ∉ K k :=
      ⟨(hint.superset (Or.inr hx)).2, fun hxk => disjoint_left.1 hdisj hx'.1 hxk⟩
    have hxR : x ∈ frontier B := inter_eq_frontier_of_isBallPair hM hB ▸ ⟨hxB, hDR' hx⟩
    refine hxR.2 ?_
    have : interior (K k ∪ B) ∩ (K k)ᶜ ⊆ interior B :=
      interior_maximal (fun y hy => (interior_subset hy.1).resolve_left hy.2)
        (isOpen_interior.inter hT.isClosed.isOpen_compl)
    exact this ⟨hxi, hxnk⟩
  have := hS₁.union_disc hM hKB hD' hint₁ hD'R
  rwa [← union_assoc, ← hsplit] at this

end NormalSurfaces
