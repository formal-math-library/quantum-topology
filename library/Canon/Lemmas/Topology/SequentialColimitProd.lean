import Mathlib.Topology.Compactness.LocallyCompact

/-!
# The product of the colimit of a sequence of locally compact spaces with itself

Let `X` be the colimit of a sequence `Y 0 → Y 1 → Y 2 → ⋯` of locally compact spaces along
continuous maps `j k`, the maps `f k : Y k → X` to the colimit being injective: a subset of `X` is
open when its preimages in all the spaces `Y k` are open. Then the product `X × X`, with the
product topology, is the colimit of the sequence of the products `Y k × Y k`: a subset of `X × X`
is open when its preimages in all the products `Y k × Y k` are open. This is what makes the
colimit of a sequence of compact Hausdorff topological groups, with the colimit topology, a
topological group.

The proof is the classical one: a point of such a subset `W` at the stage `k₀` has a compact
neighbourhood `A × B` inside `W` at that stage; by the tube lemma it is enlarged, stage after
stage, to compact sets `A_k × B_k` inside `W`, each of which contains the image of the preceding
one in its interior, and the unions of the images of the sets `A_k`, `B_k` are open in `X`.
-/

open Set

namespace Topology.SequentialColimit

variable {X : Type*} [TopologicalSpace X] {Y : ℕ → Type*} [∀ k, TopologicalSpace (Y k)]
  {f : ∀ k, Y k → X} {j : ∀ k, Y k → Y (k + 1)}

omit [TopologicalSpace X] in
/-- A subset of the colimit whose preimage at a stage `k + e` is open has an open preimage at the
stage `k`. -/
theorem isOpen_preimage_of_add (hj : ∀ k, Continuous (j k))
    (hfj : ∀ k y, f (k + 1) (j k y) = f k y) {U : Set X} (e k : ℕ)
    (h : IsOpen (f (k + e) ⁻¹' U)) : IsOpen (f k ⁻¹' U) := by
  induction e with
  | zero => exact h
  | succ e ih =>
    refine ih ?_
    have h1 : f (k + e) ⁻¹' U = j (k + e) ⁻¹' (f (k + e + 1) ⁻¹' U) := by
      ext y
      simp only [mem_preimage, hfj]
    rw [h1]
    exact h.preimage (hj (k + e))

omit [TopologicalSpace X] in
/-- A point of the stage `0` of a subset `W` of `X × X` whose preimages in all the products
`Y k × Y k` are open has a neighbourhood `U × V` inside `W`, where the preimages of `U` and of `V`
in all the spaces `Y k` are open. -/
theorem exists_prod_subset_of_mem [∀ k, LocallyCompactSpace (Y k)] (hj : ∀ k, Continuous (j k))
    (hf : ∀ k, Function.Injective (f k)) (hfj : ∀ k y, f (k + 1) (j k y) = f k y)
    {W : Set (X × X)} (hW : ∀ k, IsOpen (Prod.map (f k) (f k) ⁻¹' W)) {a b : Y 0}
    (hab : (f 0 a, f 0 b) ∈ W) :
    ∃ U V : Set X, (∀ k, IsOpen (f k ⁻¹' U)) ∧ (∀ k, IsOpen (f k ⁻¹' V)) ∧ f 0 a ∈ U ∧
      f 0 b ∈ V ∧ U ×ˢ V ⊆ W := by
  classical
  let P : ℕ → Type _ := fun m => {p : Set (Y m) × Set (Y m) //
    IsCompact p.1 ∧ IsCompact p.2 ∧ p.1 ×ˢ p.2 ⊆ Prod.map (f m) (f m) ⁻¹' W}
  have step : ∀ m (p : P m), ∃ q : P (m + 1),
      j m '' p.1.1 ⊆ interior q.1.1 ∧ j m '' p.1.2 ⊆ interior q.1.2 := by
    intro m p
    obtain ⟨hA, hB, hAB⟩ := p.2
    have hsub : (j m '' p.1.1) ×ˢ (j m '' p.1.2) ⊆ Prod.map (f (m + 1)) (f (m + 1)) ⁻¹' W := by
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      have h1 : (f m x, f m y) ∈ W := hAB (mk_mem_prod hx hy)
      simpa only [mem_preimage, Prod.map_apply, hfj] using h1
    obtain ⟨u, v, hu, hv, hAu, hBv, huv⟩ :=
      generalized_tube_lemma (hA.image (hj m)) (hB.image (hj m)) (hW (m + 1)) hsub
    obtain ⟨L, hL, hAL, hLu⟩ := exists_compact_between (hA.image (hj m)) hu hAu
    obtain ⟨M, hM, hBM, hMv⟩ := exists_compact_between (hB.image (hj m)) hv hBv
    exact ⟨⟨(L, M), hL, hM, (prod_mono hLu hMv).trans huv⟩, hAL, hBM⟩
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := isOpen_prod_iff.1 (hW 0) a b hab
  obtain ⟨L, hL, haL, hLu⟩ :=
    exists_compact_between isCompact_singleton hu (singleton_subset_iff.2 hau)
  obtain ⟨M, hM, hbM, hMv⟩ :=
    exists_compact_between isCompact_singleton hv (singleton_subset_iff.2 hbv)
  let base : P 0 := ⟨(L, M), hL, hM, (prod_mono hLu hMv).trans huv⟩
  let s : ∀ m, P m := fun m => Nat.rec base (fun m p => Classical.choose (step m p)) m
  have hs : ∀ m, j m '' (s m).1.1 ⊆ interior (s (m + 1)).1.1 ∧
      j m '' (s m).1.2 ⊆ interior (s (m + 1)).1.2 :=
    fun m => Classical.choose_spec (step m (s m))
  -- the images of the compact sets, and of their interiors, in the colimit
  have key : ∀ (A : ∀ m, Set (Y m)), (∀ m, j m '' A m ⊆ interior (A (m + 1))) →
      Monotone (fun m => f m '' A m) ∧ ∀ k, IsOpen (f k ⁻¹' ⋃ m, f m '' A m) := by
    intro A hA
    have h1 : ∀ m, f m '' A m ⊆ f (m + 1) '' interior (A (m + 1)) := by
      rintro m _ ⟨x, hx, rfl⟩
      exact ⟨j m x, hA m (mem_image_of_mem _ hx), hfj m x⟩
    have h2 : Monotone (fun m => f m '' interior (A m)) :=
      monotone_nat_of_le_succ fun m => (image_mono interior_subset).trans (h1 m)
    refine ⟨monotone_nat_of_le_succ fun m => (h1 m).trans (image_mono interior_subset),
      fun k => ?_⟩
    have h3 : (⋃ m, f m '' A m) = ⋃ e, f (k + e) '' interior (A (k + e)) := by
      refine Subset.antisymm (iUnion_subset fun m => ?_) (iUnion_subset fun e => ?_)
      · exact ((h1 m).trans (h2 (Nat.le_add_left (m + 1) k))).trans
          (subset_iUnion (fun e => f (k + e) '' interior (A (k + e))) (m + 1))
      · exact (image_mono interior_subset).trans (subset_iUnion (fun m => f m '' A m) (k + e))
    rw [h3, preimage_iUnion]
    refine isOpen_iUnion fun e => isOpen_preimage_of_add hj hfj e k ?_
    rw [(hf (k + e)).preimage_image]
    exact isOpen_interior
  obtain ⟨hmA, hoA⟩ := key (fun m => (s m).1.1) fun m => (hs m).1
  obtain ⟨hmB, hoB⟩ := key (fun m => (s m).1.2) fun m => (hs m).2
  refine ⟨⋃ m, f m '' (s m).1.1, ⋃ m, f m '' (s m).1.2, hoA, hoB,
    mem_iUnion.2 ⟨0, a, interior_subset (haL rfl), rfl⟩,
    mem_iUnion.2 ⟨0, b, interior_subset (hbM rfl), rfl⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  obtain ⟨m, hp⟩ := mem_iUnion.1 hp
  obtain ⟨m', hq⟩ := mem_iUnion.1 hq
  obtain ⟨x, hx, rfl⟩ := hmA (le_max_left m m') hp
  obtain ⟨y, hy, rfl⟩ := hmB (le_max_right m m') hq
  exact (s (max m m')).2.2.2 (mk_mem_prod hx hy)

/-- The product of the colimit `X` of a sequence of locally compact spaces `Y k` with itself is
the colimit of the products `Y k × Y k`: a subset of `X × X` whose preimages in all the products
`Y k × Y k` are open is open in the product topology. -/
theorem isOpen_prod_of_forall_isOpen_preimage [∀ k, LocallyCompactSpace (Y k)]
    (hj : ∀ k, Continuous (j k)) (hf : ∀ k, Function.Injective (f k))
    (hfj : ∀ k y, f (k + 1) (j k y) = f k y)
    (hX : ∀ U : Set X, (∀ k, IsOpen (f k ⁻¹' U)) → IsOpen U)
    (hsurj : ∀ x x' : X, ∃ (k : ℕ) (y y' : Y k), f k y = x ∧ f k y' = x')
    {W : Set (X × X)} (hW : ∀ k, IsOpen (Prod.map (f k) (f k) ⁻¹' W)) : IsOpen W := by
  refine isOpen_prod_iff.2 fun x x' hxx' => ?_
  obtain ⟨k₀, a, b, rfl, rfl⟩ := hsurj x x'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
    exists_prod_subset_of_mem (Y := fun d => Y (k₀ + d)) (f := fun d => f (k₀ + d))
      (j := fun d => j (k₀ + d)) (fun d => hj (k₀ + d)) (fun d => hf (k₀ + d))
      (fun d y => hfj (k₀ + d) y) (fun d => hW (k₀ + d)) (a := a) (b := b) hxx'
  have hall : ∀ (U : Set X), (∀ d, IsOpen (f (k₀ + d) ⁻¹' U)) → ∀ k, IsOpen (f k ⁻¹' U) :=
    fun U hU k => isOpen_preimage_of_add hj hfj k₀ k (Nat.add_comm k₀ k ▸ hU k)
  exact ⟨U, V, hX U (hall U hU), hX V (hall V hV), haU, hbV, hUV⟩

end Topology.SequentialColimit
