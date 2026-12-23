/-
The disc theorem on a compact surface with boundary: two systems of discs of the same size in
the interiors of two surfaces of the same type are exchanged by a homeomorphism.
-/
import Canon.Lemmas.Surface.DiscTheorem

/-!
# The disc theorem on a surface with boundary

A space of type `(g, n, 0)` is the standard closed surface of genus `g` with `n` open discs
removed, up to homeomorphism.  A *disc* of such a space is the image of the open unit disc under
an open embedding of the plane; it lies in the interior of the surface.

* `Surface.isOpenEmbedding_subtype_val_comp`: an open embedding of a space of planar points into
  a subset of a space of planar points is an open embedding into the whole space (invariance of
  domain).
* `Surface.disjoint_image_closedBall_of_subset`: a closed disc whose open disc misses a set is
  disjoint from every open set inside that set.
* `Surface.isOpenEmbedding_append_and_pairwise_disjoint`: the discs of a system in the
  complement of `n` open discs of a surface, read in the surface, form with these a system of
  `n + m` discs with pairwise disjoint closures.
* `Surface.IsOfType.exists_homeomorph_image_ball`: two systems of `m` discs with pairwise
  disjoint closures, in two spaces of the same type `(g, n, 0)`, are exchanged by a
  homeomorphism between the two spaces.

The last statement is reduced to the disc theorem on the closed surface
(`Surface.exists_homeomorph_discs`), applied to the two systems of `n + m` discs; the
homeomorphism of the closed surface that it gives restricts to the complements of the removed
discs.
-/

open Set Metric Topology

namespace Surface

/-- An open embedding of a space all of whose points are planar into a subset of a space all of
whose points are planar is an open embedding into the whole space.  This rests on invariance of
domain in the plane. -/
theorem isOpenEmbedding_subtype_val_comp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set Y} {f : X → A} (hf : IsOpenEmbedding f)
    (hX : ∀ x : X, IsPlanarAt x) (hY : ∀ y : Y, IsPlanarAt y) :
    IsOpenEmbedding fun x => (f x : Y) := by
  refine ⟨IsEmbedding.subtypeVal.comp hf.isEmbedding, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨O, hO, hOf⟩ := isOpen_induced_iff.1 hf.isOpen_range
  have hA : A ∈ 𝓝 ((f x : A) : Y) :=
    IsPlanarAt.mem_nhds_of_subtype (f x).2 (hY _) ((hX x).map hf)
  have hfx : f x ∈ Subtype.val ⁻¹' O := hOf ▸ mem_range_self x
  refine Filter.mem_of_superset (Filter.inter_mem (hO.mem_nhds hfx) hA) ?_
  rintro y ⟨hyO, hyA⟩
  have hy : (⟨y, hyA⟩ : A) ∈ range f := by
    rw [← hOf]
    exact hyO
  obtain ⟨x', hx'⟩ := hy
  exact ⟨x', congrArg Subtype.val hx'⟩

/-- Let `D` be a continuous map of the plane into a space such that the image of the open unit
disc misses a set `A`.  Then the image of the closed unit disc is disjoint from every open set
contained in `A`: the closed disc lies in the closure of the open one. -/
theorem disjoint_image_closedBall_of_subset {Y : Type*} [TopologicalSpace Y]
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : Continuous D) {A U : Set Y}
    (hDA : Disjoint (D '' ball 0 1) A) (hU : IsOpen U) (hUA : U ⊆ A) :
    Disjoint (D '' closedBall 0 1) U := by
  refine disjoint_left.2 fun y hy hyU => ?_
  have hcl : y ∈ closure (D '' ball 0 1) := by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hy
    exact image_closure_subset_closure_image hD hy
  obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.1 hcl U hU hyU
  exact disjoint_left.1 hDA hzD (hUA hzU)

/-- **Discs of a surface with boundary, read in the closed surface.**  Let `D j` be `n` open
embeddings of the plane into a space `M` all of whose points are planar, with pairwise disjoint
closed unit discs, let `A` be a subset of `M` that misses the open discs, and let `W k` be `m`
open embeddings of the plane into a space `S` homeomorphic to `A`, with pairwise disjoint closed
unit discs.  Then the `D j` and the `W k` read in `M` form a system of `n + m` open embeddings
of the plane into `M` with pairwise disjoint closed unit discs. -/
theorem isOpenEmbedding_append_and_pairwise_disjoint {M S : Type*} [TopologicalSpace M]
    [TopologicalSpace S] (hM : ∀ x : M, IsPlanarAt x) {n m : ℕ}
    {D : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hD : ∀ j, IsOpenEmbedding (D j))
    (hDdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {A : Set M} (hA : ∀ j, Disjoint (D j '' ball 0 1) A) (e : S ≃ₜ A)
    {W : Fin m → EuclideanSpace ℝ (Fin 2) → S} (hW : ∀ k, IsOpenEmbedding (W k))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1)) :
    (∀ j, IsOpenEmbedding (Fin.append D (fun k v => (e (W k v) : M)) j)) ∧
      Pairwise fun i j =>
        Disjoint (Fin.append D (fun k v => (e (W k v) : M)) i '' closedBall 0 1)
          (Fin.append D (fun k v => (e (W k v) : M)) j '' closedBall 0 1) := by
  have hV : ∀ k, IsOpenEmbedding fun v => (e (W k v) : M) := fun k =>
    isOpenEmbedding_subtype_val_comp (f := fun v => e (W k v))
      (e.isOpenEmbedding.comp (hW k)) isPlanarAt_euclideanSpace hM
  have hVA : ∀ k, range (fun v => (e (W k v) : M)) ⊆ A := by
    rintro k _ ⟨v, rfl⟩
    exact (e (W k v)).2
  have hinj : Function.Injective fun x : S => (e x : M) :=
    Subtype.val_injective.comp e.injective
  have hVV : Pairwise fun k l => Disjoint ((fun v => (e (W k v) : M)) '' closedBall 0 1)
      ((fun v => (e (W l v) : M)) '' closedBall 0 1) := by
    intro k l hkl
    have h1 : ∀ k, (fun v => (e (W k v) : M)) '' closedBall 0 1 =
        (fun x : S => (e x : M)) '' (W k '' closedBall 0 1) := fun k => by
      rw [image_image]
    rw [h1 k, h1 l]
    exact (disjoint_image_iff hinj).2 (hdisj hkl)
  have hDV : ∀ j k, Disjoint (D j '' closedBall 0 1)
      ((fun v => (e (W k v) : M)) '' closedBall 0 1) := fun j k =>
    (disjoint_image_closedBall_of_subset (hD j).continuous (hA j) (hV k).isOpen_range
      (hVA k)).mono_right (image_subset_range _ _)
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hD j
    | right k => simpa only [Fin.append_right] using hV k
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hDdisj fun h => hij (by rw [h])
      | right l =>
        simp only [Fin.append_left, Fin.append_right]
        exact hDV i l
    | right k =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right]
        exact (hDV j k).symm
      | right l =>
        simp only [Fin.append_right]
        exact hVV fun h => hij (by rw [h])

/-- **The disc theorem on a surface with boundary.**  Let `S` and `S'` be spaces of the same
type `(g, n, 0)`, and let `W k` and `W' k` be two systems of `m` open embeddings of the plane,
into `S` and into `S'`, each with pairwise disjoint closed unit discs.  Then a homeomorphism of
`S` onto `S'` carries the `k`-th open disc of the first system onto the `k`-th open disc of the
second, for every `k`. -/
theorem IsOfType.exists_homeomorph_image_ball {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] {g n m : ℕ} (h : IsOfType S g n 0) (h' : IsOfType S' g n 0)
    {W : Fin m → EuclideanSpace ℝ (Fin 2) → S} {W' : Fin m → EuclideanSpace ℝ (Fin 2) → S'}
    (hW : ∀ k, IsOpenEmbedding (W k)) (hW' : ∀ k, IsOpenEmbedding (W' k))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1))
    (hdisj' : Pairwise fun k l => Disjoint (W' k '' closedBall 0 1) (W' l '' closedBall 0 1)) :
    ∃ f : S ≃ₜ S', ∀ k, f '' (W k '' ball 0 1) = W' k '' ball 0 1 := by
  obtain ⟨D, P, hD, hDdisj, -, hcard, ⟨e⟩⟩ := h
  obtain ⟨D', P', hD', hDdisj', -, hcard', ⟨e'⟩⟩ := h'
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hcard
  obtain rfl : P' = ∅ := Finset.card_eq_zero.1 hcard'
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  -- the two systems of `n + m` discs of the closed surface
  have hA : ∀ (E : Fin n → EuclideanSpace ℝ (Fin 2) → standard g) (j : Fin n),
      Disjoint (E j '' ball 0 1)
        ((⋃ j, E j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ :=
    fun E j => disjoint_compl_right.mono_left
      (subset_union_of_subset_left (subset_iUnion (fun j => E j '' ball 0 1) j) _)
  obtain ⟨hE, hEdisj⟩ :=
    isOpenEmbedding_append_and_pairwise_disjoint hM hD hDdisj (hA D) e hW hdisj
  obtain ⟨hE', hEdisj'⟩ :=
    isOpenEmbedding_append_and_pairwise_disjoint hM hD' hDdisj' (hA D') e' hW' hdisj'
  -- the disc theorem on the closed surface
  obtain ⟨H, hH, -⟩ := exists_homeomorph_discs hM hE hE' hEdisj hEdisj' (P := ∅) (P' := ∅)
    (fun _ => by simp) (fun _ => by simp) rfl
  have hHD : ∀ j, H '' (D j '' ball 0 1) = D' j '' ball 0 1 := fun j => by
    simpa only [Fin.append_left] using hH (Fin.castAdd m j)
  have hHV : ∀ k, H '' ((fun v => (e (W k v) : standard g)) '' ball 0 1) =
      (fun v => (e' (W' k v) : standard g)) '' ball 0 1 := fun k => by
    simpa only [Fin.append_right] using hH (Fin.natAdd n k)
  -- it restricts to the complements of the removed discs
  have himg : H '' ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g))) =
      (⋃ j, D' j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)) := by
    rw [image_union, image_iUnion, iUnion_congr hHD, Finset.coe_empty, image_empty]
  let Hs : ↥((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ ≃ₜ
      ↥((⋃ j, D' j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ :=
    H.subtype fun x => by
      rw [mem_compl_iff, mem_compl_iff, ← himg, H.injective.mem_set_image]
  have key : ∀ (x : S) (y : S'), (e.trans Hs).trans e'.symm x = y ↔
      H (e x : standard g) = (e' y : standard g) := by
    intro x y
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_eq,
      Subtype.ext_iff]
    rfl
  refine ⟨(e.trans Hs).trans e'.symm, fun k => ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 : H (e (W k v) : standard g) ∈
        (fun v => (e' (W' k v) : standard g)) '' ball 0 1 := by
      rw [← hHV k]
      exact mem_image_of_mem H (mem_image_of_mem _ hv)
    obtain ⟨v', hv', hv'e⟩ := h1
    exact ⟨v', hv', ((key _ _).2 hv'e.symm).symm⟩
  · rintro ⟨v', hv', rfl⟩
    have h1 : (e' (W' k v') : standard g) ∈
        H '' ((fun v => (e (W k v) : standard g)) '' ball 0 1) := by
      rw [hHV k]
      exact mem_image_of_mem _ hv'
    obtain ⟨_, ⟨v, hv, rfl⟩, hve⟩ := h1
    exact ⟨W k v, mem_image_of_mem _ hv, (key _ _).2 hve⟩

end Surface
