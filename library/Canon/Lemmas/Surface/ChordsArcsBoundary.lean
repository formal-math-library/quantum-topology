/-
Chords and arcs on a surface with several boundary circles.
-/
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Lemmas.Manifold3.SlopeCurve.Basic
import Canon.Lemmas.Surface.Capping
import Canon.Lemmas.Surface.ChordsOffDiscs
import Canon.Lemmas.Surface.DiscsFillingGeneration
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Chords and arcs on a surface with several boundary circles

Let `S` be a path-connected Hausdorff space of type `(g, m + 1, 0)`, a compact orientable surface
of genus `g` with `m + 1` boundary circles `b i`, and let `W k`, `k < g`, be charts of `S` with
pairwise disjoint closed unit discs.  For every boundary circle `b i₀` the charts carry chords
and `S` carries arcs as in `Surface.IsOfType.exists_chords_arcs` such that the `2 g` loops made
of a chord and an arc, together with the classes of the other boundary circles, generate the
abelianised fundamental group of `S`: `Surface.IsOfType.exists_chords_arcs_boundary`.

The surface is capped along the circles `b i`, `i ≠ i₀` (`Surface.IsOfType.exists_capping`);
the capped surface has one boundary circle and carries a chord system for the same charts whose
arcs miss the caps (`Surface.IsOfType.exists_chords_arcs_off_discs`), so the arcs are arcs of
`S`; and the classes of the circles along which the caps are glued generate the kernel of the
homomorphism induced by the inclusion on abelianised fundamental groups
(`Surface.closure_abelianization_eq_top_of_compl_discs`).
-/

open Metric Set

namespace Surface

/-! ### Paths and classes along an embedding -/

/-- A path between the images of two points under an embedding that stays in the range of the
embedding is the image of a path between the two points. -/
theorem exists_path_of_isEmbedding {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {ι : S → Y} (hι : Topology.IsEmbedding ι) {a b : S} (p : Path (ι a) (ι b))
    (hp : ∀ t, p t ∈ range ι) : ∃ q : Path a b, ∀ t, ι (q t) = p t := by
  choose f hf using hp
  have hcont : Continuous f := by
    rw [hι.isInducing.continuous_iff]
    have e : ι ∘ f = p := funext hf
    rw [e]
    exact p.continuous
  refine ⟨⟨⟨f, hcont⟩, hι.injective ?_, hι.injective ?_⟩, hf⟩
  · rw [hf, p.source]
  · rw [hf, p.target]

/-- An embedding that carries open sets of planar points to open sets carries an open embedding
of the plane to an open embedding of the plane. -/
theorem isOpenEmbedding_comp_of_isOpen_image {S Y : Type*} [TopologicalSpace S]
    [TopologicalSpace Y] {ι : S → Y} (hι : Topology.IsEmbedding ι)
    (hopen : ∀ O : Set S, IsOpen O → (∀ s ∈ O, IsPlanarAt s) → IsOpen (ι '' O))
    {W : EuclideanSpace ℝ (Fin 2) → S} (hW : Topology.IsOpenEmbedding W) :
    Topology.IsOpenEmbedding (ι ∘ W) := by
  refine ⟨hι.comp hW.isEmbedding, ?_⟩
  rw [range_comp]
  refine hopen _ hW.isOpen_range ?_
  rintro _ ⟨v, rfl⟩
  exact (isPlanarAt_euclideanSpace v).map hW

/-- Two elements of the fundamental group of a Hausdorff space represented by injective closed
curves with the same points have equal or inverse images in the abelianised fundamental
group. -/
theorem abelianization_of_eq_or_eq_inv_of_range_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {x₀ : X} {c b : C(Circle, X)} (hc : Function.Injective c) (hb : Function.Injective b)
    (hr : range c = range b) {α β : FundamentalGroup X x₀}
    (hα : FundamentalGroup.RepresentsLoop α c) (hβ : FundamentalGroup.RepresentsLoop β b) :
    Abelianization.of α = Abelianization.of β ∨
      Abelianization.of α = (Abelianization.of β)⁻¹ := by
  rcases FundamentalGroup.isConj_or_isConj_inv_of_range_eq
      (c.continuous.isClosedEmbedding hc).isEmbedding
      (b.continuous.isClosedEmbedding hb).isEmbedding hr hα hβ with h | h
  · exact Or.inl (isConj_iff_eq.1 (Abelianization.of.map_isConj h))
  · right
    have h1 := isConj_iff_eq.1 (Abelianization.of.map_isConj h)
    rw [← h1, map_inv, inv_inv]

/-! ### Chords and arcs on a surface with several boundary circles -/

/-- **Chords and arcs.**  Let `S` be a path-connected Hausdorff space of type `(g, m + 1, 0)`,
let `W k`, `k < g`, be open embeddings of the plane into `S` with pairwise disjoint closed unit
discs, and let `b i`, `i ≤ m`, be closed curves of `S`, injective, pairwise disjoint and made of
non-planar points (the boundary circles of `S`).  For every index `i₀` there are chords and arcs
as in `Surface.IsOfType.exists_chords_arcs` such that the loops made of a chord and its arc,
together with the classes of the boundary curves `b i`, `i ≠ i₀`, generate the abelianised
fundamental group of `S`. -/
theorem IsOfType.exists_chords_arcs_boundary {S : Type*} [TopologicalSpace S] [T2Space S]
    [PathConnectedSpace S] {g m : ℕ} (h : IsOfType S g (m + 1) 0)
    (W : Fin g → EuclideanSpace ℝ (Fin 2) → S) (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1))
    (b : Fin (m + 1) → C(Circle, S)) (hb : ∀ i j z w, b i z = b j w → i = j ∧ z = w)
    (hbnp : ∀ i z, ¬ IsPlanarAt (b i z)) (i₀ : Fin (m + 1)) :
    ∃ P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ k i, ‖P k i‖ = 1) ∧ (∀ k, Function.Injective (P k)) ∧
      (∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t) ∧
      ∃ (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))),
        (∀ k t, IsPlanarAt (ca k t)) ∧ (∀ k t, IsPlanarAt (cb k t)) ∧
        (∀ k l t, ca k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
        (∀ k l t, cb k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1)) ∧
        (∀ k l t t', ca k t ≠ cb l t') ∧
        (∀ k l, k ≠ l → ∀ t t', ca k t ≠ ca l t' ∧ cb k t ≠ cb l t') ∧
        ∀ (x₀ : S) (qa : ∀ k, Path x₀ (W k (P k 0))) (qb : ∀ k, Path x₀ (W k (P k 1)))
          (γ : Fin (m + 1) → FundamentalGroup S x₀),
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (b i)) →
          Subgroup.closure
            (Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((qa k).trans
                  (((chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
                    (qa k).symm))))) ∪
              Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((qb k).trans
                  (((chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
                    (qb k).symm))))) ∪
              (fun i => Abelianization.of (γ i)) '' {i | i ≠ i₀}) = ⊤ := by
  obtain ⟨D₀, ι, D, c, hY, hι, hD, hDD, hrange, hc, hcinj, hcb, hopen, hpl⟩ :=
    h.exists_capping b hb hbnp i₀
  -- the charts of `S` are charts of the capped surface, off the caps
  have hW' : ∀ k, Topology.IsOpenEmbedding (ι ∘ W k) := fun k =>
    isOpenEmbedding_comp_of_isOpen_image hι hopen (hW k)
  have himg : ∀ (k : Fin g) (A : Set (EuclideanSpace ℝ (Fin 2))),
      (ι ∘ W k) '' A = ι '' (W k '' A) := fun k A => image_comp ι (W k) A
  have hWW : Pairwise fun k l =>
      Disjoint ((ι ∘ W k) '' closedBall 0 1) ((ι ∘ W l) '' closedBall 0 1) := by
    intro k l hkl
    rw [himg, himg]
    exact (disjoint_image_iff hι.injective).2 (hdisj hkl)
  have hWD : ∀ k j, Disjoint ((ι ∘ W k) '' closedBall 0 1) (D j '' closedBall 0 1) := by
    intro k j
    rw [disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨u, hu, hu'⟩
    have h1 : u ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro hub
      have h2 : ι (W k v) ∈ range ι := mem_range_self _
      rw [hrange] at h2
      exact h2 (mem_iUnion.2 ⟨j, u, hub, hu'⟩)
    have h3 : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_closedBall_zero_iff] at hu
      rw [mem_ball_zero_iff] at h1
      exact le_antisymm hu (not_lt.1 h1)
    rw [← range_circlePlane] at h3
    obtain ⟨z, rfl⟩ := h3
    rw [← hc j z] at hu'
    have h4 : c j z = W k v := hι.injective hu'
    obtain ⟨i, -, hi⟩ := hcb j
    have h5 : c j z ∈ range (b i) := hi ▸ mem_range_self z
    obtain ⟨z', hz'⟩ := h5
    refine hbnp i z' ?_
    rw [hz', h4]
    exact (isPlanarAt_euclideanSpace v).map (hW k)
  -- a chord system of the capped surface whose arcs miss the caps
  obtain ⟨P, hP1, hPinj, hPcross, ca', cb', ⟨⟨hpa, hpb, hda, hdb, hab, hne⟩, hgen⟩, hcaD,
    hcbD⟩ := hY.exists_chords_arcs_off_discs (fun k => ι ∘ W k) hW' D hD hWW hDD hWD
  -- its arcs are arcs of `S`
  have hmem : ∀ y : ↥(D₀ '' ball 0 1)ᶜ, (∀ j, y ∉ D j '' closedBall 0 1) → y ∈ range ι := by
    intro y hy
    rw [hrange]
    intro hy'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    exact hy j (image_mono ball_subset_closedBall hj)
  have hexa : ∀ k, ∃ q : Path (W k (P k 2)) (W k (P k 0)), ∀ t, ι (q t) = ca' k t := fun k =>
    exists_path_of_isEmbedding hι (ca' k) fun t => hmem _ (hcaD k t)
  have hexb : ∀ k, ∃ q : Path (W k (P k 3)) (W k (P k 1)), ∀ t, ι (q t) = cb' k t := fun k =>
    exists_path_of_isEmbedding hι (cb' k) fun t => hmem _ (hcbD k t)
  choose ca hca using hexa
  choose cb hcb' using hexb
  refine ⟨P, hP1, hPinj, hPcross, ca, cb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t
    refine hpl _ ?_ ?_
    · rw [hca]
      exact hpa k t
    · intro j
      rw [hca]
      exact hcaD k t j
  · intro k t
    refine hpl _ ?_ ?_
    · rw [hcb']
      exact hpb k t
    · intro j
      rw [hcb']
      exact hcbD k t j
  · intro k l t ht
    refine hda k l t ?_
    rw [← hca, himg]
    exact mem_image_of_mem ι ht
  · intro k l t ht
    refine hdb k l t ?_
    rw [← hcb', himg]
    exact mem_image_of_mem ι ht
  · intro k l t t' e
    exact hab k l t t' (by rw [← hca, ← hcb', e])
  · intro k l hkl t t'
    exact ⟨fun e => (hne k l hkl t t').1 (by rw [← hca, ← hca, e]),
      fun e => (hne k l hkl t t').2 (by rw [← hcb', ← hcb', e])⟩
  · intro x₀ qa qb γ hγ
    -- the loops of `S` go to the loops of the capped surface
    have hA : ∀ k, FundamentalGroup.map ι x₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((qa k).trans
          (((chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
            (qa k).symm)))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (((qa k).map ι.continuous).trans
          ((chordLoopA (fun k => ι ∘ W k) (fun k => (hW' k).continuous) P ca' k).trans
            ((qa k).map ι.continuous).symm))) := fun k =>
      FundamentalGroup.map_fromPath_trans_trans_symm ι rfl rfl (qa k) _ (ca k)
        ((qa k).map ι.continuous)
        (chordPath (ι ∘ W k) (hW' k).continuous (P k 0) (P k 2)) (ca' k) (fun _ => rfl)
        (Path.Homotopic.refl _) (fun t => (hca k t).symm)
    have hB : ∀ k, FundamentalGroup.map ι x₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((qb k).trans
          (((chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
            (qb k).symm)))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (((qb k).map ι.continuous).trans
          ((chordLoopB (fun k => ι ∘ W k) (fun k => (hW' k).continuous) P cb' k).trans
            ((qb k).map ι.continuous).symm))) := fun k =>
      FundamentalGroup.map_fromPath_trans_trans_symm ι rfl rfl (qb k) _ (cb k)
        ((qb k).map ι.continuous)
        (chordPath (ι ∘ W k) (hW' k).continuous (P k 1) (P k 3)) (cb' k) (fun _ => rfl)
        (Path.Homotopic.refl _) (fun t => (hcb' k t).symm)
    set T : Set (Abelianization (FundamentalGroup S x₀)) :=
      Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((qa k).trans
            (((chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
              (qa k).symm))))) ∪
        Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((qb k).trans
            (((chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
              (qb k).symm))))) with hT
    have hTtop : Subgroup.closure
        (Abelianization.map (FundamentalGroup.map ι x₀) '' T) = ⊤ := by
      rw [← hgen (ι x₀) (fun k => (qa k).map ι.continuous) (fun k => (qb k).map ι.continuous),
        hT, image_union, ← range_comp, ← range_comp]
      congr 3
      · funext k
        exact congrArg Abelianization.of (hA k)
      · funext k
        exact congrArg Abelianization.of (hB k)
    -- the classes of the circles of the caps
    have hex : ∀ j, ∃ δ : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop δ (c j) :=
      fun j => FundamentalGroup.exists_representsLoop x₀ (c j)
    choose δ hδ using hex
    have hfull := closure_abelianization_eq_top_of_compl_discs D hD hDD ι hι hrange c hc x₀ T
      hTtop δ hδ
    rw [eq_top_iff, ← hfull, Subgroup.closure_le]
    rintro x (hx | ⟨j, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl hx)
    · obtain ⟨i, hi, hr⟩ := hcb j
      have hmemi : Abelianization.of (γ i) ∈ Subgroup.closure
          (T ∪ (fun i => Abelianization.of (γ i)) '' {i | i ≠ i₀}) :=
        Subgroup.subset_closure (Or.inr ⟨i, hi, rfl⟩)
      rcases abelianization_of_eq_or_eq_inv_of_range_eq (hcinj j)
        (fun z w e => (hb i i z w e).2) hr (hδ j) (hγ i) with e | e
      · change Abelianization.of (δ j) ∈ Subgroup.closure _
        rw [e]
        exact hmemi
      · change Abelianization.of (δ j) ∈ Subgroup.closure _
        rw [e]
        exact Subgroup.inv_mem _ hmemi

end Surface
