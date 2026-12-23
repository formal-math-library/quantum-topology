/-
Tests for essential product discs and the families of them that span interval bundles.
-/
import Canon.Manifold3.ProductDisc
import Canon.Manifold3.CharacteristicSubmanifold.Sanity
import Canon.Lemmas.Manifold3.ProductDiscExamples.Balls
import Canon.Lemmas.Knot.RoundCircleCut
import Canon.Lemmas.Manifold3.ProductDiscExamples.PantsBundle
import Canon.Lemmas.Manifold3.ProductDiscExamples.Slab

/-!
# Tests for product discs

The slits of a pair of pants times an interval are essential product discs of the pair with the
two ends, and span it; the middle square of the cube is parallel to the top, so no essential
product disc.  A ball and a solid torus are spanned by no discs at all, the pants times an
interval are not.  With everything simple the pants times an interval have no complex disc, with
nothing simple a positive number.  A wall that cuts off a prism with a simple wall is not complex,
unless the second one is not simple or what they cut off is no prism.  The round circle, whose cut
exterior is the cylinder, has no complex disc.
-/

namespace Manifold3.ProductDiscSanity

open Set TopManifold ProductDiscWitness

variable {M : Type*} [TopologicalSpace M]

/-- The slits are essential product discs. -/
theorem isEssentialProductDisc_slit (i : Bool × Bool) :
    IsEssentialProductDisc (ends ↥rectangleLessDiamonds) (slit i) := by
  refine ⟨slitCollar i, isOpenEmbedding_slitCollar i, range_slitCollar_zero i, fun p => ?_, ?_⟩
  · show (collar (slitSquare i p, 0)).2 = 0 ∨ (collar (slitSquare i p, 0)).2 = 1 ↔ _
    rw [collar_snd]
    rfl
  · rintro ⟨g, hg, h0, hh, hv, ht⟩
    exact not_parallel_slit i ends_subset_rim g hg.continuous h0 hh hv ht

/-- A square parallel into the boundary is no essential product disc. -/
theorem not_isEssentialProductDisc_lid : ¬ IsEssentialProductDisc sides lid := by
  rintro ⟨c, hc, hr, hP, hng⟩
  exact hng (lid_parallel c hc hr hP)

/-- The empty set is no product disc. -/
theorem not_isEssentialProductDisc_empty (P : Set M) : ¬ IsEssentialProductDisc P (∅ : Set M) := by
  rintro ⟨c, -, hr, -⟩
  exact (hr.le ⟨(0, 0), rfl⟩ : c ((0, 0), 0) ∈ (∅ : Set M))

/-- The boundary of a product disc has two arcs outside `P`. -/
theorem not_isEssentialProductDisc_univ (Q : Set M) :
    ¬ IsEssentialProductDisc (univ : Set M) Q := by
  rintro ⟨c, -, -, hP, -⟩
  rcases (hP (0, ⟨1 / 2, by norm_num, by norm_num⟩)).1 trivial with h | h
  · exact absurd (congrArg Subtype.val h) (by norm_num)
  · exact absurd (congrArg Subtype.val h) (by norm_num)

/-- A product disc is properly embedded: its boundary is on the boundary of the manifold. -/
theorem not_isEssentialProductDisc_of_inter_rim {Q : Set Pants}
    (hQ : Q ∩ rim ⊆ ends ↥rectangleLessDiamonds) :
    ¬ IsEssentialProductDisc (ends ↥rectangleLessDiamonds) Q := by
  rintro ⟨c, hc, hr, hP, -⟩
  let p : unitInterval × unitInterval := (0, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hσ : Topology.IsOpenEmbedding unitInterval.sigmoid :=
    ⟨Topology.isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  have hb : (p, (0 : ℝ)) ∈ boundary 3 ((unitInterval × unitInterval) × ℝ) := by
    rw [← mem_boundary_iff_of_isOpenEmbedding (Topology.IsOpenEmbedding.id.prodMap hσ),
      boundary_cube]
    exact Or.inl rfl
  have h := hQ ⟨hr.le ⟨p, rfl⟩,
    boundary_subset_rim ((mem_boundary_iff_of_isOpenEmbedding hc _).2 hb)⟩
  rcases (hP p).1 h with h | h
  · exact absurd (congrArg Subtype.val h) (by norm_num [p])
  · exact absurd (congrArg Subtype.val h) (by norm_num [p])

/-- Besides the two arcs in `P`, a product disc has two arcs on the boundary of the manifold outside
`P`: the images of the open vertical sides of the square. -/
theorem exists_arcs_on_boundary {P Q : Set M} (h : IsEssentialProductDisc P Q) :
    ∃ c : (unitInterval × unitInterval) × ℝ → M, range (fun p => c (p, 0)) = Q ∧
      ∀ p : unitInterval × unitInterval, (p.1 = 0 ∨ p.1 = 1) → p.2 ≠ 0 → p.2 ≠ 1 →
        c (p, 0) ∈ boundary 3 M \ P := by
  obtain ⟨c, hc, hr, hP, -⟩ := h
  refine ⟨c, hr, fun p hp h0 h1 => ⟨?_, fun hm => ((hP p).1 hm).elim h0 h1⟩⟩
  have hσ : Topology.IsOpenEmbedding unitInterval.sigmoid :=
    ⟨Topology.isEmbedding_sigmoid, by rw [unitInterval.range_sigmoid]; exact isOpen_Ioo⟩
  refine (mem_boundary_iff_of_isOpenEmbedding hc _).2 ?_
  rw [← mem_boundary_iff_of_isOpenEmbedding (Topology.IsOpenEmbedding.id.prodMap hσ), boundary_cube]
  rcases hp with hp | hp <;> simp [hp]

/-- Over no ends there are no interval bundles. -/
theorem intervalBundlePart_empty (C : Set M) : intervalBundlePart (∅ : Set M) C = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨hx, τ, h, _, _, _, _, _, _, hr⟩ => ?_
  obtain ⟨q, -⟩ := hr.ge (mem_connectedComponentIn hx)
  exact q.1.2.2

/-- The pants times an interval are an interval bundle. -/
theorem intervalBundlePart_pants :
    intervalBundlePart (ends ↥rectangleLessDiamonds) (univ : Set Pants) = univ :=
  setOf_isIntervalBundlePiece_pants

/-- The pants times an interval, over their two ends, are their own characteristic submanifold. -/
theorem isCharacteristicSubmanifold_pants :
    IsCharacteristicSubmanifold (ends ↥rectangleLessDiamonds) (univ : Set Pants) :=
  have := connectedSpace_rectangleLessDiamonds
  CharacteristicSubmanifoldSanity.isCharacteristicSubmanifold_univ _ isIncompressiblePair_pants

/-- The four slits span the pants times an interval. -/
theorem spans_slits :
    Spans (ends ↥rectangleLessDiamonds) (univ : Set Pants) (Finset.univ.image slit) := by
  classical
  have hE : (⋃ Q ∈ Finset.univ.image slit, Q) = slitSet := by
    rw [← iUnion_slit]
    ext q
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ => ⟨i, hi ▸ h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  refine ⟨?_, ?_, fun p => collar (Homeomorph.setCongr hE p.1, p.2), ?_, subset_univ _,
    fun x => ?_, fun x t => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact fun i => ⟨isEssentialProductDisc_slit i, subset_univ _⟩
  · rintro Q hQ R hR hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hR
    exact disjoint_slit fun h => hne (h ▸ rfl)
  · exact isOpenEmbedding_collar.comp
      (((Homeomorph.setCongr hE).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  · exact collar_zero _
  · show (collar _).2 = 0 ∨ (collar _).2 = 1 ↔ _
    rw [collar_snd]
    rfl
  · have hi : (fun p : ↥(⋃ Q ∈ Finset.univ.image slit, Q) × ℝ =>
        collar (Homeomorph.setCongr hE p.1, p.2)) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
        {q | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4} := by
      rw [← collar_image_middle]
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(_, p.2), hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨((Homeomorph.setCongr hE).symm p.1, p.2), hp, by simp⟩
    rw [hi, ← compl_eq_univ_sdiff]
    intro y hy
    obtain ⟨j, hj⟩ := exists_piece hy
    rw [connectedComponentIn_eq_piece hj]
    exact Or.inl (exists_prism_piece j)

/-- The count of Euler characteristics: cutting the pants times an interval, of Euler
characteristic `-1`, along the four slits leaves three prisms, and `3 - 4 = -1`. -/
theorem spans_slits_count :
    Spans (ends ↥rectangleLessDiamonds) (univ : Set Pants)
        ((Finset.univ : Finset (Bool × Bool)).image slit) ∧
      ((Finset.univ : Finset (Bool × Bool)).image slit).card = 4 ∧
      ((fun y => connectedComponentIn
          {q : Pants | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4}ᶜ y) ''
        {q : Pants | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4}ᶜ).ncard = 3 := by
  classical
  have hne : ∀ i, (slit i).Nonempty := fun i => by
    obtain ⟨c, -, hr, -⟩ := isEssentialProductDisc_slit i
    exact ⟨_, hr.le ⟨(0, 0), rfl⟩⟩
  refine ⟨spans_slits, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ fun i j h => ?_]
    · rfl
    · by_contra hij
      obtain ⟨x, hx⟩ := hne i
      exact Set.disjoint_left.1 (disjoint_slit hij) hx (h ▸ hx)
  · set R : Set Pants := {q | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4}ᶜ
    have hp : ∀ j, ∃ q ∈ R, q ∈ piece j ∧ connectedComponentIn R q = piece j := fun j => by
      have h : pieceMap j ((0, 0), 0) ∈ piece j := range_pieceMap j ▸ mem_range_self _
      have he := connectedComponentIn_eq_piece h
      exact ⟨_, connectedComponentIn_nonempty_iff.1 ⟨_, he.symm ▸ h⟩, h, he⟩
    have himage : (fun y => connectedComponentIn R y) '' R = range piece := by
      ext W
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := exists_piece hy
        exact ⟨j, (connectedComponentIn_eq_piece hj).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨q, hq, -, he⟩ := hp j
        exact ⟨q, hq, he⟩
    rw [himage, ncard_range_of_injective fun i j h => ?_, Nat.card_fin]
    have hsep : ∀ i j : Fin 3, i < j → ∀ y, right i y < left j y := fun i j hij y => by
      have := gap_bounds y
      fin_cases i <;> fin_cases j <;> simp [left, right] at hij ⊢ <;> linarith
    obtain ⟨q, -, hq, -⟩ := hp i
    have hq' : q ∈ piece j := h ▸ hq
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact absurd (hq'.1.trans hq.2) (not_le.2 (hsep i j hl _))
    · rfl
    · exact absurd (hq.1.trans hq'.2) (not_le.2 (hsep j i hl _))

/-- Spanning by no discs. -/
theorem spans_empty_iff (P B : Set M) :
    Spans P B ∅ ↔ ∀ y ∈ B, IsPrism P (connectedComponentIn B y) ∨
      (IsIntervalBundlePiece P (connectedComponentIn B y) ∧
        Nonempty (connectedComponentIn B y ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle)) := by
  have : IsEmpty ↥(⋃ Q ∈ (∅ : Finset (Set M)), Q) := ⟨fun x => by simpa using x.2⟩
  constructor
  · rintro ⟨-, -, c, -, -, -, -, h⟩
    have e : c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = ∅ :=
      image_eq_empty.2 (eq_empty_of_isEmpty _)
    rw [e, sdiff_empty] at h
    exact h
  · intro h
    refine ⟨by simp, by simp, fun p => isEmptyElim p, ?_, ?_, isEmptyElim,
      fun x => isEmptyElim x, ?_⟩
    · exact ⟨Topology.IsEmbedding.of_subsingleton _, by simp [range_eq_empty]⟩
    · simp [range_eq_empty]
    · intro y hy
      rw [image_eq_empty.2 (eq_empty_of_isEmpty _), sdiff_empty] at hy ⊢
      exact h y hy

/-- A ball is spanned by no discs. -/
theorem spans_empty_cube :
    Spans (ends (unitInterval × unitInterval))
      (univ : Set ((unitInterval × unitInterval) × unitInterval)) ∅ := by
  rw [spans_empty_iff]
  intro y hy
  rw [isPreconnected_univ.connectedComponentIn hy]
  obtain ⟨e⟩ := exists_homeomorph_square
  exact Or.inl ⟨e.prodCongr (Homeomorph.refl _), (e.prodCongr (Homeomorph.refl _)).isEmbedding,
    (e.prodCongr (Homeomorph.refl _)).surjective.range_eq, fun p => Iff.rfl⟩

/-- A solid torus that is an interval bundle over an annulus is spanned by no discs. -/
theorem spans_empty_annulus :
    Spans (ends (Circle × unitInterval))
      (univ : Set ((Circle × unitInterval) × unitInterval)) ∅ := by
  rw [spans_empty_iff]
  intro y hy
  rw [isPreconnected_univ.connectedComponentIn hy]
  obtain ⟨e⟩ := exists_homeomorph_torus
  exact Or.inr ⟨isIntervalBundlePiece_univ _, ⟨(Homeomorph.Set.univ _).trans e⟩⟩

/-- The pants times an interval need discs. -/
theorem not_spans_empty_pants :
    ¬ Spans (ends ↥rectangleLessDiamonds) (univ : Set Pants) ∅ := by
  rw [spans_empty_iff]
  intro h
  let q : Pants := (⟨(0, 0), le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num⟩, 0)
  have hq := h q (mem_univ _)
  rw [isPreconnected_pants.connectedComponentIn (mem_univ q)] at hq
  rcases hq with ⟨g, hg, hr, -⟩ | ⟨-, ⟨e⟩⟩
  · exact isEmpty_homeomorph_prism_pants.false
      ((hg.toHomeomorph.trans (Homeomorph.setCongr hr)).trans (Homeomorph.Set.univ _)).symm
  · exact isEmpty_homeomorph_torus_pants.false ((Homeomorph.Set.univ _).symm.trans e)

/-- Prisms do not care for names of points. -/
theorem isPrism_image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {P W : Set M}
    (h : IsPrism P W) : IsPrism (e '' P) (e '' W) := by
  obtain ⟨g, hg, hr, hP⟩ := h
  refine ⟨e ∘ g, e.isEmbedding.comp hg, by rw [range_comp, hr], fun p => ?_⟩
  rw [Function.comp_apply, e.injective.mem_set_image]
  exact hP p

/-- Nor do interval bundle pieces. -/
theorem isIntervalBundlePiece_image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {P W : Set M}
    (h : IsIntervalBundlePiece P W) : IsIntervalBundlePiece (e '' P) (e '' W) := by
  obtain ⟨τ, g, hτ, hτne, hg, hgc, hg1, hgeq, hr⟩ := h
  let φ : ↥(W ∩ P) ≃ₜ ↥(e '' W ∩ e '' P) :=
    (e.image (W ∩ P)).trans (Homeomorph.setCongr (image_inter e.injective))
  refine ⟨φ ∘ τ ∘ φ.symm, fun p => e (g (φ.symm p.1, p.2)), by fun_prop, fun x hx => ?_,
    by fun_prop, ?_, fun x => ?_, fun x y s t => ?_, ?_⟩
  · exact hτne (φ.symm x) (φ.injective (hx.trans (φ.apply_symm_apply x).symm))
  · exact e.isClosedMap.comp (hgc.comp (φ.symm.prodCongr (Homeomorph.refl _)).isClosedMap)
  · show e (g (φ.symm x, 1)) = x
    rw [hg1]
    exact congrArg Subtype.val (φ.apply_symm_apply x)
  · rw [e.injective.eq_iff, hgeq]
    simp [φ.symm.injective.eq_iff, Function.comp_apply, Homeomorph.symm_apply_eq]
  · show range (e ∘ g ∘ (φ.symm.prodCongr (Homeomorph.refl _))) = _
    rw [range_comp, range_comp, Homeomorph.range_coe, image_univ, hr]

/-- Nor do essential product discs. -/
theorem isEssentialProductDisc_image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {P Q : Set M}
    (h : IsEssentialProductDisc P Q) : IsEssentialProductDisc (e '' P) (e '' Q) := by
  obtain ⟨c, hc, hr, hP, hn⟩ := h
  refine ⟨e ∘ c, e.isOpenEmbedding.comp hc, by rw [← hr, ← range_comp]; rfl, fun p => ?_, ?_⟩
  · rw [Function.comp_apply, e.injective.mem_set_image]
    exact hP p
  · rintro ⟨g, hg, h0, hh, hv, ht⟩
    have hb : ∀ x, e x ∈ boundary 3 N ↔ x ∈ boundary 3 M :=
      mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding
    have hbd : boundary 3 N \ e '' P = e '' (boundary 3 M \ P) := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      simp [hb, e.injective.mem_set_image]
    refine hn ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, fun p => ?_, fun p s hp => ?_,
      fun p s hp => ?_, fun p => ?_⟩
    · simp [h0 p]
    · obtain ⟨x, hx, hxe⟩ := hh p s hp
      simpa [← hxe] using hx
    · have h := hv p s hp
      rw [hbd, ← e.image_closure] at h
      obtain ⟨x, hx, hxe⟩ := h
      simpa [← hxe] using hx
    · have h := ht p
      rw [← e.apply_symm_apply (g (p, 1)), hb] at h
      exact h

/-- Spanning is invariant: a homeomorphism carries a spanning family to a spanning family. -/
theorem spans_image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {P B : Set M}
    {E : Finset (Set M)} (h : Spans P B E) :
    Spans (e '' P) (e '' B) (E.map ⟨Set.image e, image_injective.2 e.injective⟩) := by
  obtain ⟨hQ, hd, c, hc, hcB, hc0, hcP, hcomp⟩ := h
  set E' := E.map ⟨Set.image e, image_injective.2 e.injective⟩
  have hu : (⋃ Q ∈ E', Q) = e '' ⋃ Q ∈ E, Q := by
    ext y
    simp only [E', mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk, exists_prop, mem_image]
    constructor
    · rintro ⟨_, ⟨Q, hQE, rfl⟩, x, hx, rfl⟩
      exact ⟨x, ⟨Q, hQE, hx⟩, rfl⟩
    · rintro ⟨x, ⟨Q, hQE, hx⟩, rfl⟩
      exact ⟨_, ⟨Q, hQE, rfl⟩, x, hx, rfl⟩
  let φ : ↥(⋃ Q ∈ E', Q) ≃ₜ ↥(⋃ Q ∈ E, Q) := (Homeomorph.setCongr hu).trans (e.image _).symm
  have hφ : ∀ x, e (φ x : M) = (x : N) := fun x => by
    have h := congrArg Subtype.val
      ((e.image (⋃ Q ∈ E, Q)).apply_symm_apply (Homeomorph.setCongr hu x))
    exact h
  refine ⟨?_, ?_, fun p : ↥(⋃ Q ∈ E', Q) × ℝ => e (c (φ p.1, p.2)),
    e.isOpenEmbedding.comp (hc.comp (φ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding), ?_,
    fun x => by show e (c (φ x, 0)) = x; rw [hc0, hφ], fun x t => ?_, ?_⟩
  · intro Q hQ'
    obtain ⟨R, hR, rfl⟩ := Finset.mem_map.1 hQ'
    exact ⟨isEssentialProductDisc_image e (hQ R hR).1, image_mono (hQ R hR).2⟩
  · intro Q hQ' R hR' hne
    obtain ⟨Q, hQE, rfl⟩ := Finset.mem_map.1 hQ'
    obtain ⟨R, hRE, rfl⟩ := Finset.mem_map.1 hR'
    exact disjoint_image_of_injective e.injective (hd hQE hRE fun h => hne (h ▸ rfl))
  · rintro _ ⟨p, rfl⟩
    exact mem_image_of_mem _ (hcB (mem_range_self _))
  · show e (c (φ x, t)) ∈ e '' P ↔ _
    rw [e.injective.mem_set_image, hcP, ← hφ x, e.injective.mem_set_image]
  · have hi : (fun p : ↥(⋃ Q ∈ E', Q) × ℝ => e (c (φ p.1, p.2))) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
        e '' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨(φ p.1, p.2), hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨(φ.symm p.1, p.2), hp, by simp⟩
    rw [hi, ← image_sdiff e.injective]
    rintro _ ⟨y, hy, rfl⟩
    rw [← e.image_connectedComponentIn hy]
    rcases hcomp y hy with hp | ⟨hI, ⟨f⟩⟩
    · exact Or.inl (isPrism_image e hp)
    · exact Or.inr ⟨isIntervalBundlePiece_image e hI, ⟨(e.image _).symm.trans f⟩⟩

/-- A ball whose ends are off `P` is no prism and no bundle: nothing spans it. -/
theorem not_spans_empty_cube_closed :
    ¬ Spans (∅ : Set Cube) (univ : Set Cube) ∅ := by
  rw [spans_empty_iff]
  intro h
  rcases h ((0, 0), 0) (mem_univ _) with ⟨g, -, -, hP⟩ | ⟨⟨τ, g, -, -, -, -, -, -, hr⟩, -⟩
  · exact (hP (⟨0, by simp⟩, 0)).2 (Or.inl rfl)
  · obtain ⟨q, -⟩ := hr.ge (mem_connectedComponentIn (mem_univ _))
    exact q.1.2.2

/-- A solid torus that is no interval bundle of the pair may not be left. -/
theorem not_spans_empty_torus_closed :
    ¬ Spans (∅ : Set ((Circle × unitInterval) × unitInterval))
      (univ : Set ((Circle × unitInterval) × unitInterval)) ∅ := by
  rw [spans_empty_iff]
  intro h
  rcases h ((1, 0), 0) (mem_univ _) with ⟨g, -, -, hP⟩ | ⟨⟨τ, g, -, -, -, -, -, -, hr⟩, -⟩
  · exact (hP (⟨0, by simp⟩, 0)).2 (Or.inl rfl)
  · obtain ⟨q, -⟩ := hr.ge (mem_connectedComponentIn (mem_univ _))
    exact q.1.2.2

/-- A ball meeting `P` in one end only is no prism: the empty family does not span it. -/
theorem not_spans_empty_cube_one_end :
    ¬ Spans {q : Cube | q.2 = 0} (univ : Set Cube) ∅ := by
  rw [spans_empty_iff]
  intro h
  have h := h ((0, 0), 0) (mem_univ _)
  rw [isPreconnected_univ.connectedComponentIn (mem_univ _)] at h
  rcases h with ⟨g, hg, hr, hP⟩ | ⟨-, ⟨e⟩⟩
  · let φ := hg.toHomeomorph.trans ((Homeomorph.setCongr hr).trans (Homeomorph.Set.univ _))
    have hφ : ∀ p, φ p = g p := fun p => rfl
    have hc : IsPreconnected {q : Cube | q.2 = 0} := by
      have he : {q : Cube | q.2 = 0} = univ ×ˢ {0} := by
        ext
        simp
      rw [he]
      exact isPreconnected_univ.prod isPreconnected_singleton
    have hpre := (hc.image φ.symm φ.symm.continuous.continuousOn).image Prod.snd
      continuous_snd.continuousOn
    have hmem : ∀ t : unitInterval, t = 0 ∨ t = 1 →
        t ∈ Prod.snd '' (φ.symm '' {q : Cube | q.2 = 0}) := fun t ht =>
      ⟨(⟨0, by simp⟩, t), ⟨φ (⟨0, by simp⟩, t), (hP _).2 ht, φ.symm_apply_apply _⟩, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hp⟩ := hpre.Icc_subset (hmem 0 (Or.inl rfl)) (hmem 1 (Or.inr rfl))
      (show (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Icc 0 1 from
        ⟨unitInterval.nonneg', unitInterval.le_one'⟩)
    have hq' : g (φ.symm q) ∈ {q : Cube | q.2 = 0} := by
      rw [← hφ, φ.apply_symm_apply]
      exact hq
    rcases (hP _).1 hq' with h | h <;>
      exact absurd (congrArg Subtype.val (hp.symm.trans h)) (by norm_num)
  · obtain ⟨s⟩ := exists_homeomorph_square
    obtain ⟨f⟩ := exists_homeomorph_torus
    exact isEmpty_homeomorph_prism_annulus.false
      ((s.prodCongr (Homeomorph.refl _)).trans
        (((Homeomorph.Set.univ _).symm.trans e).trans f.symm)).symm

/-- The identity is an isotopy. -/
theorem isIsotopicInto_univ (P Q : Set M) : IsIsotopicInto P Q univ :=
  ⟨fun _ => Homeomorph.refl M, continuous_snd, rfl, fun _ => image_id P, subset_univ _⟩

/-! ### The number of complex discs -/

/-- An essential product disc is not empty, and cannot be moved into the empty set. -/
theorem not_isIsotopicInto_empty {P Q : Set M} (h : IsEssentialProductDisc P Q) :
    ¬ IsIsotopicInto P Q ∅ := by
  rintro ⟨f, -, -, -, hf⟩
  obtain ⟨c, -, hr, -⟩ := h
  exact hf ⟨c ((0, 0), 0), hr.le ⟨(0, 0), rfl⟩, rfl⟩

/-- No disc is complex on the annulus times an interval, whatever is called simple. -/
theorem isLeastComplexDiscs_annulus (𝓛 : Set (Set ((Circle × unitInterval) × unitInterval))) :
    IsLeastComplexDiscs (ends (Circle × unitInterval)) univ 𝓛 0 :=
  ⟨⟨∅, spans_empty_annulus, by simp [complexDiscs]⟩, fun _ _ => Nat.zero_le _⟩

/-- With everything simple, the pants times an interval have no complex disc. -/
theorem isLeastComplexDiscs_pants_univ :
    IsLeastComplexDiscs (ends ↥rectangleLessDiamonds) (univ : Set Pants) {univ} 0 := by
  classical
  refine ⟨⟨_, spans_slits, ?_⟩, fun k _ => Nat.zero_le k⟩
  refine (((ncard_eq_zero ((Finset.finite_toSet _).subset fun _ h => h.1)).2 ?_)).symm
  exact eq_empty_of_forall_notMem fun Q hQ =>
    hQ.2.1 ⟨univ, rfl, isIsotopicInto_univ _ Q⟩

/-- With nothing simple, every disc of the pants times an interval is complex: they have a number
of complex discs, positive and at most the four slits. -/
theorem exists_isLeastComplexDiscs_pants_none :
    ∃ m, 0 < m ∧ m ≤ 4 ∧
      IsLeastComplexDiscs (ends ↥rectangleLessDiamonds) (univ : Set Pants) {∅} m := by
  classical
  let S := {k | ∃ E : Finset (Set Pants),
    Spans (ends ↥rectangleLessDiamonds) (univ : Set Pants) E ∧
    k = (complexDiscs (ends ↥rectangleLessDiamonds) {∅} (E : Set (Set Pants))).ncard}
  have hall : ∀ E : Finset (Set Pants),
      Spans (ends ↥rectangleLessDiamonds) (univ : Set Pants) E →
      (complexDiscs (ends ↥rectangleLessDiamonds) {∅} (E : Set (Set Pants))).ncard = E.card := by
    intro E hE
    rw [← ncard_coe_finset E]
    congr 1
    refine Subset.antisymm (fun _ h => h.1) fun Q hQ => ⟨hQ, ?_, ?_⟩
    · rintro ⟨L, rfl, hi⟩
      exact not_isIsotopicInto_empty (hE.1 Q hQ).1 hi
    · rintro ⟨-, -, -, -, -, G, hGE, ⟨R, hR⟩, hl, -⟩
      obtain ⟨L, rfl, hi⟩ := hl R hR
      exact not_isIsotopicInto_empty (hE.1 R (hGE hR)).1 hi
  have h4 : (Finset.univ.image slit).card ∈ S := ⟨_, spans_slits, (hall _ spans_slits).symm⟩
  refine ⟨sInf S, Nat.pos_of_ne_zero fun h0 => ?_,
    (Nat.sInf_le h4).trans (Finset.card_image_le.trans (by simp)),
    Nat.sInf_mem ⟨_, h4⟩, fun k hk => Nat.sInf_le hk⟩
  obtain ⟨E, hE, hk⟩ := h0 ▸ Nat.sInf_mem (s := S) ⟨_, h4⟩
  rw [hall E hE, eq_comm, Finset.card_eq_zero] at hk
  exact not_spans_empty_pants (hk ▸ hE)

/-- With nothing simple, the pants times an interval cannot do without complex discs. -/
theorem not_isLeastComplexDiscs_pants_none_zero :
    ¬ IsLeastComplexDiscs (ends ↥rectangleLessDiamonds) (univ : Set Pants) {∅} 0 := fun h => by
  obtain ⟨m, hpos, -, hm⟩ := exists_isLeastComplexDiscs_pants_none
  exact hpos.ne' (Nat.le_zero.1 (hm.2 h.1))

/-- The two levels `a`, `b` leave one slab between them, and only it can be cut off by both. -/
theorem compressesToLower_slab {P : Set Cube} {𝓛 : Set (Set Cube)}
    (e : Cube ≃ₜ unitInterval × (unitInterval × unitInterval)) {a b : Set Cube}
    (ha : ∀ q, q ∈ a ↔ (e q).1 = quarter) (hb : ∀ q, q ∈ b ↔ (e q).1 = threeQuarters)
    {y : Cube} (hy : (e y).1 = halfway)
    (hW : IsPrism P (e ⁻¹' (Icc quarter threeQuarters ×ˢ univ)))
    (hl : ∃ L ∈ 𝓛, IsIsotopicInto P b L) : CompressesToLower P 𝓛 {a, b} a := by
  obtain ⟨hy', hcl, hfr⟩ := slab_facts e ha hb hy
  refine ⟨y, _, hy', hcl.symm, hW, {b}, by simp, singleton_nonempty b, ?_, ?_⟩
  · rintro R rfl
    exact hl
  · rw [sUnion_singleton]
    exact hfr

/-- A wall that cuts off a prism with a wall counted simple is not complex, although it cannot be
moved into that wall. -/
theorem complexDiscs_walls :
    complexDiscs endsAndStrip {wall (3 / 4)} {wall (1 / 4), wall (3 / 4)} = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro Q ⟨rfl | rfl, hsimple, hc⟩
  · exact hc (compressesToLower_slab across mem_wall_quarter mem_wall_threeQuarters
      (y := ((halfway, halfway), halfway)) rfl exists_prism_slab
      ⟨_, rfl, fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ => image_id _,
        (image_id _).subset⟩)
  · exact hsimple ⟨_, rfl, fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ => image_id _,
      (image_id _).subset⟩

/-- With nothing simple, both walls are complex. -/
theorem complexDiscs_walls_none :
    complexDiscs endsAndStrip {∅} {wall (1 / 4), wall (3 / 4)} =
      {wall (1 / 4), wall (3 / 4)} := by
  have hne : ∀ Q ∈ ({wall (1 / 4), wall (3 / 4)} : Set (Set Cube)), Q.Nonempty := by
    rintro Q (rfl | rfl)
    · exact ⟨((quarter, halfway), halfway), rfl⟩
    · exact ⟨((threeQuarters, halfway), halfway), rfl⟩
  have hno : ∀ Q ∈ ({wall (1 / 4), wall (3 / 4)} : Set (Set Cube)),
      ¬ ∃ L ∈ ({∅} : Set (Set Cube)), IsIsotopicInto endsAndStrip Q L := by
    rintro Q hQ ⟨L, rfl, h, -, -, -, hf⟩
    obtain ⟨x, hx⟩ := hne Q hQ
    exact hf (mem_image_of_mem _ hx)
  refine Subset.antisymm (fun Q h => h.1) fun Q hQ => ⟨hQ, hno Q hQ, ?_⟩
  rintro ⟨-, -, -, -, -, G, hG, ⟨R, hR⟩, hl, -⟩
  exact hno R (hG hR) (hl R hR)

/-- Two shelves that leave between them no prism: the lower one stays complex when the upper one
is simple. -/
theorem complexDiscs_shelves :
    complexDiscs (shelf (1 / 2)) {shelf (3 / 4)} {shelf (1 / 4), shelf (3 / 4)} =
      {shelf (1 / 4)} := by
  refine Subset.antisymm ?_ ?_
  · rintro Q ⟨rfl | rfl, hsimple, -⟩
    · rfl
    · exact absurd ⟨_, rfl, fun _ => Homeomorph.refl _, continuous_snd, rfl,
        fun _ => image_id _, (image_id _).subset⟩ hsimple
  rintro Q rfl
  refine ⟨Or.inl rfl, fun ⟨L, hL, h⟩ => not_isIsotopicInto_shelf (hL ▸ h), ?_⟩
  rintro ⟨y, W, hy, rfl, hW, G, -, -, hl, hfr⟩
  let z : Cube := ((halfway, halfway), halfway)
  obtain ⟨hz, hcl, -⟩ := slab_facts upward mem_shelf_quarter mem_shelf_threeQuarters (y := z) rfl
  -- the part has to reach the middle level, so it is the slab
  obtain ⟨g, hg, hr, hP⟩ := hW
  let o : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have hmid : g (o, 0) ∈ shelf (1 / 2) := (hP _).2 (Or.inl rfl)
  have hmemW : g (o, 0) ∈ closure (connectedComponentIn
      (⋃₀ {shelf (1 / 4), shelf (3 / 4)})ᶜ y) := hr.subset (mem_range_self _)
  have hout : g (o, 0) ∉ ⋃₀ ({shelf (1 / 4), shelf (3 / 4)} : Set (Set Cube)) := by
    have h2 : ((g (o, 0)).2 : ℝ) = 1 / 2 := hmid
    rintro ⟨_, rfl | rfl, h⟩ <;> exact absurd (show ((g (o, 0)).2 : ℝ) = _ from h) (by
      rw [h2]; norm_num)
  have hin : g (o, 0) ∈ connectedComponentIn (⋃₀ {shelf (1 / 4), shelf (3 / 4)})ᶜ y :=
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert (g (o, 0)) _)
      (insert_subset hmemW subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hy))
      (insert_subset hout (connectedComponentIn_subset _ _)) (mem_insert _ _)
  have hzcomp : z ∈ connectedComponentIn
      (⋃₀ ({shelf (1 / 4), shelf (3 / 4)} : Set (Set Cube)))ᶜ (g (o, 0)) := by
    have hlevel : IsPreconnected (shelf (1 / 2)) := by
      have h : shelf (1 / 2) = univ ×ˢ {halfway} := by
        ext q
        simp [shelf, halfway, Subtype.ext_iff]
      exact h ▸ isPreconnected_univ.prod isPreconnected_singleton
    refine hlevel.subset_connectedComponentIn hmid (fun q hq => ?_)
      (show (z.2 : ℝ) = 1 / 2 from rfl)
    have h2 : (q.2 : ℝ) = 1 / 2 := hq
    rintro ⟨_, rfl | rfl, h⟩ <;> exact absurd (show (q.2 : ℝ) = _ from h) (by rw [h2]; norm_num)
  rw [connectedComponentIn_eq hin, connectedComponentIn_eq hzcomp, hcl] at hr
  exact not_prism_slab ⟨g, hg, hr, hP⟩

/-- The two sides of the hemisphere in the cut exterior of the round circle are the ends of the
cylinder. -/
theorem preimage_bowl :
    Knot.RoundCircleCut.cutMap ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' Knot.RoundCircleCut.bowl)) =
      ends (Metric.closedBall (0 : ℂ) 1) :=
  Knot.RoundCircleCut.preimage_cutSurface

/-- **The round circle has no complex disc**: its cut exterior is one interval bundle over the
disc, a prism. -/
theorem hasComplexDiscNumber_roundCircle :
    HasComplexDiscNumber Knot.RoundCircleCut.isAllAStateSurface_bowl
      Knot.RoundCircleCut.isExteriorAdaptedTo_exterior
      Knot.RoundCircleCut.isCutAlongSurface_cutMap univ 0 := by
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall _ _).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have hI : intervalBundlePart (ends (Metric.closedBall (0 : ℂ) 1))
      (univ : Set (Metric.closedBall (0 : ℂ) 1 × unitInterval)) = univ := by
    refine eq_univ_of_forall fun x => ⟨trivial, ?_⟩
    rw [isPreconnected_univ.connectedComponentIn (mem_univ x)]
    exact isIntervalBundlePiece_univ _
  unfold HasComplexDiscNumber
  rw [preimage_bowl, hI]
  refine ⟨CharacteristicSubmanifoldSanity.isCharacteristicSubmanifold_cylinder,
    ⟨∅, ?_, by simp [complexDiscs]⟩, fun _ _ => Nat.zero_le _⟩
  rw [spans_empty_iff]
  intro y hy
  rw [isPreconnected_univ.connectedComponentIn hy]
  exact Or.inl ⟨id, Topology.IsEmbedding.id, range_id, fun p => Iff.rfl⟩

/-- That number is the only one. -/
theorem not_hasComplexDiscNumber_roundCircle_one :
    ¬ HasComplexDiscNumber Knot.RoundCircleCut.isAllAStateSurface_bowl
      Knot.RoundCircleCut.isExteriorAdaptedTo_exterior
      Knot.RoundCircleCut.isCutAlongSurface_cutMap univ 1 := fun h =>
  absurd (h.2.2 hasComplexDiscNumber_roundCircle.2.1) (by omega)

/-- The set `C` has to be a characteristic submanifold: with the empty set the round circle has no
number of complex discs. -/
theorem not_hasComplexDiscNumber_empty :
    ∀ m : ℕ, ¬ HasComplexDiscNumber Knot.RoundCircleCut.isAllAStateSurface_bowl
      Knot.RoundCircleCut.isExteriorAdaptedTo_exterior
      Knot.RoundCircleCut.isCutAlongSurface_cutMap ∅ m := fun m h => by
  obtain ⟨f, -, -, -, hf⟩ := h.1.2.2.2 univ
    hasComplexDiscNumber_roundCircle.1.2.1
  simp at hf

section General

open scoped Manifold

variable {n : ℕ} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {hF : D.IsAllAStateSurface L F}
  {E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E}
  {X : Type*} [TopologicalSpace X] {π : X → E}
  {hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π} {C : Set X} {m m' : ℕ}

/-- A surface has only one number of complex discs for a given characteristic submanifold. -/
theorem hasComplexDiscNumber_unique (h : HasComplexDiscNumber hF hE hπ C m)
    (h' : HasComplexDiscNumber hF hE hπ C m') : m = m' :=
  h.2.unique h'.2

/-- If each disc of some spanning family moves into a lower polyhedron, none is complex. -/
theorem hasComplexDiscNumber_zero_of_simple
    (hC : IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C)
    {𝓔 : Finset (Set X)}
    (hs : Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
      (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) 𝓔)
    (hl : ∀ Q ∈ 𝓔, ∃ P ∈ Knot.lowerPolyhedra hF hE hπ,
      IsIsotopicInto (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) Q P) :
    HasComplexDiscNumber hF hE hπ C 0 := by
  refine ⟨hC, ⟨𝓔, hs, ?_⟩, fun k _ => Nat.zero_le k⟩
  refine (((ncard_eq_zero (𝓔.finite_toSet.subset fun _ h => h.1)).2 ?_)).symm
  exact eq_empty_of_forall_notMem fun Q hQ => hQ.2.1 (hl Q hQ.1)

/-- If no essential product disc moves into a lower polyhedron, every disc is complex: the number is
the least size of a spanning family, and so it is positive unless no disc at all is needed. -/
theorem hasComplexDiscNumber_eq_min_card
    (h : HasComplexDiscNumber hF hE hπ C m)
    (hno : ∀ Q, IsEssentialProductDisc (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) Q →
      ∀ P ∈ Knot.lowerPolyhedra hF hE hπ,
        ¬ IsIsotopicInto (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) Q P) :
    IsLeast {k | ∃ 𝓔 : Finset (Set X), Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
      (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) 𝓔 ∧ k = 𝓔.card} m ∧
    (¬ Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
      (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) ∅ → 0 < m) := by
  have hall : ∀ 𝓔 : Finset (Set X), Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
      (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) 𝓔 →
      (complexDiscs (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
        (Knot.lowerPolyhedra hF hE hπ) (𝓔 : Set (Set X))).ncard = 𝓔.card := by
    intro 𝓔 hs
    rw [← ncard_coe_finset 𝓔]
    congr 1
    refine Subset.antisymm (fun _ hQ => hQ.1) fun Q hQ =>
      ⟨hQ, fun ⟨L, hL, hi⟩ => hno Q (hs.1 Q hQ).1 L hL hi, ?_⟩
    rintro ⟨-, -, -, -, -, G, hG, ⟨R, hR⟩, hl, -⟩
    obtain ⟨L, hL, hi⟩ := hl R hR
    exact hno R (hs.1 R (hG hR)).1 L hL hi
  obtain ⟨⟨𝓔, hs, hm⟩, hle⟩ := h.2
  refine ⟨⟨⟨𝓔, hs, hm.trans (hall 𝓔 hs)⟩, fun k ⟨𝓕, hf, hk⟩ =>
    hle ⟨𝓕, hf, hk.trans (hall 𝓕 hf).symm⟩⟩, fun hne => Nat.pos_of_ne_zero fun h0 => hne ?_⟩
  rwa [← Finset.card_eq_zero.1 ((hall 𝓔 hs).symm.trans (hm.symm.trans h0))]

/-- A semi-simple disc is not counted: if each disc of a spanning family moves into a lower
polyhedron or cuts off a prism with some that do, there is no complex disc. -/
theorem hasComplexDiscNumber_zero_of_semisimple
    (hC : IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C)
    {𝓔 : Finset (Set X)}
    (hs : Spans (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
      (intervalBundlePart (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C) 𝓔)
    (hl : ∀ Q ∈ 𝓔, (∃ P ∈ Knot.lowerPolyhedra hF hE hπ,
        IsIsotopicInto (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) Q P) ∨
      ∃ y ∉ ⋃₀ (𝓔 : Set (Set X)), ∃ G ⊆ (𝓔 : Set (Set X)), G.Nonempty ∧
        (∀ R ∈ G, ∃ P ∈ Knot.lowerPolyhedra hF hE hπ,
          IsIsotopicInto (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) R P) ∧
        IsPrism (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)))
          (closure (connectedComponentIn (⋃₀ (𝓔 : Set (Set X)))ᶜ y)) ∧
        frontier (closure (connectedComponentIn (⋃₀ (𝓔 : Set (Set X)))ᶜ y)) = Q ∪ ⋃₀ G) :
    HasComplexDiscNumber hF hE hπ C 0 := by
  refine ⟨hC, ⟨𝓔, hs, ?_⟩, fun k _ => Nat.zero_le k⟩
  refine (((ncard_eq_zero (𝓔.finite_toSet.subset fun _ h => h.1)).2 ?_)).symm
  refine eq_empty_of_forall_notMem fun Q hQ => (hl Q hQ.1).elim hQ.2.1 ?_
  rintro ⟨y, hy, G, hG, hne, hlow, hW, hfr⟩
  exact hQ.2.2 ⟨y, _, hy, rfl, hW, G, hG, hne, hlow, hfr⟩

end General

end Manifold3.ProductDiscSanity
