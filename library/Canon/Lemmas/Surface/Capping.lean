import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.DiscTheoremBoundary
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# Capping all boundary circles of a surface but one

A surface of type `(g, m + 1, 0)` whose boundary circles are parametrised, with one of them
chosen, sits in a surface of type `(g, 1, 0)` as the complement of `m` open discs: all boundary
circles but the chosen one are capped by discs (`Surface.IsOfType.exists_capping`).

The surface of type `(g, 1, 0)` is the complement of one open disc of the standard closed
surface.  The embedding is the normal form of the surface with marked boundary circles
(`Surface.IsOfType.exists_homeomorph_compl_discs_of_circles`) read in this complement; the
capping discs are the other discs of the normal form, shrunk off the closed disc that stays
removed (`Surface.exists_isOpenEmbedding_range_subset`).
-/

open Metric Set

namespace Surface

/-- **Capping.**  Let `S` be a space of type `(g, m + 1, 0)` and `b i`, `i ≤ m`, closed
curves of `S`, injective, pairwise disjoint and made of non-planar points (the boundary circles
of `S`, parametrised), and let `i₀` be one of the indices.  Then `S` embeds into a space `Y` of
type `(g, 1, 0)`, the complement of one open disc in the standard closed surface, as the
complement of the open unit discs of `m` open embeddings `D j` of the plane into `Y` with
pairwise disjoint closed unit discs; the closed curve `c j` of `S` that goes to the unit circle
of `D j` is injective and has the same points as one of the curves `b i` with `i ≠ i₀`; the
embedding carries open sets of planar points to open sets, and a point of `S` whose image is
planar and off the closed unit discs is planar. -/
theorem IsOfType.exists_capping {S : Type*} [TopologicalSpace S] {g m : ℕ}
    (h : IsOfType S g (m + 1) 0) (b : Fin (m + 1) → C(Circle, S))
    (hb : ∀ i j z w, b i z = b j w → i = j ∧ z = w)
    (hbnp : ∀ i z, ¬ IsPlanarAt (b i z)) (i₀ : Fin (m + 1)) :
    ∃ (D₀ : EuclideanSpace ℝ (Fin 2) → standard g)
      (ι : C(S, ↥(D₀ '' ball 0 1)ᶜ))
      (D : Fin m → EuclideanSpace ℝ (Fin 2) → ↥(D₀ '' ball 0 1)ᶜ)
      (c : Fin m → C(Circle, S)),
      IsOfType ↥(D₀ '' ball 0 1)ᶜ g 1 0 ∧ Topology.IsEmbedding ι ∧
      (∀ j, Topology.IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      Set.range ι = (⋃ j, D j '' ball 0 1)ᶜ ∧
      (∀ j z, ι (c j z) = D j (circlePlane z)) ∧
      (∀ j, Function.Injective (c j)) ∧
      (∀ j, ∃ i, i ≠ i₀ ∧ Set.range (c j) = Set.range (b i)) ∧
      (∀ O : Set S, IsOpen O → (∀ s ∈ O, IsPlanarAt s) → IsOpen (ι '' O)) ∧
      ∀ s : S, IsPlanarAt (ι s) → (∀ j, ι s ∉ D j '' closedBall 0 1) → IsPlanarAt s := by
  classical
  -- the discs of the type and the normal form of `S` with its marked boundary circles
  obtain ⟨D', -, hD', hdisj', -⟩ := id h
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  obtain ⟨H, ε, hH⟩ := IsOfType.exists_homeomorph_compl_discs_of_circles (k := m + 1) (m := 0) h
    (γ := fun i => b i) (fun i => (b i).continuous) (fun i z w hzw => (hb i i z w hzw).2) hbnp
    (fun i j hij => disjoint_left.2 fun x hxi hxj => by
      obtain ⟨z, rfl⟩ := hxi
      obtain ⟨w, hw⟩ := hxj
      exact hij (hb j i w z hw).1.symm)
    (M := standard g) ⟨Homeomorph.refl _⟩ hD' hdisj'
  have hH' : ∀ i z, (H (b i z) : standard g) = D' i (circlePlane (z ^ ((ε i : ℤˣ) : ℤ))) :=
    fun i z => hH i z
  -- the embedding into the complement of the open disc of `D' i₀`
  have hsub : (⋃ j, D' j '' ball 0 1)ᶜ ⊆ (D' i₀ '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (subset_iUnion (fun j => D' j '' ball 0 1) i₀)
  let ι : C(S, ↥(D' i₀ '' ball 0 1)ᶜ) :=
    ⟨fun s => inclusion hsub (H s), (continuous_inclusion hsub).comp H.continuous⟩
  have hι : Topology.IsEmbedding ι := (Topology.IsEmbedding.inclusion hsub).comp H.isEmbedding
  -- the other discs, shrunk off the closed disc of `D' i₀`
  have hO : IsOpen (D' i₀ '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image (hD' i₀).continuous).isClosed.isOpen_compl
  have hOsub : (D' i₀ '' closedBall 0 1)ᶜ ⊆ (D' i₀ '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (image_mono ball_subset_closedBall)
  choose D'' hD''e hD''r hD''s hD''b hD''c _ using fun j : Fin m =>
    exists_isOpenEmbedding_range_subset (hD' (i₀.succAbove j)) hO
      (hdisj' (Fin.succAbove_ne i₀ j)).subset_compl_right
  let D : Fin m → EuclideanSpace ℝ (Fin 2) → ↥(D' i₀ '' ball 0 1)ᶜ := fun j v =>
    ⟨D'' j v, hOsub (hD''r j (mem_range_self v))⟩
  have hDimg : ∀ (j : Fin m) (K : Set (EuclideanSpace ℝ (Fin 2))) (y : ↥(D' i₀ '' ball 0 1)ᶜ),
      y ∈ D j '' K ↔ (y : standard g) ∈ D'' j '' K := by
    intro j K y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, hvy⟩
      exact ⟨v, hv, Subtype.ext hvy⟩
  have hDe : ∀ j, Topology.IsOpenEmbedding (D j) := by
    intro j
    refine ⟨(hD''e j).isEmbedding.codRestrict _ _, ?_⟩
    have hr : range (D j) = Subtype.val ⁻¹' range (D'' j) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, hv⟩
        exact ⟨v, Subtype.ext hv⟩
    rw [hr]
    exact (hD''e j).isOpen_range.preimage continuous_subtype_val
  have hrange : range ι = (⋃ j, D j '' ball 0 1)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨s, rfl⟩ j hj
      rw [hDimg, hD''b] at hj
      exact (H s).2 (mem_iUnion.2 ⟨_, hj⟩)
    · intro hy
      have hyM : (y : standard g) ∈ (⋃ j, D' j '' ball 0 1)ᶜ := by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        intro i hi
        by_cases hi0 : i = i₀
        · rw [hi0] at hi
          exact y.2 hi
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi0
          exact hy j ((hDimg j _ y).2 (by rw [hD''b]; exact hi))
      refine ⟨H.symm ⟨y, hyM⟩, Subtype.ext ?_⟩
      show (H (H.symm ⟨y, hyM⟩) : standard g) = y
      rw [H.apply_symm_apply]
  -- the curves that go to the unit circles of the capping discs
  let c : Fin m → C(Circle, S) := fun j =>
    (b (i₀.succAbove j)).comp (signPow (ε (i₀.succAbove j)) : C(Circle, Circle))
  have hc : ∀ j z, c j z = b (i₀.succAbove j) (z ^ ((ε (i₀.succAbove j) : ℤˣ) : ℤ)) :=
    fun j z => rfl
  refine ⟨D' i₀, ι, D, c, ?_, hι, hDe, ?_, hrange, ?_, ?_, ?_, ?_, ?_⟩
  · -- the type of the complement of one disc
    refine ⟨fun _ => D' i₀, ∅, fun _ => hD' i₀, fun i j hij => ?_, fun _ => by simp, rfl,
      ⟨Homeomorph.setCongr ?_⟩⟩
    · exact absurd (Subsingleton.elim i j) hij
    · rw [Finset.coe_empty, union_empty, iUnion_const]
  · intro i j hij
    refine disjoint_left.2 fun y hyi hyj => ?_
    rw [hDimg, hD''c] at hyi hyj
    exact disjoint_left.1 (hdisj' fun h => hij (Fin.succAbove_right_injective h)) hyi hyj
  · intro j z
    refine Subtype.ext ?_
    show (H (c j z) : standard g) = D'' j (circlePlane z)
    rw [hc, hH', hD''s j _ (mem_sphere_zero_iff_norm.2 (norm_circlePlane z))]
    congr 2
    exact (signPow (ε (i₀.succAbove j))).left_inv z
  · intro j z w hzw
    exact (signPow (ε (i₀.succAbove j))).injective (hb _ _ _ _ hzw).2
  · intro j
    refine ⟨i₀.succAbove j, Fin.succAbove_ne i₀ j, ?_⟩
    exact (signPow (ε (i₀.succAbove j))).surjective.range_comp _
  · -- open sets of planar points: invariance of domain
    intro O hO hOp
    have hf : Topology.IsOpenEmbedding fun x : O => H (x : S) :=
      H.isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal
    have hOM := isOpenEmbedding_subtype_val_comp hf
      (fun x => (isPlanarAt_subtype_iff hO).1 (hOp x x.2)) hM
    have himg : ι '' O = Subtype.val ⁻¹' range fun x : O => ((H (x : S) :
        ↥(⋃ j, D' j '' ball 0 1)ᶜ) : standard g) := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨s, hs⟩, rfl⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, x.2, Subtype.ext hx⟩
    rw [himg]
    exact hOM.isOpen_range.preimage continuous_subtype_val
  · -- a planar point off the closed discs is an interior point of the image
    intro s hs hsD
    have hopen : IsOpen (⋃ j, D j '' closedBall 0 1)ᶜ :=
      (isClosed_iUnion_of_finite fun j =>
        ((isCompact_closedBall 0 1).image (hDe j).continuous).isClosed).isOpen_compl
    have hsubr : (⋃ j, D j '' closedBall 0 1)ᶜ ⊆ range ι := by
      rw [hrange]
      exact compl_subset_compl.2 (iUnion_mono fun j => image_mono ball_subset_closedBall)
    have hmem : ι s ∈ interior (range ι) :=
      interior_maximal hsubr hopen (by simpa using hsD)
    exact (isPlanarAt_homeomorph_iff hι.toHomeomorph).1 (IsPlanarAt.of_mem_interior hmem hs)

end Surface
