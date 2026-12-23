/-
A ball folded along two discs of its sphere.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Chord
import Canon.NormalSurfaces.BallJoins.Proofs.Cut
import Canon.NormalSurfaces.BallJoins.Proofs.Joins

/-!
# A ball folded round an arc

The sphere of a ball consists of three discs, two of which meet in an arc and are glued to one
another with the arc fixed.  The result is a ball, bounded by the image of the third disc.  For the
proof the ball is cut by a disc through the arc into two balls, on each of which the gluing map is
one-to-one; their images meet in two discs, which meet in the arc.

## Main results

* `NormalSurfaces.isBallPair_image_fold`: the folded ball.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A ball mapped one-to-one is a ball. -/
theorem isBallPair_image_of_injOn [T2Space Y] {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {A T : Set X} (h : IsBallPair E A T) {q : X → Y}
    (hq : ContinuousOn q A) (hi : InjOn q A) : IsBallPair E (q '' A) (q '' (A ∩ T)) := by
  obtain ⟨φ, hφ, hφA, hφT⟩ := exists_isEmbedding_of_isBallPair h
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine isBallPair_of_isEmbedding (φ := q ∘ φ) ((hq.comp_continuous hφ.continuous fun p =>
    hφA.subset (mem_range_self p)).isClosedEmbedding fun x y e => hφ.injective (hi
      (hφA.subset (mem_range_self x)) (hφA.subset (mem_range_self y)) e)).isEmbedding ?_ ?_
  · rw [range_comp, hφA]
  · rw [image_comp, hφT]

variable [T2Space X]

/-- Two discs of the sphere of a ball that meet in an arc are parted by a disc of the sphere
containing the first. -/
private theorem exists_parting_disc {F F' U A C C' CU E : Set X}
    (hF : IsBallPair (EuclideanSpace ℝ (Fin 2)) F C)
    (hU : IsBallPair (EuclideanSpace ℝ (Fin 2)) U CU)
    (hA : IsBallPair ℝ A E) (hint : F ∩ F' = A) (hAC : A ⊆ C) (hAC' : A ⊆ C')
    (hFU : F ∩ U = (F ∩ C) \ (A \ E)) (hFU' : F' ∩ U = (F' ∩ C') \ (A \ E))
    (hCU : U ∩ CU = F ∩ U ∪ F' ∩ U) :
    ∃ D D₀ : Set X, IsBallPair (EuclideanSpace ℝ (Fin 2)) D D₀ ∧ F ⊆ D ∧ D ⊆ F ∪ U ∧
      D ∩ F' ⊆ A ∧ A ⊆ D₀ ∧
      D ∩ D₀ ∩ F ⊆ A := by
  obtain ⟨f, hf, rfl, hfE⟩ := exists_isEmbedding_of_isBallPair hA
  obtain ⟨g, hg, hge, hfg, hun⟩ := exists_complementary_arc
    (isBallPair_congr_model Complex.orthonormalBasisOneI.repr.symm hF) hf
    (subset_inter (hint ▸ inter_subset_left) hAC)
  rw [hfE] at hfg
  have hgE : g '' {t | ‖(t : ℝ)‖ = 1} = range f ∩ E := (image_congr hge).trans hfE
  have hg1 : range g = F ∩ U := by
    rw [hFU, ← hun]
    ext x
    constructor
    · exact fun hx => ⟨.inr hx, fun h => h.2 (hfg ⟨h.1, hx⟩).2⟩
    · rintro ⟨hx | hx, hn⟩
      exacts [image_subset_range _ _ (hgE.superset ⟨hx, by_contra fun h => hn ⟨hx, h⟩⟩), hx]
  have hgp : IsBallPair ℝ (range g) (range f ∩ E) := isBallPair_of_isEmbedding hg rfl hgE
  -- the free arc of `F` is cut off from the third disc
  obtain ⟨χ, U₁, U₂, hU12, -, -, -, -, hU₁C, -, hU₁, -⟩ :=
    exists_chord_of_arc hU hgp (hg1.subset.trans ((subset_union_left.trans hCU.superset)))
  have hU₁U : U₁ ⊆ U := hU12 ▸ subset_union_left
  have hgU₁ : range g ⊆ U₁ := fun x hx => (hU₁C.superset hx).1
  have hFU₁ : F ∩ U₁ = range g := subset_antisymm (fun x hx => hg1.superset ⟨hx.1, hU₁U hx.2⟩)
    fun x hx => ⟨(hg1.subset hx).1, hgU₁ hx⟩
  have hFU₁' : F' ∩ U₁ ⊆ range f := fun x hx => by
    have hxg : x ∈ range g :=
      hU₁C.subset ⟨hx.2, (hCU.superset (Or.inr ⟨hx.1, hU₁U hx.2⟩)).2⟩
    exact hint ▸ ⟨(hg1.subset hxg).1, hx.1⟩
  have hgC : range g ⊆ C := fun x hx => ((hFU.subset (hg1.subset hx)).1).2
  have hD := isBallPair_disc_union hF hU₁ hgp hFU₁ hgC subset_union_left
  refine ⟨_, _, hD, subset_union_left, union_subset_union_right _ hU₁U,
    fun x hx => hx.1.elim (fun h => hint ▸ ⟨h, hx.2⟩) fun h => hFU₁' ⟨hx.2, h⟩,
    fun x hx => ⟨.inl ⟨(hint.superset hx).1, hAC hx⟩,
      fun h => h.2 (hfg ⟨hx, h.1⟩)⟩, ?_⟩
  rintro x ⟨⟨-, hxD, hxo⟩, hxF⟩
  have hxC : x ∈ F ∩ C := hxD.elim id fun h => ⟨hxF, hgC (hFU₁.subset ⟨hxF, h.1⟩)⟩
  rcases hun.superset hxC with hx | hx
  · exact hx
  · exact (by_contra fun h : x ∉ range f ∩ E => hxo ⟨hx, h⟩ : x ∈ range f ∩ E).1

omit [TopologicalSpace Y] [T2Space X] [TopologicalSpace X] in
/-- Two points with the same image are equal or are glued points of the two discs. -/
private theorem eq_or_glued {K R F F' A : Set X} {q : X → Y} (hFR : F ⊆ K ∩ R)
    (hint : F ∩ F' = A) (hinj : InjOn q (K \ (F' \ A))) (hinj' : InjOn q F')
    (himg : q '' F' = q '' F) :
    ∀ x ∈ K, ∀ y ∈ K, q x = q y →
      x = y ∨ (x ∈ F \ A ∧ y ∈ F' \ A) ∨ (x ∈ F' \ A ∧ y ∈ F \ A) := by
  have hAF' : A ⊆ F' := hint ▸ inter_subset_right
  have hmem : ∀ x ∈ K, ∀ y ∈ K, y ∈ F' \ A → x ∉ F' \ A → q x = q y → x ∈ F \ A := by
    intro x hx y hy hyF hxF e
    obtain ⟨z, hz, hze⟩ := himg.subset (mem_image_of_mem q hyF.1)
    have hzF' : z ∉ F' \ A := fun h => h.2 (hint ▸ ⟨hz, h.1⟩)
    obtain rfl := hinj ⟨hx, hxF⟩ ⟨(hFR hz).1, hzF'⟩ (e.trans hze.symm)
    exact ⟨hz, fun hxA => hyF.2 (hinj' (hAF' hxA) hyF.1 e ▸ hxA)⟩
  intro x hx y hy e
  by_cases h1 : x ∈ F' \ A <;> by_cases h2 : y ∈ F' \ A
  · exact .inl (hinj' h1.1 h2.1 e)
  · exact .inr (.inr ⟨h1, hmem y hy x hx h1 h2 e.symm⟩)
  · exact .inr (.inl ⟨hmem x hx y hy h2 h1 e, h2⟩)
  · exact .inl (hinj ⟨hx, h1⟩ ⟨hy, h2⟩ e)

omit [TopologicalSpace Y] [T2Space X] [TopologicalSpace X] in
/-- The two halves map one-to-one, and their images meet in the images of the cut and a glued
disc. -/
private theorem injOn_and_image_inter {K W₁ W₂ Δ F F' A : Set X} {q : X → Y}
    (hpair : ∀ x ∈ K, ∀ y ∈ K, q x = q y →
      x = y ∨ (x ∈ F \ A ∧ y ∈ F' \ A) ∨ (x ∈ F' \ A ∧ y ∈ F \ A))
    (hWU : W₁ ∪ W₂ = K) (hWI : W₁ ∩ W₂ = Δ) (hoff₁ : W₁ ∩ F' ⊆ A) (hoff₂ : W₂ ∩ F ⊆ A)
    (hFW₁ : F ⊆ W₁) (hF'W₂ : F' ⊆ W₂) (himg : q '' F' = q '' F) (hAF : A ⊆ F) (hAΔ : A ⊆ Δ) :
    InjOn q W₁ ∧ InjOn q W₂ ∧ q '' W₁ ∩ q '' W₂ = q '' Δ ∪ q '' F ∧
      q '' Δ ∩ q '' F = q '' A := by
  have hW₁K : W₁ ⊆ K := hWU ▸ subset_union_left
  have hW₂K : W₂ ⊆ K := hWU ▸ subset_union_right
  have hΔ₁ : Δ ⊆ W₁ := hWI ▸ inter_subset_left
  have hΔ₂ : Δ ⊆ W₂ := hWI ▸ inter_subset_right
  refine ⟨fun x hx y hy e => ?_, fun x hx y hy e => ?_, subset_antisymm ?_ (union_subset
    (subset_inter (image_mono hΔ₁) (image_mono hΔ₂))
    (subset_inter (image_mono hFW₁) (himg ▸ image_mono hF'W₂))), subset_antisymm ?_
    (subset_inter (image_mono hAΔ) (image_mono hAF))⟩
  · rcases hpair x (hW₁K hx) y (hW₁K hy) e with h | ⟨-, h⟩ | ⟨h, -⟩
    exacts [h, absurd (hoff₁ ⟨hy, h.1⟩) h.2, absurd (hoff₁ ⟨hx, h.1⟩) h.2]
  · rcases hpair x (hW₂K hx) y (hW₂K hy) e with h | ⟨h, -⟩ | ⟨-, h⟩
    exacts [h, absurd (hoff₂ ⟨hx, h.1⟩) h.2, absurd (hoff₂ ⟨hy, h.1⟩) h.2]
  · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    rcases hpair y (hW₂K hy) x (hW₁K hx) e with rfl | ⟨-, h⟩ | ⟨-, h⟩
    exacts [.inl (mem_image_of_mem q (hWI.subset ⟨hx, hy⟩)), absurd (hoff₁ ⟨hx, h.1⟩) h.2,
      .inr (mem_image_of_mem q h.1)]
  · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    rcases hpair y (hW₁K (hFW₁ hy)) x (hW₁K (hΔ₁ hx)) e with rfl | ⟨-, h⟩ | ⟨-, h⟩
    exacts [mem_image_of_mem q (hoff₂ ⟨hΔ₂ hx, hy⟩), absurd (hoff₁ ⟨hΔ₁ hx, h.1⟩) h.2,
      absurd (hoff₂ ⟨hΔ₂ hx, h.1⟩) h.2]

omit [TopologicalSpace Y] [T2Space X] [TopologicalSpace X] in
/-- A point of a glued disc with image outside those of the inner parts of both glued sets has the
image of a point of the third disc. -/
private theorem mem_image_free {W₁ F U A C E : Set X} {q : X → Y} (hi : InjOn q W₁)
    (hFW₁ : F ⊆ W₁) (hAF : A ⊆ F) (hFU : F ∩ U = (F ∩ C) \ (A \ E)) {x : X} {y : X}
    (hy : y ∈ F) (e : q y = q x) (hn₁ : q x ∉ q '' F \ q '' (F ∩ C))
    (hn₂ : q x ∉ q '' A \ q '' (A ∩ E)) : q x ∈ q '' U := by
  have hyC : y ∈ F ∩ C := by
    refine ⟨hy, by_contra fun hyC => hn₁ ⟨⟨y, hy, e⟩, ?_⟩⟩
    rintro ⟨y', hy', e'⟩
    exact hyC (hi (hFW₁ hy'.1) (hFW₁ hy) (e'.trans e.symm) ▸ hy'.2)
  refine ⟨y, (hFU.superset ⟨hyC, fun hyA => hn₂ ⟨⟨y, hyA.1, e⟩, ?_⟩⟩).2, e⟩
  rintro ⟨y', hy', e'⟩
  exact hyA.2 (hi (hFW₁ (hAF hy'.1)) (hFW₁ hy) (e'.trans e.symm) ▸ hy'.2)

/-- **A ball folded round an arc is a ball**, bounded by the image of the third disc. -/
theorem isBallPair_image_fold [T2Space Y] {K R F F' U A C C' CU E : Set X}
    (hK : IsBallPair (EuclideanSpace ℝ (Fin 3)) K R)
    (hF : IsBallPair (EuclideanSpace ℝ (Fin 2)) F C)
    (hU : IsBallPair (EuclideanSpace ℝ (Fin 2)) U CU) (hA : IsBallPair ℝ A E)
    (hR : F ∪ F' ∪ U = K ∩ R) (hint : F ∩ F' = A) (hAC : A ⊆ C) (hAC' : A ⊆ C')
    (hFU : F ∩ U = (F ∩ C) \ (A \ E)) (hFU' : F' ∩ U = (F' ∩ C') \ (A \ E))
    (hCU : U ∩ CU = F ∩ U ∪ F' ∩ U) {q : X → Y} (hq : ContinuousOn q K)
    (hinj : InjOn q (K \ (F' \ A))) (hinj' : InjOn q F') (himg : q '' F' = q '' F)
    (hrim : q '' (F' ∩ C') = q '' (F ∩ C)) :
    IsBallPair (EuclideanSpace ℝ (Fin 3)) (q '' K) (q '' U) := by
  obtain ⟨D, D₀, hD, hFD, hDsub, hDF', hAD₀, hDF⟩ :=
    exists_parting_disc hF hU hA hint hAC hAC' hFU hFU' hCU
  have hsub : ∀ {S}, S ⊆ F ∪ F' ∪ U → S ⊆ K ∩ R := fun h => h.trans hR.subset
  have hDR : D ⊆ K ∩ R := hsub (hDsub.trans (union_subset_union_left _ subset_union_left))
  obtain ⟨Δ, W₁, W₂, hWU, hWI, hΔR, hW₁R, hW₂R, hΔ, hW₁, hW₂⟩ := exists_cut_of_disc hK hD hDR
  have hW₁K : W₁ ⊆ K := hWU ▸ subset_union_left
  have hW₂K : W₂ ⊆ K := hWU ▸ subset_union_right
  have hFR : F ⊆ K ∩ R := hsub (subset_union_left.trans subset_union_left)
  have hFR' : F' ⊆ K ∩ R := hsub (subset_union_right.trans subset_union_left)
  have hAF : A ⊆ F := hint ▸ inter_subset_left
  -- equal values: the points are on the two glued discs
  have hpair := eq_or_glued hFR hint hinj hinj' himg
  have hoff₁ : W₁ ∩ F' ⊆ A := fun x hx => hDF' ⟨hW₁R.subset ⟨hx.1, (hFR' hx.2).2⟩, hx.2⟩
  have hoff₂ : W₂ ∩ F ⊆ A := fun x hx => by
    have h := hW₂R.subset ⟨hx.1, (hFR hx.2).2⟩
    exact hDF ⟨⟨hFD hx.2, by_contra fun hn => h.2 ⟨hFD hx.2, hn⟩⟩, hx.2⟩
  have hΔ₁ : Δ ⊆ W₁ := hWI ▸ inter_subset_left
  have hΔ₂ : Δ ⊆ W₂ := hWI ▸ inter_subset_right
  have hFW₁ : F ⊆ W₁ := hFD.trans (hW₁R ▸ inter_subset_left)
  have hF'₂ : F' ⊆ (K ∩ R) \ (D \ D₀) := fun x hx =>
    ⟨hFR' hx, fun h => h.2 (hAD₀ (hDF' ⟨h.1, hx⟩))⟩
  have hF'W₂ : F' ⊆ W₂ := hF'₂.trans (hW₂R ▸ inter_subset_left)
  have hAΔ : A ⊆ Δ := fun x hx => (hΔR.superset ⟨hFD (hAF hx), hAD₀ hx⟩).1
  have hΔFF : ∀ x ∈ Δ, x ∈ F ∪ F' → x ∈ A := fun x hx h => h.elim
    (fun h => hoff₂ ⟨hΔ₂ hx, h⟩) fun h => hoff₁ ⟨hΔ₁ hx, h⟩
  -- the images of the two halves
  obtain ⟨hi₁, hi₂, hint', hΔF⟩ :=
    injOn_and_image_inter hpair hWU hWI hoff₁ hoff₂ hFW₁ hF'W₂ himg hAF hAΔ
  have hqΔ := isBallPair_image_of_injOn hΔ (hq.mono (hΔ₁.trans hW₁K)) (hi₁.mono hΔ₁)
  have hqF := isBallPair_image_of_injOn hF (hq.mono (hFW₁.trans hW₁K)) (hi₁.mono hFW₁)
  have hqA := isBallPair_image_of_injOn hA (hq.mono (hAF.trans (hFR.trans inter_subset_left)))
    (hi₁.mono (hAF.trans hFW₁))
  have hqW₁ := isBallPair_image_of_injOn hW₁ (hq.mono hW₁K) hi₁
  have hqW₂ := isBallPair_image_of_injOn hW₂ (hq.mono hW₂K) hi₂
  have h := isBallPair_union_of_two_discs hqW₁ hqW₂ hqΔ hqF hqA hint' hΔF
    (image_mono fun x hx => ⟨hAΔ hx, hFD (hAF hx), hAD₀ hx⟩)
    (image_mono fun x hx => ⟨hAF hx, hAC hx⟩)
    (union_subset (image_mono fun x hx => ⟨hΔ₁ hx, .inr hx⟩)
      (image_mono fun x hx => ⟨hFW₁ hx, .inl (hFD hx)⟩))
    (union_subset (image_mono fun x hx => ⟨hΔ₂ hx, .inr hx⟩)
      (himg ▸ image_mono fun x hx => ⟨hF'W₂ hx, .inl (hF'₂ hx)⟩))
  rw [← image_union, hWU] at h
  convert h using 1
  -- what is left is the image of the third disc
  have hUK : U ⊆ K ∩ R := hsub subset_union_right
  have hAU : A ∩ U ⊆ E := fun x hx =>
    by_contra fun hn => (hFU.subset ⟨hAF hx.1, hx.2⟩).2 ⟨hx.1, hn⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hxD : x ∈ D ∨ x ∈ (K ∩ R) \ (D \ D₀) :=
      (em (x ∈ D)).imp_right fun h => ⟨hUK hx, fun h' => h h'.1⟩
    refine ⟨?_, ?_⟩
    · rcases hxD with h | h
      · have hw := (hW₁R.superset h).1
        exact .inl ⟨mem_image_of_mem q hw, mem_image_of_mem q ⟨hw, .inl h⟩⟩
      · have hw := (hW₂R.superset h).1
        exact .inr ⟨mem_image_of_mem q hw, mem_image_of_mem q ⟨hw, .inl h⟩⟩
    rintro ((⟨⟨y, hy, e⟩, hn⟩ | ⟨⟨y, hy, e⟩, hn⟩) | ⟨⟨y, hy, e⟩, hn⟩)
    · rcases hpair y (hW₁K (hΔ₁ hy)) x (hUK hx).1 e with rfl | ⟨h, -⟩ | ⟨h, -⟩
      · exact hn ⟨y, ⟨hy, (hΔR.subset ⟨hy, (hUK hx).2⟩)⟩, rfl⟩
      exacts [h.2 (hΔFF y hy (.inl h.1)), h.2 (hΔFF y hy (.inr h.1))]
    · rcases hpair y (hFR hy).1 x (hUK hx).1 e with rfl | ⟨-, h⟩ | ⟨h, -⟩
      · exact hn ⟨y, ⟨hy, (hFU.subset ⟨hy, hx⟩).1.2⟩, rfl⟩
      · obtain ⟨z, hz, hze⟩ := hrim.subset
          (mem_image_of_mem q (hFU'.subset ⟨h.1, hx⟩).1)
        exact hn ⟨z, hz, hze⟩
      · exact h.2 (hint ▸ ⟨hy, h.1⟩)
    · rcases hpair y (hFR (hAF hy)).1 x (hUK hx).1 e with rfl | ⟨h, -⟩ | ⟨h, -⟩
      exacts [hn ⟨y, ⟨hy, hAU ⟨hy, hx⟩⟩, rfl⟩, h.2 hy, h.2 hy]
  · rintro _ ⟨hz, hn⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ K ∩ R ∪ Δ, q x = _ := by
      rcases hz with ⟨-, x, ⟨-, hx | hx⟩, e⟩ | ⟨-, x, ⟨-, hx | hx⟩, e⟩
      exacts [⟨x, .inl (hDR hx), e⟩, ⟨x, .inr hx, e⟩, ⟨x, .inl hx.1, e⟩, ⟨x, .inr hx, e⟩]
    have hin : ∀ {y}, y ∈ F → q y = q x → q x ∈ q '' U := fun hy e =>
      mem_image_free hi₁ hFW₁ hAF hFU hy e (fun h => hn (.inl (.inr h))) fun h => hn (.inr h)
    by_cases hxR : x ∈ K ∩ R
    · rcases hR.superset hxR with (h | h) | h
      · exact hin h rfl
      · obtain ⟨y, hy, e⟩ := himg.subset (mem_image_of_mem q h)
        exact hin hy e
      · exact mem_image_of_mem q h
    · have hxΔ := hx.resolve_left hxR
      refine absurd (.inl (.inl ⟨mem_image_of_mem q hxΔ, ?_⟩)) hn
      rintro ⟨y, ⟨hy, hy'⟩, e⟩
      obtain rfl := hi₁ (hΔ₁ hy) (hΔ₁ hxΔ) e
      exact hxR (hDR hy'.1)

end NormalSurfaces
