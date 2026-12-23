/-
Families of bands with horizontal ends over the marked points of a surface.
-/
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.SmoothingPieces
import Canon.Lemmas.MixedLemmas.Skein.EndMoving

/-!
# Families of bands with ends over marked points

A moving link of a marked surface is a family of bands whose ends are horizontal and run over the
marked points.  When the ends of the bands have the direction of the boundary at one time, they are,
near this time, ends over fixed marked points, in a fixed order.

## Main definitions

* `MixedLemmas.Skein.bandEnd`: the ends of a system of bands.
* `MixedLemmas.Skein.IsEndFamily`: families of bands with horizontal ends over the marked points.
* `MixedLemmas.Skein.HasDirectedEnds`: the ends have the direction of the boundary.

## Main results

* `MixedLemmas.Skein.IsEndFamily.exists_isEndFrame`: the ends of a moving link near one time.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- Along a cross-section of an embedded rectangle the velocity does not vanish. -/
theorem mfderivWithin_cross_ne_zero {g : ℝ × ℝ → W} (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g bandRect)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g bandRect (s, t))) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun t => g (s, t)) (Icc (-1) 1) t ≠ 0 := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
  have h1 := ((hg (s, t) ⟨hs, ht⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t => (s, t)) (Icc (-1) 1) t
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    (hasFDerivAt_prodMk_right s t).hasFDerivWithinAt.hasMFDerivWithinAt
  have h3 := h1.comp t h2 fun t ht => ⟨hs, ht⟩
  intro h0
  have h4 : mfderivWithin 𝓘(ℝ, ℝ) I (g ∘ fun t => (s, t)) (Icc (-1) 1) t = 0 := h0
  rw [h3.mfderivWithin hU] at h4
  have h5 : ((0 : ℝ), (1 : ℝ)) = 0 := hi ((DFunLike.congr_fun h4 (1 : ℝ)).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h5)

end Band

/-- The ends of the rectangles `a`, those at `s = 0` and those at `s = 1`, with the directions that
they have as framed points of a relative link: the first are run through backwards. -/
def bandEnd {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W) : Fin m ⊕ Fin m → ℝ → W :=
  Sum.elim (fun j t => a j (0, -t)) fun j t => a j (1, t)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {B : Set F} {n m : ℕ}

/-- A smooth **family of bands with horizontal ends over the marked points** `B`: for `0 ≤ u ≤ 1`
the maps `c u` and `a u` parametrise a system of bands, the ends of the rectangles are horizontal
and each of them has exactly one point over `B`.  These are the conditions on a family of links of a
marked surface which do not concern half twists. -/
structure IsEndFamily (B : Set F) (c : ℝ → Fin n → ℝ × ℝ → F × ℝ)
    (a : ℝ → Fin m → ℝ × ℝ → F × ℝ) : Prop where
  /-- The family is smooth. -/
  isSmooth : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a
  /-- The maps parametrise systems of bands. -/
  isBandSystem : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c u) (a u)
  /-- The ends are horizontal. -/
  snd_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
    (a u j (s, t)).2 = (a u j (s, 0)).2
  /-- Each end has exactly one point over the marked points. -/
  existsUnique : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ ({0, 1} : Set ℝ),
    ∃! t, t ∈ Icc (-1 : ℝ) 1 ∧ (a u j (s, t)).1 ∈ B

namespace IsEndFamily

variable {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}

/-- A family of links of a marked surface is a family of bands with horizontal ends. -/
theorem of_isMarkedLinkParam (hs : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (c u) (a u)) : IsEndFamily B c a := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmem : ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, (s, t) ∈ bandRect := by
    rintro s (rfl | rfl) t ht
    exacts [⟨by norm_num, ht⟩, ⟨by norm_num, ht⟩]
  refine ⟨hs, fun u hu => (h u hu).1, fun u hu j s hs t ht =>
    (h u hu).2.1 j _ (hmem s hs t ht) _ (hmem s hs 0 h0) rfl hs, fun u hu j s hs => ?_⟩
  obtain ⟨⟨s', t⟩, ⟨hp, rfl, hB⟩, hu⟩ := (h u hu).2.2.1 j s hs
  exact ⟨t, ⟨hp.2, hB⟩, fun t' ht' =>
    congrArg Prod.snd (hu (s', t') ⟨hmem s' hs t' ht'.1, rfl, ht'.2⟩)⟩

/-- Rectangles reflected in their middle lines. -/
theorem comp_sign (h : IsEndFamily B c a) {g : Fin m → ℝ} (hg : ∀ j, |g j| = 1) :
    IsEndFamily B c fun u j q => a u j (q.1, g j * q.2) := by
  have hgI : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, g j * t ∈ Icc (-1 : ℝ) 1 := fun j t ht => by
    rw [mem_Icc, ← abs_le, abs_mul, hg j, one_mul]
    exact abs_le.2 ht
  have hgg : ∀ j t, g j * (g j * t) = t := fun j t => by
    rw [← mul_assoc, ← abs_mul_abs_self, hg j, one_mul, one_mul]
  refine ⟨⟨h.isSmooth.1, fun j => ?_⟩, fun u hu => ?_, fun u hu j s hs t ht => ?_,
    fun u hu j s hs => ?_⟩
  · exact (h.isSmooth.2 j).comp (contMDiff_iff_contDiff.2
      (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, g j * p.2.2) by fun_prop)).contMDiffOn
      fun p hp => ⟨trivial, hp.2.1, hgI j _ hp.2.2⟩
  · simpa only [one_mul] using
      (h.isBandSystem u hu).comp_sign (f := fun _ => 1) (fun _ => abs_one) hg
  · simp only [mul_zero]
    exact h.snd_eq u hu j s hs _ (hgI j t ht)
  · obtain ⟨t, ⟨ht, hB⟩, hut⟩ := h.existsUnique u hu j s hs
    refine ⟨g j * t, ⟨hgI j t ht, by simpa only [hgg] using hB⟩, fun t' ht' => ?_⟩
    rw [← hut _ ⟨hgI j t' ht'.1, ht'.2⟩, hgg]

/-- The ends of the rectangles are moving ends. -/
theorem isMovingEnd_side (h : IsEndFamily B c a) (j : Fin m) {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) :
    IsMovingEnd B fun q => a q.1 j (s, q.2) := by
  have hsI : s ∈ Icc (0 : ℝ) 1 := by
    rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_, fun u hu t ht => ?_, fun u hu t ht => h.snd_eq u hu j s hs t ht, fun u hu t ht => ?_,
    fun u hu => h.existsUnique u hu j s hs⟩
  · exact (h.isSmooth.2 j).comp (contMDiff_iff_contDiff.2
      (show ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, s, p.2) by fun_prop)).contMDiffOn
      fun p hp => ⟨trivial, hsI, hp.2⟩
  · have h1 := ((h.isBandSystem u hu).2.2.2.2.1 j (s, t) ⟨hsI, ht⟩).2 hs
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
    exact h1.1
  · exact mfderivWithin_cross_ne_zero ((h.isBandSystem u hu).2.1 j) hsI ht
      ((h.isBandSystem u hu).2.2.1 j (s, t) ⟨hsI, ht⟩)

/-- The ends of the rectangles are moving ends. -/
theorem isMovingEnd (h : IsEndFamily B c a) (x : Fin m ⊕ Fin m) :
    IsMovingEnd B fun q => bandEnd (a q.1) x q.2 := by
  rcases x with j | j
  · have h1 := (h.comp_sign (g := fun _ => -1) fun _ => by norm_num).isMovingEnd_side j (s := 0)
      (Or.inl rfl)
    simp only [neg_one_mul] at h1
    exact h1
  · exact h.isMovingEnd_side j (Or.inr rfl)

end IsEndFamily

/-- The ends of the rectangles of a system of bands are embedded and disjoint. -/
theorem eq_of_bandEnd_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {c : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsBandSystem I c a)
    {x x' : Fin m ⊕ Fin m} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (he : bandEnd a x t = bandEnd a x' t') : x = x' ∧ t = t' := by
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases x with j | j <;> rcases x' with j' | j'
  · obtain ⟨rfl, e⟩ := h.2.2.2.1 j j' _ ⟨h0, hneg t ht⟩ _ ⟨h0, hneg t' ht'⟩ he
    exact ⟨rfl, neg_injective (congrArg Prod.snd e)⟩
  · exact absurd (congrArg Prod.fst (h.2.2.2.1 j j' _ ⟨h0, hneg t ht⟩ _ ⟨h1, ht'⟩ he).2)
      zero_ne_one
  · exact absurd (congrArg Prod.fst (h.2.2.2.1 j j' _ ⟨h1, ht⟩ _ ⟨h0, hneg t' ht'⟩ he).2)
      one_ne_zero
  · obtain ⟨rfl, e⟩ := h.2.2.2.1 j j' _ ⟨h1, ht⟩ _ ⟨h1, ht'⟩ he
    exact ⟨rfl, congrArg Prod.snd e⟩

/-- A system of bands is a relative link for the ends of its rectangles. -/
theorem isRelLinkParam_bandEnd [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) {k : ℕ} (σ : Fin k ≃ Fin m ⊕ Fin m) :
    IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fun e => bandEnd a (σ e)) c a := by
  refine h.isRelLinkParam_univ (fun j => ⟨σ.symm (.inl j), σ.symm (.inr j), fun t _ => ?_⟩)
    fun e => ?_
  · simp only [Equiv.apply_symm_apply, bandEnd, Sum.elim_inl, Sum.elim_inr, neg_neg, and_self]
  · rcases σ e with j | j
    · exact ⟨j, Or.inl (by simp only [bandEnd, Sum.elim_inl, neg_zero])⟩
    · exact ⟨j, Or.inr rfl⟩

/-- The ends of the rectangles of a family are framed points. -/
theorem IsEndFamily.isFramedPoints [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ} (h : IsEndFamily B c a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {k : ℕ} (σ : Fin k ≃ Fin m ⊕ Fin m) :
    IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ fun e => bandEnd (a u) (σ e) := by
  refine ⟨fun e => ?_, fun e t ht => (h.isMovingEnd (σ e)).ne_zero u hu t ht,
    fun e e' t ht t' ht' he => ?_, fun e t ht => ?_⟩
  · exact (h.isMovingEnd (σ e)).contMDiffOn.comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
      fun t ht => ⟨trivial, ht⟩
  · obtain ⟨h1, h2⟩ := eq_of_bandEnd_eq (h.isBandSystem u hu) ht ht' he
    exact ⟨σ.injective h1, h2⟩
  · rw [regionBoundary_univ_eq_boundary, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(h.isMovingEnd (σ e)).mem_boundary u hu t ht, trivial⟩

/-- A finite type can be listed in the order of the values of an injective function. -/
theorem exists_equiv_strictMono {X α : Type*} [Finite X] [LinearOrder α] {f : X → α}
    (hf : Injective f) : ∃ (k : ℕ) (σ : Fin k ≃ X), StrictMono (f ∘ σ) := by
  let := Fintype.ofFinite X
  let := LinearOrder.lift' f hf
  exact ⟨_, (monoEquivOfFin X rfl).toEquiv, fun i j hij => (monoEquivOfFin X rfl).strictMono hij⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The rectangles `a` have **directed ends**: as framed points of a relative link their ends run in
the direction in which the second coordinate of the end charts increases. -/
def HasDirectedEnds (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (a : Fin m → ℝ × ℝ → F × ℝ) : Prop :=
  ∀ x i, ∀ p ∈ Icc (-1 : ℝ) 1, (bandEnd a x p).1 ∈ (κ i).source →
    0 < derivWithin (fun t => (κ i (bandEnd a x t).1).1 1) (Icc (-1) 1) p

/-- **The ends of a moving link near one time.**  Near a time at which the ends are directed, the
ends of the rectangles of a family of bands are ends over fixed marked points, in a fixed order and
on fixed sub-arcs. -/
theorem IsEndFamily.exists_isEndFrame [T2Space F] {c : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → F × ℝ} (h : IsEndFamily B c a) (hκ : IsEndCharts o B κ) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hd : HasDirectedEnds κ (a u₀)) :
    ∃ (k : ℕ) (σ : Fin k ≃ Fin m ⊕ Fin m) (β : Fin k → Fin r) (ψ : Fin k → ℝ → ℝ), ∃ ε > 0,
      (∀ e, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (κ (β e) (bandEnd (a q.1) (σ e) (ψ e q.2)).1).1 1)
        (Metric.ball u₀ ε ×ˢ Icc (-1) 1)) ∧
      ∀ u ∈ Metric.ball u₀ ε, u ∈ Icc (0 : ℝ) 1 →
        IsEndFrame B κ β (fun e => (bandEnd (a u) (σ e) 0).2) (fun e => bandEnd (a u) (σ e)) ψ
          fun e t => (κ (β e) (bandEnd (a u) (σ e) (ψ e t)).1).1 1 := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  choose p hp hpu using fun x => (h.isMovingEnd x).existsUnique u₀ hu₀
  have hi : ∀ x, ∃ i, (κ i).symm (halfPoint 0 0) = (bandEnd (a u₀) x (p x)).1 := fun x =>
    (hκ.range_eq ▸ (hp x).2 : _ ∈ range _)
  choose i hi using hi
  have hpos : ∀ x, 0 < derivWithin (fun t => (κ (i x) (bandEnd (a u₀) x t).1).1 1) (Icc (-1) 1)
      (p x) := fun x => hd x (i x) (p x) (hp x).1 (hi x ▸ hκ.symm_mem _ _)
  choose ψ ε hε hψ hend using fun x =>
    (h.isMovingEnd x).exists_isEnd hκ hu₀ (hp x).1 (hi x).symm (hpos x)
  obtain ⟨k, σ, hσ⟩ := exists_equiv_strictMono (X := Fin m ⊕ Fin m)
    (f := fun x => toLex (i x, (bandEnd (a u₀) x 0).2)) fun x x' hxx => by
      have h1 : i x = i x' := congrArg (fun q => (ofLex q).1) hxx
      have h2 : (bandEnd (a u₀) x 0).2 = (bandEnd (a u₀) x' 0).2 :=
        congrArg (fun q => (ofLex q).2) hxx
      refine (eq_of_bandEnd_eq (h.isBandSystem u₀ hu₀) (hp x).1 (hp x').1 (Prod.ext ?_ ?_)).1
      · rw [← hi, ← hi, h1]
      · rw [(h.isMovingEnd x).snd_eq u₀ hu₀ _ (hp x).1,
          (h.isMovingEnd x').snd_eq u₀ hu₀ _ (hp x').1, h2]
  -- the order of the heights does not change near the time
  have hH : ∀ x, Continuous fun u => (bandEnd (a u) x 0).2 := fun x =>
    continuous_snd.comp (continuousOn_univ.1 ((h.isMovingEnd x).contMDiffOn.continuousOn.comp
      (Continuous.prodMk_left (0 : ℝ)).continuousOn fun u _ => ⟨trivial, h00⟩))
  have hinc : ∀ᶠ u in 𝓝 u₀, IsIncreasing (fun e => i (σ e)) fun e => (bandEnd (a u) (σ e) 0).2 := by
    refine eventually_all.2 fun e => eventually_all.2 fun e' => ?_
    by_cases hee : e < e' ∧ i (σ e) = i (σ e')
    · have h1 : (bandEnd (a u₀) (σ e) 0).2 < (bandEnd (a u₀) (σ e') 0).2 := by
        rcases Prod.Lex.toLex_lt_toLex.1 (hσ hee.1) with h1 | h1
        · exact absurd hee.2 h1.ne
        · exact h1.2
      exact (((hH (σ e)).tendsto u₀).eventually_lt ((hH (σ e')).tendsto u₀) h1).mono
        fun u hu _ _ => hu
    · exact Eventually.of_forall fun u h1 h2 => absurd ⟨h1, h2⟩ hee
  have hall : ∀ᶠ u in 𝓝 u₀, (∀ x, u ∈ Metric.ball u₀ (ε x)) ∧
      IsIncreasing (fun e => i (σ e)) fun e => (bandEnd (a u) (σ e) 0).2 :=
    (eventually_all.2 fun x => Metric.ball_mem_nhds u₀ (hε x)).and hinc
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨k, σ, fun e => i (σ e), fun e => ψ (σ e), δ, hδ, fun e => (hψ (σ e)).mono fun q hq =>
    ⟨(hall q.1 hq.1).1 _, hq.2⟩, fun u hu hu1 => ⟨fun e e' hee => ?_, (hall u hu).2,
      h.isFramedPoints hu1 σ, fun e => hend (σ e) u ((hall u hu).1 _) hu1⟩⟩
  exact Prod.Lex.monotone_fst _ _ (hσ.monotone hee)

end MixedLemmas.Skein
