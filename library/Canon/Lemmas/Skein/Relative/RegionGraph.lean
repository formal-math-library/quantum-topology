/-
Relative framed links of a region, lifted to the cylinder over the manifold.
-/
import Canon.Lemmas.Manifold.CylinderDiffeomorph
import Canon.Lemmas.Manifold.ZeroSet
import Canon.Lemmas.Skein.Relative.CocorePush.Transport
import Canon.Lemmas.Skein.Relative.SmoothingBands

/-!
# Relative framed links of a region and the cylinder over the manifold

The results on systems of bands in a manifold with boundary concern bands whose ends lie on the
boundary of the manifold.  The bands of a relative framed link of a region `N` of a manifold `W` end
on the boundary of the region, which need not be a boundary of a manifold.  They are lifted to the
cylinder `W × [0, 1]` by the graph of a smooth function which vanishes at the ends of the link and
nowhere else on it: the ends of the lifted bands lie on the bottom of the cylinder, and the rest of
the lifted bands lies in its interior.

## Main definitions

* `Skein.graphMap f`: the graph of a function, as a map to the cylinder.

## Main results

* `Skein.IsRelLinkParam.comp_graphMap`, `Skein.IsRelLinkParam.of_graphMap`: the lift of a relative
  framed link, and the way back.
* `Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing_region`: a smoothing of a crossing of a
  relative framed link of a region is a relative framed link of the region.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The graph of the function `f`, as a map to the cylinder `W × [0, 1]`. -/
def graphMap (f : W → ℝ) (x : W) : W × unitInterval :=
  (x, projIcc 0 1 zero_le_one (f x))

omit [TopologicalSpace W] in
/-- The graph of a function is injective. -/
theorem graphMap_injective (f : W → ℝ) : Injective (graphMap f) := fun _ _ h =>
  (Prod.ext_iff.1 h).1

/-- The graph of a smooth function is smooth. -/
theorem contMDiff_graphMap {f : W → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (h01 : ∀ x, f x ∈ Ico (0 : ℝ) 1) : ContMDiff I (I.prod (𝓡∂ 1)) ∞ (graphMap f) :=
  Manifold.contMDiff_prodMk_projIcc contMDiff_id hf fun x => Ico_subset_Icc_self (h01 x)

/-- The graph of a smooth function is an immersion. -/
theorem injective_mfderiv_graphMap {f : W → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (h01 : ∀ x, f x ∈ Ico (0 : ℝ) 1) (x : W) :
    Injective (mfderiv I (I.prod (𝓡∂ 1)) (graphMap f) x) := by
  have h1 : MDifferentiableAt I (I.prod (𝓡∂ 1)) (graphMap f) x :=
    (contMDiff_graphMap hf h01).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (I.prod (𝓡∂ 1)) I (Prod.fst : W × unitInterval → W) (graphMap f x) :=
    mdifferentiableAt_fst
  have h3 := mfderiv_comp x h2 h1
  have h4 : (Prod.fst : W × unitInterval → W) ∘ graphMap f = id := rfl
  rw [h4, mfderiv_id] at h3
  exact LeftInverse.injective (g := mfderiv (I.prod (𝓡∂ 1)) I Prod.fst (graphMap f x)) fun v =>
    (DFunLike.congr_fun h3 v).symm

/-- A point of the graph of a function lies on the boundary of the cylinder when the function
vanishes there, or when the point lies over a boundary point. -/
theorem graphMap_mem_boundary_iff {f : W → ℝ} {x : W} (h01 : f x ∈ Ico (0 : ℝ) 1) :
    graphMap f x ∈ (I.prod (𝓡∂ 1)).boundary (W × unitInterval) ↔ x ∈ I.boundary W ∨ f x = 0 := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  have h1 : projIcc 0 1 zero_le_one (f x) = (⟨f x, Ico_subset_Icc_self h01⟩ : unitInterval) :=
    projIcc_of_mem _ (Ico_subset_Icc_self h01)
  constructor
  · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
    · exact Or.inr (congrArg Subtype.val (h1.symm.trans h))
    · have h2 : f x = 1 := congrArg Subtype.val (h1.symm.trans h)
      exact absurd h2 h01.2.ne
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr ⟨h, mem_univ _⟩
    · refine Or.inl ⟨mem_univ _, Or.inl (h1.trans (Subtype.ext ?_))⟩
      exact h

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {f : W → ℝ}

/-- **The lift of a relative framed link.**  The graph of a smooth function which vanishes at the
ends of a relative framed link of a region, and nowhere else on the link, carries the link to a
relative framed link of the cylinder. -/
theorem IsRelLinkParam.comp_graphMap (h : IsRelLinkParam I N ξ b a)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (h01 : ∀ x, f x ∈ Ico (0 : ℝ) 1)
    (h0 : ∀ x ∈ bandSet b ∪ arcSet a, f x = 0 ↔ x ∈ regionBoundary I N) :
    IsRelLinkParam (I.prod (𝓡∂ 1)) univ (fun i t => graphMap f (ξ i t))
      (fun i p => graphMap f (b i p)) (fun j p => graphMap f (a j p)) := by
  obtain ⟨⟨hb1, hb2, hb3, hb4, hb5⟩, hbN, ha, hda, hinj, hba, haN, hends, hall⟩ := h
  have hg := contMDiff_graphMap hf h01
  have hgd : ∀ x, MDifferentiableAt I (I.prod (𝓡∂ 1)) (graphMap f) x := fun x =>
    hg.mdifferentiableAt (by simp)
  refine ⟨⟨fun i => hg.comp (hb1 i), fun i s t => congrArg _ (hb2 i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' he => hb4 i j s t s' t' ht ht' (graphMap_injective f he),
    fun i s t ht => ?_⟩, fun i s t _ => by simp, fun j => hg.comp_contMDiffOn (ha j),
    fun j p hp => ?_, fun j j' p hp p' hp' he => hinj j j' p hp p' hp' (graphMap_injective f he),
    fun i j s t ht p hp he => hba i j s t ht p hp (graphMap_injective f he),
    fun j p hp => ⟨mem_univ _, ?_⟩, fun j => ?_, fun i => ?_⟩
  · have h1 := mfderiv_comp (s, t) (hgd _) ((hb1 i).mdifferentiableAt (x := (s, t)) (by simp))
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) (graphMap f ∘ b i) (s, t))
    rw [h1]
    exact (injective_mfderiv_graphMap hf h01 _).comp (hb3 i s t ht)
  · have hx : b i (s, t) ∈ bandSet b ∪ arcSet a := Or.inl ⟨i, s, t, ht, rfl⟩
    have h1 : b i (s, t) ∉ I.boundary W :=
      (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb5 i s t ht)
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h2 => ?_
    rcases (graphMap_mem_boundary_iff (h01 _)).1 h2 with h3 | h3
    · exact h1 h3
    · rcases (h0 _ hx).1 h3 with h4 | h4
      · exact h4.2 (hbN i s t ht)
      · exact h1 h4.2
  · have h1 := mfderiv_comp_mfderivWithin p (hgd (a j p))
      ((ha j p hp).mdifferentiableWithinAt (by simp))
      (HalfPlaneBand.uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) (graphMap f ∘ a j)
      (Icc 0 1 ×ˢ Icc (-1) 1) p)
    rw [h1]
    exact (injective_mfderiv_graphMap hf h01 _).comp (hda j p hp)
  · have hx : a j p ∈ bandSet b ∪ arcSet a :=
      Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
    rw [regionBoundary_univ_eq_boundary, graphMap_mem_boundary_iff (h01 _), h0 _ hx,
      ← (haN j p hp).2]
    exact ⟨fun h => h.elim (fun h => Or.inr ⟨(haN j p hp).1, h⟩) id, Or.inr⟩
  · obtain ⟨i, i', hi⟩ := hends j
    exact ⟨i, i', fun t ht => ⟨congrArg _ (hi t ht).1, congrArg _ (hi t ht).2⟩⟩
  · obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (congrArg _) (congrArg _)⟩

/-- **The way back.**  A relative framed link of the cylinder which is the graph of a smooth
function over a subset `L` of the region `N` comes from a relative framed link of the region, if the
function vanishes at the points of `L` on the boundary of the region and at no other point of
`L`. -/
theorem IsRelLinkParam.of_graphMap {b' : Fin n → ℝ × ℝ → W × unitInterval}
    {a' : Fin m → ℝ × ℝ → W × unitInterval}
    (h : IsRelLinkParam (I.prod (𝓡∂ 1)) univ (fun i t => graphMap f (ξ i t)) b' a')
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (h01 : ∀ x, f x ∈ Ico (0 : ℝ) 1) {L : Set W} (hLN : L ⊆ N)
    (h0 : ∀ x ∈ L, f x = 0 ↔ x ∈ regionBoundary I N)
    (hL : bandSet b' ∪ arcSet a' = graphMap f '' L) :
    IsRelLinkParam I N ξ (fun i p => (b' i p).1) (fun j p => (a' j p).1) ∧
      bandSet (fun i p => (b' i p).1) ∪ arcSet (fun j p => (a' j p).1) = L := by
  obtain ⟨⟨hb1, hb2, hb3, hb4, hb5⟩, -, ha, hda, hinj, hba, haN, hends, hall⟩ := h
  have hg := contMDiff_graphMap hf h01
  have hbL : ∀ i s t, |t| ≤ 1 → (b' i (s, t)).1 ∈ L ∧ b' i (s, t) = graphMap f (b' i (s, t)).1 := by
    intro i s t ht
    obtain ⟨x, hx, hxe⟩ : b' i (s, t) ∈ graphMap f '' L := hL ▸ Or.inl ⟨i, s, t, ht, rfl⟩
    rw [← hxe]
    exact ⟨hx, rfl⟩
  have haL : ∀ j, ∀ p ∈ bandRect, (a' j p).1 ∈ L ∧ a' j p = graphMap f (a' j p).1 := by
    intro j p hp
    obtain ⟨x, hx, hxe⟩ : a' j p ∈ graphMap f '' L :=
      hL ▸ Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
    rw [← hxe]
    exact ⟨hx, rfl⟩
  have hint : ∀ i s t, |t| ≤ 1 → (b' i (s, t)).1 ∉ I.boundary W ∧ f (b' i (s, t)).1 ≠ 0 := by
    intro i s t ht
    have h1 := (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb5 i s t ht)
    rw [(hbL i s t ht).2] at h1
    exact not_or.1 fun h2 => h1 ((graphMap_mem_boundary_iff (h01 _)).2 h2)
  -- a map into the graph is immersed together with its projection
  have himm : ∀ {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → W × unitInterval} {p : ℝ × ℝ},
      UniqueDiffWithinAt ℝ S p → p ∈ S →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) F S p →
      (∀ q ∈ S, F q = graphMap f (F q).1) →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) F S p) →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q => (F q).1) S p) := by
    intro S F p hS hp hF hFg hFi
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (F q).1) S p :=
      mdifferentiableAt_fst.comp_mdifferentiableWithinAt p hF
    have h2 := mfderiv_comp_mfderivWithin p (hg.mdifferentiableAt (x := (F p).1) (by simp)) h1
      hS.uniqueMDiffWithinAt
    have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) F S p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) (graphMap f ∘ fun q => (F q).1) S p :=
      mfderivWithin_congr hFg (hFg p hp)
    rw [h3, h2] at hFi
    exact Injective.of_comp hFi
  refine ⟨⟨⟨fun i => contMDiff_fst.comp (hb1 i), fun i s t => congrArg Prod.fst (hb2 i s t),
    fun i s t ht => ?_,
    fun i j s t s' t' ht ht' he => hb4 i j s t s' t' ht ht' ?_, fun i s t ht => ?_⟩,
    fun i s t ht => ?_, fun j => contMDiff_fst.comp_contMDiffOn (ha j), fun j p hp => ?_,
    fun j j' p hp p' hp' he => hinj j j' p hp p' hp' ?_, fun i j s t ht p hp he =>
      hba i j s t ht p hp ?_, fun j p hp => ⟨hLN (haL j p hp).1, ?_⟩, fun j => ?_, fun i => ?_⟩, ?_⟩
  · have hS : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ ⟨mem_univ _, abs_le.1 ht⟩
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡∂ 1)) (b' i) (s, t) :=
      (hb1 i).mdifferentiableAt (by simp)
    have h1 := himm hS ⟨mem_univ _, abs_le.1 ht⟩ hd.mdifferentiableWithinAt
      (fun q hq => (hbL i q.1 q.2 (abs_le.2 hq.2)).2)
      (by rw [mfderivWithin_eq_mfderiv hS.uniqueMDiffWithinAt hd]; exact hb3 i s t ht)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q => (b' i q).1) (s, t) :=
      mdifferentiableAt_fst.comp (s, t) hd
    rwa [mfderivWithin_eq_mfderiv hS.uniqueMDiffWithinAt h2] at h1
  · exact (hbL i s t ht).2.trans ((congrArg _ he).trans (hbL j s' t' ht').2.symm)
  · exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 (hint i s t ht).1
  · have h1 := (hbL i s t ht).1
    by_contra h2
    exact (hint i s t ht).2 ((h0 _ h1).2 (Or.inl ⟨subset_closure (hLN h1), h2⟩))
  · exact himm (HalfPlaneBand.uniqueDiffOn_bandRect p hp) hp
      ((ha j p hp).mdifferentiableWithinAt (by simp)) (fun q hq => (haL j q hq).2) (hda j p hp)
  · exact (haL j p hp).2.trans ((congrArg _ he).trans (haL j' p' hp').2.symm)
  · exact (hbL i s t ht).2.trans ((congrArg _ he).trans (haL j p hp).2.symm)
  · obtain ⟨h1, h2⟩ := haL j p hp
    have h3 := (haN j p hp).2
    rw [regionBoundary_univ_eq_boundary, h2, graphMap_mem_boundary_iff (h01 _), h0 _ h1] at h3
    rw [← h3]
    exact ⟨Or.inr, fun h => h.elim (fun h => Or.inr ⟨hLN h1, h⟩) id⟩
  · obtain ⟨i, i', hi⟩ := hends j
    exact ⟨i, i', fun t ht => ⟨congrArg Prod.fst (hi t ht).1, congrArg Prod.fst (hi t ht).2⟩⟩
  · obtain ⟨j, hj⟩ := hall i
    exact ⟨j, hj.imp (congrArg Prod.fst) (congrArg Prod.fst)⟩
  · rw [← image_bandSet_union_arcSet Prod.fst b' a', hL, image_image]
    exact image_id' L

/-- **The smoothings of a crossing of a relative framed link of a region.**  Let `b`, `a`
parametrise a relative framed link of the region `N` of the manifold `W`, and let `φ` be a chart of
the standard ball into the interior of the region, off the boundary of `W`, in which the link is the
standard crossing, the two bands of the crossing being lengthwise pieces of the bands `x₁` and `x₂`;
if these are one band, or two rectangles, let them pass the crossing with the same side up.  Then
each smoothing of the crossing is again a relative framed link of the region with the same framed
points. -/
theorem IsRelLinkParam.exists_isRelLinkParam_smoothing_region [FiniteDimensional ℝ E]
    (h : IsRelLinkParam I N ξ b a) {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (hφN : φ '' standardBall ⊆ interior N)
    {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0)
    {T C : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b' a' ∧ bandSet b' ∪ arcSet a' =
        ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) := by
  have hball : IsCompact (φ '' standardBall) :=
    (show IsCompact standardBall from isCompact_centredCube (r := 3) (by norm_num)).image
      hφ.continuous
  have hbd : ∀ q ∈ standardBall, φ q ∉ regionBoundary I N := by
    rintro q hq (h1 | h1)
    · exact h1.2 (hφN (mem_image_of_mem _ hq))
    · exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint q hq) h1.2
  -- the ends of the link
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⋃ j, a j '' ({0, 1} ×ˢ Icc (-1) 1) := ⟨_, rfl⟩
  have hends : ({0, 1} ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) ⊆ bandRect := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases hs with hs | hs
    · exact ⟨⟨hs.ge, hs.le.trans zero_le_one⟩, ht⟩
    · exact ⟨⟨zero_le_one.trans hs.ge, hs.le⟩, ht⟩
  have hZc : IsClosed Z := by
    rw [hZ]
    refine (isCompact_iUnion fun j => IsCompact.image_of_continuousOn ?_
      ((h.2.2.1 j).continuousOn.mono hends)).isClosed
    exact (Set.toFinite {0, 1}).isCompact.prod isCompact_Icc
  have hZr : Z ⊆ regionBoundary I N := by
    rw [hZ]
    refine iUnion_subset fun j => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (h.2.2.2.2.2.2.1 j p (hends hp)).2.2 hp.1
  obtain ⟨f, hf, hf01, hfZ⟩ := Manifold.exists_contMDiff_eq_zero_iff I hZc (h.isCompact.union hball)
  have hf0 : ∀ x ∈ bandSet b ∪ arcSet a ∪ φ '' standardBall, f x = 0 ↔ x ∈ regionBoundary I N := by
    intro x hx
    rw [hfZ x hx]
    refine ⟨fun hxZ => hZr hxZ, fun hxr => ?_⟩
    rcases hx with (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩) | ⟨q, hq, rfl⟩
    · rcases hxr with h1 | h1
      · exact absurd (h.2.1 i s t ht) h1.2
      · exact absurd h1.2 ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.1.2.2.2.2 i s t ht))
    · have hp : ((s, t) : ℝ × ℝ) ∈ bandRect := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      rw [hZ]
      exact mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨(h.2.2.2.2.2.2.1 j _ hp).2.1 hxr, hp.2⟩⟩
    · exact absurd hxr (hbd q hq)
  -- the lift to the cylinder
  have hlift := h.comp_graphMap hf hf01 fun x hx => hf0 x (Or.inl hx)
  have hlset : bandSet (fun i p => graphMap f (b i p)) ∪ arcSet (fun j p => graphMap f (a j p)) =
      graphMap f '' (bandSet b ∪ arcSet a) := (image_bandSet_union_arcSet _ b a).symm
  have hφ' : (fun q => graphMap f (φ q)) '' standardBall = graphMap f '' (φ '' standardBall) :=
    (image_image _ _ _).symm
  -- the rectangles leave the ball near their ends
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δ ∨ 1 - δ ≤ σ) → a j (σ, t) ∉ φ '' standardBall := by
    have hQ : IsCompact (⋃ j, bandRect ∩ a j ⁻¹' (φ '' standardBall)) :=
      isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((h.2.2.1 j).continuousOn.preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_Icc) hball.isClosed) inter_subset_left
    obtain ⟨r, hr0, hr⟩ := hQ.exists_forall_le' (f := fun p : ℝ × ℝ => min p.1 (1 - p.1))
      (by fun_prop) (a := 0) (fun p hp => by
        obtain ⟨j, hpR, z, hzB, hz⟩ := mem_iUnion.1 hp
        have h1 : ¬ (p.1 = 0 ∨ p.1 = 1) := fun h2 =>
          hbd z hzB (hz ▸ (h.2.2.2.2.2.2.1 j p hpR).2.2 h2)
        rw [not_or] at h1
        exact lt_min (lt_of_le_of_ne hpR.1.1 (Ne.symm h1.1))
          (sub_pos.2 (lt_of_le_of_ne hpR.1.2 h1.2)))
    refine ⟨min (r / 2) (1 / 4), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun j σ hσ t ht hσδ hB => ?_⟩
    have h1 := le_min_iff.1 (hr (σ, t) (mem_iUnion.2 ⟨j, ⟨hσ, ht⟩, hB⟩))
    have h2 : min (r / 2) (1 / 4) ≤ r / 2 := min_le_left _ _
    rcases hσδ with h3 | h3
    · linarith [h1.1]
    · linarith [h1.2]
  have hder' : ∀ q ∈ standardBall, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (I.prod (𝓡∂ 1)) (fun q => graphMap f (φ q)) q) := fun q hq => by
    have h1 := mfderiv_comp q ((contMDiff_graphMap hf hf01).mdifferentiableAt (x := φ q) (by simp))
      (hφ.mdifferentiableAt (x := q) (by simp))
    change Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod (𝓡∂ 1)) (graphMap f ∘ φ) q)
    rw [h1]
    exact (injective_mfderiv_graphMap hf hf01 _).comp (hder q hq)
  have hint' : ∀ q ∈ standardBall, (I.prod (𝓡∂ 1)).IsInteriorPoint (graphMap f (φ q)) := by
    refine fun q hq => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h1 => ?_
    rcases (graphMap_mem_boundary_iff (hf01 _)).1 h1 with h2 | h2
    · exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint q hq) h2
    · exact hbd q hq ((hf0 _ (Or.inr (mem_image_of_mem _ hq))).1 h2)
  have helim : ∀ (x : Fin n ⊕ Fin m) (p : ℝ × ℝ),
      Sum.elim (fun i p => graphMap f (b i p)) (fun j p => graphMap f (a j p)) x p =
        graphMap f (Sum.elim b a x p) := by
    rintro (i | j) p <;> rfl
  obtain ⟨n', m', b', a', hrel, hset, -⟩ := hlift.exists_isRelLinkParam_smoothing
    (φ := fun q => graphMap f (φ q)) ((contMDiff_graphMap hf hf01).comp hφ)
    (fun q hq q' hq' he => hinj hq hq' (graphMap_injective f he)) hder' hint' hc₁ hc₂ he₁ he₂
    (fun x hx s hs => ⟨(hover x hx s hs).1, by rw [helim, (hover x hx s hs).2]⟩)
    (fun y hy s hs => ⟨(hunder y hy s hs).1, by rw [helim, (hunder y hy s hs).2]⟩)
    (by rw [hlset, hφ', ← image_inter (graphMap_injective f), hinter, image_image]) hside hδ0 hδ1
    (fun j σ hσ t ht hσδ => by
      rw [hφ', (graphMap_injective f).mem_set_image]
      exact hδ j σ hσ t ht hσδ) hT
  have hsub : ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ⊆
      bandSet b ∪ arcSet a ∪ φ '' standardBall :=
    union_subset_union sdiff_subset (image_mono inter_subset_right)
  have hLN : ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ⊆ N :=
    union_subset (sdiff_subset.trans h.subset_region)
      ((image_mono inter_subset_right).trans (hφN.trans interior_subset))
  obtain ⟨h1, h2⟩ := hrel.of_graphMap hf hf01 hLN (fun x hx => hf0 x (hsub hx)) (by
    rw [hset, hlset, hφ', ← image_sdiff (graphMap_injective f), image_union, image_image])
  exact ⟨n', m', _, _, h1, h2⟩

end Skein
