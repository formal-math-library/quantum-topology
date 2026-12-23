/-
Smooth small loops around the punctures of a punctured surface.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Smooth small loops around a puncture

A punctured surface (`Surface.IsPuncturedSurface`) is a smooth surface `S` with a map `ι` onto
the complement of finitely many points, the punctures, of a closed surface `Sbar`; the closed
surface is a topological space only, and the smooth structure of `S` need not extend over the
punctures.  This file shows that every puncture `v` has, inside any of its neighbourhoods, an
embedded closed disc of `Sbar` which contains no other puncture and whose boundary circle is a
smooth simple closed curve of `S`.

The curve is a circle of a regular level of a proper smooth function on `S`.  Plane charts of
`Sbar` centred at the punctures are, off their centres, charts of the ends of `S`
(`Surface.IsEndCharts`), and at a regular level high in the ends exactly one circle of the level
set cuts off the puncture `v`: in the chart it is a Jordan curve with the centre inside
(`Surface.IsEndLevel.isJordanCurve_endCurve`, `Surface.IsEndLevel.zero_mem_inside_endCurve`).
The disc is the closed disc that this Jordan curve bounds in the plane
(`Jordan.exists_isEmbedding_closedBall`).

## Main results

* `Surface.exists_isEndCharts_of_isOpenEmbedding`: end charts of the complement of finitely many
  planar points in a compact Hausdorff space which extend to plane charts centred at these
  points, inside given neighbourhoods.
* `Surface.LevelCollar.exists_smooth_param`: a circle of a bicollared level is a smooth simple
  closed curve with injective differential.
* `Skein.KCF.exists_smooth_isPeripheralLoopAround`: the smooth small loops around a puncture.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace Surface

section EndCharts

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]

/-- **End charts adapted to a compactification.**  Let `f` embed the space `F` as an open subset
of a compact Hausdorff space `X` whose complement is a finite set of planar points, the
punctures.  Then inside any given neighbourhoods `U q` of the punctures `q` there are plane
charts `φ q : ℂ → X` of `X` centred at them which, off the origin and read in `F`, are charts
`e q` of the ends of `F` in the sense of `Surface.IsEndCharts`. -/
theorem exists_isEndCharts_of_isOpenEmbedding [Nonempty F] [T2Space X] [CompactSpace X]
    {f : F → X} (hf : IsOpenEmbedding f) (hfin : (range f)ᶜ.Finite)
    (hpl : ∀ q ∈ (range f)ᶜ, IsPlanarAt q) {U : X → Set X} (hU : ∀ q ∈ (range f)ᶜ, U q ∈ 𝓝 q) :
    ∃ (φ : ↥(range f)ᶜ → ℂ → X) (e : ↥(range f)ᶜ → OpenPartialHomeomorph ℂ F),
      (∀ q, IsOpenEmbedding (φ q)) ∧ (∀ q, φ q 0 = q) ∧ (∀ q, range (φ q) ⊆ U q) ∧
        IsEndCharts e ∧ ∀ q (z : ℂ), z ≠ 0 → f (e q z) = φ q z := by
  have : Finite ↥(range f)ᶜ := hfin.to_subtype
  -- plane charts at the punctures, inside pairwise disjoint neighbourhoods
  obtain ⟨W, hW, hWd⟩ := hfin.t2_separation
  have key : ∀ q : ↥(range f)ᶜ, ∃ φ : ℂ → X, IsOpenEmbedding φ ∧ φ 0 = q ∧
      range φ ⊆ U q ∩ W q := fun q =>
    (hpl q q.2).exists_isOpenEmbedding_complex
      (Filter.inter_mem (hU q q.2) ((hW q).2.mem_nhds (hW q).1))
  choose φ hφ hφ0 hφr using key
  -- off the origin the charts take their values in the image of `F`
  have hmem : ∀ (q : ↥(range f)ᶜ) (z : ℂ), z ≠ 0 → φ q z ∈ range f := by
    intro q z hz
    by_contra hn
    by_cases hqq : φ q z = q
    · exact hz ((hφ q).injective (hqq.trans (hφ0 q).symm))
    · exact disjoint_left.1 (hWd q.2 hn (Ne.symm hqq)) (hφr q (mem_range_self z)).2 (hW _).1
  have hzero : ∀ (q : ↥(range f)ᶜ) (z : ℂ), φ q z ∈ range f → z ≠ 0 := by
    rintro q z hz rfl
    rw [hφ0 q] at hz
    exact q.2 hz
  have hdisj : ∀ q q' : ↥(range f)ᶜ, q ≠ q' → ∀ z w : ℂ, φ q z ≠ φ q' w := by
    intro q q' hne z w hzw
    have hne' : (q : X) ≠ q' := fun h => hne (Subtype.ext h)
    exact disjoint_left.1 (hWd q.2 q'.2 hne') (hφr q (mem_range_self z)).2
      (hzw ▸ (hφr q' (mem_range_self w)).2)
  -- the charts of the ends: the plane charts followed by the inverse of the embedding
  let e : ↥(range f)ᶜ → OpenPartialHomeomorph ℂ F := fun q =>
    ((hφ q).toOpenPartialHomeomorph (φ q)).trans (hf.toOpenPartialHomeomorph f).symm
  have hsrc : ∀ q, (e q).source = {0}ᶜ := by
    intro q
    ext z
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, univ_inter, mem_preimage, mem_compl_iff,
      mem_singleton_iff, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact ⟨hzero q z, hmem q z⟩
  have he : ∀ q (z : ℂ), z ≠ 0 → f (e q z) = φ q z := by
    intro q z hz
    have h1 : φ q z ∈ (hf.toOpenPartialHomeomorph f).target := by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hmem q z hz
    exact (hf.toOpenPartialHomeomorph f).right_inv h1
  have hpunct : ∀ (q : ↥(range f)ᶜ) (x : F) (z : ℂ), f x = φ q z → z ≠ 0 ∧ e q z = x := by
    intro q x z hxz
    have hz : z ≠ 0 := hzero q z (hxz ▸ mem_range_self x)
    exact ⟨hz, hf.injective ((he q z hz).trans hxz.symm)⟩
  refine ⟨φ, e, hφ, hφ0, fun q => (hφr q).trans inter_subset_left, ⟨hsrc, ?_, ?_, ?_⟩, he⟩
  · -- the images are pairwise disjoint
    intro q q' hne
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 := he q _ ((hsrc q ▸ (e q).map_target hx : (e q).symm x ∈ ({0}ᶜ : Set ℂ)))
    have h2 := he q' _ ((hsrc q' ▸ (e q').map_target hx' : (e q').symm x ∈ ({0}ᶜ : Set ℂ)))
    rw [(e q).right_inv hx] at h1
    rw [(e q').right_inv hx'] at h2
    exact hdisj q q' hne _ _ (h1.symm.trans h2)
  · -- the complement of the punctured discs is compact
    intro r hr
    have hC : IsCompact (⋃ q, φ q '' ball 0 r)ᶜ :=
      (isOpen_iUnion fun q => (hφ q).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
    have hrange : (⋃ q, φ q '' ball 0 r)ᶜ ⊆ range f := by
      intro y hy
      by_contra hn
      exact hy (mem_iUnion.2 ⟨⟨y, hn⟩, 0, mem_ball_self hr, hφ0 _⟩)
    have heq : (⋃ q, e q '' (ball 0 r \ {0}))ᶜ = f ⁻¹' (⋃ q, φ q '' ball 0 r)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists]
      constructor
      · rintro hx q ⟨z, hz, hzx⟩
        obtain ⟨hz0, hzx'⟩ := hpunct q x z hzx.symm
        exact hx q ⟨z, ⟨hz, hz0⟩, hzx'⟩
      · rintro hx q ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact hx q ⟨z, hz, (he q z hz0).symm⟩
    rw [heq]
    exact (hf.isInducing.isCompact_preimage_iff hrange).2 hC
  · -- a compact set misses small punctured discs
    intro K hK
    have hfK : IsClosed (f '' K) := (hK.image hf.continuous).isClosed
    have hr : ∀ q : ↥(range f)ᶜ, ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ φ q ⁻¹' (f '' K)ᶜ := by
      intro q
      refine Metric.isOpen_iff.1 (hfK.isOpen_compl.preimage (hφ q).continuous) 0 ?_
      rw [mem_preimage, hφ0 q]
      rintro ⟨x, -, hx⟩
      exact q.2 ⟨x, hx⟩
    choose r hr0 hr using hr
    obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ q, ρ ≤ r q := by
      by_cases hp : Nonempty ↥(range f)ᶜ
      · obtain ⟨q₀, hq₀⟩ := Finite.exists_min r
        exact ⟨r q₀, hr0 q₀, hq₀⟩
      · exact ⟨1, one_pos, fun q => absurd ⟨q⟩ hp⟩
    refine ⟨ρ, hρ, fun q => ?_⟩
    rw [disjoint_left]
    rintro _ hxK ⟨z, ⟨hz, hz0⟩, rfl⟩
    have h1 := hr q (ball_subset_ball (hρr q) hz)
    rw [mem_preimage, ← he q z hz0] at h1
    exact h1 (mem_image_of_mem f hxK)

end EndCharts

section Collar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}

/-- Each circle of a bicollared level is the image of a smooth injective map from the circle
whose differential is injective everywhere. -/
theorem LevelCollar.exists_smooth_param (D : LevelCollar o f c)
    (C : ConnectedComponents D.L.carrier) :
    ∃ γ : C(Circle, F), Function.Injective γ ∧ range γ = D.circle C ∧
      ContMDiff (𝓡 1) (𝓡∂ 2) ∞ γ ∧ ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) γ z) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨φ, hφ⟩ := BordismB.ClosedOrientedManifold.exists_isParam D.L C
  -- the zero section along the parametrisation
  have hu : ContMDiff (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ fun z : Circle => ((0 : ℝ), φ z) :=
    contMDiff_const.prodMk hφ.isLocalDiffeomorph.contMDiff
  have hβ : ∀ z : Circle, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ D.β (0, φ z) := fun z =>
    (D.isLocalDiffeomorphAt_β (0, φ z) (D.abs_zero_lt (φ z))).contMDiffAt
  have hγ : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ fun z : Circle => D.β (0, φ z) := fun z =>
    (hβ z).comp z (hu z)
  refine ⟨⟨fun z => D.β (0, φ z), hγ.continuous⟩, ?_, ?_, hγ, fun z => ?_⟩
  · intro z z' h
    exact hφ.injective
      (Prod.mk.inj (D.injOn_β (D.abs_zero_lt (φ z)) (D.abs_zero_lt (φ z')) h)).2
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(0, φ z), ⟨rfl, by rw [← hφ.range_eq]; exact mem_range_self z⟩, rfl⟩
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain rfl : s = 0 := hs
      rw [← hφ.range_eq] at hy
      obtain ⟨z, rfl⟩ := hy
      exact ⟨z, rfl⟩
  · have h1 : mfderiv (𝓡 1) (𝓡∂ 2) (D.β ∘ fun z : Circle => ((0 : ℝ), φ z)) z =
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) D.β (0, φ z)).comp
          (mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun z : Circle => ((0 : ℝ), φ z)) z) :=
      mfderiv_comp z ((hβ z).mdifferentiableAt hn) ((hu z).mdifferentiableAt hn)
    have h2 : mfderiv (𝓡 1) (𝓡 1) (Prod.snd ∘ fun z : Circle => ((0 : ℝ), φ z)) z =
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) Prod.snd (0, φ z)).comp
          (mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun z : Circle => ((0 : ℝ), φ z)) z) :=
      mfderiv_comp z (contMDiff_snd.mdifferentiableAt hn) ((hu z).mdifferentiableAt hn)
    have h3 : Function.Injective (mfderiv (𝓡 1) (𝓡 1) φ z) :=
      ((hφ.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv hn).injective
    have h4 : Function.Injective
        (mfderiv (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun z : Circle => ((0 : ℝ), φ z)) z) := by
      have h5 : (Prod.snd ∘ fun z : Circle => ((0 : ℝ), φ z)) = φ := rfl
      rw [h5] at h2
      rw [h2] at h3
      exact Function.Injective.of_comp h3
    have h6 : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) D.β (0, φ z)) :=
      ((D.isLocalDiffeomorphAt_β (0, φ z)
        (D.abs_zero_lt (φ z))).mfderivToContinuousLinearEquiv hn).injective
    show Function.Injective
      (mfderiv (𝓡 1) (𝓡∂ 2) (D.β ∘ fun z : Circle => ((0 : ℝ), φ z)) z)
    rw [h1]
    exact h6.comp h4

end Collar

end Surface

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Smooth small loops around a puncture.**  Let `ι` present the smooth oriented surface `S`
as a closed surface `Sbar` with finitely many points removed, and let `v` be one of these
punctures.  Inside every neighbourhood `U` of `v` in `Sbar` there is an embedded closed disc
which contains no puncture other than `v` and whose boundary circle is the image of a smooth
simple closed curve of `S` with nowhere vanishing velocity.

The curve is a circle of a regular level, high in the ends, of a proper smooth function on `S`:
in a plane chart of `Sbar` centred at `v` it is a Jordan curve with `v` inside, and the closed
disc that it bounds there is the disc. -/
theorem exists_smooth_isPeripheralLoopAround (o : Manifold.Orientation I S) {Sbar : Type*}
    [TopologicalSpace Sbar] {g s : ℕ} (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s)
    {v : Sbar} (hv : v ∉ Set.range ι) {U : Set Sbar} (hU : U ∈ nhds v) :
    ∃ γ : C(Circle, S), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      ∃ f : ↥(Metric.closedBall (0 : ℂ) 1) → Sbar, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = ι '' Set.range γ ∧ Set.range f ∩ (Set.range ι)ᶜ = {v} ∧
        Set.range f ⊆ U := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hST : Surface.IsOfType S g 0 s := hS.isOfType
  obtain ⟨hbar, hι, hfin, -⟩ := hS
  -- the same surface over the half-plane, on a type of the lowest universe
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, -⟩ := exists_halfSpace_model o hST
  have := hF₀.t2Space
  have := hF₀.secondCountableTopology
  have := hF₀.connectedSpace
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have : LocallyCompactSpace F₀ := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have := hbar.t2Space
  have := hbar.compactSpace
  -- charts of its ends which extend to plane charts of the closed surface, the one at `v` in `U`
  have hι₀ : IsOpenEmbedding (ι ∘ Φ.symm) := hι.comp Φ.symm.toHomeomorph.isOpenEmbedding
  have hr : range (ι ∘ Φ.symm) = range ι := Φ.symm.surjective.range_comp ι
  obtain ⟨φ, e, hφ, hφ0, hφU, he, heφ⟩ :=
    Surface.exists_isEndCharts_of_isOpenEmbedding hι₀ (hr ▸ hfin)
      (fun q _ => hbar.isPlanarAt q) (U := fun q => if q = v then U else univ) fun q _ => by
        split_ifs with hq
        · exact hq ▸ hU
        · exact Filter.univ_mem
  let j : ↥(range (ι ∘ Φ.symm))ᶜ := ⟨v, by rw [hr]; exact hv⟩
  have hφjU : range (φ j) ⊆ U := by
    have h1 := hφU j
    rwa [if_pos rfl] at h1
  -- a regular level, in the ends, of a proper function
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := F₀)
      fun x => hF₀.isInteriorPoint (𝓡∂ 2) x
  obtain ⟨a, ha⟩ := he.exists_forall_isEndLevel hf.continuous hproper
  obtain ⟨c, hc, hrc⟩ := hreg a
  obtain ⟨D⟩ := Surface.nonempty_levelCollar o₀ hf hproper hrc
  have h : Surface.IsEndLevel e f c := ha c hc
  -- its circle that cuts off the puncture `v`, a Jordan curve `σ` in the chart with `0` inside
  obtain ⟨γ₀, hγinj, hγr, hγs, hγd⟩ := D.exists_smooth_param (h.endComponent D j)
  have hσ : e j '' Surface.endCurve (e j) f c = range γ₀ :=
    (h.image_endCurve D j).trans hγr.symm
  have hσ0 : ∀ z ∈ Surface.endCurve (e j) f c, z ≠ 0 := fun z hz => (h.endCurve_subset j hz).1
  -- the closed disc bounded by `σ`
  obtain ⟨γ', hγ'c, hγ'inj, hγ'r⟩ := h.isJordanCurve_endCurve D j
  obtain ⟨k, hk, hkC, hkr⟩ := Jordan.exists_isEmbedding_closedBall hγ'c hγ'inj
  rw [hγ'r] at hkC hkr
  have hk0 : (0 : ℂ) ∈ range k := by
    rw [hkr]
    exact Or.inl (h.zero_mem_inside_endCurve D j)
  refine ⟨⟨fun z => Φ.symm (γ₀ z), Φ.symm.continuous.comp γ₀.continuous⟩,
    Φ.symm.injective.comp hγinj, ?_, fun t => ?_, fun z => hST.isInteriorPoint I _,
    fun w => φ j (k w), (hφ j).isEmbedding.comp hk, ?_, ?_, ?_⟩
  · exact Φ.symm.contMDiff.comp (hγs.comp contMDiff_circleExp)
  · have h1 : MDifferentiableAt (𝓡 1) (𝓡∂ 2) γ₀ (Circle.exp t) := (hγs _).mdifferentiableAt hn
    have h2 : MDifferentiableAt (𝓡∂ 2) I Φ.symm (γ₀ (Circle.exp t)) :=
      (Φ.symm.contMDiff _).mdifferentiableAt hn
    refine Manifold.mfderiv_comp_circleExp_ne_zero (e := fun z : Circle => Φ.symm (γ₀ z))
      (h2.comp _ h1) ?_
    have h3 : mfderiv (𝓡 1) I (Φ.symm ∘ γ₀) (Circle.exp t) =
        (mfderiv (𝓡∂ 2) I Φ.symm (γ₀ (Circle.exp t))).comp
          (mfderiv (𝓡 1) (𝓡∂ 2) γ₀ (Circle.exp t)) := mfderiv_comp _ h2 h1
    show Function.Injective (mfderiv (𝓡 1) I (Φ.symm ∘ γ₀) (Circle.exp t))
    rw [h3]
    exact ((Φ.symm.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv hn).injective.comp
      (hγd _)
  · -- the boundary circle of the disc is the curve
    have h1 : (fun w => φ j (k w)) '' {z | ‖(z : ℂ)‖ = 1} =
        φ j '' Surface.endCurve (e j) f c := by
      rw [← hkC, ← image_comp]
      rfl
    have h2 : range (fun z : Circle => Φ.symm (γ₀ z)) = Φ.symm '' range γ₀ := range_comp _ _
    rw [h1]
    show _ = ι '' range (fun z : Circle => Φ.symm (γ₀ z))
    rw [h2, ← hσ, ← image_comp, ← image_comp]
    exact image_congr fun z hz => (heφ j z (hσ0 z hz)).symm
  · -- the disc contains the puncture `v` and no other
    ext x
    constructor
    · rintro ⟨⟨w, rfl⟩, hx⟩
      by_cases hw : k w = 0
      · show φ j (k w) = v
        rw [hw, hφ0 j]
      · refine absurd ?_ hx
        show φ j (k w) ∈ range ι
        rw [← heφ j (k w) hw]
        exact mem_range_self _
    · rintro rfl
      obtain ⟨w, hw⟩ := hk0
      refine ⟨⟨w, ?_⟩, hv⟩
      show φ j (k w) = x
      rw [hw, hφ0 j]
  · rintro _ ⟨w, rfl⟩
    exact hφjU (mem_range_self _)

end Skein.KCF
