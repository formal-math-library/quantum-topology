/-
Straightening the pieces of a one-manifold and of a finite set in a four-manifold.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.TietzeExtension

/-!
# Straightened pieces

Near an interior point of an embedded compact one-manifold of a four-manifold, and near an
interior point of a finite set, the set lies on the line `ℝ × 0` of a neighbourhood read as
`ℝ × ℝ³`: a curve with a velocity that is not zero is the graph of a continuous function over one
coordinate, and a shear makes the graph a line.

## Main results

* `FloerAnalysis.IsStraightAt`, `FloerAnalysis.isStraightAt_of_isEmbeddedOneManifold`,
  `FloerAnalysis.isStraightAt_of_finite`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace FloerAnalysis

/-- Near `p` the set `C` lies on a straight line: a neighbourhood of `p` is `ℝ × ℝ³` with the
part of `C` in it on `ℝ × 0`. -/
def IsStraightAt {X : Type} [TopologicalSpace X] (C : Set X) (p : X) : Prop :=
  ∃ (B : Set X) (e : B ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3)),
    IsOpen B ∧ p ∈ B ∧ ∀ x : B, (x : X) ∈ C → (e x).2 = 0

/-- An open set of `ℝ × ℝ³` around a point of the line contains a copy of `ℝ × ℝ³` with the same
line. -/
theorem exists_axis_box {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) {t₀ : ℝ}
    (h0 : ((t₀, 0) : ℝ × EuclideanSpace ℝ (Fin 3)) ∈ U) :
    ∃ (Ω : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (e : Ω ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3)),
      IsOpen Ω ∧ ((t₀, 0) : ℝ × EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧ Ω ⊆ U ∧
      ∀ q : Ω, q.1.2 = 0 → (e q).2 = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ h0
  have hsub : ball t₀ r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ U := by
    rw [ball_prod_same]
    exact hball
  have e1 : ball t₀ r ≃ₜ ℝ :=
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target t₀ hr)).symm.trans
      (OpenPartialHomeomorph.univBall t₀ r).toHomeomorphSourceTarget.symm).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source t₀ r)).trans
        (Homeomorph.Set.univ ℝ))
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
  let e2 : ball (0 : EuclideanSpace ℝ (Fin 3)) r ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target 0 hr)).symm.trans
      u.toHomeomorphSourceTarget.symm).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source 0 r)).trans
        (Homeomorph.Set.univ _))
  refine ⟨ball t₀ r ×ˢ ball 0 r, (Homeomorph.Set.prod _ _).trans (e1.prodCongr e2),
    isOpen_ball.prod isOpen_ball, ⟨mem_ball_self hr, mem_ball_self hr⟩, hsub, fun q hq => ?_⟩
  show u.symm q.1.2 = 0
  rw [hq]
  have h := u.left_inv (x := 0) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  rwa [OpenPartialHomeomorph.univBall_apply_zero] at h

/-- The shear which makes the graph of `G` over the coordinate `i` the line `ℝ × 0`. -/
def graphShear (G : C(ℝ, Fin 4 → ℝ)) (i : Fin 4) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x i, WithLp.toLp 2 fun k => x (i.succAbove k) - G (x i) (i.succAbove k))
  invFun q := WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) q.1
    fun k => q.2 k + G q.1 (i.succAbove k))
  left_inv x := by
    refine PiLp.ext fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp
  right_inv q := by
    refine Prod.ext ?_ (PiLp.ext fun _ => ?_) <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_apply 2 _ i).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
    exact (PiLp.continuous_apply 2 _ _).sub
      ((continuous_apply _).comp (G.continuous.comp (PiLp.continuous_apply 2 _ i)))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst (continuous_pi fun k => ?_))
    exact ((PiLp.continuous_apply 2 _ k).comp continuous_snd).add
      ((continuous_apply _).comp (G.continuous.comp continuous_fst))

/-- The shear sends the graph to the line. -/
theorem graphShear_snd_eq_zero (G : C(ℝ, Fin 4 → ℝ)) (i : Fin 4) {x : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ j, x j = G (x i) j) : (graphShear G i x).2 = 0 :=
  PiLp.ext fun _ => sub_eq_zero.2 (h _)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {C : Set X} {p : X}

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A set which near an interior point is, in the chart, on the graph of a continuous function
over one coordinate is straight there. -/
theorem isStraightAt_of_graph (hp : (𝓡∂ 4).IsInteriorPoint p) {G : C(ℝ, Fin 4 → ℝ)} {i : Fin 4}
    {O : Set X} (hO : IsOpen O) (hpO : p ∈ O)
    (hgraph : ∀ x ∈ C ∩ O, x ∈ (extChartAt (𝓡∂ 4) p).source →
      ∀ j, extChartAt (𝓡∂ 4) p x j = G (extChartAt (𝓡∂ 4) p x i) j)
    (hG : ∀ j, extChartAt (𝓡∂ 4) p p j = G (extChartAt (𝓡∂ 4) p p i) j) :
    IsStraightAt C p := by
  set φ := extChartAt (𝓡∂ 4) p with hφ
  let sh := graphShear G i
  let T : Set (EuclideanSpace ℝ (Fin 4)) := interior φ.target ∩ φ.symm ⁻¹' O
  have hT : IsOpen T :=
    ((continuousOn_extChartAt_symm p).mono interior_subset).isOpen_inter_preimage isOpen_interior hO
  have hpT : φ p ∈ T := ⟨(𝓡∂ 4).isInteriorPoint_iff.1 hp, by
    show φ.symm (φ p) ∈ O
    rwa [φ.left_inv (mem_extChartAt_source p)]⟩
  have h0 : sh (φ p) = ((φ p i, 0) : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    Prod.ext rfl (graphShear_snd_eq_zero G i hG)
  obtain ⟨Ω, e, hΩ, hΩ0, hΩU, haxis⟩ := exists_axis_box (U := sh.symm ⁻¹' T)
    (hT.preimage sh.symm.continuous) (t₀ := φ p i) (by
      show sh.symm _ ∈ T
      rwa [← h0, sh.symm_apply_apply])
  let B : Set X := φ.source ∩ φ ⁻¹' (sh ⁻¹' Ω)
  have hinv : ∀ q : Ω, φ.symm (sh.symm q) ∈ B := fun q => by
    have hq := hΩU q.2
    refine ⟨φ.map_target (interior_subset hq.1), ?_⟩
    show sh (φ (φ.symm (sh.symm q))) ∈ Ω
    rw [φ.right_inv (interior_subset hq.1), sh.apply_symm_apply]
    exact q.2
  let ε : B ≃ₜ Ω :=
    { toFun := fun x => ⟨sh (φ x), x.2.2⟩
      invFun := fun q => ⟨φ.symm (sh.symm q), hinv q⟩
      left_inv := fun x => Subtype.ext (by simp [φ.left_inv x.2.1])
      right_inv := fun q => Subtype.ext (by
        show sh (φ (φ.symm (sh.symm q))) = q
        rw [φ.right_inv (interior_subset (hΩU q.2).1), sh.apply_symm_apply])
      continuous_toFun := (sh.continuous.comp
        (((continuousOn_extChartAt p).mono inter_subset_left).domRestrict)).subtype_mk _
      continuous_invFun := ((continuousOn_extChartAt_symm p).comp_continuous
        (sh.symm.continuous.comp continuous_subtype_val)
          fun q => interior_subset (hΩU q.2).1).subtype_mk _ }
  refine ⟨B, ε.trans e, (continuousOn_extChartAt p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) (hΩ.preimage sh.continuous),
    ⟨mem_extChartAt_source p, by show sh (φ p) ∈ Ω; rwa [h0]⟩, fun x hx => haxis _ ?_⟩
  refine graphShear_snd_eq_zero G i (hgraph x ⟨hx, ?_⟩ x.2.1)
  have h := (hΩU (ε x).2).2
  change φ.symm (sh.symm (sh (φ x))) ∈ O at h
  rwa [sh.symm_apply_apply, φ.left_inv x.2.1] at h

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A finite set is straight at its interior points. -/
theorem isStraightAt_of_finite [T2Space X] (hC : C.Finite) (hp : (𝓡∂ 4).IsInteriorPoint p) :
    IsStraightAt C p := by
  refine isStraightAt_of_graph (i := 0) hp (O := (C \ {p})ᶜ) (G := ⟨fun t => Function.update
    (fun j => extChartAt (𝓡∂ 4) p p j) 0 t, continuous_const.update 0 continuous_id⟩)
    (hC.subset sdiff_subset).isClosed.isOpen_compl (fun h => h.2 rfl) ?_ ?_
  · intro x hx _ j
    obtain rfl : x = p := by_contra fun h => hx.2 ⟨hx.1, h⟩
    exact congrFun (Function.update_eq_self 0 _).symm j
  · exact fun j => congrFun (Function.update_eq_self 0 _).symm j

/-- Near a point of a compact interval where a curve has a velocity that is not zero, a set
covered by the curve is straight. -/
theorem isStraightAt_of_curve {γ : ℝ → X} {a b s₀ : ℝ} (hab : a < b) (hs₀ : s₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc a b))
    (hd : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc a b) s₀))
    (hp : (𝓡∂ 4).IsInteriorPoint (γ s₀))
    (hcover : ∀ S ∈ 𝓝[Icc a b] s₀, ∃ O, IsOpen O ∧ γ s₀ ∈ O ∧ C ∩ O ⊆ γ '' S) :
    IsStraightAt C (γ s₀) := by
  set φ := extChartAt (𝓡∂ 4) (γ s₀) with hφ
  have hcont : ContinuousWithinAt γ (Icc a b) s₀ := hγ.continuousOn s₀ hs₀
  obtain ⟨δ, hδ, hsrc⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := 𝓡∂ 4) (γ s₀)).mem_nhds
      (mem_extChartAt_source _)))
  let lo := max a (s₀ - δ / 2)
  let hi := min b (s₀ + δ / 2)
  have hlo : lo ≤ s₀ := max_le hs₀.1 (by linarith)
  have hhi : s₀ ≤ hi := le_min hs₀.2 (by linarith)
  have hlohi : lo < hi :=
    max_lt (lt_min hab (by linarith [hs₀.1])) (lt_min (by linarith [hs₀.2]) (by linarith))
  have hJab : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hJs : MapsTo γ (Icc lo hi) φ.source := fun s hs => hsrc ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : s₀ - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
    have h2 : s ≤ s₀ + δ / 2 := hs.2.trans (min_le_right _ _)
    constructor <;> linarith, hJab hs⟩
  have hJn : Icc lo hi ∈ 𝓝[Icc a b] s₀ := by
    refine mem_nhdsWithin_iff.2 ⟨δ / 2, by linarith, fun s hs => ?_⟩
    have h := abs_lt.1 (by simpa [Real.dist_eq] using hs.1)
    exact ⟨max_le hs.2.1 (by linarith [h.1]), le_min hs.2.2 (by linarith [h.2])⟩
  let f : ℝ → EuclideanSpace ℝ (Fin 4) := φ ∘ γ
  have hf : ContDiffOn ℝ 1 f (Icc lo hi) :=
    ((contMDiffOn_extChartAt (n := ∞)).comp (hγ.mono hJab) fun s hs => by
      simpa [hφ] using hJs hs).contDiffOn.of_le (by simp)
  have hu : UniqueDiffOn ℝ (Icc lo hi) := uniqueDiffOn_Icc hlohi
  -- the velocity in the chart
  have hf' : derivWithin f (Icc lo hi) s₀ ≠ 0 := by
    intro h0
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc a b) s₀ = fderivWithin ℝ f (Icc a b) s₀ := by
      simp only [mfderivWithin, (hγ s₀ hs₀).mdifferentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)]
      simp [writtenInExtChartAt, chartAt_self_eq, f, hφ]
      rfl
    have h2 : fderivWithin ℝ f (Icc a b) s₀ = fderivWithin ℝ f (Icc lo hi) s₀ :=
      fderivWithin_of_mem_nhdsWithin hJn
        ((uniqueDiffOn_Icc hab) s₀ hs₀) ((hf.differentiableOn one_ne_zero) s₀ ⟨hlo, hhi⟩)
    have h3 : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc a b) s₀) (1 : ℝ) = 0 := by
      rw [h1]
      show fderivWithin ℝ f (Icc a b) s₀ 1 = 0
      rw [h2]
      exact h0
    have h4 := hd (h3.trans (map_zero _).symm)
    exact one_ne_zero (α := ℝ) h4
  obtain ⟨i, hi'⟩ : ∃ i, derivWithin f (Icc lo hi) s₀ i ≠ 0 := by
    by_contra h
    exact hf' (PiLp.ext fun i => by_contra fun hne => h ⟨i, hne⟩)
  let g : ℝ → ℝ := fun s => f s i
  have hg : ContDiffOn ℝ 1 g (Icc lo hi) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).comp_contDiffOn hf
  have hg' : derivWithin g (Icc lo hi) s₀ ≠ 0 := by
    have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
      (x := f s₀)).comp_hasDerivWithinAt s₀
        ((hf.differentiableOn one_ne_zero) s₀ ⟨hlo, hhi⟩).hasDerivWithinAt
    have h' : HasDerivWithinAt g (derivWithin f (Icc lo hi) s₀ i) (Icc lo hi) s₀ := h
    rw [h'.derivWithin (hu s₀ ⟨hlo, hhi⟩)]
    exact hi'
  -- an interval around the point on which the coordinate is injective
  obtain ⟨η, hη, hne⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg.continuousOn_derivWithin hu le_rfl s₀ ⟨hlo, hhi⟩).preimage_mem_nhdsWithin
      (isOpen_compl_singleton.mem_nhds hg'))
  let K : Set ℝ := Icc lo hi ∩ Icc (s₀ - η / 2) (s₀ + η / 2)
  have hKn : K ∈ 𝓝[Icc a b] s₀ :=
    inter_mem hJn (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)))
  have hinj : InjOn g K := by
    have key : ∀ x ∈ K, ∀ y ∈ K, x < y → g x ≠ g y := fun x hx y hy hxy he => by
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hxy
        (hg.continuousOn.mono (Icc_subset_Icc hx.1.1 hy.1.2)) he
      have hcn : Icc lo hi ∈ 𝓝 c :=
        Icc_mem_nhds (hx.1.1.trans_lt hc.1) (hc.2.trans_le hy.1.2)
      refine hne ⟨?_, mem_of_mem_nhds hcn⟩ ((derivWithin_of_mem_nhds hcn).trans hc0)
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.2.1, hy.2.2, hc.1, hc.2]
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    exacts [absurd he (key x hx y hy h), h, absurd he.symm (key y hy x hx h)]
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.inter isCompact_Icc)
  have hgK : Topology.IsClosedEmbedding fun s : K => g s :=
    ((hg.continuousOn.mono inter_subset_left).domRestrict).isClosedEmbedding
      fun s t h => Subtype.ext (hinj s.2 t.2 h)
  have hfK : Continuous fun s : K => fun j => f s j :=
    continuous_pi fun j => (PiLp.continuous_apply 2 _ j).comp
      (hf.continuousOn.mono inter_subset_left).domRestrict
  obtain ⟨G, hG⟩ := (⟨_, hfK⟩ : C(K, Fin 4 → ℝ)).exists_extension' hgK
  have hGeq : ∀ s ∈ K, ∀ j, f s j = G (g s) j := fun s hs j =>
    (congrFun (congrFun hG ⟨s, hs⟩) j).symm
  obtain ⟨O, hO, hpO, hOC⟩ := hcover K hKn
  refine isStraightAt_of_graph hp (G := G) (i := i) hO hpO (fun x hx _ j => ?_) fun j =>
    hGeq s₀ ⟨⟨hlo, hhi⟩, by constructor <;> linarith⟩ j
  obtain ⟨s, hs, rfl⟩ := hOC hx
  exact hGeq s hs j

/-- **An embedded one-manifold is straight at its interior points.** -/
theorem isStraightAt_of_isEmbeddedOneManifold [T2Space X] (hC : IsEmbeddedOneManifold C)
    (hpC : p ∈ C) (hp : (𝓡∂ 4).IsInteriorPoint p) : IsStraightAt C p := by
  obtain ⟨m, n, a, c, ha, hc, -, -, hemb, rfl⟩ := hC
  set F := Sum.elim (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2) fun p : Fin n × Circle => c p.1 p.2
  -- a piece of the parameters around a point contains the set near its image
  have hcov : ∀ (q : (Fin m × Icc (0 : ℝ) 1) ⊕ (Fin n × Circle)) (W : Set _), W ∈ 𝓝 q →
      ∃ O, IsOpen O ∧ F q ∈ O ∧ range F ∩ O ⊆ F '' W := fun q W hW => by
    obtain ⟨W', hW', hqW⟩ := mem_nhds_iff.1 hW |>.imp fun W' h => (h : W' ⊆ W ∧ IsOpen W' ∧ q ∈ W')
    refine ⟨(F '' W'ᶜ)ᶜ, (hqW.1.isClosed_compl.isCompact.image hemb.continuous).isClosed.isOpen_compl,
      fun ⟨r, hr, he⟩ => hr (hemb.injective he ▸ hqW.2), ?_⟩
    rintro _ ⟨⟨r, rfl⟩, hr⟩
    exact ⟨r, hW' (by_contra fun h => hr ⟨r, h, rfl⟩), rfl⟩
  obtain ⟨(⟨k, s₀⟩ | ⟨k, z₀⟩), rfl⟩ := hpC
  · refine isStraightAt_of_curve (γ := a k) zero_lt_one s₀.2 (ha k).1 ((ha k).2 _ s₀.2) hp
      fun S hS => ?_
    obtain ⟨V, hV, hVS⟩ := (mem_nhdsWithin_iff_exists_mem_nhds_inter).1 hS
    obtain ⟨O, hO, hpO, hOs⟩ := hcov (Sum.inl (k, s₀))
      (Sum.inl '' ({k} ×ˢ (Subtype.val ⁻¹' V)))
      (isOpenMap_inl.image_mem_nhds (prod_mem_nhds (isOpen_discrete {k} |>.mem_nhds rfl)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)))
    refine ⟨O, hO, hpO, fun x hx => ?_⟩
    obtain ⟨_, ⟨⟨k', s⟩, ⟨rfl, hs⟩, rfl⟩, rfl⟩ := hOs hx
    exact ⟨s, hVS ⟨hs, s.2⟩, rfl⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z₀
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ fun t => c k (Circle.exp t) :=
      (hc k).1.comp (contMDiff_circleExp (m := ∞))
    have hd : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun t => c k (Circle.exp t))
        (Icc (θ - 1) (θ + 1)) θ) := by
      rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        ((uniqueDiffOn_Icc (by linarith : θ - 1 < θ + 1)) θ ⟨by linarith, by linarith⟩))
        ((hγ θ).mdifferentiableAt (by simp))]
      rw [show (fun t => c k (Circle.exp t)) = c k ∘ Circle.exp from rfl,
        mfderiv_comp θ (((hc k).1 _).mdifferentiableAt (by simp))
          (Manifold.mdifferentiableAt_circleExp θ)]
      refine ((hc k).2 _).comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
      have h := (Manifold.mfderiv_circleExp_apply θ v).symm.trans hv
      exact (smul_eq_zero.1 h).resolve_right (Manifold.circleExpVelocity_ne_zero θ)
    refine isStraightAt_of_curve (γ := fun t => c k (Circle.exp t)) (a := θ - 1) (b := θ + 1)
      (by linarith) ⟨by linarith, by linarith⟩ hγ.contMDiffOn hd hp fun S hS => ?_
    have hS' : Circle.exp '' S ∈ 𝓝 (Circle.exp θ) :=
      isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds
        (by rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds (by linarith) (by linarith))] at hS)
    obtain ⟨O, hO, hpO, hOs⟩ := hcov (Sum.inr (k, Circle.exp θ))
      (Sum.inr '' ({k} ×ˢ (Circle.exp '' S)))
      (isOpenMap_inr.image_mem_nhds (prod_mem_nhds (isOpen_discrete {k} |>.mem_nhds rfl) hS'))
    refine ⟨O, hO, hpO, fun x hx => ?_⟩
    obtain ⟨_, ⟨⟨k', z⟩, ⟨rfl, hz⟩, rfl⟩, rfl⟩ := hOs hx
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨s, hs, rfl⟩

end FloerAnalysis

end
