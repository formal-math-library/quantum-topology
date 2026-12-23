/-
The ends of the surface of a balanced diagram have collars.
-/
import Canon.Lemmas.Surface.EndCollars
import Canon.Lemmas.Sutured.Decomposition.FirstStage.SutureGraph

/-!
# Collars of the surface of a balanced diagram

The graphs near the sutures give collars of the ends of the surface of a balanced diagram: at
depth `r` and angle `θ` the point at the root, with the depth scaled and the sense of the angle
chosen to keep orientation.

## Main results

* `Sutured.BalancedDiagram.SutureGraph.contDiffAt_root`: the roots are smooth off the boundary.
* `Sutured.BalancedDiagram.SutureGraph.exists_endCollars`: the collars.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.SutureGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} (G : D.SutureGraph)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The point of the graph at a depth and angle. -/
def point (i : Fin γ.numAnnuli) (w : ℝ × ℝ) : M :=
  γ.collarPoint G.collar i (w.1, w.2, G.root i w)

theorem root_periodic (i : Fin γ.numAnnuli) {r : ℝ} (hr : r ∈ Icc 0 G.depth) (θ : ℝ) (n : ℤ) :
    G.root i (r, θ + n * (2 * Real.pi)) = G.root i (r, θ) := by
  refine (G.root_iff i r hr θ _ (Ioo_subset_Icc_self (G.root_mem i r hr _))).1 ?_
  rw [← D.coordinateHeight_periodic G.collar i r θ _ n]
  exact (G.root_iff i r hr _ _ (Ioo_subset_Icc_self (G.root_mem i r hr _))).2 rfl

/-- Off the boundary the root is smooth. -/
theorem contDiffAt_root (i : Fin γ.numAnnuli) {w : ℝ × ℝ} (hw : w.1 ∈ Ioo 0 G.depth) :
    ContDiffAt ℝ ∞ (G.root i) w := by
  set H : (ℝ × ℝ) × ℝ → ℝ := fun q => D.coordinateHeight G.collar i (q.1.1, q.1.2, q.2)
  have hmem : Icc 0 G.depth ×ˢ (univ : Set ℝ) ∈ 𝓝 w :=
    prod_mem_nhds (Icc_mem_nhds hw.1 hw.2) univ_mem
  have hd : ∀ᶠ x in 𝓝 (w.1, w.2, G.root i w), x ∈ depthDomain :=
    (continuous_fst.tendsto _).eventually (Ici_mem_nhds hw.1)
  have hH : ContDiffAt ℝ ∞ (D.coordinateHeight G.collar i) (w.1, w.2, G.root i w) :=
    (D.contDiffOn_coordinateHeight G.isLocalDiffeomorph.contMDiff i).contDiffAt hd
  have hH' : ContDiffAt ℝ ∞ H (w, G.root i w) :=
    hH.comp (w, G.root i w) (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  refine MonotoneRoot.contDiffAt_of_root hH' (ne_of_gt ?_)
    ((G.continuousOn_root i).continuousAt hmem) ?_
  · have h := G.deriv_pos i w.1 (Ioo_subset_Icc_self hw) w.2 _
      (Ioo_subset_Icc_self (G.root_mem i w.1 (Ioo_subset_Icc_self hw) w.2))
    have hl : HasDerivAt (fun s : ℝ => (w, s)) ((0 : ℝ × ℝ), (1 : ℝ)) (G.root i w) :=
      (hasDerivAt_const _ w).prodMk (hasDerivAt_id _)
    have h2 : HasDerivAt (fun s : ℝ => D.coordinateHeight G.collar i (w.1, w.2, s))
        (fderiv ℝ H (w, G.root i w) (0, 1)) (G.root i w) :=
      (hH'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hl
    rwa [h2.deriv] at h
  · filter_upwards [hmem] with q hq
    exact (G.root_iff i q.1 hq.1 q.2 _
      (Ioo_subset_Icc_self (G.root_mem i q.1 hq.1 q.2))).2 rfl

theorem height_point (i : Fin γ.numAnnuli) {w : ℝ × ℝ} (hw : w.1 ∈ Icc 0 G.depth) :
    D.height (G.point i w) = 0 :=
  (G.root_iff i w.1 hw w.2 _ (Ioo_subset_Icc_self (G.root_mem i w.1 hw w.2))).2 rfl

theorem isInteriorPoint_point (i : Fin γ.numAnnuli) {w : ℝ × ℝ} (hw : 0 < w.1) :
    (𝓡∂ 3).IsInteriorPoint (G.point i w) :=
  G.isInteriorPoint _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg hw.le]; exact hw)

theorem point_mem_range (i : Fin γ.numAnnuli) {w : ℝ × ℝ} (hw : w.1 ∈ Ioc 0 G.depth) :
    G.point i w ∈ range D.inclusion := by
  rw [D.range_inclusion]
  exact ⟨G.isInteriorPoint_point i hw.1, G.height_point i (Ioc_subset_Icc_self hw)⟩

/-- Two points of the graphs are equal when depth and angle agree. -/
theorem point_eq_iff {i j : Fin γ.numAnnuli} {v w : ℝ × ℝ} (hv : v.1 ∈ Icc 0 G.depth)
    (hw : w.1 ∈ Icc 0 G.depth) :
    G.point i v = G.point j w ↔ i = j ∧ v.1 = w.1 ∧ Circle.exp v.2 = Circle.exp w.2 := by
  rw [point, point, γ.collarPoint_eq_iff G.isOpenEmbedding.injective hv.1 hw.1]
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hij, hr, he⟩ => ⟨hij, hr, he, ?_⟩⟩
  subst hij
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  rw [show v = (w.1, w.2 + n * (2 * Real.pi)) from Prod.ext hr hn, G.root_periodic i hw]

/-- The graphs as maps of the plane into the surface. -/
def lift [Nonempty D.Surface] (i : Fin γ.numAnnuli) (z : ℂ) : D.Surface :=
  Function.invFun D.inclusion (G.point i (z.re, z.im))

variable [Nonempty D.Surface]

theorem inclusion_lift (i : Fin γ.numAnnuli) {z : ℂ} (hz : z.re ∈ Ioc 0 G.depth) :
    D.inclusion (G.lift i z) = G.point i (z.re, z.im) :=
  Function.invFun_eq (G.point_mem_range i (w := (z.re, z.im)) hz)

omit [Nonempty D.Surface] in
theorem contMDiffAt_point (i : Fin γ.numAnnuli) {z : ℂ} (hz : z.re ∈ Ioo 0 G.depth) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (fun w : ℂ => G.point i (w.re, w.im)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (w.re, w.im, G.root i (w.re, w.im))) z :=
    Complex.reCLM.contDiff.contDiffAt.prodMk (Complex.imCLM.contDiff.contDiffAt.prodMk
      ((G.contDiffAt_root i (w := (z.re, z.im)) hz).comp z
        (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff).contDiffAt))
  exact ((γ.contMDiffOn_collarPoint G.isLocalDiffeomorph.contMDiff i).contMDiffAt
    ((continuous_fst.tendsto _).eventually (Ici_mem_nhds hz.1))).comp z h1.contMDiffAt

theorem contMDiffAt_lift (i : Fin γ.numAnnuli) {z : ℂ} (hz : z.re ∈ Ioo 0 G.depth) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (G.lift i) z := by
  set U : TopologicalSpace.Opens ℂ :=
    ⟨{w | w.re ∈ Ioo 0 G.depth}, isOpen_Ioo.preimage Complex.continuous_re⟩
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun w : U => G.lift i w := by
    refine D.contMDiff_of_comp_inclusion ?_
    have h' : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ fun w : U => G.point i (w.1.re, w.1.im) := fun w =>
      (G.contMDiffAt_point i w.2).comp w (contMDiff_subtype_val w)
    exact h'.congr fun w =>
      G.inclusion_lift i ⟨w.2.1, w.2.2.le⟩
  exact contMDiffAt_subtype_iff.1 (h ⟨z, hz⟩)

/-- The differential of a graph in the surface is injective. -/
theorem det_lift_ne_zero (i : Fin γ.numAnnuli) {z : ℂ} (hz : z.re ∈ Ioo 0 G.depth) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.lift i) z : ℂ →L[ℝ] ℂ).det ≠ 0 := by
  obtain ⟨L, hL, hLe⟩ := γ.exists_leftInverse_collarPoint G.isLocalDiffeomorph i
    (z.re, z.im, G.root i (z.re, z.im)) hz.1
  set Φ : ℂ → ℝ × ℝ × ℝ := fun w => (w.re, w.im, G.root i (w.re, w.im))
  have hpair : ContDiff ℝ ∞ fun w : ℂ => (w.re, w.im) :=
    Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
  have hΦc : ContinuousAt Φ z := Complex.continuous_re.continuousAt.prodMk
    (Complex.continuous_im.continuousAt.prodMk
      (((G.contDiffAt_root i (w := (z.re, z.im)) hz).comp z hpair.contDiffAt).continuousAt))
  set π : ℝ × ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) + (x.2.1 : ℂ) * Complex.I
  have hπ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ π :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        contDiff_const)).contMDiff
  set Λ : M → ℂ := π ∘ L
  have hΛ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ Λ (D.inclusion (G.lift i z)) := by
    rw [G.inclusion_lift i ⟨hz.1, hz.2.le⟩]
    exact (hπ _).comp _ hL
  have hev : (Λ ∘ D.inclusion) ∘ G.lift i =ᶠ[𝓝 z] id := by
    filter_upwards [hΦc.eventually hLe,
      (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw hwd
    show π (L (D.inclusion (G.lift i w))) = w
    rw [G.inclusion_lift i ⟨hwd.1, hwd.2.le⟩]
    exact (congrArg π hw).trans (Complex.re_add_im w)
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Λ ∘ D.inclusion) (G.lift i z) :=
    (hΛ.comp _ (D.contMDiff _)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.lift i) z :=
    (G.contMDiffAt_lift i hz).mdifferentiableAt (by simp)
  intro h0
  have h := FloerAnalysis.det_mfderiv_comp hg hf
  rw [hev.mfderiv_eq, mfderiv_id, h0, mul_zero] at h
  exact one_ne_zero ((by simp [ContinuousLinearMap.det] :
    (ContinuousLinearMap.id ℝ ℂ).det = 1).symm.trans h)

/-- **The collars.**  In them the surface is the graphs, with depth and angle scaled. -/
theorem exists_endCollars : ∃ (C : Surface.EndCollars D.Surface (Fin γ.numAnnuli))
    (σ : Fin γ.numAnnuli → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, ∀ z ∈ Surface.collarStrip,
        D.inclusion (C.map i z) = G.point i (G.depth * z.re, σ i * z.im) := by
  classical
  set T : ℝ → ℂ → ℂ := fun s z =>
    ((G.depth * z.re : ℝ) : ℂ) + ((s * z.im : ℝ) : ℂ) * Complex.I
  have hTre : ∀ s z, (T s z).re = G.depth * z.re := fun s z => by simp [T]
  have hTim : ∀ s z, (T s z).im = s * z.im := fun s z => by simp [T]
  have hdep : ∀ {z : ℂ}, z ∈ Surface.collarStrip → G.depth * z.re ∈ Ioo 0 G.depth := fun hz =>
    ⟨mul_pos G.depth_pos hz.1, mul_lt_of_lt_one_right G.depth_pos hz.2⟩
  have hT : ∀ s, ContDiff ℝ ∞ (T s) := fun s =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul
        contDiff_const)
  have hdT : ∀ s z, (fderiv ℝ (T s) z).det = G.depth * s := fun s z => by
    have he : T s = ⇑((G.depth • Complex.reCLM).smulRight (1 : ℂ) +
        (s • Complex.imCLM).smulRight Complex.I) := funext fun w => by simp [T]
    rw [he, ContinuousLinearMap.fderiv]
    show LinearMap.det _ = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
  have hs : ∀ s i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (G.lift i ∘ T s) Surface.collarStrip :=
    fun s i z hz => ((G.contMDiffAt_lift i (by rw [hTre]; exact hdep hz)).comp z
      (hT s).contMDiff.contMDiffAt).contMDiffWithinAt
  have hdet : ∀ s i, ∀ z ∈ Surface.collarStrip,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.lift i ∘ T s) z : ℂ →L[ℝ] ℂ).det =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.lift i) (T s z) : ℂ →L[ℝ] ℂ).det * (G.depth * s) := by
    intro s i z hz
    rw [FloerAnalysis.det_mfderiv_comp
      ((G.contMDiffAt_lift i (by rw [hTre]; exact hdep hz)).mdifferentiableAt (by simp))
      ((hT s).contMDiff.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    congr 1
    exact hdT s z
  -- the sense of the angle
  have hsense : ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ Surface.collarStrip,
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.lift i ∘ T s) z : ℂ →L[ℝ] ℂ).det := by
    intro i
    set d : ℝ → ℂ → ℝ := fun s z =>
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.lift i ∘ T s) z : ℂ →L[ℝ] ℂ).det with hd
    have hev : ∀ s, IsOpen (Surface.collarStrip ∩ {z | 0 < d s z}) := fun s => by
      refine isOpen_iff_mem_nhds.2 fun z hz => inter_mem (Surface.isOpen_collarStrip.mem_nhds hz.1) ?_
      exact FloerAnalysis.eventually_det_mfderiv_pos
        (eventually_of_mem (Surface.isOpen_collarStrip.mem_nhds hz.1) fun y hy =>
          (hs s i).contMDiffAt (Surface.isOpen_collarStrip.mem_nhds hy)) hz.2
    set A := Surface.collarStrip ∩ {z | 0 < d 1 z}
    have hB : IsOpen (Surface.collarStrip ∩ {z : ℂ | (starRingEnd ℂ) z ∈ Surface.collarStrip ∧
        0 < d (-1) ((starRingEnd ℂ) z)}) :=
      Surface.isOpen_collarStrip.inter ((hev (-1)).preimage Complex.continuous_conj)
    set B := Surface.collarStrip ∩ {z : ℂ | (starRingEnd ℂ) z ∈ Surface.collarStrip ∧
        0 < d (-1) ((starRingEnd ℂ) z)}
    have hcs : ∀ {z : ℂ}, z ∈ Surface.collarStrip → (starRingEnd ℂ) z ∈ Surface.collarStrip := fun {z} hz => by
      simpa [Surface.collarStrip] using hz
    have hTc : ∀ z, T (-1) ((starRingEnd ℂ) z) = T 1 z := fun z => by simp [T]
    have hopp : ∀ z ∈ Surface.collarStrip, d (-1) ((starRingEnd ℂ) z) = -d 1 z := fun z hz => by
      simp only [hd]
      rw [hdet _ i _ (hcs hz), hdet _ i _ hz, hTc]
      ring
    have hne : ∀ z ∈ Surface.collarStrip, d 1 z ≠ 0 := fun z hz => by
      simp only [hd]
      rw [hdet _ i z hz]
      exact mul_ne_zero (G.det_lift_ne_zero i (by rw [hTre]; exact hdep hz))
        (by simp [G.depth_pos.ne'])
    have hconn : IsPreconnected Surface.collarStrip :=
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected
    have hcover : Surface.collarStrip ⊆ A ∪ B := fun z hz => by
      rcases (hne z hz).lt_or_gt with h | h
      · exact .inr ⟨hz, hcs hz, by rw [hopp z hz]; linarith⟩
      · exact .inl ⟨hz, h⟩
    have hdis : Disjoint A B := disjoint_left.2 fun z hA hB => by
      have h1 : 0 < d 1 z := hA.2
      have h2 := hB.2.2
      rw [hopp z hA.1] at h2
      linarith
    rcases (isPreconnected_iff_subset_of_disjoint.1 hconn A B (hev 1) hB hcover
      (by rw [disjoint_iff_inter_eq_empty.1 hdis, inter_empty])) with h | h
    · exact ⟨1, .inl rfl, fun z hz => (h hz).2⟩
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      have h' := (h (hcs hz)).2.2
      rwa [Complex.conj_conj] at h'
  choose σ hσ hσd using hsense
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> simp [h]
  have hmap : ∀ i, ∀ z ∈ Surface.collarStrip,
      D.inclusion (G.lift i (T (σ i) z)) = G.point i (G.depth * z.re, σ i * z.im) := fun i z hz => by
    rw [G.inclusion_lift i (by rw [hTre]; exact Ioo_subset_Ioc_self (hdep hz)), hTre, hTim]
  have hexp : ∀ i (a b : ℝ), Circle.exp (σ i * a) = Circle.exp (σ i * b) ↔
      Circle.exp a = Circle.exp b := fun i a b => by
    rcases hσ i with h | h <;> simp [h, Circle.exp_neg]
  -- the boxes around the sutures
  set W : ℝ → Set M := fun b => G.collar '' ({t | Manifold.halfLineCoord t < b} ×ˢ
    ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Ioo (-G.width) G.width))
  have hWo : ∀ b, IsOpen (W b) := fun b => G.isOpenEmbedding.isOpenMap _
    ((isOpen_lt Manifold.continuous_halfLineCoord continuous_const).prod (isOpen_iUnion fun i =>
      (γ.isLocalDiffeomorph_collarToBoundary i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)))
  have hW : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ p, D.inclusion p ∈ W (a * G.depth) ↔
      ∃ i z, z.re ∈ Ioo 0 a ∧ G.lift i (T (σ i) z) = p := by
    intro a ha p
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, he⟩
      obtain ⟨i, ⟨z, u⟩, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      set r := Manifold.halfLineCoord t
      have hr0 : 0 ≤ r := Manifold.halfLineCoord_nonneg t
      have hr : r ∈ Icc 0 G.depth :=
        ⟨hr0, (le_of_lt ht).trans (mul_le_of_le_one_left G.depth_pos.le ha.2)⟩
      have hcp : γ.collarPoint G.collar i (r, θ, u) = D.inclusion p := by
        rw [← he]
        simp [SuturedManifold.collarPoint, r, Manifold.halfLineMk_coord]
      obtain ⟨hpi, hph⟩ := D.range_inclusion.subset ⟨p, rfl⟩
      have hroot : u = G.root i (r, θ) := (G.root_iff i r hr θ u (Ioo_subset_Icc_self hu)).1 (by
        show D.height _ = 0
        rw [hcp]; exact hph)
      have hrpos : 0 < r := by
        refine hr0.lt_of_ne fun h0 => ?_
        rw [← h0, γ.collarPoint_zero G.collar_zero] at hcp
        exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hpi
          (hcp ▸ γ.collar_subset i (mem_range_self _))
      refine ⟨i, ((r / G.depth : ℝ) : ℂ) + ((σ i * θ : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · simp; exact div_pos hrpos G.depth_pos
      · simp; exact (div_lt_iff₀ G.depth_pos).2 ht
      · refine D.isEmbedding.injective ?_
        rw [hmap i _ ⟨by simp; exact div_pos hrpos G.depth_pos, by
          simp; exact ((div_lt_iff₀ G.depth_pos).2 ht).trans_le ha.2⟩, ← hcp, hroot]
        rcases hσ i with h | h <;> simp [point, h, mul_div_cancel₀ _ G.depth_pos.ne']
    · rintro ⟨i, z, hz, rfl⟩
      have hz' : z ∈ Surface.collarStrip := ⟨hz.1, hz.2.trans_le ha.2⟩
      rw [hmap i z hz']
      refine mem_image_of_mem _ ⟨?_, mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨mem_univ _,
        G.root_mem i _ (Ioo_subset_Icc_self (hdep hz')) _⟩⟩⟩
      show Manifold.halfLineCoord (Manifold.halfLineMk (G.depth * z.re)) < a * G.depth
      rw [Manifold.halfLineCoord_mk_of_nonneg (hdep hz').1.le, mul_comm a]
      exact mul_lt_mul_of_pos_left hz.2 G.depth_pos
  refine ⟨{
    map := fun i => G.lift i ∘ T (σ i)
    eq_iff := fun i j z hz w hw => ?_
    contMDiffOn := fun i => hs (σ i) i
    det_pos := hσd
    isCompact_compl := fun a ha => ?_
    exists_disjoint := fun K hK => ?_ }, σ, hσ, hmap⟩
  · rw [← D.isEmbedding.injective.eq_iff]
    show D.inclusion (G.lift i (T (σ i) z)) = D.inclusion (G.lift j (T (σ j) w)) ↔ _
    rw [hmap i z hz, hmap j w hw, G.point_eq_iff (Ioo_subset_Icc_self (hdep hz))
      (Ioo_subset_Icc_self (hdep hw))]
    refine and_congr_right fun hij => and_congr (mul_right_inj' G.depth_pos.ne') ?_
    subst hij
    exact hexp i _ _
  · have hcl : IsCompact (D.height ⁻¹' {0} \ W (a * G.depth)) :=
      (isClosed_singleton.preimage D.isGradientLike.2.1.continuous).isCompact.diff (hWo _)
    have hsub : D.height ⁻¹' {0} \ W (a * G.depth) ⊆ range D.inclusion := by
      rintro q ⟨hq, hqW⟩
      rw [D.range_inclusion]
      refine ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).2 fun hb => hqW ?_, hq⟩
      obtain ⟨i, z, rfl⟩ := D.exists_eq_suture_of_height_eq_zero hb hq
      refine ⟨(Manifold.halfLineMk 0, γ.collarToBoundary i (z, 0)),
        ⟨?_, mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨mem_univ _, by simp [G.width_pos]⟩⟩⟩,
        G.collar_zero _⟩
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) < a * G.depth
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact mul_pos ha.1 G.depth_pos
    refine (congrArg IsCompact (Set.ext fun p => ?_)).mpr
      (D.isEmbedding.isInducing.isCompact_preimage' hcl hsub)
    have h := hW a ha p
    constructor
    · exact fun hp => ⟨(D.range_inclusion.subset ⟨p, rfl⟩).2, fun hpW => hp <| by
        obtain ⟨i, z, hz, he⟩ := h.1 hpW
        exact mem_iUnion.2 ⟨i, z, hz, he⟩⟩
    · intro hp hmem
      obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 hmem
      exact hp.2 (h.2 ⟨i, z, hz, he⟩)
  · set Tc : ℕ → Set M := fun n => ⋃ i, γ.collarPoint G.collar i ''
      (Icc 0 (G.depth / (n + 1)) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (-G.width) G.width)
    have hTcc : ∀ n, IsCompact (Tc n) := fun n => isCompact_iUnion fun i =>
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
        ((γ.contMDiffOn_collarPoint G.isLocalDiffeomorph.contMDiff i).continuousOn.mono
          fun x hx => hx.1.1))
    have hle : ∀ {n m : ℕ}, n ≤ m → G.depth / ((m : ℝ) + 1) ≤ G.depth / ((n : ℝ) + 1) := fun h =>
      div_le_div_of_nonneg_left G.depth_pos.le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
    have hanti : Antitone Tc := fun n m hnm => iUnion_mono fun i => image_mono
      (prod_mono (Icc_subset_Icc_right (hle hnm)) subset_rfl)
    obtain ⟨n, hn⟩ : ∃ n, Disjoint (D.inclusion '' K) (Tc n) := by
      by_contra! hne
      obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => D.inclusion '' K ∩ Tc n) (fun n => inter_subset_inter_right _ (hanti n.le_succ))
        (fun n => not_disjoint_iff_nonempty_inter.1 (hne n))
        ((hK.image D.isEmbedding.continuous).inter_right (hTcc 0).isClosed)
        (fun n => ((hK.image D.isEmbedding.continuous).inter_right (hTcc n).isClosed).isClosed)
      rw [mem_iInter] at hq
      obtain ⟨p, -, rfl⟩ := (hq 0).1
      obtain ⟨i, ⟨r, θ, t⟩, ⟨⟨hr0, -⟩, -⟩, he⟩ := mem_iUnion.1 (hq 0).2
      have hr : ∀ n : ℕ, r ≤ G.depth / (n + 1) := fun n => by
        obtain ⟨j, ⟨r', θ', t'⟩, ⟨⟨hr0', hr'⟩, -⟩, he'⟩ := mem_iUnion.1 (hq n).2
        have h := ((γ.collarPoint_eq_iff G.isOpenEmbedding.injective hr0 hr0').1
          (he.trans he'.symm)).2.1
        simp only at h hr' ⊢
        linarith
      have hr0' : r = 0 := by
        refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) hr0
        obtain ⟨k, hk⟩ := exists_nat_gt (G.depth / e)
        refine (hr k).trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
        rw [div_lt_iff₀ he] at hk
        nlinarith
      rw [hr0', γ.collarPoint_zero G.collar_zero] at he
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (D.range_inclusion.subset ⟨p, rfl⟩).1 (he ▸ γ.collar_subset i (mem_range_self _))
    refine ⟨1 / (n + 2), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩,
      disjoint_left.2 fun p hp hpK => disjoint_left.1 hn ⟨p, hpK, rfl⟩ ?_⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
    have hz' : z ∈ Surface.collarStrip := ⟨hz.1, hz.2.trans_le (by
      rw [div_le_one (by positivity)]; linarith)⟩
    have hin := Ioo_subset_Icc_self (hdep hz')
    show D.inclusion (G.lift i (T (σ i) z)) ∈ Tc n
    rw [hmap i z hz']
    set θ := σ i * z.im
    set k := ⌊θ / (2 * Real.pi)⌋
    have hn1 := Int.floor_le (θ / (2 * Real.pi))
    have hn2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hn1
    rw [div_lt_iff₀ Real.two_pi_pos] at hn2
    refine mem_iUnion.2 ⟨i, (G.depth * z.re, θ + ((-k : ℤ) : ℝ) * (2 * Real.pi),
      G.root i (G.depth * z.re, θ)), ⟨⟨hin.1, ?_⟩, ⟨?_, ?_⟩,
        Ioo_subset_Icc_self (G.root_mem i _ hin θ)⟩, ?_⟩
    · calc G.depth * z.re ≤ G.depth * (1 / (n + 2)) :=
            mul_le_mul_of_nonneg_left hz.2.le G.depth_pos.le
        _ ≤ G.depth / (n + 1) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left G.depth_pos.le (by positivity) (by linarith)
    · push_cast; linarith
    · push_cast; linarith
    · exact (γ.collarPoint_eq_iff G.isOpenEmbedding.injective hin.1 hin.1).2
        ⟨rfl, rfl, Circle.exp_eq_exp.2 ⟨-k, rfl⟩, rfl⟩

end Sutured.BalancedDiagram.SutureGraph
