/-
One step of a motion of a ribbon diagram over a surface: a motion inside a small ball.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceIsotopic
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# A motion of a diagram inside a ball

Let `K v`, `v ∈ ℝ`, be a smooth family of maps of `M × ℝ`, defined on an open set `V` that
contains a diagram `S`, injective there with invertible differentials, that changes with `v` only
at the points of a compact set `L ⊆ V`, where `K 0` takes its values inside a 3-ball. Then a
diagram with the figure of `S` moved by `K 0` is isotopic to one with the figure of `S` moved by
`K 1`: the isotopy is `K v` after the inverse of `K 0`, extended by the identity.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isotopicB_of_local_motion`: the step.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The map `Θ` after the inverse of the map `Ξ` on `V`, extended by the identity. -/
def relativeMap {α β : Type*} (Ξ Θ : α → β) (V : Set α) (y : β) : β :=
  open Classical in
  if h : ∃ x ∈ V, Ξ x = y then Θ h.choose else y

/-- The relative map carries the image of a point under the first map to its image under the
second. -/
theorem relativeMap_apply {α β : Type*} {Ξ Θ : α → β} {V : Set α} (hinj : InjOn Ξ V)
    {x : α} (hx : x ∈ V) : relativeMap Ξ Θ V (Ξ x) = Θ x := by
  have h : ∃ x' ∈ V, Ξ x' = Ξ x := ⟨x, hx, rfl⟩
  unfold relativeMap
  rw [dif_pos h, hinj h.choose_spec.1 hx h.choose_spec.2]

/-- Where the two maps agree off a set, the relative map fixes the points off its image. -/
theorem relativeMap_eq_self {α β : Type*} {Ξ Θ : α → β} {V L : Set α}
    (heq : ∀ x ∈ V, x ∉ L → Θ x = Ξ x) {y : β} (hy : y ∉ Ξ '' L) :
    relativeMap Ξ Θ V y = y := by
  unfold relativeMap
  split_ifs with h
  · obtain ⟨hxV, hxy⟩ := h.choose_spec
    rw [heq _ hxV fun hL => hy ⟨_, hL, hxy⟩]
    exact hxy
  · rfl

/-- For an injective local diffeomorphism `Ξ` on an open set the image is open, and the maps of a
smooth family after the inverse of `Ξ` form a smooth family there. -/
theorem isOpen_image_and_contMDiffOn_relativeMap {Ξ : M × ℝ → N × ℝ} {K : ℝ → M × ℝ → N × ℝ}
    {V : Set (M × ℝ)} (hV : IsOpen V)
    (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => K z.1 z.2) (univ ×ˢ V))
    (hinj : InjOn Ξ V)
    (hloc : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Ξ x) :
    IsOpen (Ξ '' V) ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × N × ℝ => relativeMap Ξ (K z.1) V z.2)
      (univ ×ˢ (Ξ '' V)) := by
  have key : ∀ x₀ ∈ V, ∃ O : Set (N × ℝ), IsOpen O ∧ Ξ x₀ ∈ O ∧ O ⊆ Ξ '' V ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × N × ℝ => relativeMap Ξ (K z.1) V z.2) (univ ×ˢ O) := by
    intro x₀ hx₀
    have h := hloc x₀ hx₀
    set O : Set (N × ℝ) := h.localInverse.source ∩ h.localInverse ⁻¹' V with hO
    have hOo : IsOpen O :=
      h.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage h.localInverse_open_source hV
    refine ⟨O, hOo, ⟨h.localInverse_mem_source, ?_⟩,
      fun y hy => ⟨h.localInverse y, hy.2, h.localInverse_right_inv hy.1⟩, ?_⟩
    · show h.localInverse (Ξ x₀) ∈ V
      rw [h.localInverse_left_inv h.localInverse_mem_target]
      exact hx₀
    · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
          (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
          (fun w : ℝ × N × ℝ => ((w.1, h.localInverse w.2) : ℝ × M × ℝ)) (univ ×ˢ O) :=
        contMDiffOn_fst.prodMk
          (h.contmdiffOn_localInverse.comp contMDiffOn_snd fun w hw => hw.2.1)
      refine (hK.comp h1 fun w hw => ⟨mem_univ _, hw.2.2⟩).congr fun w hw => ?_
      show relativeMap Ξ (K w.1) V w.2 = K w.1 (h.localInverse w.2)
      conv_lhs => rw [← h.localInverse_right_inv hw.2.1]
      exact relativeMap_apply hinj hw.2.2
  refine ⟨isOpen_iff_forall_mem_open.2 ?_, ?_⟩
  · rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨O, hOo, hxO, hOV, -⟩ := key x₀ hx₀
    exact ⟨O, hOV, hOo, hxO⟩
  · rintro z ⟨-, ⟨x₀, hx₀, hz⟩⟩
    obtain ⟨O, hOo, hxO, -, hsm⟩ := key x₀ hx₀
    exact (hsm.contMDiffAt ((isOpen_univ.prod hOo).mem_nhds
      ⟨mem_univ _, hz ▸ hxO⟩)).contMDiffWithinAt

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The relative maps of a smooth family, for an injective local diffeomorphism at the start and
a compact set of change, form a smooth family. -/
theorem contMDiff_relativeMap {K : ℝ → M × ℝ → M × ℝ} {V L : Set (M × ℝ)} (hV : IsOpen V)
    (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => K z.1 z.2) (univ ×ˢ V))
    (hinj : InjOn (K 0) V)
    (hloc : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (K 0) x)
    (hL : IsCompact L) (hLV : L ⊆ V) (heq : ∀ v, ∀ x ∈ V, x ∉ L → K v x = K 0 x) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => relativeMap (K 0) (K z.1) V z.2) := by
  have hc : IsClosed (K 0 '' L) :=
    (hL.image_of_continuousOn fun x hx =>
      (hloc x (hLV hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  intro z
  by_cases hz : z.2 ∈ K 0 '' L
  · obtain ⟨hopen, hsm⟩ := isOpen_image_and_contMDiffOn_relativeMap hV hK hinj hloc
    exact hsm.contMDiffAt ((isOpen_univ.prod hopen).mem_nhds ⟨mem_univ _, image_mono hLV hz⟩)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hc.isOpen_compl.preimage continuous_snd).mem_nhds hz] with w hw
    exact relativeMap_eq_self (heq w.1) hw

variable {C : Type u} [Category.{v} C]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M] in
/-- Maps that agree near the points of a figure, and on the squares of the figure, give the same
image. -/
theorem SurfaceFigure.mapSpace_congr {Θ Θ' : M × ℝ → M × ℝ} (T : SurfaceFigure M C)
    (h₁ : ∀ z ∈ T.1, Θ =ᶠ[𝓝 z.1] Θ') (h₂ : ∀ w ∈ T.2, ∀ q, Θ (w.1 q) = Θ' (w.1 q)) :
    T.mapSpace Θ = T.mapSpace Θ' :=
  T.across_congr h₁ h₂

variable [MonoidalCategory C] [RightRigidCategory C] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

omit [T2Space M] in
/-- The points of the figure of a diagram are points of the diagram. -/
theorem fst_mem_support_of_mem_figure (S : SurfaceDiagram U A B)
    {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ S.figure.1) : z.1 ∈ S.support := by
  rw [support_eq_figure]
  exact Or.inl ⟨z, hz, rfl⟩

omit [T2Space M] in
/-- The points of the squares of the figure of a diagram are points of the diagram. -/
theorem apply_mem_support_of_mem_figure (S : SurfaceDiagram U A B)
    {w : (unitSquare → M × ℝ) × Arrow C} (hw : w ∈ S.figure.2) (q : unitSquare) :
    w.1 q ∈ S.support := by
  rw [support_eq_figure]
  exact Or.inr (mem_biUnion hw (mem_range_self q))

omit [T2Space M] in
/-- Maps that agree near the points of a diagram give the same image of its figure. -/
theorem mapSpace_figure_congr (S : SurfaceDiagram U A B) {Θ Θ' : M × ℝ → M × ℝ}
    (h : ∀ x ∈ S.support, Θ =ᶠ[𝓝 x] Θ') : S.figure.mapSpace Θ = S.figure.mapSpace Θ' :=
  SurfaceFigure.mapSpace_congr _ (fun _ hz => h _ (S.fst_mem_support_of_mem_figure hz))
    fun _ hw q => (h _ (S.apply_mem_support_of_mem_figure hw q)).self_of_nhds

/-- **A motion inside a ball.** Let `K v` be a smooth family of maps of `M × ℝ` on an open set
`V` around the diagram `S`, which changes with `v` only on a compact set `L ⊆ V` whose image
under `K 0` lies inside a 3-ball over the closure of `U` at heights in `[0, 1]`, with `K 0`
injective on `V` and a local diffeomorphism there. Suppose that for `v ∈ [0, 1]` the map `K v` is
injective on the points of `S`, keeps the orientation there, keeps the coupons upward, keeps the
points over `U` at heights in `(0, 1)` there, and is the identity near the points of the bottom
and top. Then a diagram whose figure is that of `S` moved by `K 0` is isotopic to one whose
figure is that of `S` moved by `K 1`. -/
theorem exists_isotopicB_of_local_motion (S : SurfaceDiagram U A B)
    {K : ℝ → M × ℝ → M × ℝ} {V L : Set (M × ℝ)} (hV : IsOpen V) (hSV : S.support ⊆ V)
    (hK : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => K z.1 z.2) (univ ×ˢ V))
    (hinj : InjOn (K 0) V)
    (hloc : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (K 0) x)
    (hL : IsCompact L) (hLV : L ⊆ V) (heq : ∀ v, ∀ x ∈ V, x ∉ L → K v x = K 0 x)
    {ball : Set (M × ℝ)}
    (hball : Nonempty (ball ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hballU : ball ⊆ closure (U : Set M) ×ˢ Icc (0 : ℝ) 1) (hLball : K 0 '' L ⊆ interior ball)
    (hinjS : ∀ v ∈ Icc (0 : ℝ) 1, InjOn (K v) S.support)
    (hdet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, 0 < det3 (spaceMapDeriv (K v) x (1, 0, 0))
      (spaceMapDeriv (K v) x (0, 1, 0)) (spaceMapDeriv (K v) x (0, 0, 1)))
    (hup : ∀ v ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (K v) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2)
    (hin : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, (K 0 x).1 ∈ U → (K 0 x).2 ∈ Ioo (0 : ℝ) 1 →
      (K v x).1 ∈ U ∧ (K v x).2 ∈ Ioo (0 : ℝ) 1)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((a.1.proj, level top) : M × ℝ), ∀ v, K v x = x)
    (E : SurfaceDiagram U A B) (hE : E.figure = S.figure.mapSpace (K 0)) :
    ∃ E' : SurfaceDiagram U A B, E.IsotopicB E' ∧ E'.figure = S.figure.mapSpace (K 1) := by
  set H : ℝ → M × ℝ → M × ℝ := fun v => relativeMap (K 0) (K v) V with hH
  have hHsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => H z.1 z.2) :=
    contMDiff_relativeMap hV hK hinj hloc hL hLV heq
  have hHv : ∀ v, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H v) :=
    fun v => hHsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hHapp : ∀ v, ∀ x ∈ V, H v (K 0 x) = K v x := fun v x hx => relativeMap_apply hinj hx
  have hderiv : ∀ v, ∀ x ∈ V, ∀ w,
      spaceMapDeriv (H v) (K 0 x) (spaceMapDeriv (K 0) x w) = spaceMapDeriv (K v) x w := by
    intro v x hx w
    rw [← spaceMapDeriv_comp ((hHv v).mdifferentiableAt (by simp))
      ((hloc x hx).contMDiffAt.mdifferentiableAt (by simp))]
    exact spaceMapDeriv_congr ((hV.eventually_mem hx).mono fun y hy => hHapp v y hy) w
  have hsupp : E.support = K 0 '' S.support := by
    rw [E.support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
  have hHinj : ∀ v ∈ Icc (0 : ℝ) 1, InjOn (H v) E.support := by
    intro v hv y hy y' hy' h
    rw [hsupp] at hy hy'
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', rfl⟩ := hy'
    rw [hHapp v x (hSV hx), hHapp v x' (hSV hx')] at h
    rw [hinjS v hv hx hx' h]
  have hHdet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.support,
      0 < det3 (spaceMapDeriv (H v) y (1, 0, 0)) (spaceMapDeriv (H v) y (0, 1, 0))
        (spaceMapDeriv (H v) y (0, 0, 1)) := by
    intro v hv y hy
    rw [hsupp] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h1 := hdet v hv x hx
    rw [← hderiv v x (hSV hx), ← hderiv v x (hSV hx), ← hderiv v x (hSV hx)] at h1
    simp only [← spaceMapCLM_apply] at h1 ⊢
    rw [det3_map (spaceMapCLM (H v) (K 0 x))] at h1
    exact pos_of_mul_pos_left h1 (hdet 0 ⟨le_rfl, zero_le_one⟩ x hx).le
  have hHup : ∀ v ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (H v) (E.plaque c q) (spaceDeriv (E.plaque c) q (0, 1))).2.2 := by
    intro v hv c q hq
    have hw : (unitSquare.domRestrict (E.plaque c), Arrow.mk (E.colouring.coupon c)) ∈
        (S.figure.mapSpace (K 0)).2 := hE ▸ mem_range_self c
    obtain ⟨_, ⟨c', rfl⟩, hc'⟩ := hw
    have heqc : ∀ y ∈ unitSquare, E.plaque c y = K 0 (S.plaque c' y) := fun y hy =>
      (congrArg (fun w => w.1 ⟨y, hy⟩) hc').symm
    have hqS : S.plaque c' q ∈ S.support := Or.inr (mem_iUnion.2 ⟨c', q, hq, rfl⟩)
    have hd := (hloc _ (hSV hqS)).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
    rw [heqc q hq, spaceDeriv_eq_spaceMapDeriv_of_eqOn hq heqc
      ((S.plaque_contMDiff c').1.mdifferentiableAt (by simp))
      ((S.plaque_contMDiff c').2.differentiable (by simp) q)
      ((E.plaque_contMDiff c).1.mdifferentiableAt (by simp))
      ((E.plaque_contMDiff c).2.differentiable (by simp) q) hd.fst hd.snd,
      hderiv v _ (hSV hqS)]
    exact hup v hv c' q hq
  have hHin : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.support, y.1 ∈ U → y.2 ∈ Ioo (0 : ℝ) 1 →
      (H v y).1 ∈ U ∧ (H v y).2 ∈ Ioo (0 : ℝ) 1 := by
    intro v hv y hy h1 h2
    rw [hsupp] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hHapp v x (hSV hx)]
    exact hin v hv x hx h1 h2
  have hHface : ∀ v, ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ y in 𝓝 ((a.1.proj, level top) : M × ℝ), H v y = y := by
    intro v top a ha
    obtain ⟨b, -, hb⟩ := S.boundary_covered top a ha
    have hmem : ((a.1.proj, level top) : M × ℝ) ∈ V :=
      hSV (Or.inl (mem_iUnion.2 ⟨b.1, level b.2, level_mem_Icc _, hb⟩))
    filter_upwards [hface top a ha, hV.mem_nhds hmem] with y hy hyV
    conv_lhs => rw [← hy 0]
    rw [hHapp v y hyV, hy v]
  have hinjD : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ E.support, Injective (spaceMapDeriv (H v) y) :=
    fun v hv y hy => injective_of_det3_pos (spaceMapCLM (H v) y) (hHdet v hv y hy)
  have hplq : ∀ (c : Fin E.graph.coupons) (q : ℝ × ℝ), q ∈ unitSquare →
      E.plaque c q ∈ E.support := fun c q hq => Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  set T : ∀ v ∈ Icc (0 : ℝ) 1, SurfaceDiagram U A B := fun v hv =>
    E.mapSpace (hHv v) (hHinj v hv) (hHin v hv) (hHface v) (hinjD v hv)
      (fun c q hq => hHdet v hv _ (hplq c q hq)) (hHup v hv) with hT
  have hfigT : ∀ v (hv : v ∈ Icc (0 : ℝ) 1), (T v hv).figure = E.figure.mapSpace (H v) :=
    fun v hv => figure_mapSpace _ _ _ _ _ _ _ _
  refine ⟨T 1 ⟨zero_le_one, le_rfl⟩, ⟨H, hHsm, fun y => ?_, ⟨ball, hball, hballU, ?_⟩,
    fun v hv => ⟨hHinj v hv, T v hv, hfigT v hv⟩, congrArg _ (hfigT 1 ⟨zero_le_one, le_rfl⟩)⟩, ?_⟩
  · show relativeMap (K 0) (K 0) V y = y
    unfold relativeMap
    split_ifs with h
    · exact h.choose_spec.2
    · rfl
  · exact fun v y hy => relativeMap_eq_self (heq v) fun hy' => hy (hLball hy')
  · rw [hfigT 1 ⟨zero_le_one, le_rfl⟩, hE, SurfaceFigure.mapSpace_comp _
      (fun z _ => (hHv 1).mdifferentiableAt (by simp))
      (fun z hz => (hloc _ (hSV (S.fst_mem_support_of_mem_figure hz))).contMDiffAt.mdifferentiableAt
        (by simp))]
    exact S.mapSpace_figure_congr fun x hx =>
      (hV.eventually_mem (hSV hx)).mono fun y hy => hHapp 1 y hy

end SurfaceDiagram

end RibbonGraphB

end
