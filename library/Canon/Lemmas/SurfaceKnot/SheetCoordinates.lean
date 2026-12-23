/-
Coordinates of a surface given by the sides of the sheets over it.
-/
import Canon.Lemmas.SurfaceKnot.SheetsAbove
import Canon.Lemmas.SurfaceKnot.TripleLine

/-!
# Coordinates from sides

Near a point of the surface two functions with independent differentials are coordinates: they
identify a neighbourhood with a square, so that the convex parts of the square give connected parts
of the surface.  Functions of the projection give such coordinates where their differentials and
the normal of the sheet are independent, as the sides of transverse sheets over the point do.

## Main results

* `SurfaceKnot.Atlas.exists_boxCoords`: coordinates on a square.
* `SurfaceKnot.Family.exists_sheetCoords`: coordinates from functions of the projection.
* `SurfaceKnot.Family.eventually_sheetsAbove_shadow`: the sheets above the nearby points of the
  surface.
-/

noncomputable section

open scoped RealInnerProductSpace ContDiff
open Set Filter Topology Metric

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

/-- A map to the plane with an injective differential gives coordinates on a square around its
value. -/
theorem Atlas.exists_boxCoords {φ : M → ℝ × ℝ} {a : M} {L : E2 →L[ℝ] ℝ × ℝ}
    (hL : Function.Injective L)
    (hφ : HasStrictFDerivAt (φ ∘ (A.chart a).symm) L (A.chart a a)) {N : Set M} (hN : N ∈ 𝓝 a) :
    ∃ r > 0, ∃ ι : ℝ × ℝ → M, ι (φ a) = a ∧ ContinuousOn ι (ball (φ a) r) ∧
      (∀ q ∈ ball (φ a) r, ι q ∈ N ∧ φ (ι q) = q) ∧ ι '' ball (φ a) r ∈ 𝓝 a := by
  set x₀ := A.chart a a with hx₀
  set F := φ ∘ (A.chart a).symm with hF
  let Leq : E2 ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL⟩
      ).toContinuousLinearEquiv
  have hF' : HasStrictFDerivAt F (Leq : E2 →L[ℝ] ℝ × ℝ) x₀ :=
    hφ.congr_fderiv (by ext v <;> rfl)
  set Φ := hF'.toOpenPartialHomeomorph F with hΦ
  have hΦF : ∀ x, Φ x = F x := fun x => rfl
  have hsrc : x₀ ∈ Φ.source := hF'.mem_toOpenPartialHomeomorph_source
  set S := Φ.source ∩ ((A.chart a).target ∩ (A.chart a).symm ⁻¹' interior N) with hS
  have hSo : IsOpen S :=
    Φ.open_source.inter ((A.chart a).isOpen_inter_preimage_symm isOpen_interior)
  have ha' : (A.chart a).symm x₀ = a := (A.chart a).left_inv (A.mem_source a)
  have hx : x₀ ∈ S := ⟨hsrc, (A.chart a).map_source (A.mem_source a),
    show (A.chart a).symm x₀ ∈ interior N by rw [ha']; exact mem_interior_iff_mem_nhds.2 hN⟩
  have hFa : F x₀ = φ a := congrArg φ ha'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (Φ.isOpen_image_of_subset_source hSo inter_subset_left) (φ a) ⟨x₀, hx, (hΦF x₀).trans hFa⟩
  have hpre : ∀ q ∈ ball (φ a) r, Φ.symm q ∈ S ∧ F (Φ.symm q) = q := fun q hq => by
    obtain ⟨x, hxS, rfl⟩ := hball hq
    rw [Φ.left_inv hxS.1]
    exact ⟨hxS, rfl⟩
  refine ⟨r, hr, (A.chart a).symm ∘ Φ.symm, ?_, ?_, fun q hq =>
    ⟨interior_subset (hpre q hq).1.2.2, (hpre q hq).2⟩, ?_⟩
  · show (A.chart a).symm (Φ.symm (φ a)) = a
    rw [← hFa, ← hΦF, Φ.left_inv hsrc, ha']
  · refine (A.chart a).symm.continuousOn.comp (Φ.symm.continuousOn.mono fun q hq => ?_)
      fun q hq => (hpre q hq).1.2.1
    obtain ⟨x, hxS, rfl⟩ := hball hq
    exact Φ.map_source hxS.1
  · have hc : Tendsto (A.chart a) (𝓝 a) (𝓝 x₀) := (A.chart a).continuousAt (A.mem_source a)
    filter_upwards [(A.chart a).open_source.mem_nhds (A.mem_source a), hc.eventually (hSo.mem_nhds hx),
      hc.eventually (hF'.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (show F x₀ ∈ ball (φ a) r by rw [hFa]; exact mem_ball_self hr)))]
      with p hp hpS hpF
    refine ⟨F (A.chart a p), hpF, ?_⟩
    show (A.chart a).symm (Φ.symm (F (A.chart a p))) = p
    rw [← hΦF, Φ.left_inv hpS.1, (A.chart a).left_inv hp]

namespace Family

variable {e : Family A} {t : ℝ}

/-- The projection at a time, in a chart, is strictly differentiable at its centre. -/
theorem hasStrictFDerivAt_shadow_chart (a : M) :
    HasStrictFDerivAt (e.shadow t ∘ (A.chart a).symm) (e.shadowDeriv t a) (A.chart a a) := by
  have hx : A.chart a a ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  have h : ContDiffAt ℝ ∞ (e.shadow t ∘ (A.chart a).symm) (A.chart a a) :=
    (e.contDiffAt_chartShadow (p := (t, A.chart a a)) hx).comp (A.chart a a)
      (f := fun x => (t, x)) (contDiffAt_const.prodMk contDiffAt_id)
  exact h.hasStrictFDerivAt (by simp)

/-- Two functions of the projection, independent with the normal of a sheet, are coordinates on
it. -/
theorem exists_sheetCoords {a : M} (ha : e.IsImmersedAt t a) {f : E3 → ℝ × ℝ}
    {L : E3 →L[ℝ] ℝ × ℝ} (hf : HasStrictFDerivAt f L (e.shadow t a))
    (hker : ∀ η, ⟪e.normal t a, η⟫ = 0 → L η = 0 → η = 0) {N : Set M} (hN : N ∈ 𝓝 a) :
    ∃ r > 0, ∃ ι : ℝ × ℝ → M, ι (f (e.shadow t a)) = a ∧
      ContinuousOn ι (ball (f (e.shadow t a)) r) ∧
      (∀ q ∈ ball (f (e.shadow t a)) r, ι q ∈ N ∧ f (e.shadow t (ι q)) = q) ∧
      ι '' ball (f (e.shadow t a)) r ∈ 𝓝 a := by
  refine A.exists_boxCoords (φ := f ∘ e.shadow t) (L := L.comp (e.shadowDeriv t a)) ?_ ?_ hN
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ha ?_
    rw [hker _ (e.inner_normal_shadowDeriv t a w) hw, map_zero]
  · refine HasStrictFDerivAt.comp (g := f) (A.chart a a) ?_ (hasStrictFDerivAt_shadow_chart a)
    show HasStrictFDerivAt f L (e.shadow t ((A.chart a).symm (A.chart a a)))
    rw [(A.chart a).left_inv (A.mem_source a)]
    exact hf

/-- The side of a sheet has a positive multiple of the normal as its gradient. -/
theorem hasStrictFDerivAt_sideAt {b : M} (hb : e.IsImmersedAt t b) :
    ∃ k : ℝ, 0 < k ∧
      HasStrictFDerivAt (e.sideAt t b) (k • innerSL ℝ (e.normal t b)) (e.shadow t b) := by
  obtain ⟨D, k, hk, hD, hDη⟩ := (e.sheetData t hb).side_deriv
  refine ⟨k, hk, ?_⟩
  rw [funext (sideAt_eq hb)]
  refine (hD.comp (e.shadow t b)
    (((hasStrictFDerivAt_const t _).prodMk (hasStrictFDerivAt_id _)) :
      HasStrictFDerivAt (fun x : E3 => (t, x)) _ (e.shadow t b))).congr_fderiv ?_
  ext η
  simp [hDη]

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- Above the points of the surface near an immersed one are the sheets above it that pass over
them. -/
theorem eventually_sheetsAbove_shadow (h : e.IsRegularAt t) {a : M} (ha : e.IsImmersedAt t a) :
    ∀ᶠ p in 𝓝 a, e.sheetsAbove t (e.toFun t p) =
      ((e.sheetsAbove t (e.toFun t a)).filter fun d =>
        decide (e.sideAt t d (e.shadow t p) = 0)).map fun d => e.pointAt t d (e.shadow t p) := by
  have himm : ∀ d ∈ e.sheetsAbove t (e.toFun t a), e.IsImmersedAt t d := fun d hd => by
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    by_contra hb
    exact absurd h2 (by rw [h.branch_alone d a hb h1.symm]; exact lt_irrefl _)
  have hl := eventually_sheetsAbove_eq h (z := e.toFun t a)
    (l := a :: e.sheetsAbove t (e.toFun t a))
    (List.pairwise_cons.2 ⟨fun d hd => (h.mem_sheetsAbove.1 hd).2, h.pairwise_sheetsAbove _⟩)
    (fun d => by
      rw [List.mem_cons, h.mem_sheetsAbove]
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · rcases hd with rfl | hd
        exacts [⟨rfl, le_rfl⟩, ⟨hd.1, hd.2.le⟩]
      · rcases hd.2.eq_or_lt with heq | hlt
        exacts [Or.inl (e.eq_of_shadow_level hd.1 heq.symm), Or.inr ⟨hd.1, hlt⟩])
    (List.forall_mem_cons.2 ⟨ha, himm⟩)
  have hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t a)) :=
    (proj.continuous.comp (e.continuous_toFun t)).tendsto a
  have hhigh : ∀ᶠ p in 𝓝 a, ∀ d ∈ {d | d ∈ e.sheetsAbove t (e.toFun t a)},
      e.level t p < e.levelAt t d (e.shadow t p) := by
    refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    have hc : ContinuousAt (e.levelAt t d) (e.shadow t a) := by
      have := (continuousAt_levelAt (himm d hd)).self_of_nhds
      rwa [show e.shadow t d = e.shadow t a from h1] at this
    refine ((lastCoord.continuous.comp (e.continuous_toFun t)).continuousAt).eventually_lt
      (hc.comp (proj.continuous.comp (e.continuous_toFun t)).continuousAt) ?_
    show e.level t a < e.levelAt t d (proj (e.toFun t a))
    rw [show proj (e.toFun t a) = e.shadow t d from h1.symm, levelAt_self]
    exact h2
  filter_upwards [((e.continuous_toFun t).tendsto a).eventually hl, hhigh,
    eventually_on_sheet ha] with p hp hph hpa
  have hoff : e.passesAbove t (e.toFun t p) a = false := by
    simp only [passesAbove, decide_eq_false_iff_not, not_and, not_lt]
    intro _
    exact le_of_eq hpa.2.2
  rw [hp, List.filter_cons_of_neg (by simp [hoff])]
  refine congrArg _ (List.filter_congr fun d hd => ?_)
  have hlt : lastCoord (e.toFun t p) < e.levelAt t d (proj (e.toFun t p)) := hph d hd
  simp only [passesAbove, hlt, and_true]
  rfl

/-- Where a sheet over a point passes over a nearby one, the sheet through the point that lies
over the nearby one has the same positive side. -/
theorem eventually_positiveSide_pointAt {a d : M} (hd : e.IsImmersedAt t d)
    (had : e.shadow t d = e.shadow t a) :
    ∀ᶠ p in 𝓝 a, e.sideAt t d (e.shadow t p) = 0 →
      ∀ᶠ x in 𝓝 (e.shadow t p), (e.positiveSide t (e.pointAt t d (e.shadow t p)) x = true ↔
        0 < e.sideAt t d x) := by
  have hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t d)) := by
    rw [had]; exact (proj.continuous.comp (e.continuous_toFun t)).tendsto a
  filter_upwards [((tendsto_pointAt hd).comp hsh).eventually
      (SheetData.eventually_positiveSide_iff hd (e.sheetData t hd)),
    hsh.eventually (eventually_pointAt hd)] with p hp hp' h0
  simp only [Function.comp_apply] at hp
  rw [(hp' h0).1] at hp
  exact hp.mono fun x hx => by rw [hx, sideAt_eq hd]

end Family

end SurfaceKnot
