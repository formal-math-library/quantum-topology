import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusDisc
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SideOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.TorusChart
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.SplittingSurface

/-!
# The punctured torus of the handle in the stabilised surface

In the chart of a stabilisation the model of the surface gives a punctured torus in the new
surface, positive at the point opposite the puncture for the orientation as the boundary of the
first handlebody. It holds all of the handle in its far part. Its two circles through that point
cross there once, along the axes of the positive plane, and each bounds a disc in one handlebody.

## Main results

* `Canon.CassonHeegaard.IsHandleChart.exists_handleTorus`
* `Canon.CassonHeegaard.IsHandleChart.crossing_torusCircles`
* `Canon.CassonHeegaard.IsHandleChart.map_torusCircle_right`,
  `Canon.CassonHeegaard.IsHandleChart.map_torusCircle_left`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.CassonHeegaard

open StabilisedModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {U V U' V' : Set M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A loop through `φ` that is contracted along segments to its base point is trivial. -/
private theorem fromPath_eq_one_of_lineMap_mem {X : Set M} (hφ : Continuous φ) {x : ↥X}
    (p : Path x x) {c : EuclideanSpace ℝ (Fin 3)} {v : I → EuclideanSpace ℝ (Fin 3)}
    (hv : Continuous v) (h0 : v 0 = c) (h1 : v 1 = c) (hp : ∀ t, (p t : M) = φ (v t))
    (hmem : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap (v t) c s) ∈ X) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1 := by
  have hx : (x : M) = φ c := by rw [← h0, ← hp, p.source]
  let H : C(I × I, ↥X) :=
    ⟨fun q => ⟨φ (AffineMap.lineMap (v q.2) c (q.1 : ℝ)), hmem q.2 q.1 q.1.2⟩,
      (hφ.comp (by simp only [AffineMap.lineMap_apply_module]; fun_prop)).subtype_mk _⟩
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨H, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · exact Subtype.ext (by simp [H, hp])
  · exact Subtype.ext (by simp [H, hx])
  · rintro s t (rfl | rfl) <;> exact Subtype.ext (by simp [H, h0, h1, hx])

namespace IsHandleChart

variable (hφ : IsHandleChart o U V U' V' φ)
include hφ

section Torus

variable [T2Space M] [ConnectedSpace M] {g : ℕ} (h' : IsHeegaardSplitting g U' V')
include h'

/-- The model of the surface is a punctured torus in the new surface, with the handle in its far
part and with positive plane about the point opposite the puncture. -/
theorem exists_handleTorus : ∃ e : Circle × Circle → ↥(U' ∩ V'),
    IsOpenEmbedding (fun z : (punctureᶜ : Set (Circle × Circle)) => e z) ∧
    (∀ z, z ≠ 1 → (e z : M) = φ (torusMap z)) ∧
    (∀ x : ↥(U' ∩ V'), (x : M) ∈ φ '' unknottedHandle → x ∈ e '' {z | (z, (0 : ℝ)) ∈ farTorus}) ∧
    (e (Circle.exp 1, Circle.exp 1) : M) ∉ φ '' unknottedHandle ∧
    IsOpenEmbedding (e ∘ torusChart) ∧ (sideOrientation o h').IsPositiveAt (e ∘ torusChart) 0 := by
  classical
  have hb : torusBase ≠ 1 := ne_one_of_mem_outerTorus (circle_mem_outerTorus _).1
  let e : Circle × Circle → ↥(U' ∩ V') := fun z => if hz : z = 1 then
    ⟨φ (torusMap torusBase), hφ.mem_surface_iff.2 (torusMap_mem_surface hb)⟩
    else ⟨φ (torusMap z), hφ.mem_surface_iff.2 (torusMap_mem_surface hz)⟩
  have he : ∀ z, z ≠ 1 → (e z : M) = φ (torusMap z) := fun z hz => by simp [e, hz]
  have hec : ContinuousOn e {1}ᶜ := IsInducing.subtypeVal.continuousOn_iff.2
    ((hφ.isOpenEmbedding.continuous.comp_continuousOn continuousOn_torusMap).congr he)
  have hei : InjOn e {1}ᶜ := fun z hz w hw h => injOn_torusMap hz hw
    (hφ.isOpenEmbedding.injective ((he z hz).symm.trans ((congrArg Subtype.val h).trans (he w hw))))
  obtain ⟨f⟩ := h'.nonempty_homeomorph_surface
  -- invariance of domain, read in translates of the chart of the torus
  have hopen : ∀ W : Set (Circle × Circle), IsOpen W → W ⊆ {1}ᶜ → IsOpen (e '' W) := by
    intro W hW hW1
    refine f.isOpen_image.1 (isOpen_iff_forall_mem_open.2 ?_)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    let c : ℂ → Circle × Circle := Homeomorph.mulLeft (z * torusBase⁻¹) ∘ torusChart
    have hc : IsOpenEmbedding c :=
      (Homeomorph.mulLeft _).isOpenEmbedding.comp isOpenEmbedding_torusChart
    have hc0 : c 0 = z := by
      simp only [c, comp_apply, Homeomorph.coe_mulLeft,
        show torusChart 0 = torusBase by simp [torusChart, torusBase]]
      exact inv_mul_cancel_right z torusBase
    refine ⟨(fun v => f (e (c v))) '' (c ⁻¹' W), ?_,
      isOpen_image_of_injOn_of_chartedSpace Complex.finrank_real_complex
        (hW.preimage hc.continuous) (f.continuous.comp_continuousOn ((hec.mono hW1).comp
          hc.continuous.continuousOn fun v hv => hv))
        fun v hv w hw h => hc.injective (hei (hW1 hv) (hW1 hw) (f.injective h)),
      ⟨0, show c 0 ∈ W by rwa [hc0], by simp only [hc0]⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, ⟨_, hv, rfl⟩, rfl⟩
  have hp1 : (punctureᶜ : Set (Circle × Circle)) ⊆ {1}ᶜ := compl_subset_compl.2
    (singleton_subset_iff.2 ⟨0, by norm_num, by simp [Prod.ext_iff]⟩)
  have hpo : IsOpen (punctureᶜ : Set (Circle × Circle)) :=
    (puncture_eq ▸ isClosed_image_closedBall 1).isOpen_compl
  have hplane : e ∘ torusChart = hφ.isSideChart_chart.plane := funext fun z => by
    refine Subtype.ext ((he _ (ne_one_of_mem_outerTorus (torusChart_mem_outerTorus z))).trans ?_)
    show φ _ = φ (chart _)
    rw [chart_eq_torusMap (by simp)]
    simp [torusChart]
  refine ⟨e, ?_, he, ?_, ?_, hplane ▸ hφ.isSideChart_chart.isOpenEmbedding_plane,
    hplane ▸ hφ.isSideChart_chart.isPositiveAt_plane h' 0⟩
  · refine .of_continuous_injective_isOpenMap
      (hec.comp_continuous continuous_subtype_val fun z => hp1 z.2)
      (fun z w h => Subtype.ext (hei (hp1 z.2) (hp1 w.2) h)) fun W hW => ?_
    rw [← image_image]
    exact hopen _ (hpo.isOpenMap_subtype_val _ hW) fun z ⟨w, _, hz⟩ => hz ▸ hp1 w.2
  · rintro x ⟨v, hv, hvx⟩
    obtain ⟨z, hz, hzv⟩ := handle_subset_image_torusMap
      ⟨hv, hφ.mem_surface_iff.1 (hvx ▸ x.2)⟩
    exact ⟨z, hz, Subtype.ext
      ((he z fun h => one_notMem_farTorus (h ▸ hz)).trans ((congrArg φ hzv).trans hvx))⟩
  · have hne : ((Circle.exp 1, Circle.exp 1) : Circle × Circle) ≠ 1 := ne_one_of_mem_outerTorus
      (by simpa [diagonalArc] using diagonalArc_mem_outerTorus 1)
    rw [he _ hne, hφ.isOpenEmbedding.injective.mem_set_image]
    exact torusMap_exp_one.2

end Torus

variable {e : Circle × Circle → ↥(U' ∩ V')} (he : ∀ z, z ≠ 1 → (e z : M) = φ (torusMap z))
  {p q : Path (e torusBase) (e torusBase)}
  (hp : ∀ t : I, p t = e (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi))
  (hq : ∀ t : I, q t = e (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t)))
include he hp hq

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] hφ hq in
private theorem coe_circle_left (t : I) : (p t : M) =
    φ (torusMap (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi)) := by
  rw [hp, he _ (ne_one_of_mem_outerTorus (circle_mem_outerTorus _).1)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] hφ hp in
private theorem coe_circle_right (t : I) : (q t : M) =
    φ (torusMap (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t))) := by
  rw [hq, he _ (ne_one_of_mem_outerTorus (circle_mem_outerTorus _).2)]

/-- The two circles lie in the chart of the handle, are simple, meet only at the base point and
leave and return there along the axes of the chart of the torus. -/
theorem crossing_torusCircles :
    ((∀ t, (p t : M) ∈ range φ) ∧ ∀ t, (q t : M) ∈ range φ) ∧
    InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {e torusBase} ∧
    ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s : ℝ, 0 < s ∧ p t = (e ∘ torusChart) s) ∧
      (∃ s : ℝ, s < 0 ∧ p (unitInterval.symm t) = (e ∘ torusChart) s) ∧
      (∃ s : ℝ, 0 < s ∧ q t = (e ∘ torusChart) (s * Complex.I)) ∧
      ∃ s : ℝ, s < 0 ∧ q (unitInterval.symm t) = (e ∘ torusChart) (s * Complex.I) := by
  have hinj : ∀ {z w}, z ≠ 1 → w ≠ 1 → e z = e w → z = w := fun {z w} hz hw h =>
    injOn_torusMap hz hw (hφ.isOpenEmbedding.injective
      ((he z hz).symm.trans ((congrArg Subtype.val h).trans (he w hw))))
  have hne := fun a : ℝ => ne_one_of_mem_outerTorus (circle_mem_outerTorus a).1
  have hne' := fun a : ℝ => ne_one_of_mem_outerTorus (circle_mem_outerTorus a).2
  have hturn : InjOn (fun t : I => Circle.exp (Real.pi + 2 * Real.pi * t)) {t | t ≠ 1} := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
    have h2 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    have h3 : (s : ℝ) - t = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h4 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> linarith [s.2.1, t.2.1]
    have : -1 < m ∧ m < 1 := by exact_mod_cast h4
    obtain rfl : m = 0 := by omega
    exact Subtype.ext (by simpa [sub_eq_zero] using h3)
  refine ⟨⟨fun t => coe_circle_left he hp t ▸ mem_range_self _,
    fun t => coe_circle_right he hq t ▸ mem_range_self _⟩,
    fun s hs t ht h => hturn hs ht (Prod.ext_iff.1 (hinj (hne _) (hne _) (by rw [← hp, h, hp]))).1,
    fun s hs t ht h =>
      hturn hs ht (Prod.ext_iff.1 (hinj (hne' _) (hne' _) (by rw [← hq, h, hq]))).2,
    Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, p.source⟩, ⟨0, q.source⟩⟩), ?_⟩
  · rintro x ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rw [hq, hp] at ht
    show p s = e torusBase
    rw [hp]
    exact congrArg e (Prod.ext (Prod.ext_iff.1 (hinj (hne' _) (hne _) ht)).1.symm rfl)
  · have hnear : ∀ᶠ t : I in 𝓝[≠] 0, 0 < (t : ℝ) ∧ (t : ℝ) < 1 / 4 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_subtype_val.tendsto' (0 : I) 0 rfl (Iio_mem_nhds (by norm_num :
          (0 : ℝ) < 1 / 4)))] with t (ht : t ≠ 0) ht'
      exact ⟨lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm), ht'⟩
    filter_upwards [hnear] with t ⟨h0, h1⟩
    have hθ : 2 * Real.pi * t ∈ Ioo 0 (Real.pi / 2) := by
      constructor <;> nlinarith [Real.pi_pos]
    have hs : 0 < Real.tan (2 * Real.pi * t) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have ha : Real.arctan (Real.tan (2 * Real.pi * t)) = 2 * Real.pi * t :=
      Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2
    have hσ : Circle.exp (Real.pi + 2 * Real.pi * (unitInterval.symm t : ℝ)) =
        Circle.exp (Real.pi + -(2 * Real.pi * (t : ℝ))) :=
      exp_eq_of_sub_eq 1 (by rw [unitInterval.coe_symm_eq]; push_cast; ring)
    refine ⟨⟨_, hs, ?_⟩, ⟨_, neg_lt_zero.2 hs, ?_⟩, ⟨_, hs, ?_⟩, ⟨_, neg_lt_zero.2 hs, ?_⟩⟩
    · simp [hp, torusChart, ha, -Complex.ofReal_tan]
    · rw [hp, hσ]; simp [torusChart, ha, Real.arctan_neg, -Complex.ofReal_tan]
    · simp [hq, torusChart, ha, -Complex.ofReal_tan]
    · rw [hq, hσ]; simp [torusChart, ha, Real.arctan_neg, -Complex.ofReal_tan]

omit hq in
/-- The first circle bounds a disc in the second handlebody. -/
theorem map_torusCircle_right :
    FundamentalGroup.map ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
      (e torusBase) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      (1 : FundamentalGroup ↥V' (inclusion inter_subset_right (e torusBase))) := by
  refine fromPath_eq_one_of_lineMap_mem hφ.isOpenEmbedding.continuous
    (p.map (continuous_inclusion inter_subset_right)) (c := torusMap torusBase)
    (v := fun t : I => torusMap (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi))
    (continuousOn_torusMap.comp_continuous (by fun_prop) fun t =>
      ne_one_of_mem_outerTorus (circle_mem_outerTorus _).1)
    (by simp [torusBase]) ?_ (fun t => coe_circle_left he hp t)
    (fun t s hs => hφ.preimage_handle_right.ge (lineMap_longitude_mem _ hs).1)
  simp [torusBase]

omit hp in
/-- The second circle bounds a disc in the first handlebody. -/
theorem map_torusCircle_left :
    FundamentalGroup.map ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
      (e torusBase) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      (1 : FundamentalGroup ↥U' (inclusion inter_subset_left (e torusBase))) := by
  refine fromPath_eq_one_of_lineMap_mem hφ.isOpenEmbedding.continuous
    (q.map (continuous_inclusion inter_subset_left)) (c := torusMap torusBase)
    (v := fun t : I => torusMap (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t)))
    (continuousOn_torusMap.comp_continuous (by fun_prop) fun t =>
      ne_one_of_mem_outerTorus (circle_mem_outerTorus _).2)
    (by simp [torusBase]) ?_ (fun t => coe_circle_right he hq t)
    (fun t s hs => hφ.left_eq ▸ .inr (mem_image_of_mem φ (lineMap_meridian_mem _ hs).1))
  simp [torusBase]

end IsHandleChart

end Canon.CassonHeegaard

end
