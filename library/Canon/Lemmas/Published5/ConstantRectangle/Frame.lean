/-
Frames along constant rectangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# Frames along constant rectangles

Along a constant rectangle a frame is a function with values in the automorphisms of one vector
space, and the linearised equation is the same for all frames: `∂η/∂s + J ∂η/∂t = g` for functions
`η` with values in that space.

## Main result

* `Published5.exists_solution_of_isRegularRectangle_const`: the solutions that regularity gives.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5

variable {d : ℕ} {h : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x : X}

/-- At an end the frame in the chart of its point is bounded. -/
theorem exists_norm_frameInChart_le {σ : ℤˣ} (hr : r.HasEnd x σ) : ∃ C R : ℝ, ∀ p ∈ strip,
    R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖r.frameInChart x p‖ ≤ C := by
  obtain ⟨l, -, -, hl, -, -, hf, -⟩ := hr
  obtain ⟨δ, hδ, C, R, h⟩ := hf 0
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨L + |C|, R, fun p hp hR => ?_⟩
  have h1 := h p hp hR
  rw [norm_iteratedFDerivWithin_zero] at h1
  have h2 : C * Real.exp (-δ * |p.2|) ≤ |C| := (le_abs_self _).trans (by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by
      nlinarith [abs_nonneg p.2])))
  calc ‖r.frameInChart x p‖ = ‖l p.1 + (r.frameInChart x p - l p.1)‖ := by rw [add_sub_cancel]
    _ ≤ L + |C| := (norm_add_le _ _).trans (add_le_add (hL _ hp.1) (h1.trans h2))

/-- A function that decays at an end is bounded there. -/
theorem exists_norm_le_of_convergesAtEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {σ : ℤˣ} (hf : ConvergesAtEnd f (fun _ => 0) σ) : ∃ C R : ℝ, ∀ p ∈ strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ C := by
  obtain ⟨δ, hδ, C, R, h⟩ := hf 0
  refine ⟨|C|, R, fun p hp hR => ?_⟩
  have h1 := h p hp hR
  rw [norm_iteratedFDerivWithin_zero, sub_zero] at h1
  refine h1.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by
    nlinarith [abs_nonneg p.2]))

/-- A continuous function on the rectangle that is bounded at its four ends is bounded. -/
theorem exists_norm_le_of_ends {F : Type*} [NormedAddCommGroup F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f (rectangleStrip h))
    (h1 : ∀ σ : ℤˣ, ∃ C R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ C)
    (h2 : ∀ k : ℝ, k = 0 ∨ k = h → ∃ C R : ℝ, ∀ q ∈ strip, R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      ‖f (vertexPoint k q)‖ ≤ C) :
    ∃ M, ∀ p ∈ rectangleStrip h, ‖f p‖ ≤ M := by
  obtain ⟨C₁, R₁, hC₁⟩ := h1 1
  obtain ⟨C₂, R₂, hC₂⟩ := h1 (-1)
  obtain ⟨C₃, R₃, hC₃⟩ := h2 0 (Or.inl rfl)
  obtain ⟨C₄, R₄, hC₄⟩ := h2 h (Or.inr rfl)
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
    at hC₁ hC₂ hC₃ hC₄
  obtain ⟨ε, hε, hε2, hc⟩ := exists_cornerCoordinate_lt (max R₃ R₄)
  have hv : ∀ k p, p ∈ rectangleStrip h → p ≠ (0, k) → ‖p - (0, k)‖ < ε →
      ∃ q ∈ strip, max R₃ R₄ ≤ -q.2 ∧ vertexPoint k q = p := fun k p hp hk hn => by
    have hm : p - (0, k) ∈ FarFloer.ContactIndependence.triangleStrip :=
      ⟨⟨by simpa using hp.1.1, mem_univ _⟩, sub_ne_zero.2 hk⟩
    have hs : (p - (0, k)).1 < 1 / 2 := (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt
      (hn.trans hε2))
    exact ⟨_, (cornerCoordinate_mem hm hs).1, by linarith [hc _ hm hn], by
      rw [vertexPoint, cornerPoint_cornerCoordinate hm hs, sub_add_cancel]⟩
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (-R₂) R₁ ∧ ε ≤ ‖p - (0, 0)‖ ∧
    ε ≤ ‖p - (0, h)‖} with hS
  have hSc : IsCompact S := by
    have hc : ∀ k : ℝ, IsClosed {p : ℝ × ℝ | ε ≤ ‖p - (0, k)‖} := fun k =>
      isClosed_le continuous_const (by fun_prop)
    exact (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ
      Icc (-R₂) R₁)).of_isClosed_subset ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_Icc.preimage continuous_snd).inter ((hc 0).inter (hc h))))
          fun p hp => ⟨hp.1, hp.2.1⟩
  have hSs : S ⊆ rectangleStrip h := fun p hp => ⟨⟨hp.1, mem_univ _⟩, by
    rintro (rfl | rfl)
    · simpa [hε.not_ge] using hp.2.2.1
    · simpa [hε.not_ge] using hp.2.2.2⟩
  obtain ⟨C₅, hC₅⟩ := hSc.exists_bound_of_continuousOn (hf.mono hSs)
  refine ⟨max (max (max C₁ C₂) (max C₃ C₄)) C₅, fun p hp => ?_⟩
  by_cases e1 : R₁ ≤ p.2
  · exact (hC₁ p hp.1 e1).trans (by simp)
  by_cases e2 : R₂ ≤ -p.2
  · exact (hC₂ p hp.1 e2).trans (by simp)
  by_cases e3 : ‖p - (0, 0)‖ < ε
  · obtain ⟨q, hq, hR, rfl⟩ := hv 0 p hp (fun e => hp.2 (Or.inl e)) e3
    exact (hC₃ q hq ((le_max_left _ _).trans hR)).trans (by simp)
  by_cases e4 : ‖p - (0, h)‖ < ε
  · obtain ⟨q, hq, hR, rfl⟩ := hv h p hp (fun e => hp.2 (Or.inr e)) e4
    exact (hC₄ q hq ((le_max_right _ _).trans hR)).trans (by simp)
  exact (hC₅ p ⟨hp.1.1, ⟨by linarith, by linarith⟩, not_lt.1 e3, not_lt.1 e4⟩).trans
    (le_max_right _ _)

/-! ### The equation along a constant rectangle -/

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Tα Tβ Tγ Tδ : Set X}

section Constant

variable (hr : IsRectangleFrame r K h Tα Tβ Tγ Tδ x x x x (ContinuousMap.const _ x))

include hr

theorem IsRectangleFrame.map_eq_const {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) : r.map p = x := by
  rw [hr.map_eq p hp]
  unfold diskExtension
  split <;> rfl

theorem IsRectangleFrame.frameInChart_const {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    r.frameInChart x p = r.frame p := by
  have h1 := hr.map_eq_const hp
  rw [← h1]
  show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p))
    (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p) = _
  rw [mfderiv_extChartAt_self]
  exact ContinuousLinearMap.id_comp (r.frame p)

/-- Along a constant rectangle the frame is a smooth function. -/
theorem IsRectangleFrame.contDiffOn_frame_const : ContDiffOn ℝ ∞ r.frame (rectangleStrip h) :=
  fun p hp => by
    have h1 := (contDiffWithinAt_frameInChart hr.isFramedOn (z := x) hp
      (by rw [hr.map_eq_const hp]; exact mem_extChartAt_source x)).1
    exact h1.congr (fun q hq => (hr.frameInChart_const hq).symm) (hr.frameInChart_const hp).symm

theorem IsRectangleFrame.contDiffOn_coframe_const :
    ContDiffOn ℝ ∞ r.coframe (rectangleStrip h) := fun p hp => by
  have hinv : ∀ q ∈ rectangleStrip h, r.coframe q = Ring.inverse (r.frame q) := fun q hq => by
    obtain ⟨h1, h2⟩ := hr.isFramedOn.1 q hq
    exact (Ring.inverse_unit (⟨r.frame q, r.coframe q, h1, h2⟩ :
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)).symm
  obtain ⟨h1, h2⟩ := hr.isFramedOn.1 p hp
  have h3 : ContDiffAt ℝ ∞ Ring.inverse (r.frame p) := contDiffAt_ringInverse ℝ
    (⟨r.frame p, r.coframe p, h1, h2⟩ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)
  exact (h3.comp_contDiffWithinAt p (hr.contDiffOn_frame_const p hp)).congr hinv (hinv p hp)

/-- A constant rectangle does not move with the height. -/
theorem heightDerivative_const {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (χ : ℝ → ℝ) :
    heightDerivative r J h χ = 0 := by
  funext p
  unfold heightDerivative
  split_ifs with hp
  · have h1 : fderivWithin ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) strip p =
        0 := by
      have e : (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) =ᶠ[𝓝[strip] p]
          fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p) := by
        filter_upwards [rectangleStrip_mem_nhdsWithin hp] with q hq
        rw [hr.map_eq_const hq, hr.map_eq_const hp]
      rw [e.fderivWithin_eq rfl, fderivWithin_const_apply]
    rw [h1, zero_apply, map_zero, map_zero, smul_zero]
    rfl
  · rfl

/-- The linearised equation along a constant rectangle. -/
theorem frame_rectangleOperator_const {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ rectangleTargets d h)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    r.frame p (rectangleOperator r K h ξ p) = (triangleWeight (p - (0, h)) * triangleWeight p) •
      (fderiv ℝ (fun q => r.frame q (ξ q)) p (1, 0) +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x)
          (fderiv ℝ (fun q => r.frame q (ξ q)) p (0, 1))) := by
  have hO : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hps := mem_rectangleStrip_of_mem_interior (h := h) hp
  have h1 := frame_triangleOperator_of_contDiffOn hr.isLinearization hp hO
    (hξ.2.1.mono fun q hq => mem_rectangleStrip_of_mem_interior hq)
  have e1 : (fun q => r.frameInChart (r.map p) q (ξ q)) =ᶠ[𝓝 p] fun q => r.frame q (ξ q) := by
    filter_upwards [hO] with q hq
    rw [hr.map_eq_const hps, hr.frameInChart_const (mem_rectangleStrip_of_mem_interior hq)]
  have e2 : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p = 0 := by
    have e : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) =ᶠ[𝓝 p]
        fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p) := by
      filter_upwards [hO] with q hq
      rw [hr.map_eq_const (mem_rectangleStrip_of_mem_interior hq), hr.map_eq_const hps]
    rw [e.fderiv_eq, fderiv_const_apply]
  rw [e1.fderiv_eq, e2, zero_apply, map_zero, add_zero] at h1
  have e3 : ∀ v : Fin d → ℂ,
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) (r.map p)) v =
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x) v := by
    rw [hr.map_eq_const hps]
    exact fun v => rfl
  rw [rectangleOperator, map_smul, h1, smul_smul, ← e3]
  rfl

end Constant

/-- **The equation along a constant rectangle.**  Where a constant rectangle is regular the equation
`∂η/∂s + J ∂η/∂t = g` has, for every smooth `g` with compact support inside, a bounded solution with
values in the tangent spaces on the edges. -/
theorem exists_solution_of_isRegularRectangle_const {φ : RectangleClass Tα Tβ Tγ Tδ x x x x}
    (hreg : IsRegularRectangle J φ h (ContinuousMap.const _ x)) {g : ℝ × ℝ → Fin d → ℂ}
    (hg : ContDiff ℝ ∞ g) {a b R : ℝ} (ha : 0 < a) (hb : b < 1)
    (h0 : ∀ p : ℝ × ℝ, p.1 < a ∨ b < p.1 ∨ R < |p.2| → g p = 0) :
    ∃ η : ℝ × ℝ → Fin d → ℂ, ContDiffOn ℝ ∞ η (rectangleStrip h) ∧
      (∃ M, ∀ p ∈ rectangleStrip h, ‖η p‖ ≤ M) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ η p (1, 0) +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J h (stripPoint p) x) (fderiv ℝ η p (0, 1)) =
          g p) ∧
      ∀ t : ℝ, η (1, t) ∈ tangentVectors Tα x ∧ (t < 0 → η (0, t) ∈ tangentVectors Tβ x) ∧
        (0 < t → t < h → η (0, t) ∈ tangentVectors Tγ x) ∧
        (h < t → η (0, t) ∈ tangentVectors Tδ x) := by
  obtain ⟨hmod, r, χ, hr, -, hs⟩ := hreg
  have hh : 0 < h := hmod.1.1
  set f : ℝ × ℝ → Fin d → ℂ := fun p =>
    (triangleWeight (p - (0, h)) * triangleWeight p) • r.coframe p (g p) with hf
  have hne : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p - (0, h) ≠ 0 ∧ p ≠ 0 := fun p hp =>
    ⟨fun e => hp.1.1.ne' (by simpa using congrArg Prod.fst e), fun e => hp.1.1.ne' (by rw [e]; rfl)⟩
  have hfs : f ∈ rectangleSections d h := by
    refine mem_rectangleSections_of_eq_zero (R := R) (contDiff_iff_contDiffAt.2 fun p => ?_) ha hb
      fun p hp => by simp [hf, h0 p hp]
    by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
    · obtain ⟨h1, h2⟩ := hne p hp
      have h3 : ContDiffAt ℝ ∞ r.coframe p := hr.contDiffOn_coframe_const.contDiffAt
        (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
          fun q hq => mem_rectangleStrip_of_mem_interior hq)
      exact (((contDiffAt_triangleWeight h1).comp p (contDiffAt_id.sub contDiffAt_const)).mul
        (contDiffAt_triangleWeight h2)).smul (h3.clm_apply hg.contDiffAt)
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      have h1 : p.1 < a ∨ b < p.1 := by
        by_contra hc
        push Not at hc
        exact hp ⟨⟨ha.trans_le hc.1, hc.2.trans_lt hb⟩, mem_univ _⟩
      have h2 : {q : ℝ × ℝ | q.1 < a ∨ b < q.1} ∈ 𝓝 p := ((isOpen_lt continuous_fst
        continuous_const).union (isOpen_lt continuous_const continuous_fst)).mem_nhds h1
      filter_upwards [h2] with q hq
      simp [hf, h0 q (hq.imp_right Or.inl)]
  obtain ⟨c, ξ, hξ, e⟩ := hs f hfs.1
  rw [heightDerivative_const hr, smul_zero, add_zero] at e
  refine ⟨fun p => r.frame p (ξ p), hr.contDiffOn_frame_const.clm_apply hξ.1.2.1, ?_,
    fun p hp => ?_, fun t => ?_⟩
  · have key : ∀ {r' : StripRep d X} {ξ' : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}, r'.HasEnd x σ →
        ConvergesAtEnd ξ' (fun _ => 0) σ → ∃ C R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
          ‖r'.frameInChart x p (ξ' p)‖ ≤ C := fun h1 h2 => by
      obtain ⟨C₁, R₁, h1⟩ := exists_norm_frameInChart_le h1
      obtain ⟨C₂, R₂, h2⟩ := exists_norm_le_of_convergesAtEnd h2
      refine ⟨C₁ * C₂, max R₁ R₂, fun p hp hR => ?_⟩
      have h3 := h1 p hp ((le_max_left _ _).trans hR)
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h3
        (h2 p hp ((le_max_right _ _).trans hR)) (norm_nonneg _) ((norm_nonneg _).trans h3))
    refine exists_norm_le_of_ends (hr.contDiffOn_frame_const.clm_apply hξ.1.2.1).continuousOn
      (fun σ => ?_) fun k hk => ?_
    · obtain ⟨C, R, hC⟩ : ∃ C R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
          ‖r.frameInChart x p (ξ p)‖ ≤ C := by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · exact key hr.hasEnd.2.2.2 hξ.1.2.2.2.1
        · exact key hr.hasEnd.1 hξ.1.2.2.1
      refine ⟨C, max R (|h| + 1), fun p hp hR => ?_⟩
      have hm := endRegion_subset_rectangleStrip (h := h) σ
        ⟨hp, (by linarith [(le_max_right R (|h| + 1)).trans hR] : |h| < ((σ : ℤ) : ℝ) * p.2)⟩
      rw [← hr.frameInChart_const hm]
      exact hC p hp ((le_max_left _ _).trans hR)
    · obtain ⟨N, -, hN⟩ := exists_vertexPoint_mem hh
      obtain ⟨C, R, hC⟩ : ∃ C R : ℝ, ∀ q ∈ strip, R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
          ‖(vertexRep r (J h) k).frameInChart x q ((ξ ∘ vertexPoint k) q)‖ ≤ C := by
        rcases hk with rfl | rfl
        · exact key hr.hasEnd.2.1 hξ.1.2.2.2.2.1
        · exact key hr.hasEnd.2.2.1 hξ.1.2.2.2.2.2
      refine ⟨C, max R (N + 1), fun q hq hR => ?_⟩
      have hm := (hN q ⟨hq, (by linarith [(le_max_right R (N + 1)).trans hR] :
        N < (((-1 : ℤˣ) : ℤ) : ℝ) * q.2)⟩).2
      have hm' : vertexPoint k q ∈ rectangleStrip h := by
        rcases hk with rfl | rfl
        exacts [hm.1, hm.2]
      rw [← hr.frameInChart_const hm']
      exact hC q hq ((le_max_left _ _).trans hR)
  · have h1 := frame_rectangleOperator_const hr hξ.1 hp
    have hps := mem_rectangleStrip_of_mem_interior (h := h) hp
    rw [e, hf] at h1
    simp only [map_smul, hr.isFramedOn.frame_coframe hps] at h1
    exact (smul_right_injective _ (mul_pos (triangleWeight_pos (hne p hp).1)
      (triangleWeight_pos (hne p hp).2)).ne' h1).symm
  · obtain ⟨h1, h2, h3, h4⟩ := hr.image_realVectors t
    have key : ∀ {s : ℝ} {T : Set X}, (s, t) ∈ rectangleStrip h →
        r.frame (s, t) '' realVectors d = tangentVectors T (r.map (s, t)) →
        ξ (s, t) ∈ realVectors d → r.frame (s, t) (ξ (s, t)) ∈ tangentVectors T x :=
      fun hm e h => by
        rw [← hr.map_eq_const hm, ← e]
        exact mem_image_of_mem _ h
    have hm : t ≠ 0 → t ≠ h → ((0 : ℝ), t) ∈ rectangleStrip h := fun h0 h1 =>
      ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, by simp [h0, h1]⟩
    exact ⟨key ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, by simp⟩ h1 (hξ.2 t).2,
      fun h => key (hm h.ne (h.trans hh).ne) (h2 h) (hξ.2 t).1,
      fun h h' => key (hm h.ne' h'.ne) (h3 h h') (hξ.2 t).1,
      fun h => key (hm (hh.trans h).ne' h.ne') (h4 h) (hξ.2 t).1⟩

end Published5

end
