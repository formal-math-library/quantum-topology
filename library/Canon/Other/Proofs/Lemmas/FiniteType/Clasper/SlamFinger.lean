import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.FingerCurves

/-!
# The image of a line under a slam-dunk is a finger

Lines in the plane of one oval which pass between it and the far side of the other oval are,
inside a thin tube, vertical lines of the disc coordinate. The slam-dunk shifts these lines past
the origin, and their images are again graphs over the height, which now pass the oval on the
other side: fingers round it.

## Main results

* `Canon.Clasper.exists_slamFinger`
-/

noncomputable section

open Complex Set Topology Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Clasper

open UnknotTube (V)
open SlamDunk (shiftMap)

/-- In a thin tube the lines at the abscissae `c` and their shifts are finger lines. -/
theorem eventually_isFingerLine {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    {g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {R : ℝ} (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1)
    (him : ∀ x, (g x).im = x.im) (hfar : ∀ x, R ≤ ‖x‖ → g x = x)
    (hbd : ∀ x, |(g x).re - x.re| ≤ 1) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 10) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsFingerLine δ a η R c (fun _ => c) ∧
      IsFingerLine δ a η R c (fun t => (g ⟨c, t⟩).re) := by
  set H : ℝ → ℝ := fun t => (g ⟨c, t⟩).re
  have hu : ∀ t, (⟨H t, t⟩ : ℂ) = g ⟨c, t⟩ := fun t => Complex.ext rfl (by rw [him])
  have hne₀ : ∀ t, (⟨c, t⟩ : ℂ) ≠ 0 := fun t h => hc.ne' (congrArg re h)
  have hne : ∀ t, (⟨H t, t⟩ : ℂ) ≠ 0 := fun t h => by
    have := congrArg re ((SlamDunk.shift_eq_zero_iff hg).1 (hu t ▸ h))
    simp at this
    linarith
  have hHs : ContDiff ℝ ∞ H := by
    have h : ContDiff ℝ ∞ fun t : ℝ => (g (equivRealProdCLM.symm (c, t))).re :=
      reCLM.contDiff.comp (g.contMDiff.contDiff.comp (equivRealProdCLM.symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id)))
    rwa [show H = fun t : ℝ => (g (equivRealProdCLM.symm (c, t))).re from funext fun t =>
      congrArg (fun u : ℂ => (g u).re) (Complex.ext (by simp) (by simp))]
  have hHfar : ∀ t, R ≤ |t| → H t = c := fun t ht => by
    simp only [H]
    rw [hfar _ (ht.trans (norm_mk_le c t).1)]
  have hnorm : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [← Complex.normSq_eq_norm_sq, normSq_mk]; ring
  have hzone : ∀ t ∈ Icc (-(4 * R)) (4 * R),
      |H t| < 11 / 13 * ‖(⟨H t, t⟩ : ℂ)‖ ∨ deriv H t = 0 ∧ H t ≠ 0 := by
    intro t _
    by_cases h : c ^ 2 + t ^ 2 < 4
    · right
      have hev : H =ᶠ[𝓝 t] fun _ => c - 1 := by
        filter_upwards [(isOpen_lt (by fun_prop) continuous_const :
          IsOpen {s : ℝ | c ^ 2 + s ^ 2 < 4}).mem_nhds h] with s hs
        have h2 : ‖(⟨c, s⟩ : ℂ)‖ ≤ 2 := by
          nlinarith [hnorm c s, norm_nonneg (⟨c, s⟩ : ℂ), hs.le]
        simp [H, hg _ h2]
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev.eq_of_nhds]; linarith⟩
    · left
      push Not at h
      have h1 : |H t| ≤ 11 / 10 := by
        have := hbd ⟨c, t⟩
        simp only [H]
        rw [abs_le] at this ⊢
        constructor <;> linarith
      nlinarith [hnorm (H t) t, abs_nonneg (H t), norm_nonneg (⟨H t, t⟩ : ℂ), sq_abs (H t)]
  filter_upwards [eventually_deriv_fingerHeight_pos hδ ha contDiff_const hne₀ (4 * R)
      fun t _ => .inr ⟨deriv_const _ _, hc.ne'⟩,
    eventually_deriv_fingerHeight_pos hδ ha hHs hne (4 * R) hzone] with η h₀ h₁
  exact ⟨⟨hc, hc', contDiff_const, hne₀, fun _ _ => rfl, h₀⟩, ⟨hc, hc', hHs, hne, hHfar, h₁⟩⟩

/-- A thin tube has the numbers of a finger tube. -/
theorem eventually_isFingerData {δ a ρ R Y : ℝ} (hδ : 0 < δ) (hδ' : δ < 13 / 7) (ha : 0 < a)
    (hρ : ρ ∈ Ico (19 / 20 : ℝ) 1) (hR : 2 ≤ R) (hY : 1 < Y) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsFingerData δ a ρ η R ∧ 1 + fingerSlope δ a η * (13 / 10 * R) < Y := by
  have hk : ∀ b : ℝ, 0 < b → ∀ᶠ η in 𝓝[>] (0 : ℝ), fingerSlope δ a η * (5 * R) < b := fun b hb =>
    ((((continuous_pow 2).mul continuous_const).mul continuous_const).tendsto'
      (f := fun η : ℝ => η ^ 2 * (60 / 13 * δ * a) * (5 * R)) 0 0 (by simp)).eventually
        (gt_mem_nhds hb) |>.filter_mono inf_le_left
  filter_upwards [hk _ (show (0 : ℝ) < 1 / 4 by norm_num), hk _ (sub_pos.2 hY),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_fingerRadius_estimate hδ ha (ε := 60 / 13 * δ * a / 40) (by positivity) (5 * R)]
    with η h1 h2 hη he
  refine ⟨⟨hδ, hδ', ha, hρ, ⟨hη.1, hη.2.le⟩, hR, h1.le, fun r hr => ?_⟩, ?_⟩
  · obtain ⟨d, -, -, h⟩ := he r hr
    exact h.trans_eq (by rw [fingerSlope]; ring)
  · have : 0 ≤ fingerSlope δ a η := by unfold fingerSlope; positivity
    nlinarith

/-- A slam-dunk sends lines beside the left oval to fingers round it: there are a thin tube
about that oval, a shift, and two families of graphs over the height in the plane of the oval,
the first of which is carried to the second. -/
theorem exists_slamFinger {O : Set V} (hO : IsOpen O) (hB : ClaspModel.leftOval ⊆ O)
    (hA : ovalDisc true ⊆ O) {m : ℕ} {x₀ : Fin m → ℝ} (hmono : StrictMono x₀)
    (hx₀ : ∀ j, 2 < x₀ j) {Y : ℝ} (hY : 1 < Y) :
    ∃ (Φ : Circle × ℂ → V) (g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R : ℝ) (G₀ G₁ : Fin m → ℝ → ℝ),
      (IsOrientedTube (standardOrientation 3) (oval false) Φ ∧ range Φ ⊆ O ∧
        (∀ z (t : ℝ), Φ (z, (t : ℂ)) 2 = 0) ∧ (∀ w : ℂ, Φ (1, w) 1 = 0) ∧
        range (fun u : Circle => Φ (1, (u : ℂ))) = oval true) ∧
      (2 ≤ R ∧ (∀ x, ‖x‖ ≤ 2 → g x = x - 1) ∧ ∀ x, R ≤ ‖x‖ → g x = x) ∧
      (∀ j, ContDiff ℝ ∞ (G₀ j) ∧ ContDiff ℝ ∞ (G₁ j) ∧
        ∀ y, Y ≤ |y| → G₀ j y = x₀ j ∧ G₁ j y = x₀ j) ∧
      (∀ i j, i < j → ∀ y, G₀ i y < G₀ j y ∧ G₁ i y < G₁ j y) ∧
      (∀ j y, -5 ≤ G₀ j y ∧ G₀ j y ≤ x₀ j ∧
        ∀ x ∈ ClaspModel.leftOval, x 1 = y → x 0 < G₀ j y) ∧
      (∀ j, G₁ j 0 < -23 / 2 ∧ ∀ y, planePoint (G₁ j y) y ∉ ClaspModel.leftOval ∧
        (planePoint (G₁ j y) y ∈ O ∨ 1 < |y| ∧ G₁ j y = G₀ j y)) ∧
      ∀ j, Function.extend Φ (Φ ∘ shiftMap g) id '' planeGraph (G₀ j) Y = planeGraph (G₁ j) Y := by
  obtain ⟨δ, a, ρ, η₀, hδ1, hδ', ha, hρ, hη₀, -, htube⟩ := exists_fingerTube hO hB hA
  have hδ : 0 < δ := one_pos.trans hδ1
  obtain ⟨g, R, hR, hg, him, hfar, hbd⟩ := SlamDunk.exists_discShift
  set cmax : ℝ := min (1 / 10) (1 / (80 * δ * a))
  have hcmax : 0 < cmax := lt_min (by norm_num) (by positivity)
  set c : Fin m → ℝ := fun j => cmax * ((j : ℝ) + 1) / (m + 1)
  have hc : ∀ j, 0 < c j ∧ c j ≤ 1 / 10 ∧ c j ≤ 1 / (80 * δ * a) := fun j => by
    have : c j ≤ cmax := by
      rw [div_le_iff₀ (by positivity)]
      have : (j : ℝ) ≤ m := by exact_mod_cast j.2.le
      nlinarith
    exact ⟨by positivity, this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  have hcmono : StrictMono c := fun i j h => by
    have : (i : ℝ) < j := by exact_mod_cast h
    simp only [c]
    gcongr
  set H₁ : Fin m → ℝ → ℝ := fun j t => (g ⟨c j, t⟩).re
  obtain ⟨η, hline, ⟨hD, hY₂⟩, hη⟩ :=
    ((eventually_all.2 fun j => eventually_isFingerLine hδ ha hg him hfar hbd (hc j).1
        (hc j).2.1).and
      ((eventually_isFingerData hδ hδ' ha hρ hR hY).and (Ioo_mem_nhdsGT hη₀))).exists
  obtain ⟨Φ, hΦ, hΦO, himΦ, hone, hcirc, hreal⟩ := htube η hη
  have hinj := hΦ.isOpenEmbedding.injective
  obtain ⟨-, hcut1, hcut0, hcutI⟩ := hD.cutoff_props
  have hk := mul_pos hD.slope_pos (show (0 : ℝ) < R by linarith)
  set k := fingerSlope δ a η with hkdef
  set G₀ : Fin m → ℝ → ℝ := fun j => fingerGraph δ a ρ η R (x₀ j) fun _ => c j with hG₀
  set G₁ : Fin m → ℝ → ℝ := fun j => fingerGraph δ a ρ η R (x₀ j) (H₁ j) with hG₁
  have hu₁ : ∀ j t, (⟨H₁ j t, t⟩ : ℂ) = g ⟨c j, t⟩ := fun j t => Complex.ext rfl (by rw [him])
  have hH₁0 : ∀ j, H₁ j 0 = c j - 1 := fun j => by
    simp only [H₁]
    rw [hg _ ((norm_mk_le _ _).2.trans (by simp [abs_of_pos (hc j).1]; linarith [(hc j).2.1]))]
    simp
  have hrad := fun z : ℂ => strictMono_fingerRadius hδ hδ' ha
    (fingerThin_props hρ.2 hD.eta.1 hD.eta.2 z).1 (fingerThin_props hρ.2 hD.eta.1 hD.eta.2 z).2.1
  refine ⟨Φ, g, R, G₀, G₁, ⟨hΦ, hΦO, fun z t => (himΦ z _).2 (Complex.ofReal_im t), hone, hcirc⟩,
    ⟨hR, hg, hfar⟩,
    fun j => ⟨(hline j).1.contDiff_graph hD, (hline j).2.contDiff_graph hD, fun y hy => ?_⟩,
    fun i j hij y => ?_, fun j y => ?_, fun j => ⟨?_, fun y => ?_⟩, fun j => ?_⟩
  · simp [hG₀, hG₁, fingerGraph, ← hkdef, hcut0 y (hY₂.le.trans hy)]
  · -- the order of the graphs
    have hci := hcmono hij
    have hpos : ∀ d, 0 < d → ‖(⟨d, 0⟩ : ℂ)‖ = d ∧ d⁻¹ • (⟨d, 0⟩ : ℂ) = 1 := by
      intro d hd
      rw [show (⟨d, 0⟩ : ℂ) = (d : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact ⟨rfl, by simp [hd.ne']⟩
    have hneg : ∀ d, d < 0 → ‖(⟨d, 0⟩ : ℂ)‖ = -d ∧ (-d)⁻¹ • (⟨d, 0⟩ : ℂ) = -1 := by
      intro d hd
      rw [show (⟨d, 0⟩ : ℂ) = (d : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonpos hd.le]
      refine ⟨rfl, ?_⟩
      rw [Complex.real_smul, ← Complex.ofReal_mul, show (-d)⁻¹ * d = -1 by rw
          [inv_neg, neg_mul, inv_mul_cancel₀ hd.ne]]
      simp
    refine ⟨(hline i).1.graph_lt (hline j).1 hD hinj hreal (fun _ => hci.ne) (hmono hij) ?_ y,
      (hline i).2.graph_lt (hline j).2 hD hinj hreal (fun t h => ?_) (hmono hij) ?_ y⟩
    · simp only [fingerAbscissa, (hpos _ (hc i).1).1, (hpos _ (hc i).1).2, (hpos _ (hc j).1).1,
        (hpos _ (hc j).1).2]
      have := (hrad 1).1 hci
      simp
      linarith
    · have e : g ⟨c i, t⟩ = g ⟨c j, t⟩ := by
        rw [← hu₁, ← hu₁]; exact Complex.ext h rfl
      exact hci.ne (congrArg re (g.injective e))
    · show fingerAbscissa δ a ρ η ⟨H₁ i 0, 0⟩ < fingerAbscissa δ a ρ η ⟨H₁ j 0, 0⟩
      have hi : c i - 1 < 0 := by linarith [(hc i).2.1]
      have hj : c j - 1 < 0 := by linarith [(hc j).2.1]
      simp only [hH₁0, fingerAbscissa, (hneg _ hi).1, (hneg _ hi).2, (hneg _ hj).1, (hneg _ hj).2]
      have := (hrad (-1)).1 (show -(c j - 1) < -(c i - 1) by linarith)
      simp at this ⊢
      linarith
  · -- on the right of the oval
    rcases le_or_gt |y| (1 + k * (13 / 10 * R)) with hy | hy
    · obtain ⟨ht, e, -⟩ := (hline j).1.fingerTime_spec hD (y := y) (hy.trans (by linarith))
      set t := fingerTime δ a η R (fun _ => c j) y
      obtain ⟨hre, hlo, hhi⟩ := hD.fingerAbscissa_vertical (hc j).1 (hc j).2.1 (hc j).2.2
        (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      obtain ⟨b0, b1⟩ := hcutI y
      have := hx₀ j
      refine ⟨by simp only [hG₀, fingerGraph, ← hkdef]; nlinarith,
        by simp only [hG₀, fingerGraph, ← hkdef]; nlinarith, fun x hx h1 => ?_⟩
      obtain ⟨-, ⟨-, hx0⟩, -⟩ := ClaspModel.leftOval_bounds hx
      set u : ℂ := ⟨c j, t⟩
      have hune : u ≠ 0 := (hline j).1.ne_zero t
      have hz := fingerMap_polar (δ := δ) (a := a) hρ hD.eta hune
      have hr : 0 < fingerRadius δ a (fingerThin ρ η (Circle.exp u.arg : ℂ)) ‖u‖ := by
        obtain ⟨hm, h0⟩ := hrad (Circle.exp u.arg : ℂ)
        rw [← h0]; exact hm (norm_pos_iff.2 hune)
      have hlt := lt_of_mem_leftOval (z := Circle.exp u.arg) (by rw [coe_exp_arg hune]; exact hre)
        hr hx (by rw [h1, hz]; simpa [planePoint] using e.symm)
      rw [hz] at hlt
      simp [planePoint] at hlt
      simp only [hG₀, fingerGraph, ← hkdef]
      nlinarith
    · refine ⟨?_, ?_, fun x hx _ => ?_⟩ <;>
        simp only [hG₀, fingerGraph, ← hkdef, hcut0 y hy.le, zero_mul, add_zero]
      · linarith [hx₀ j]
      · exact le_rfl
      · linarith [(ClaspModel.leftOval_bounds hx).2.1.2, hx₀ j]
  · -- on the left of the oval at height zero
    have hck : c j - 1 < 0 := by linarith [(hc j).2.1]
    have ht0 : fingerTime δ a η R (H₁ j) 0 = 0 := (hline j).2.fingerTime_zero hD
    simp only [hG₁, fingerGraph, ← hkdef, hcut1 0 (by rw [abs_zero]; linarith), ht0, one_mul,
      add_sub_cancel, hH₁0]
    rw [fingerAbscissa, show (⟨c j - 1, 0⟩ : ℂ) = ((c j - 1 : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonpos hck.le]
    rw [Complex.real_smul, ← Complex.ofReal_mul,
      show (-(c j - 1))⁻¹ * (c j - 1) = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ hck.ne]]
    have h := (hrad ((-1 : ℝ) : ℂ)).1 (show (0 : ℝ) < -(c j - 1) by linarith)
    rw [(hrad _).2] at h
    simp at h ⊢
    linarith
  · rcases le_or_gt |y| (1 + k * (6 / 5 * R)) with hy | hy
    · rw [hG₁, (hline j).2.graph_eq_point hD hy,
        ← fingerMap_polar hρ hD.eta ((hline j).2.ne_zero _), ← hreal]
      refine ⟨?_, .inl (hΦO (mem_range_self _))⟩
      rw [← oval_eq.1, ← hΦ.range_core]
      rintro ⟨z, hz⟩
      have := congrArg Prod.snd (hinj hz)
      simp at this
      exact (hline j).2.ne_zero _ (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 this.symm))
    · refine ⟨fun h => ?_, .inr ⟨by linarith,
        (hline j).1.graph_eq (hline j).2 hD (by rw [← hkdef]; linarith)⟩⟩
      have := (ClaspModel.leftOval_bounds h).2.2
      simp [planePoint] at this
      linarith
  · -- the gluing map
    have hfix : ∀ x y, 1 + k * (11 / 10 * R) < |y| →
        Function.extend Φ (Φ ∘ shiftMap g) id (planePoint x y) = planePoint x y := by
      intro x y hy
      set p := planePoint x y
      have hp : ∀ q, Φ q = p → R < ‖q.2‖ := by
        rintro ⟨z, w⟩ e
        by_contra hle
        push Not at hle
        have hw0 : w.im = 0 := (himΦ z w).1 (by rw [e]; simp [p, planePoint])
        obtain ⟨s, rfl⟩ : ∃ s : ℝ, w = (s : ℂ) := ⟨w.re, Complex.ext rfl (by simp [hw0])⟩
        rw [hreal] at e
        have e1 : ovalHeight z + fingerRadius δ a η s * fingerBlend z = y := by
          have := congrArg (fun r : V => r 1) e
          simpa [fingerMap, p, planePoint, fingerThin_blend hρ hD.eta] using this
        have := hD.abs_height_le z (s := s) (by simpa using hle)
        rw [e1] at this
        linarith
      by_cases h : p ∈ range Φ
      · obtain ⟨q, hq⟩ := h
        rw [← hq, hinj.extend_apply, comp_apply,
          SlamDunk.shiftMap_eq_self (by linarith) hfar (hp q hq).le]
      · exact extend_apply' _ _ _ (by rwa [mem_range] at h)
    have hmove : ∀ t, Function.extend Φ (Φ ∘ shiftMap g) id
        (planePoint (fingerAbscissa δ a ρ η ⟨c j, t⟩) (fingerHeight δ a η ⟨c j, t⟩)) =
        planePoint (fingerAbscissa δ a ρ η ⟨H₁ j t, t⟩) (fingerHeight δ a η ⟨H₁ j t, t⟩) := by
      intro t
      rw [← fingerMap_polar hρ hD.eta ((hline j).1.ne_zero t), ← hreal, hinj.extend_apply,
        comp_apply, shiftMap_polar, ← hu₁, hreal,
        fingerMap_polar hρ hD.eta ((hline j).2.ne_zero t)]
    have hbelow : ∀ y, 1 + k * (11 / 10 * R) < |y| → G₁ j y = G₀ j y := fun y hy =>
      (hline j).1.graph_eq (hline j).2 hD hy
    ext p
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rcases le_or_gt |y| (1 + k * (11 / 10 * R)) with h | h
      · obtain ⟨ht, e, -⟩ := (hline j).1.fingerTime_spec hD (y := y) (h.trans (by linarith))
        set t := fingerTime δ a η R (fun _ => c j) y
        have hy' : |fingerHeight δ a η ⟨H₁ j t, t⟩| ≤ 1 + k * (11 / 10 * R) :=
          ((hline j).1.fingerTime_eq (hline j).2 hD ht).1.1 (by rwa [e])
        refine ⟨_, abs_le.1 (hy'.trans (by linarith)), ?_⟩
        show planePoint (G₁ j _) _ = _
        simp only [hG₀, hG₁]
        rw [(hline j).2.graph_eq_point hD (hy'.trans (by linarith)),
          (hline j).2.fingerTime_height ht,
          (hline j).1.graph_eq_point hD (h.trans (by linarith)), hmove]
      · exact ⟨y, hy, by show planePoint (G₁ j y) y = _; rw [hfix _ _ h, hbelow y h]⟩
    · rintro ⟨y, hy, rfl⟩
      rcases le_or_gt |y| (1 + k * (11 / 10 * R)) with h | h
      · obtain ⟨ht, e, -⟩ := (hline j).2.fingerTime_spec hD (y := y) (h.trans (by linarith))
        set t := fingerTime δ a η R (H₁ j) y
        have hy' : |fingerHeight δ a η ⟨c j, t⟩| ≤ 1 + k * (11 / 10 * R) :=
          ((hline j).2.fingerTime_eq (hline j).1 hD ht).1.1 (by rwa [e])
        refine ⟨_, ⟨_, abs_le.1 (hy'.trans (by linarith)), rfl⟩, ?_⟩
        show Function.extend Φ _ id (planePoint (G₀ j _) _) = planePoint (G₁ j y) y
        simp only [hG₀, hG₁]
        rw [(hline j).1.graph_eq_point hD (hy'.trans (by linarith)),
          (hline j).1.fingerTime_height ht, hmove,
          (hline j).2.graph_eq_point hD (h.trans (by linarith))]
      · refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
        show _ = planePoint (G₁ j y) y
        rw [hfix _ _ h, hbelow y h]

end Canon.Clasper
