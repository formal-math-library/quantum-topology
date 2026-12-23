/-
General position of two curve diagrams on a marked surface: the induction.
-/
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.GeneralPosition.Assemble
import Canon.Lemmas.MarkedSurface.GeneralPosition.Crosscut
import Canon.Lemmas.MarkedSurface.GeneralPosition.Implant
import Canon.Lemmas.MarkedSurface.GeneralPosition.LineStep
import Canon.Lemmas.MarkedSurface.GeneralPosition.Marked
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedHalfPlanar
import Canon.Lemmas.MarkedSurface.GeneralPosition.Open
import Canon.Lemmas.MarkedSurface.StateSum.Ring

/-!
# Moving a curve diagram into general position with another one

Let `K` and `L` be curve diagrams on a Hausdorff marked surface `(S, M)` with finitely many
marked points.  This file moves `L` by an ambient isotopy into general position with `K`; the
diagram `K` is never moved.  The induction takes two local moves as hypotheses, in the form in
which they are proved elsewhere: the move at a marked point of `K`, and the move in the square of
a chart in which `K` is the real axis and `L` misses the two corners on that axis.

The proof keeps track of the points of `K` at which `K` and the current diagram are in general
position.  This set is open in `K`, and a move that changes the diagram only inside an open set
whose closure contains no such point loses none of them.

* `MarkedSurface.IsGeneralAt.of_inter_eq`: general position at a point depends only on the germ
  of the second set.
* `MarkedSurface.exists_ambientIsotopic_notMem_arm`: a point of an interval of the axis of a line
  chart of `K` is freed from the diagram.
* `MarkedSurface.exists_ambientIsotopic_isGeneralAt_half_of`: the points of `K` over the half
  square of a line chart are brought into general position.
* `MarkedSurface.exists_ambientIsotopic_isGeneralAt_finite_of`: finitely many points of `K` are
  brought into general position.
* `MarkedSurface.exists_ambientIsotopic_inGeneralPosition_of`: the diagram `L` is moved into
  general position with `K`, given the two local moves.
* `MarkedSurface.exists_ambientIsotopic_inGeneralPosition`: every curve diagram is ambient
  isotopic to one in general position with a given curve diagram.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Locality -/

/-- General position of `K` and `L` at a point depends only on the germ of `L` there: it passes
to every set which agrees with `L` on an open neighbourhood of the point. -/
theorem IsGeneralAt.of_inter_eq {K L L' O : Set S} {x : S} (h : IsGeneralAt M K L x)
    (hO : IsOpen O) (hx : x ∈ O) (hLL' : L ∩ O = L' ∩ O) : IsGeneralAt M K L' x := by
  have hmem : ∀ y ∈ O, (y ∈ L' ↔ y ∈ L) := fun y hy => by
    have h2 : y ∈ L ∩ O ↔ y ∈ L' ∩ O := by rw [hLL']
    exact ⟨fun hy' => (h2.2 ⟨hy', hy⟩).1, fun hy' => (h2.1 ⟨hy', hy⟩).1⟩
  rcases h with h | ⟨hxM, e, hxe, hx0, hKe, hLe⟩ | ⟨hxM, ⟨U, hU, hKL⟩, dirs, hne, hnorm, hstar⟩
  · exact Or.inl fun hx' => h ((hmem x hx).1 hx')
  · refine Or.inr (Or.inl ⟨hxM, e.restrOpen O hO, ⟨hxe, hx⟩, hx0, ?_, ?_⟩)
    · rw [image_inter_source_eq_iff] at hKe ⊢
      exact fun y hy => hKe y hy.1
    · rw [image_inter_source_eq_iff] at hLe ⊢
      exact fun y hy => (hmem y hy.2).trans (hLe y hy.1)
  · refine Or.inr (Or.inr ⟨hxM, ⟨U ∩ O, Filter.inter_mem hU (hO.mem_nhds hx), ?_⟩, dirs, hne,
      hnorm, ?_⟩)
    · ext y
      constructor
      · rintro ⟨⟨hyK, hyL'⟩, hyU, hyO⟩
        rw [← hKL]
        exact ⟨⟨hyK, (hmem y hyO).1 hyL'⟩, hyU⟩
      · intro hy
        have hy' : y ∈ K ∩ L ∩ U := hKL ▸ hy
        rw [mem_singleton_iff] at hy
        exact ⟨⟨hy'.1.1, (hmem y (hy ▸ hx)).2 hy'.1.2⟩, hy'.2, hy ▸ hx⟩
    · have hU' : (K ∪ L) ∩ O = (K ∪ L') ∩ O := by
        rw [union_inter_distrib_right, union_inter_distrib_right, hLL']
      rcases hstar with ⟨e, hxe, hx0, hKe⟩ | ⟨hpos, hH⟩
      · refine Or.inl ⟨e.restrOpen O hO, ⟨hxe, hx⟩, hx0, ?_⟩
        rw [image_inter_source_eq_iff] at hKe ⊢
        intro y hy
        have hy' : y ∈ K ∪ L' ↔ y ∈ K ∪ L :=
          ⟨fun h => ((Set.ext_iff.1 hU' y).2 ⟨h, hy.2⟩).1,
            fun h => ((Set.ext_iff.1 hU' y).1 ⟨h, hy.2⟩).1⟩
        exact hy'.trans (hKe y hy.1)
      · exact Or.inr ⟨hpos, hH.of_inter_eq hO hx hU'⟩

/-! ### Charts -/

/-- The part of a Hausdorff space over the closed unit square of a planar chart whose image
contains that square is closed. -/
theorem isClosed_image_symm_diamond [T2Space S] (e : OpenPartialHomeomorph S ℂ)
    (he : diamond 1 ⊆ e.target) : IsClosed (e.symm '' diamond 1) := by
  have hcl : IsClosed (diamond 1) :=
    isClosed_le ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  have hc : IsCompact (diamond 1) :=
    Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans hz)
  exact (hc.image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed

/-- A planar chart centred at a point can be restricted to any open neighbourhood of the point
and rescaled by a positive factor so that its image contains the closed unit square. -/
theorem exists_chart_diamond (e₀ : OpenPartialHomeomorph S ℂ) {p : S} (hp : p ∈ e₀.source)
    (hp0 : e₀ p = 0) {U : Set S} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ (e : OpenPartialHomeomorph S ℂ) (r : ℝ), 0 < r ∧ p ∈ e.source ∧ e p = 0 ∧
      diamond 1 ⊆ e.target ∧ e.source ⊆ e₀.source ∩ U ∧ ∀ x ∈ e.source, e x = (r : ℂ) * e₀ x := by
  have hW : IsOpen (e₀.target ∩ e₀.symm ⁻¹' U) := e₀.isOpen_inter_preimage_symm hU
  have h0W : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' U := by
    rw [← hp0]
    exact ⟨e₀.map_source hp, by rwa [mem_preimage, e₀.left_inv hp]⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 h0W
  have hc : ((2 / r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨(e₀.restrOpen U hU).transHomeomorph (Homeomorph.mulLeft₀ ((2 / r : ℝ) : ℂ) hc), 2 / r,
    by positivity, ⟨hp, hpU⟩, ?_, fun z hz => ?_, fun x hx => hx, fun x _ => rfl⟩
  · show ((2 / r : ℝ) : ℂ) * e₀ p = 0
    rw [hp0, mul_zero]
  · show ((2 / r : ℝ) : ℂ)⁻¹ * z ∈ e₀.target ∩ e₀.symm ⁻¹' U
    apply hrW
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / r)]
    have h1 : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
    have h2 : (2 / r)⁻¹ = r / 2 := by rw [inv_div]
    rw [h2]
    nlinarith [norm_nonneg z]

/-- In a planar chart whose image contains the closed unit square, no marked point lying over the
square, and in which `K` is the real axis, a smaller square with centre `c` on the real axis and
radius `ρ` is the unit square of another chart with the same properties. -/
theorem exists_chart_sub {K : Set S} (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1)
    (hKe : e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target) {c ρ : ℝ} (hρ : 0 < ρ)
    (hc : |c| + ρ ≤ 1) :
    ∃ e' : OpenPartialHomeomorph S ℂ, diamond 1 ⊆ e'.target ∧
      (∀ x ∈ e'.source ∩ M, e' x ∉ diamond 1) ∧
      e' '' (K ∩ e'.source) = {z | z.im = 0} ∩ e'.target ∧
      ∀ w : ℂ, e'.symm w = e.symm (ρ * w + c) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hmem : ∀ w ∈ diamond 1, (ρ : ℂ) * w + c ∈ diamond 1 := by
    intro w hw
    have hw' : |w.re| + |w.im| ≤ 1 := hw
    show |((ρ : ℂ) * w + c).re| + |((ρ : ℂ) * w + c).im| ≤ 1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    have h1 : |ρ * w.re + c| ≤ ρ * |w.re| + |c| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hρ])
    have h2 : |ρ * w.im| = ρ * |w.im| := by rw [abs_mul, abs_of_pos hρ]
    have h3 : ρ * (|w.re| + |w.im|) ≤ ρ := by nlinarith
    linarith
  refine ⟨e.transHomeomorph (_root_.affineHomeomorph (ρ : ℂ) c hρ').symm,
    fun w hw => he (hmem w hw), fun x hx hx' => ?_, ?_, fun w => rfl⟩
  · have h1 : (ρ : ℂ) * (_root_.affineHomeomorph (ρ : ℂ) c hρ').symm (e x) + c ∈ diamond 1 :=
      hmem _ hx'
    have h2 : (ρ : ℂ) * (_root_.affineHomeomorph (ρ : ℂ) c hρ').symm (e x) + c = e x :=
      (_root_.affineHomeomorph (ρ : ℂ) c hρ').apply_symm_apply (e x)
    rw [h2] at h1
    exact hM x hx h1
  · rw [image_inter_source_eq_iff] at hKe ⊢
    intro x hx
    refine (hKe x hx).trans ?_
    have h1 : e.transHomeomorph (_root_.affineHomeomorph (ρ : ℂ) c hρ').symm x =
        (e x - c) / (ρ : ℂ) := by
      simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply]
      exact affineHomeomorph_symm_apply (ρ : ℂ) c hρ' (e x)
    rw [h1]
    show (e x).im = 0 ↔ ((e x - c) / (ρ : ℂ)).im = 0
    rw [Complex.div_ofReal_im]
    simp [hρ.ne']

/-! ### A free point on an arm -/

/-- Let `K` be the real axis in a planar chart.  If `K` and `L` are in general position at an
unmarked point of an open interval of the axis, some point of that interval is not on `L`. -/
theorem IsGeneralAt.exists_notMem_of_line {K L : Set S} (e : OpenPartialHomeomorph S ℂ)
    (hKe : e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hte : (t : ℂ) ∈ e.target) (htM : e.symm (t : ℂ) ∉ M)
    (h : IsGeneralAt M K L (e.symm (t : ℂ))) :
    ∃ t' ∈ Ioo a b, (t' : ℂ) ∈ e.target ∧ e.symm (t' : ℂ) ∉ L := by
  rcases h with h | ⟨-, f, hxf, hx0, hKf, hLf⟩ | ⟨hxM, -⟩
  · exact ⟨t, ht, hte, h⟩
  · rw [image_inter_source_eq_iff] at hKe hKf hLf
    -- the parameters near `t` whose points lie in the source of the transverse chart
    have hW : IsOpen {s : ℝ | (s : ℂ) ∈ e.target ∩ e.symm ⁻¹' f.source} :=
      (e.isOpen_inter_preimage_symm f.open_source).preimage Complex.continuous_ofReal
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hW.inter isOpen_Ioo) t ⟨⟨hte, hxf⟩, ht⟩
    have ht' : t + ε / 2 ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    obtain ⟨⟨hte', hxf'⟩, hab'⟩ := hεW ht'
    refine ⟨t + ε / 2, hab', hte', fun hL' => ?_⟩
    have hyK : e.symm ((t + ε / 2 : ℝ) : ℂ) ∈ K :=
      (hKe _ (e.map_target hte')).2 (by rw [e.right_inv hte']; exact Complex.ofReal_im _)
    have h1 : (f (e.symm ((t + ε / 2 : ℝ) : ℂ))).im = 0 := (hKf _ hxf').1 hyK
    have h2 : (f (e.symm ((t + ε / 2 : ℝ) : ℂ))).re = 0 := (hLf _ hxf').1 hL'
    have h3 : f (e.symm ((t + ε / 2 : ℝ) : ℂ)) = f (e.symm (t : ℂ)) := by
      rw [hx0]
      exact Complex.ext h2 h1
    have h4 : ((t + ε / 2 : ℝ) : ℂ) = (t : ℂ) := e.symm.injOn hte' hte (f.injOn hxf' hxf h3)
    have h5 : t + ε / 2 = t := Complex.ofReal_injective h4
    linarith
  · exact absurd hxM htM

/-- Let `K` be the real axis in a planar chart whose image contains the closed unit square, no
marked point lying over the square, and let `(a, b)` be an interval inside `[-1, 1]`.  A curve
diagram `L` can be moved, inside the part of the open square over that interval, so that it
misses a point of `K` over the interval, without losing a point of `K` at which `K` and `L` are
in general position. -/
theorem exists_ambientIsotopic_notMem_arm [T2Space S] {K L : Set S} (hL : IsCurveDiagram M L)
    (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1)
    (hKe : e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target) {a b : ℝ} (hab : a < b)
    (ha : -1 ≤ a) (hb : b ≤ 1) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      (∀ x ∈ K, IsGeneralAt M K L x → IsGeneralAt M K L' x) ∧
      (∃ t ∈ Ioo a b, e.symm (t : ℂ) ∉ L') ∧
      L' \ e.symm '' {z | |z.re| + |z.im| < 1 ∧ a < z.re ∧ z.re < b} =
        L \ e.symm '' {z | |z.re| + |z.im| < 1 ∧ a < z.re ∧ z.re < b} := by
  have hreal : ∀ t : ℝ, t ∈ Ioo a b → (t : ℂ) ∈ diamond 1 := fun t ht => by
    show |(t : ℂ).re| + |(t : ℂ).im| ≤ 1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hgood : ∃ t ∈ Ioo a b, IsGeneralAt M K L (e.symm (t : ℂ))
  · -- a point of general position over the interval gives a point off `L`
    obtain ⟨t, ht, hg⟩ := hgood
    have hte := he (hreal t ht)
    have htM : e.symm (t : ℂ) ∉ M := fun h =>
      hM _ ⟨e.map_target hte, h⟩ (by rw [e.right_inv hte]; exact hreal t ht)
    obtain ⟨t', ht', -, htL⟩ := hg.exists_notMem_of_line e hKe ht hte htM
    exact ⟨L, exists_isotopy_refl M L, fun _ _ h => h, ⟨t', ht', htL⟩, rfl⟩
  · -- otherwise push `L` off the middle of the interval, inside a small square
    push Not at hgood
    have hc : |(a + b) / 2| + (b - a) / 4 ≤ 1 := by
      have h : |(a + b) / 2| ≤ 1 - (b - a) / 4 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨e', he', hM', -, hsymm⟩ := exists_chart_sub e he hM hKe (c := (a + b) / 2)
      (ρ := (b - a) / 4) (by linarith) hc
    obtain ⟨L', hLL', h0, hoff⟩ :=
      exists_ambientIsotopic_notMem_of_interior_eq_empty hL.interior_eq_empty e' he' hM'
    -- the points of the small closed square
    have hsq : ∀ w ∈ diamond 1, |(((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ).re| +
        |(((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ).im| < 1 ∧
        a < (((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ).re ∧
        (((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ).re < b := by
      intro w hw
      have hw' : |w.re| + |w.im| ≤ 1 := hw
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_im, Complex.mul_im, add_zero]
      have hρ : (0 : ℝ) < (b - a) / 4 := by linarith
      have h1 : |(b - a) / 4 * w.re| = (b - a) / 4 * |w.re| := by rw [abs_mul, abs_of_pos hρ]
      have h2 : |(b - a) / 4 * w.im| = (b - a) / 4 * |w.im| := by rw [abs_mul, abs_of_pos hρ]
      have h3 : (b - a) / 4 * |w.re| ≤ (b - a) / 4 := by nlinarith [abs_nonneg w.im]
      have h4 : (b - a) / 4 * (|w.re| + |w.im|) ≤ (b - a) / 4 := by nlinarith
      have h5 := abs_le.1 (h1.le.trans h3)
      refine ⟨?_, by linarith [h5.1], by linarith [h5.2]⟩
      have h6 : |(b - a) / 4 * w.re + (a + b) / 2| ≤ (b - a) / 4 * |w.re| + |(a + b) / 2| :=
        (abs_add_le _ _).trans (by rw [h1])
      have h7 : |(a + b) / 2| < 1 - (b - a) / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [h2]
      linarith
    have hsub : e'.symm '' {z | |z.re| + |z.im| < 1} ⊆
        e.symm '' {z | |z.re| + |z.im| < 1 ∧ a < z.re ∧ z.re < b} := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hsq w (show |w.re| + |w.im| ≤ 1 from le_of_lt hw), (hsymm w).symm⟩
    have hsub' : e'.symm '' {z | |z.re| + |z.im| < 1} ⊆ e'.symm '' diamond 1 :=
      image_mono fun z hz => show |z.re| + |z.im| ≤ 1 from le_of_lt hz
    refine ⟨L', hLL', fun x hxK hg => ?_, ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · -- a point of general position is not over the small closed square
      have hx : x ∉ e'.symm '' diamond 1 := by
        rintro ⟨w, hw, rfl⟩
        rw [hsymm] at hxK hg
        obtain ⟨h1, h2, h3⟩ := hsq w hw
        have hz : (((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ) ∈ e.target := he (le_of_lt h1)
        rw [image_inter_source_eq_iff] at hKe
        have him := (hKe _ (e.map_target hz)).1 hxK
        rw [e.right_inv hz] at him
        have hzr : (((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ) =
            (((((b - a) / 4 : ℝ) * w + ((a + b) / 2 : ℝ) : ℂ).re : ℝ) : ℂ) :=
          Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)
        rw [hzr] at hg
        exact hgood _ ⟨h2, h3⟩ hg
      refine hg.of_inter_eq (isClosed_image_symm_diamond e' he').isOpen_compl hx ?_
      ext y
      constructor
      · rintro ⟨hyL, hyO⟩
        have h1 : y ∈ L \ e'.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyO (hsub' h)⟩
        rw [← hoff] at h1
        exact ⟨h1.1, hyO⟩
      · rintro ⟨hyL, hyO⟩
        have h1 : y ∈ L' \ e'.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyO (hsub' h)⟩
        rw [hoff] at h1
        exact ⟨h1.1, hyO⟩
    · have h1 := hsymm 0
      rw [mul_zero, zero_add] at h1
      rwa [← h1]
    · ext y
      constructor
      · rintro ⟨hyL, hyW⟩
        have h1 : y ∈ L' \ e'.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyW (hsub h)⟩
        rw [hoff] at h1
        exact ⟨h1.1, hyW⟩
      · rintro ⟨hyL, hyW⟩
        have h1 : y ∈ L \ e'.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyW (hsub h)⟩
        rw [← hoff] at h1
        exact ⟨h1.1, hyW⟩

/-! ### The step in a line chart -/

/-- Let `K` be the real axis in a planar chart whose image contains the closed unit square, no
marked point lying over the square.  A curve diagram `L` can be moved by an ambient isotopy so
that `K` and the new diagram are in general position at every point of `K` over the closed half
square, and at every point of `K` at which `K` and `L` were in general position.  The move in
the square of a chart in which the diagram misses the two corners on the axis is a hypothesis:
a point of each arm of the axis between the half square and the square is freed first, and the
square with these two corners is a square of another chart. -/
theorem exists_ambientIsotopic_isGeneralAt_half_of [T2Space S] {K L : Set S}
    (hline : ∀ L : Set S, IsCurveDiagram M L → ∀ e : OpenPartialHomeomorph S ℂ,
      diamond 1 ⊆ e.target → (∀ x ∈ e.source ∩ M, e x ∉ diamond 1) →
      e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target → e.symm 1 ∉ L → e.symm (-1) ∉ L →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧
        L' \ e.symm '' {z | |z.re| + |z.im| < 1} = L \ e.symm '' {z | |z.re| + |z.im| < 1} ∧
        ∀ x ∈ K ∩ e.symm '' diamond 1, IsGeneralAt M K L' x)
    (hL : IsCurveDiagram M L) (e : OpenPartialHomeomorph S ℂ) (he : diamond 1 ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, e x ∉ diamond 1)
    (hKe : e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      (∀ x ∈ K, IsGeneralAt M K L x → IsGeneralAt M K L' x) ∧
      ∀ x ∈ K ∩ e.symm '' diamond (1 / 2), IsGeneralAt M K L' x := by
  -- a free point on each arm
  obtain ⟨L₁, hLL₁, hg₁, ⟨t, ht, htL₁⟩, -⟩ :=
    exists_ambientIsotopic_notMem_arm (K := K) hL e he hM hKe (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) le_rfl
  have hL₁ := AmbientIsotopic.isCurveDiagram hLL₁ hL
  obtain ⟨L₂, hL₁L₂, hg₂, ⟨s, hs, hsL₂⟩, hoff₂⟩ :=
    exists_ambientIsotopic_notMem_arm (K := K) hL₁ e he hM hKe (a := -1) (b := -(1 / 2))
      (by norm_num) le_rfl (by norm_num)
  have hL₂ := AmbientIsotopic.isCurveDiagram hL₁L₂ hL₁
  have htd : (t : ℂ) ∈ diamond 1 := by
    show |(t : ℂ).re| + |(t : ℂ).im| ≤ 1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero, abs_le]
    exact ⟨by linarith [ht.1], ht.2.le⟩
  -- the first point is still free
  have htL₂ : e.symm (t : ℂ) ∉ L₂ := by
    intro h
    have h1 : e.symm (t : ℂ) ∈
        L₂ \ e.symm '' {z | |z.re| + |z.im| < 1 ∧ -1 < z.re ∧ z.re < -(1 / 2)} := by
      refine ⟨h, ?_⟩
      rintro ⟨z, ⟨hz1, -, hz3⟩, hzt⟩
      have hzt' : z = (t : ℂ) :=
        e.symm.injOn (he (show |z.re| + |z.im| ≤ 1 from le_of_lt hz1)) (he htd) hzt
      rw [hzt', Complex.ofReal_re] at hz3
      linarith [ht.1]
    rw [hoff₂] at h1
    exact htL₁ h1.1
  -- the square with corners over `s` and `t` is the square of another chart
  have hρ : 0 < (t - s) / 2 := by linarith [ht.1, hs.2]
  have hc : |(t + s) / 2| + (t - s) / 2 ≤ 1 := by
    have h : |(t + s) / 2| ≤ 1 - (t - s) / 2 :=
      abs_le.2 ⟨by linarith [hs.1], by linarith [ht.2]⟩
    linarith
  obtain ⟨e', he', hM', hKe', hsymm⟩ := exists_chart_sub e he hM hKe hρ hc
  have h1' : e'.symm 1 ∉ L₂ := by
    rw [hsymm]
    have h : (((t - s) / 2 : ℝ) : ℂ) * 1 + (((t + s) / 2 : ℝ) : ℂ) = (t : ℂ) := by
      push_cast
      ring
    rwa [h]
  have h2' : e'.symm (-1) ∉ L₂ := by
    rw [hsymm]
    have h : (((t - s) / 2 : ℝ) : ℂ) * (-1) + (((t + s) / 2 : ℝ) : ℂ) = (s : ℂ) := by
      push_cast
      ring
    rwa [h]
  obtain ⟨L₃, hL₂L₃, hoff₃, hg₃⟩ := hline L₂ hL₂ e' he' hM' hKe' h1' h2'
  have hsub' : e'.symm '' {z | |z.re| + |z.im| < 1} ⊆ e'.symm '' diamond 1 :=
    image_mono fun z hz => show |z.re| + |z.im| ≤ 1 from le_of_lt hz
  have hg₃' : ∀ x ∈ K, IsGeneralAt M K L₂ x → IsGeneralAt M K L₃ x := by
    intro x hxK hg
    by_cases hx : x ∈ e'.symm '' diamond 1
    · exact hg₃ x ⟨hxK, hx⟩
    · refine hg.of_inter_eq (isClosed_image_symm_diamond e' he').isOpen_compl hx ?_
      ext y
      constructor
      · rintro ⟨hyL, hyO⟩
        have h1 : y ∈ L₂ \ e'.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyO (hsub' h)⟩
        rw [← hoff₃] at h1
        exact ⟨h1.1, hyO⟩
      · rintro ⟨hyL, hyO⟩
        have h1 : y ∈ L₃ \ e'.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyO (hsub' h)⟩
        rw [hoff₃] at h1
        exact ⟨h1.1, hyO⟩
  refine ⟨L₃, exists_isotopy_trans (exists_isotopy_trans hLL₁ hL₁L₂) hL₂L₃,
    fun x hxK hg => hg₃' x hxK (hg₂ x hxK (hg₁ x hxK hg)), ?_⟩
  -- the half square lies in the new square
  rintro x ⟨hxK, z, hz, rfl⟩
  have hρ' : (((t - s) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  refine hg₃ _ ⟨hxK, (z - ((t + s) / 2 : ℝ)) / ((t - s) / 2 : ℝ), ?_, ?_⟩
  · have hz' : |z.re| + |z.im| ≤ 1 / 2 := hz
    show |((z - ((t + s) / 2 : ℝ)) / (((t - s) / 2 : ℝ) : ℂ)).re| +
      |((z - ((t + s) / 2 : ℝ)) / (((t - s) / 2 : ℝ) : ℂ)).im| ≤ 1
    have e1 : ((z - ((t + s) / 2 : ℝ)) / (((t - s) / 2 : ℝ) : ℂ)).re =
        (z.re - (t + s) / 2) / ((t - s) / 2) := by
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    have e2 : ((z - ((t + s) / 2 : ℝ)) / (((t - s) / 2 : ℝ) : ℂ)).im = z.im / ((t - s) / 2) := by
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [e1, e2, abs_div (z.re - (t + s) / 2) ((t - s) / 2), abs_div z.im ((t - s) / 2),
      abs_of_pos hρ, ← add_div, div_le_one hρ]
    have h1 : |z.re - (t + s) / 2| ≤ |z.re| + |(t + s) / 2| := abs_sub _ _
    have h2 : |(t + s) / 2| ≤ (t - s) / 2 - 1 / 2 :=
      abs_le.2 ⟨by linarith [ht.1], by linarith [hs.2]⟩
    linarith
  · rw [hsymm]
    congr 1
    field_simp
    ring

/-! ### Finitely many points -/

/-- One point of `K` is brought into general position by a move inside a given open
neighbourhood of the point: at an unmarked point the diagram `L` is pushed off the point, the
move at a marked point is a hypothesis. -/
theorem exists_ambientIsotopic_isGeneralAt_point_of [T2Space S] (hM : M.Finite) {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) {p : S} (hp : p ∈ K) {U : Set S}
    (hU : IsOpen U) (hpU : p ∈ U)
    (hmark : p ∈ M →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p := by
  by_cases hpM : p ∈ M
  · exact hmark hpM
  · obtain ⟨e₀, hp₀, hp0⟩ : ∃ e₀ : OpenPartialHomeomorph S ℂ, p ∈ e₀.source ∧ e₀ p = 0 := by
      rcases hK.unmarked p hp hpM with ⟨e₀, h1, h2, -⟩ | ⟨e₀, h1, h2, -⟩
      exacts [⟨e₀, h1, h2⟩, ⟨e₀, h1, h2⟩]
    obtain ⟨e, r, -, hpe, hpe0, hd, hsrc, -⟩ :=
      exists_chart_diamond e₀ hp₀ hp0 (hU.inter hM.isClosed.isOpen_compl) ⟨hpU, hpM⟩
    obtain ⟨L', hLL', h0, hoff⟩ :=
      exists_ambientIsotopic_notMem_of_interior_eq_empty hL.interior_eq_empty e hd
        fun x hx => absurd hx.2 (hsrc hx.1).2.2
    have hsub : e.symm '' {z | |z.re| + |z.im| < 1} ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hsrc (e.map_target (hd (show |z.re| + |z.im| ≤ 1 from le_of_lt hz)))).2.1
    refine ⟨L', hLL', ?_, Or.inl ?_⟩
    · ext y
      constructor
      · rintro ⟨hyL, hyU⟩
        have h1 : y ∈ L' \ e.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyU (hsub h)⟩
        rw [hoff] at h1
        exact ⟨h1.1, hyU⟩
      · rintro ⟨hyL, hyU⟩
        have h1 : y ∈ L \ e.symm '' {z | |z.re| + |z.im| < 1} := ⟨hyL, fun h => hyU (hsub h)⟩
        rw [← hoff] at h1
        exact ⟨h1.1, hyU⟩
    · rwa [← hpe0, e.left_inv hpe] at h0

/-- Finitely many points of `K` are brought into general position: the points are treated one
after the other inside disjoint open neighbourhoods, so that a move does not change the germ of
the diagram at the other points.  The move at a marked point is a hypothesis. -/
theorem exists_ambientIsotopic_isGeneralAt_finite_of [T2Space S] (hM : M.Finite) {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L)
    (hmark : ∀ L : Set S, IsCurveDiagram M L → ∀ p ∈ M, p ∈ K → ∀ U ∈ 𝓝 p,
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p)
    {F : Set S} (hF : F.Finite) (hFK : F ⊆ K) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ ∀ p ∈ F, IsGeneralAt M K L' p := by
  classical
  obtain ⟨U, hU, hdisj⟩ := hF.t2_separation
  have key : ∀ t : Finset S, (∀ p ∈ t, p ∈ F) →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ ∀ p ∈ t, IsGeneralAt M K L' p := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨L, exists_isotopy_refl M L, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert p t hpt ih =>
      intro ht
      obtain ⟨L₁, hLL₁, hgood⟩ := ih fun q hq => ht q (Finset.mem_insert_of_mem hq)
      have hpF : p ∈ F := ht p (Finset.mem_insert_self p t)
      have hL₁ := AmbientIsotopic.isCurveDiagram hLL₁ hL
      obtain ⟨L₂, hL₁L₂, hoff, hp⟩ :=
        exists_ambientIsotopic_isGeneralAt_point_of hM hK hL₁ (hFK hpF) (hU p).2 (hU p).1
          fun hpM => hmark L₁ hL₁ p hpM (hFK hpF) (U p) ((hU p).2.mem_nhds (hU p).1)
      refine ⟨L₂, exists_isotopy_trans hLL₁ hL₁L₂, fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with hqp | hq
      · exact hqp ▸ hp
      · have hqF : q ∈ F := ht q (Finset.mem_insert_of_mem hq)
        have hne : q ≠ p := fun h => hpt (h ▸ hq)
        have hd : Disjoint (U q) (U p) := hdisj hqF hpF hne
        refine (hgood q hq).of_inter_eq (hU q).2 (hU q).1 ?_
        ext y
        constructor
        · rintro ⟨hyL, hyU⟩
          have h1 : y ∈ L₁ \ U p := ⟨hyL, fun h => Set.disjoint_left.1 hd hyU h⟩
          rw [← hoff] at h1
          exact ⟨h1.1, hyU⟩
        · rintro ⟨hyL, hyU⟩
          have h1 : y ∈ L₂ \ U p := ⟨hyL, fun h => Set.disjoint_left.1 hd hyU h⟩
          rw [hoff] at h1
          exact ⟨h1.1, hyU⟩
  obtain ⟨L', h1, h2⟩ := key hF.toFinset fun p hp => hF.mem_toFinset.1 hp
  exact ⟨L', h1, fun p hp => h2 p (hF.mem_toFinset.2 hp)⟩

/-! ### Finitely many line charts -/

/-- The step in a line chart, repeated for finitely many charts: the points of `K` over the half
squares of all of them are brought into general position, and no point of general position is
lost. -/
theorem exists_ambientIsotopic_isGeneralAt_charts_of [T2Space S] {K L : Set S}
    (hline : ∀ L : Set S, IsCurveDiagram M L → ∀ e : OpenPartialHomeomorph S ℂ,
      diamond 1 ⊆ e.target → (∀ x ∈ e.source ∩ M, e x ∉ diamond 1) →
      e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target → e.symm 1 ∉ L → e.symm (-1) ∉ L →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧
        L' \ e.symm '' {z | |z.re| + |z.im| < 1} = L \ e.symm '' {z | |z.re| + |z.im| < 1} ∧
        ∀ x ∈ K ∩ e.symm '' diamond 1, IsGeneralAt M K L' x)
    (hL : IsCurveDiagram M L) {ι : Type*} (t : Finset ι) (e : ι → OpenPartialHomeomorph S ℂ)
    (he : ∀ i ∈ t, diamond 1 ⊆ (e i).target)
    (hM : ∀ i ∈ t, ∀ x ∈ (e i).source ∩ M, e i x ∉ diamond 1)
    (hKe : ∀ i ∈ t, e i '' (K ∩ (e i).source) = {z | z.im = 0} ∩ (e i).target) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      (∀ x ∈ K, IsGeneralAt M K L x → IsGeneralAt M K L' x) ∧
      ∀ i ∈ t, ∀ x ∈ K ∩ (e i).symm '' diamond (1 / 2), IsGeneralAt M K L' x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨L, exists_isotopy_refl M L, fun _ _ h => h,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i t hit ih =>
    obtain ⟨L₁, hLL₁, hg₁, hgood⟩ := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
      (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hKe j (Finset.mem_insert_of_mem hj))
    have hi := Finset.mem_insert_self i t
    obtain ⟨L₂, hL₁L₂, hg₂, hgood₂⟩ := exists_ambientIsotopic_isGeneralAt_half_of hline
      (AmbientIsotopic.isCurveDiagram hLL₁ hL) (e i) (he i hi) (hM i hi) (hKe i hi)
    refine ⟨L₂, exists_isotopy_trans hLL₁ hL₁L₂, fun x hxK hg => hg₂ x hxK (hg₁ x hxK hg),
      fun j hj x hx => ?_⟩
    rcases Finset.mem_insert.1 hj with hji | hj
    · exact hgood₂ x (hji ▸ hx)
    · exact hg₂ x hx.1 (hgood j hj x hx)

/-! ### General position -/

/-- Let `K` and `L` be curve diagrams on a Hausdorff marked surface with finitely many marked
points.  Then `L` is ambient isotopic to a diagram in general position with `K`, as soon as the
two local moves are available: at a marked point of `K` a diagram can be moved, inside any
neighbourhood of the point, into general position with `K` there; and in the square of a chart
in which `K` is the real axis, a diagram which misses the two corners on the axis can be moved,
inside the open square, into general position with `K` at all points of `K` over the closed
square.

First the marked points and the crossings of `K` are treated.  The points of `K` at which the
diagrams are not in general position then form a compact set of line points of `K`, which is
covered by the half squares of finitely many line charts. -/
theorem exists_ambientIsotopic_inGeneralPosition_of [T2Space S] (hM : M.Finite) {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L)
    (hmark : ∀ L : Set S, IsCurveDiagram M L → ∀ p ∈ M, p ∈ K → ∀ U ∈ 𝓝 p,
      ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p)
    (hline : ∀ L : Set S, IsCurveDiagram M L → ∀ e : OpenPartialHomeomorph S ℂ,
      diamond 1 ⊆ e.target → (∀ x ∈ e.source ∩ M, e x ∉ diamond 1) →
      e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target → e.symm 1 ∉ L → e.symm (-1) ∉ L →
      ∃ L' : Set S, AmbientIsotopic M L L' ∧
        L' \ e.symm '' {z | |z.re| + |z.im| < 1} = L \ e.symm '' {z | |z.re| + |z.im| < 1} ∧
        ∀ x ∈ K ∩ e.symm '' diamond 1, IsGeneralAt M K L' x) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ InGeneralPosition M K L' := by
  -- the marked points and the crossings of `K`
  have hF : ((K ∩ M) ∪ {p | IsCrossing M K p}).Finite := hK.finite_marked.union hK.finite_crossings
  obtain ⟨L₀, hLL₀, hgood₀⟩ := exists_ambientIsotopic_isGeneralAt_finite_of hM hK hL hmark hF
    (by
      rintro p (hp | hp)
      exacts [hp.1, hp.1])
  have hL₀ := AmbientIsotopic.isCurveDiagram hLL₀ hL
  -- the points of `K` which are not in general position form a compact set
  have hBc : IsCompact (K ∩ {x | ¬ IsGeneralAt M K L₀ x}) := by
    refine hK.isCompact.of_isClosed_subset ?_ inter_subset_left
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxK : x ∈ K
    · have hg : IsGeneralAt M K L₀ x := by
        by_contra h
        exact hx ⟨hxK, h⟩
      obtain ⟨V, hV, hVK⟩ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hg.eventually hL₀.isCompact.isClosed)
      exact Filter.mem_of_superset hV fun y hy hyB => hyB.2 (hVK ⟨hy, hyB.1⟩)
    · exact Filter.mem_of_superset (hK.isCompact.isClosed.isOpen_compl.mem_nhds hxK)
        fun y hy hyB => hy hyB.1
  -- each of them has a line chart
  have hchart : ∀ x ∈ K ∩ {x | ¬ IsGeneralAt M K L₀ x}, ∃ e : OpenPartialHomeomorph S ℂ,
      x ∈ e.source ∧ e x = 0 ∧ diamond 1 ⊆ e.target ∧ (∀ y ∈ e.source ∩ M, e y ∉ diamond 1) ∧
      e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target := by
    intro x hx
    have hxM : x ∉ M := fun h => hx.2 (hgood₀ x (Or.inl ⟨hx.1, h⟩))
    have hlin : ∃ e₀ : OpenPartialHomeomorph S ℂ, x ∈ e₀.source ∧ e₀ x = 0 ∧
        e₀ '' (K ∩ e₀.source) = {z | z.im = 0} ∩ e₀.target := by
      rcases hK.unmarked x hx.1 hxM with h | h
      · exact h
      · exact absurd (hgood₀ x (Or.inr ⟨hx.1, hxM, h⟩)) hx.2
    obtain ⟨e₀, hx₀, hx0, hK₀⟩ := hlin
    obtain ⟨e, r, hr, hxe, hxe0, hd, hsrc, hsc⟩ :=
      exists_chart_diamond e₀ hx₀ hx0 hM.isClosed.isOpen_compl hxM
    refine ⟨e, hxe, hxe0, hd, fun y hy => absurd hy.2 (hsrc hy.1).2, ?_⟩
    rw [image_inter_source_eq_iff] at hK₀ ⊢
    intro y hy
    rw [hK₀ y (hsrc hy).1, hsc y hy]
    simp [hr.ne']
  choose e hxe hxe0 hd hMe hKe using hchart
  -- finitely many half squares cover the set
  obtain ⟨t, ht⟩ := hBc.elim_nhds_subcover'
    (fun x hx => (e x hx).symm '' {z | |z.re| + |z.im| < 1 / 2}) fun x hx => by
      have hO : IsOpen {z : ℂ | |z.re| + |z.im| < 1 / 2} :=
        isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
          (continuous_abs.comp Complex.continuous_im)) continuous_const
      have hsub : {z : ℂ | |z.re| + |z.im| < 1 / 2} ⊆ (e x hx).target := fun z hz =>
        hd x hx (show |z.re| + |z.im| ≤ 1 from by
          have hz' : |z.re| + |z.im| < 1 / 2 := hz
          linarith)
      refine ((e x hx).isOpen_image_symm_of_subset_target hO hsub).mem_nhds ⟨0, ?_, ?_⟩
      · show |(0 : ℂ).re| + |(0 : ℂ).im| < 1 / 2
        simp
      · rw [← hxe0 x hx, (e x hx).left_inv (hxe x hx)]
  obtain ⟨L', hL₀L', hg, hgood⟩ := exists_ambientIsotopic_isGeneralAt_charts_of hline hL₀ t
    (fun x => e x x.2) (fun x _ => hd x x.2) (fun x _ => hMe x x.2) (fun x _ => hKe x x.2)
  have hLL' := exists_isotopy_trans hLL₀ hL₀L'
  refine ⟨L', hLL', inGeneralPosition_of_forall_isGeneralAt hK
    (AmbientIsotopic.isCurveDiagram hLL' hL) fun x hxK => ?_⟩
  by_cases hx : IsGeneralAt M K L₀ x
  · exact hg x hxK hx
  · obtain ⟨i, hi, z, hz, hzx⟩ : ∃ i ∈ t, x ∈ (e i i.2).symm '' {z | |z.re| + |z.im| < 1 / 2} := by
      simpa using ht ⟨hxK, hx⟩
    exact hgood i hi x ⟨hxK, z, show |z.re| + |z.im| ≤ 1 / 2 from le_of_lt hz, hzx⟩

/-- Let `K` and `L` be curve diagrams on a Hausdorff marked surface with finitely many marked
points.  Then `L` is ambient isotopic to a curve diagram in general position with `K`: transverse
to `K`, the union being a curve diagram. -/
theorem exists_ambientIsotopic_inGeneralPosition [T2Space S] (hM : M.Finite) {K L : Set S}
    (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ InGeneralPosition M K L' :=
  exists_ambientIsotopic_inGeneralPosition_of hM hK hL
    (fun _ hL' _ hp hpK _ hU => exists_ambientIsotopic_isGeneralAt_marked_of hK hL' hp hpK
      (fun _ _ hdK hdL hKp hLp =>
        exists_ambientIsotopic_isGeneralAt_planar hM hp hpK hdK hdL hKp hLp hU)
      (fun _ _ hdK hdL hdK' hdL' hKp hLp =>
        exists_ambientIsotopic_isGeneralAt_halfPlanar hM hp hpK hdK hdL hdK' hdL' hKp hLp hU))
    (fun _ hL' e he hMe hKe h1 h2 =>
      exists_ambientIsotopic_isGeneralAt_of_line hL' e he hMe hKe h1 h2)

end MarkedSurface
