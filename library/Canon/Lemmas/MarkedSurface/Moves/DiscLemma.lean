/-
The disc lemma: a state sum of a union does not change under a crosscut move.
-/
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed
import Canon.Lemmas.Jordan.Ladder

/-!
# The disc lemma for a crosscut move

Let `K` and `L` be diagrams in general position on a marked surface and let `L'` come from `L`
by a crosscut move in a disc `B` whose boundary circle `C` is in general position with `K` and
passes through no common point of `K` and `L`.  The old crosscut `L ∩ B` and the new one
`L' ∩ B` have the same end points `a`, `b` on `C`; with one of the two arcs `Γ₁` of `C` between
`a` and `b` each of them bounds a disc, and the diagram `K ∪ L` is changed into `K ∪ L'` by two
sweeps, of the old crosscut onto `Γ₁` and of `Γ₁` onto the new crosscut.  The rest of the diagram
during both sweeps is `K` together with the part of `L` off the interior of `B`.

## Main results

* `MarkedSurface.planarAt_line_of_corner`: a set that is, in a planar chart, the union of a
  half of the real axis and a half of the imaginary axis is a line in a planar chart.
* `MarkedSurface.exists_halfAxis_of_isArc`: near a common end point, one of the two arcs of a
  circle is a half of the line that the circle is in a planar chart.
* `MarkedSurface.isCurveDiagram_union_diff_union_arc`: the diagram between the two sweeps, bent
  at `a` and `b`, is a curve diagram.
* `MarkedSurface.isSweep_of_crosscut`: a crosscut and an arc of the boundary circle form a sweep.
* `MarkedSurface.union_eq_of_isCrosscutMove_of`: a function that does not change under sweeps
  takes the same value on `K ∪ L` and on `K ∪ L'`.
-/

open Topology Set Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### A corner is a line -/

/-- A set which in a planar chart at `x`, on a neighbourhood of `x`, is the union of a half of
the real axis and a half of the imaginary axis, is a line in a planar chart at `x`: the chart is
turned by an eighth and followed by the shear `z ↦ z - |re z| i`, which flattens the graph of the
absolute value. -/
theorem planarAt_line_of_corner {X : Set S} {x : S} (e : OpenPartialHomeomorph S ℂ)
    (hx : x ∈ e.source) (hx0 : e x = 0) {U : Set S} (hU : IsOpen U) (hxU : x ∈ U) {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hX : ∀ y ∈ e.source, y ∈ U →
      (y ∈ X ↔ (e y).im = 0 ∧ 0 ≤ s * (e y).re ∨ (e y).re = 0 ∧ 0 ≤ t * (e y).im)) :
    PlanarAt X x {z | z.im = 0} := by
  have hc : (⟨t, s⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 : s = 0 := congrArg Complex.im h
    rcases hs with hs | hs <;> rw [hs] at h1 <;> norm_num at h1
  set φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (⟨t, s⟩ : ℂ) hc).trans
    (shear (fun u => -|u|) (by fun_prop)) with hφ
  have hφim : ∀ z : ℂ, (φ z).im = s * z.re + t * z.im - |t * z.re - s * z.im| := by
    intro z
    simp only [hφ, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, shear_apply,
      Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have key : ∀ y ∈ e.source, y ∈ U → (y ∈ X ↔ φ (e y) ∈ {z : ℂ | z.im = 0}) := by
    intro y hy hyU
    rw [hX y hy hyU, mem_ofPred_eq, hφim]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        rcases abs_cases (t * (e y).re - s * (e y).im) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
    · intro h
      rcases abs_cases (t * (e y).re - s * (e y).im) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨e', hxe', hx0', hX', -⟩ := exists_chart_of_forall_of_isOpen e hx hU hxU φ
    (K₁ := X) (K₂ := X) (A₁ := {z | z.im = 0}) (A₂ := {z | z.im = 0}) key key
  refine ⟨e', hxe', ?_, hX'⟩
  rw [hx0', hx0]
  apply Complex.ext
  · simp [hφ, shear_apply]
  · rw [hφim]
    simp

/-! ### The two arcs of a circle at a common end point -/

/-- Let the circle `C` be the union of two arcs `Γ₁`, `Γ₂` from `a` to `b` with no other common
point, and let `C` be the imaginary axis in a planar chart at `a`.  Near `a` the arc `Γ₁` is one
half of the imaginary axis: each open half of the axis is connected and misses the common points
of the two arcs, so it lies in one of them, and neither arc contains both halves. -/
theorem exists_halfAxis_of_isArc [T2Space S] {Γ₁ Γ₂ C : Set S} {a b : S}
    (h₁ : Jordan.IsArc Γ₁ a b) (h₂ : Jordan.IsArc Γ₂ a b) (hΓ : Γ₁ ∪ Γ₂ = C)
    (hint : Γ₁ ∩ Γ₂ = {a, b}) (e : OpenPartialHomeomorph S ℂ) (ha : a ∈ e.source)
    (ha0 : e a = 0) (hC : ∀ y ∈ e.source, (y ∈ C ↔ (e y).re = 0)) :
    ∃ r > 0, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ball (0 : ℂ) r ⊆ e.target ∧
      ∀ y ∈ e.source, e y ∈ ball (0 : ℂ) r → (y ∈ Γ₁ ↔ (e y).re = 0 ∧ 0 ≤ t * (e y).im) := by
  have hab : a ≠ b := h₁.ne
  -- a ball in the target whose points do not come from `b`
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' {b}ᶜ) :=
    e.symm.isOpen_inter_preimage isOpen_compl_singleton
  have h0W : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' {b}ᶜ := by
    refine ⟨ha0 ▸ e.map_source ha, ?_⟩
    rw [mem_preimage, ← ha0, e.left_inv ha]
    exact hab
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 h0W
  have hrt : ball (0 : ℂ) r ⊆ e.target := fun z hz => (hrW hz).1
  -- the two open halves of the imaginary axis in the ball
  set g : ℝ → ℝ → S := fun u τ => e.symm (((u * τ : ℝ) : ℂ) * Complex.I) with hg
  have hgball : ∀ u : ℝ, (u = 1 ∨ u = -1) → ∀ τ ∈ Ioo 0 r,
      ((u * τ : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) r := by
    intro u hu τ hτ
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hτ.1]
    rcases hu with rfl | rfl <;> simp [hτ.2]
  have hgc : ∀ u : ℝ, (u = 1 ∨ u = -1) → ContinuousOn (g u) (Ioo 0 r) := fun u hu =>
    e.continuousOn_symm.comp (by fun_prop) fun τ hτ => hrt (hgball u hu τ hτ)
  have hgC : ∀ u : ℝ, (u = 1 ∨ u = -1) → ∀ τ ∈ Ioo 0 r,
      g u τ ∈ C ∧ g u τ ≠ a ∧ g u τ ≠ b := by
    intro u hu τ hτ
    have hz := hgball u hu τ hτ
    have hsrc : g u τ ∈ e.source := e.map_target (hrt hz)
    have hval : e (g u τ) = ((u * τ : ℝ) : ℂ) * Complex.I := e.right_inv (hrt hz)
    refine ⟨(hC _ hsrc).2 (by rw [hval]; simp), fun h => ?_, fun h => (hrW hz).2 h⟩
    rw [h, ha0] at hval
    have him := congrArg Complex.im hval
    simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
    rcases hu with rfl | rfl <;> linarith [hτ.1]
  have hsplit : ∀ u : ℝ, (u = 1 ∨ u = -1) →
      g u '' Ioo 0 r ⊆ Γ₁ ∨ g u '' Ioo 0 r ⊆ Γ₂ := by
    intro u hu
    have hpre : IsPreconnected (g u '' Ioo 0 r) := isPreconnected_Ioo.image _ (hgc u hu)
    refine isPreconnected_iff_subset_of_disjoint_closed.1 hpre Γ₁ Γ₂ h₁.isClosed h₂.isClosed
      ?_ ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [hΓ]
      exact (hgC u hu τ hτ).1
    · rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨τ, hτ, rfl⟩, hx⟩
      have hx' : g u τ ∈ ({a, b} : Set S) := hint ▸ hx
      rcases hx' with h | h
      · exact (hgC u hu τ hτ).2.1 h
      · exact (hgC u hu τ hτ).2.2 h
  -- a point of the circle near `a` off the real axis lies on one of the two halves
  have hmem : ∀ y ∈ e.source, e y ∈ ball (0 : ℂ) r → (e y).re = 0 → ∀ u : ℝ,
      (u = 1 ∨ u = -1) → 0 < u * (e y).im → y ∈ g u '' Ioo 0 r := by
    intro y hy hyr hre u hu hpos
    refine ⟨u * (e y).im, ⟨hpos, ?_⟩, ?_⟩
    · have hn : ‖e y‖ < r := mem_ball_zero_iff.1 hyr
      have him : |(e y).im| ≤ ‖e y‖ := Complex.abs_im_le_norm _
      rcases hu with rfl | rfl
      · linarith [le_abs_self (e y).im]
      · linarith [neg_abs_le (e y).im]
    · have hval : ((u * (u * (e y).im) : ℝ) : ℂ) * Complex.I = e y := by
        apply Complex.ext
        · simp [hre]
        · rcases hu with rfl | rfl <;> simp
      simp only [hg]
      rw [hval, e.left_inv hy]
  -- neither arc contains both halves
  have hnot : ∀ Γ Γ' : Set S, Jordan.IsArc Γ' a b → Γ ∩ Γ' = {a, b} → Γ' ⊆ C →
      ¬ (g 1 '' Ioo 0 r ⊆ Γ ∧ g (-1) '' Ioo 0 r ⊆ Γ) := by
    rintro Γ Γ' hΓ' hΓΓ' hΓ'C ⟨hp, hn⟩
    have hopen : IsOpen (e.source ∩ e ⁻¹' ball (0 : ℂ) r) := e.isOpen_inter_preimage isOpen_ball
    have hamem : a ∈ e.source ∩ e ⁻¹' ball (0 : ℂ) r :=
      ⟨ha, by rw [mem_preimage, ha0]; exact mem_ball_self hr⟩
    obtain ⟨y, hyO, hyΓ', hyab⟩ := mem_closure_iff.1 hΓ'.left_mem_closure_diff _ hopen hamem
    have hre : (e y).re = 0 := (hC y hyO.1).1 (hΓ'C hyΓ')
    have hya : y ≠ a := fun h => hyab (Or.inl h)
    have hyb : y ≠ b := fun h => hyab (Or.inr h)
    have him : (e y).im ≠ 0 := fun him =>
      hya (e.injOn hyO.1 ha (by rw [ha0]; exact Complex.ext hre him))
    have hyΓ : y ∈ Γ := by
      rcases lt_or_gt_of_ne him with hneg | hpos
      · exact hn (hmem y hyO.1 hyO.2 hre (-1) (Or.inr rfl) (by linarith))
      · exact hp (hmem y hyO.1 hyO.2 hre 1 (Or.inl rfl) (by linarith))
    have hy' : y ∈ ({a, b} : Set S) := hΓΓ' ▸ ⟨hyΓ, hyΓ'⟩
    rcases hy' with h | h
    · exact hya h
    · exact hyb h
  have h11 := hnot Γ₁ Γ₂ h₂ hint (hΓ ▸ subset_union_right)
  have h22 := hnot Γ₂ Γ₁ h₁ (by rw [inter_comm]; exact hint) (hΓ ▸ subset_union_left)
  obtain ⟨t, ht, hpos, hneg⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ g t '' Ioo 0 r ⊆ Γ₁ ∧
      g (-t) '' Ioo 0 r ⊆ Γ₂ := by
    rcases hsplit 1 (Or.inl rfl) with hp | hp <;> rcases hsplit (-1) (Or.inr rfl) with hn | hn
    · exact (h11 ⟨hp, hn⟩).elim
    · exact ⟨1, Or.inl rfl, hp, hn⟩
    · exact ⟨-1, Or.inr rfl, hn, by rwa [neg_neg]⟩
    · exact (h22 ⟨hp, hn⟩).elim
  refine ⟨r, hr, t, ht, hrt, fun y hy hyr => ⟨fun hyΓ₁ => ?_, fun ⟨hre, him⟩ => ?_⟩⟩
  · have hre : (e y).re = 0 := (hC y hy).1 (hΓ ▸ Or.inl hyΓ₁)
    refine ⟨hre, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hy2 : y ∈ Γ₂ := hneg (hmem y hy hyr hre (-t)
      (by rcases ht with rfl | rfl <;> simp) (by linarith))
    have hy' : y ∈ ({a, b} : Set S) := hint ▸ ⟨hyΓ₁, hy2⟩
    rcases hy' with h | h
    · rw [h, ha0] at hlt
      simp at hlt
    · have hb' : e.symm (e y) ∈ ({b}ᶜ : Set S) := (hrW hyr).2
      rw [e.left_inv hy] at hb'
      exact hb' h
  · rcases eq_or_lt_of_le him with h0 | hpos'
    · have him0 : (e y).im = 0 := by rcases ht with rfl | rfl <;> linarith
      have hya : y = a := e.injOn hy ha (by rw [ha0]; exact Complex.ext hre him0)
      rw [hya]
      exact h₁.left_mem
    · exact hpos (hmem y hy hyr hre t ht hpos')

/-! ### The diagram between the two sweeps -/

/-- The corner of the diagram between the two sweeps at an end point `a` of the crosscut: in the
chart in which `L` and the circle `C` are the two axes, the disc is a closed half-plane, the part
of `L` off the interior of the disc a half of the real axis, and the arc `Γ₁` a half of the
imaginary axis. -/
private theorem planarAt_line_of_crosscut_end [T2Space S] {K L B C Γ₁ Γ₂ : Set S} {a b : S}
    (hKc : IsClosed K) (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : Disjoint B M)
    (hLC : L ∩ C = {a, b}) (hT : Transverse M L C) (hΓ₁ : Jordan.IsArc Γ₁ a b)
    (hΓ₂ : Jordan.IsArc Γ₂ a b) (hΓ : Γ₁ ∪ Γ₂ = C) (hint : Γ₁ ∩ Γ₂ = {a, b}) (hKa : a ∉ K) :
    PlanarAt (K ∪ L \ (B \ C) ∪ Γ₁) a {z | z.im = 0} := by
  have haLC : a ∈ L ∩ C := hLC ▸ Or.inl rfl
  have haM : a ∉ M := fun h => Set.disjoint_left.1 hBM (hB.circle_subset_disc haLC.2) h
  obtain ⟨e, hae, ha0, hLe, hCe⟩ := hT.1 a haLC haM
  obtain ⟨r₁, hr₁, s, hs, -, hside⟩ := hB.exists_side hBo e hae ha0 hCe
  rw [image_inter_source_eq_iff] at hLe hCe
  obtain ⟨r₂, hr₂, t, ht, -, harc⟩ := exists_halfAxis_of_isArc hΓ₁ hΓ₂ hΓ hint e hae ha0 hCe
  refine planarAt_line_of_corner e hae ha0
    (U := e.source ∩ e ⁻¹' ball (0 : ℂ) (min r₁ r₂) ∩ Kᶜ) (s := -s) (t := t)
    ((e.isOpen_inter_preimage isOpen_ball).inter hKc.isOpen_compl)
    ⟨⟨hae, by rw [mem_preimage, ha0]; exact mem_ball_self (lt_min hr₁ hr₂)⟩, hKa⟩
    (by rcases hs with rfl | rfl <;> simp) ht ?_
  rintro y hy ⟨⟨-, hyr⟩, hyK⟩
  have hL' : y ∈ L ↔ (e y).im = 0 := hLe y hy
  have hC' : y ∈ C ↔ (e y).re = 0 := hCe y hy
  have hB' : y ∈ B ↔ 0 ≤ s * (e y).re := hside y hy (ball_subset_ball (min_le_left _ _) hyr)
  have hΓ' := harc y hy (ball_subset_ball (min_le_right _ _) hyr)
  have hiff : ¬ (0 ≤ s * (e y).re ∧ ¬ (e y).re = 0) ↔ 0 ≤ -s * (e y).re := by
    constructor
    · intro h
      by_contra hlt
      rw [not_le] at hlt
      refine h ⟨by linarith, fun h0 => ?_⟩
      rw [h0] at hlt
      simp at hlt
    · rintro h ⟨h1, h2⟩
      refine h2 ?_
      rcases hs with rfl | rfl <;> linarith
  have hyK' : y ∉ K := hyK
  simp only [mem_union, mem_sdiff, hyK', false_or, hL', hC', hB', hΓ', hiff]

/-- **The diagram between the two sweeps.**  Let `K` be a curve diagram whose unions with a
compact set `L` and with the boundary circle `C` of a disc `B` without marked points are curve
diagrams, let `L` meet `C` transversally, in two points `a`, `b` off `K`, and let `Γ₁` be one of
the two arcs of `C` between `a` and `b`.  Then `K`, the part of `L` off the interior of the disc
and the arc `Γ₁` form a curve diagram: it is bent at `a` and `b`, and elsewhere it agrees
locally with `K ∪ L`, with `K ∪ C` or with `K`. -/
theorem isCurveDiagram_union_diff_union_arc [T2Space S] {K L B C Γ₁ Γ₂ : Set S} {a b : S}
    (hK : IsCurveDiagram M K) (hL : IsCompact L) (hKL : IsCurveDiagram M (K ∪ L))
    (hKC : IsCurveDiagram M (K ∪ C)) (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hBM : Disjoint B M) (hLC : L ∩ C = {a, b}) (hT : Transverse M L C)
    (hΓ₁ : Jordan.IsArc Γ₁ a b) (hΓ₂ : Jordan.IsArc Γ₂ a b) (hΓ : Γ₁ ∪ Γ₂ = C)
    (hint : Γ₁ ∩ Γ₂ = {a, b}) (hKa : a ∉ K) (hKb : b ∉ K) :
    IsCurveDiagram M (K ∪ L \ (B \ C) ∪ Γ₁) := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hLc : IsClosed L := hL.isClosed
  have hBc : IsClosed B := IsDisk.isClosed_disc hB
  have hCB : C ⊆ B := hB.circle_subset_disc
  have hΓ₁C : Γ₁ ⊆ C := hΓ ▸ subset_union_left
  -- where the diagram agrees with `K ∪ L`, with `K`, and with `K ∪ C`
  have hout : (K ∪ L \ (B \ C) ∪ Γ₁) ∩ Bᶜ = (K ∪ L) ∩ Bᶜ := by
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
    constructor
    · rintro ⟨(hy | ⟨hy, -⟩) | hy, hyB⟩
      exacts [⟨Or.inl hy, hyB⟩, ⟨Or.inr hy, hyB⟩, (hyB (hCB (hΓ₁C hy))).elim]
    · rintro ⟨hy | hy, hyB⟩
      exacts [⟨Or.inl (Or.inl hy), hyB⟩, ⟨Or.inl (Or.inr ⟨hy, fun h => hyB h.1⟩), hyB⟩]
  have hin : (K ∪ L \ (B \ C) ∪ Γ₁) ∩ (B \ C) = K ∩ (B \ C) := by
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨(hy | ⟨-, hy⟩) | hy, hyB⟩
      exacts [⟨hy, hyB⟩, (hy hyB).elim, (hyB.2 (hΓ₁C hy)).elim]
    · rintro ⟨hy, hyB⟩
      exact ⟨Or.inl (Or.inl hy), hyB⟩
  have h1 : (K ∪ L \ (B \ C) ∪ Γ₁) ∩ (Lᶜ ∩ Γ₂ᶜ) = (K ∪ C) ∩ (Lᶜ ∩ Γ₂ᶜ) := by
    ext y
    simp only [← hΓ, mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
    tauto
  have h2 : (K ∪ L \ (B \ C) ∪ Γ₁) ∩ (Lᶜ ∩ Γ₁ᶜ) = K ∩ (Lᶜ ∩ Γ₁ᶜ) := by
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
    tauto
  refine ⟨(hK.isCompact.union (hL.diff hBo)).union hΓ₁.isCompact, fun p hp hpM => ?_,
    fun p hp hpM => ?_, ?_⟩
  · by_cases hpB : p ∈ B
    · by_cases hpC : p ∈ C
      · by_cases hpa : p = a
        · subst hpa
          exact Or.inl (planarAt_line_of_crosscut_end hKc hB hBo hBM hLC hT hΓ₁ hΓ₂ hΓ hint hKa)
        by_cases hpb : p = b
        · subst hpb
          exact Or.inl (planarAt_line_of_crosscut_end hKc hB hBo hBM
            (by rw [pair_comm]; exact hLC) hT hΓ₁.symm hΓ₂.symm hΓ
            (by rw [pair_comm]; exact hint) hKb)
        have hpL : p ∉ L := fun h => by
          have hp' : p ∈ ({a, b} : Set S) := hLC ▸ ⟨h, hpC⟩
          rcases hp' with h | h
          exacts [hpa h, hpb h]
        by_cases hp1 : p ∈ Γ₁
        · have hp2 : p ∉ Γ₂ := fun h => by
            have hp' : p ∈ ({a, b} : Set S) := hint ▸ ⟨hp1, h⟩
            rcases hp' with h | h
            exacts [hpa h, hpb h]
          have hU : IsOpen (Lᶜ ∩ Γ₂ᶜ) := hLc.isOpen_compl.inter hΓ₂.isClosed.isOpen_compl
          rcases hKC.unmarked p (Or.inr hpC) hpM with h | h
          · exact Or.inl (h.of_inter_eq hU ⟨hpL, hp2⟩ h1.symm)
          · exact Or.inr (h.of_inter_eq hU ⟨hpL, hp2⟩ h1.symm)
        · have hU : IsOpen (Lᶜ ∩ Γ₁ᶜ) := hLc.isOpen_compl.inter hΓ₁.isClosed.isOpen_compl
          have hpK : p ∈ K := ((Set.ext_iff.1 h2 p).1 ⟨hp, hpL, hp1⟩).1
          rcases hK.unmarked p hpK hpM with h | h
          · exact Or.inl (h.of_inter_eq hU ⟨hpL, hp1⟩ h2.symm)
          · exact Or.inr (h.of_inter_eq hU ⟨hpL, hp1⟩ h2.symm)
      · have hpK : p ∈ K := ((Set.ext_iff.1 hin p).1 ⟨hp, hpB, hpC⟩).1
        rcases hK.unmarked p hpK hpM with h | h
        · exact Or.inl (h.of_inter_eq hBo ⟨hpB, hpC⟩ hin.symm)
        · exact Or.inr (h.of_inter_eq hBo ⟨hpB, hpC⟩ hin.symm)
    · have hpKL : p ∈ K ∪ L := ((Set.ext_iff.1 hout p).1 ⟨hp, hpB⟩).1
      rcases hKL.unmarked p hpKL hpM with h | h
      · exact Or.inl (h.of_inter_eq hBc.isOpen_compl hpB hout.symm)
      · exact Or.inr (h.of_inter_eq hBc.isOpen_compl hpB hout.symm)
  · have hpB : p ∉ B := fun h => Set.disjoint_left.1 hBM h hpM
    have hpKL : p ∈ K ∪ L := ((Set.ext_iff.1 hout p).1 ⟨hp, hpB⟩).1
    obtain ⟨dirs, hne, hnorm, h | ⟨him, h⟩⟩ := hKL.marked p hpKL hpM
    · exact ⟨dirs, hne, hnorm, Or.inl (h.of_inter_eq hBc.isOpen_compl hpB hout.symm)⟩
    · exact ⟨dirs, hne, hnorm, Or.inr ⟨him, h.of_inter_eq hBc.isOpen_compl hpB hout.symm⟩⟩
  · refine hKL.finite_marked.subset ?_
    rintro y ⟨hy, hyM⟩
    have hyB : y ∉ B := fun h => Set.disjoint_left.1 hBM h hyM
    exact ⟨((Set.ext_iff.1 hout y).1 ⟨hy, hyB⟩).1, hyM⟩

/-! ### The two sweeps -/

/-- **A crosscut and an arc of the circle form a sweep.**  Let `K` be in general position with
`L` and transverse to the boundary circle `C` of a disc `B` without marked points, let `L` meet
`C` in two points `a`, `b` off `K` and `B` in an arc from `a` to `b`, and let this arc bound a
disc `E` in `B` together with one of the two arcs `Γ₁` of `C` between `a` and `b`.  Then the
crosscut `L ∩ B` is swept onto `Γ₁` across `E`, the rest of the diagram being `K` together with
the part of `L` off the interior of `B`. -/
theorem isSweep_of_crosscut [T2Space S] {K L B C Γ₁ Γ₂ E : Set S} {a b : S}
    (hKc : IsClosed K) (hLc : IsClosed L) (hKL : InGeneralPosition M K L)
    (hKC : Transverse M K C) (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : Disjoint B M)
    (hLC : L ∩ C = {a, b}) (hσ : Jordan.IsArc (L ∩ B) a b) (hΓ₁ : Jordan.IsArc Γ₁ a b)
    (hΓ₂ : IsClosed Γ₂) (hΓ : Γ₁ ∪ Γ₂ = C) (hint : Γ₁ ∩ Γ₂ = {a, b})
    (hE : IsDisk E (L ∩ B ∪ Γ₁)) (hEo : IsOpen (E \ (L ∩ B ∪ Γ₁))) (hEB : E ⊆ B)
    (hX : IsCurveDiagram M (K ∪ L \ (B \ C) ∪ Γ₁)) :
    IsSweep M E (K ∪ L \ (B \ C)) (L ∩ B) Γ₁ a b := by
  have hCB : C ⊆ B := hB.circle_subset_disc
  have hΓ₁C : Γ₁ ⊆ C := hΓ ▸ subset_union_left
  have hends : ∀ x, x ∈ L → x ∈ C → x = a ∨ x = b := fun x hxL hxC =>
    (hLC ▸ (⟨hxL, hxC⟩ : x ∈ L ∩ C) : x ∈ ({a, b} : Set S))
  refine ⟨hE, hEo, fun x hx => (Set.disjoint_left.1 hBM (hEB hx.1) hx.2).elim, hσ, hΓ₁, ?_,
    hKc.union (hLc.sdiff hBo), ?_, ?_, hX⟩
  · ext x
    constructor
    · rintro ⟨⟨hxL, -⟩, hx1⟩
      exact hends x hxL (hΓ₁C hx1)
    · rintro (rfl | rfl)
      · exact ⟨hσ.left_mem, hΓ₁.left_mem⟩
      · exact ⟨hσ.right_mem, hΓ₁.right_mem⟩
  · rintro x ⟨hxK₀, hx⟩ hxa hxb
    have hxL' : x ∉ L \ (B \ C) := by
      rintro ⟨hxL, hxBC⟩
      have hxC : x ∈ C := by
        rcases hx with ⟨-, hxB⟩ | hx1
        · by_contra hxC
          exact hxBC ⟨hxB, hxC⟩
        · exact hΓ₁C hx1
      rcases hends x hxL hxC with h | h
      exacts [hxa h, hxb h]
    have hxK : x ∈ K := hxK₀.resolve_right hxL'
    rcases hx with ⟨hxL, hxB⟩ | hx1
    · -- a common point of `K` and the crosscut, inside the disc
      have hxC : x ∉ C := fun hxC => by
        rcases hends x hxL hxC with h | h
        exacts [hxa h, hxb h]
      have hxM : x ∉ M := fun h => Set.disjoint_left.1 hBM hxB h
      have hcross : CrossesAt K L x := hKL.1.1 x ⟨hxK, hxL⟩ hxM
      refine hcross.of_inter_eq hBo ⟨hxB, hxC⟩ ?_ ?_
      · ext y
        simp only [mem_inter_iff, mem_union, mem_sdiff]
        tauto
      · ext y
        simp only [mem_inter_iff, mem_union, mem_sdiff]
        constructor
        · rintro ⟨hyL, hyB, hyC⟩
          exact ⟨Or.inl ⟨hyL, hyB⟩, hyB, hyC⟩
        · rintro ⟨⟨hyL, -⟩ | hy1, hyB, hyC⟩
          · exact ⟨hyL, hyB, hyC⟩
          · exact (hyC (hΓ₁C hy1)).elim
    · -- a common point of `K` and the arc of the circle
      have hxC : x ∈ C := hΓ₁C hx1
      have hxL : x ∉ L := fun hxL => by
        rcases hends x hxL hxC with h | h
        exacts [hxa h, hxb h]
      have hx2 : x ∉ Γ₂ := fun h => by
        have hx' : x ∈ ({a, b} : Set S) := hint ▸ ⟨hx1, h⟩
        rcases hx' with h | h
        exacts [hxa h, hxb h]
      have hxM : x ∉ M := fun h => Set.disjoint_left.1 hBM (hCB hxC) h
      have hcross : CrossesAt K C x := hKC.1 x ⟨hxK, hxC⟩ hxM
      refine hcross.of_inter_eq (hLc.isOpen_compl.inter hΓ₂.isOpen_compl) ⟨hxL, hx2⟩ ?_ ?_
      · ext y
        simp only [mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
        tauto
      · ext y
        simp only [← hΓ, mem_inter_iff, mem_union, mem_compl_iff]
        tauto
  · have h : K ∪ L \ (B \ C) ∪ L ∩ B = K ∪ L := by
      ext y
      simp only [mem_inter_iff, mem_union, mem_sdiff]
      tauto
    rw [h]
    exact hKL.2

/-- **The disc lemma for a crosscut move**, from the sweep.  Let `N` be a function on subsets
which does not change when an arc of a diagram is swept across a lens into which nothing enters
at the corners, as a state sum.  Let `K`, `L`, `L'` be curve diagrams, `K` in general position
with `L` and with `L'`, and let `L'` come from `L` by a crosscut move in a disc whose boundary
circle `C` is in general position with `K` and passes through no common point of `K` and `L`.
Then `N (K ∪ L) = N (K ∪ L')`: the old crosscut is swept onto one of the two arcs of `C` between
its end points, and this arc onto the new crosscut. -/
theorem union_eq_of_isCrosscutMove_of [T2Space S] {Y : Type*} {N : Set S → Y}
    (hsweep : ∀ (E K₀ α β : Set S) (a b : S), IsSweep M E K₀ α β a b →
      (a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ E ∩ U ⊆ {a}) → (b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ E ∩ U ⊆ {b}) →
      N (K₀ ∪ α) = N (K₀ ∪ β))
    {K L L' B C : Set S} (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L)
    (hL' : IsCurveDiagram M L') (hmove : IsCrosscutMove M B C L L')
    (hKL : InGeneralPosition M K L) (hKL' : InGeneralPosition M K L')
    (hKC : InGeneralPosition M K C) (hKLC : K ∩ L ∩ C = ∅) : N (K ∪ L) = N (K ∪ L') := by
  have hB : IsDisk B C := hmove.isDisk
  have hBM : Disjoint B M := hmove.disjoint
  obtain ⟨e₀, hBe⟩ := hmove.chart
  have hBo : IsOpen (B \ C) := hB.isOpen_diff_of_subset_source e₀ hBe
  have hCB : C ⊆ B := hB.circle_subset_disc
  obtain ⟨a, b, -, hLC, hσ, hσ'⟩ := hmove.arcs
  obtain ⟨U, -, hCU, hLU⟩ := hmove.eqOn
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hLc : IsClosed L := hL.isCompact.isClosed
  have hL'c : IsClosed L' := hL'.isCompact.isClosed
  -- the two diagrams agree off the interior of the disc
  have hLL' : ∀ y, y ∉ B \ C → (y ∈ L ↔ y ∈ L') := by
    intro y hy
    have hyU : y ∈ U := by
      by_cases hyB : y ∈ B
      · exact hCU (Or.inl (by_contra fun hyC => hy ⟨hyB, hyC⟩))
      · exact hCU (Or.inr hyB)
    have h := Set.ext_iff.1 hLU y
    simp only [mem_inter_iff, hyU, and_true] at h
    exact h
  have hdiff : L' \ (B \ C) = L \ (B \ C) := by
    ext y
    simp only [mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hLL' y h2).2 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hLL' y h2).1 h1, h2⟩⟩
  have hL'C : L' ∩ C = {a, b} := by
    rw [← hLC]
    ext y
    simp only [mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hLL' y fun h => h.2 h2).2 h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨(hLL' y fun h => h.2 h2).1 h1, h2⟩⟩
  have haLC : a ∈ L ∩ C := hLC ▸ Or.inl rfl
  have hbLC : b ∈ L ∩ C := hLC ▸ Or.inr rfl
  have hKa : a ∉ K := fun h => (eq_empty_iff_forall_notMem.1 hKLC) a ⟨⟨h, haLC.1⟩, haLC.2⟩
  have hKb : b ∉ K := fun h => (eq_empty_iff_forall_notMem.1 hKLC) b ⟨⟨h, hbLC.1⟩, hbLC.2⟩
  -- the two crosscuts cut the disc
  have hσC : L ∩ B ∩ C = {a, b} := by
    rw [inter_assoc, inter_eq_self_of_subset_right hCB, hLC]
  have hσ'C : L' ∩ B ∩ C = {a, b} := by
    rw [inter_assoc, inter_eq_self_of_subset_right hCB, hL'C]
  obtain ⟨Γ₁, Γ₂, E₁, E₂, hΓ₁, hΓ₂, hΓ, hint, hE₁, -, hE, -, hE₁o, -⟩ :=
    hB.exists_isDisk_of_crosscut hBo hσ inter_subset_right hσC
  obtain ⟨Γ₁', Γ₂', E₁', E₂', hΓ₁', hΓ₂', hΓ', hint', hE₁', hE₂', hE', -, hE₁'o, hE₂'o⟩ :=
    hB.exists_isDisk_of_crosscut hBo hσ' inter_subset_right hσ'C
  -- the disc between the new crosscut and the arc `Γ₁`
  obtain ⟨E', hE'd, hE'o, hE'B⟩ : ∃ E' : Set S, IsDisk E' (L' ∩ B ∪ Γ₁) ∧
      IsOpen (E' \ (L' ∩ B ∪ Γ₁)) ∧ E' ⊆ B := by
    rcases hΓ₁'.eq_or_eq_of_subset_union hΓ₂' hint' hΓ₁ (by rw [hΓ', ← hΓ]; exact subset_union_left)
      with h | h
    · exact ⟨E₁', h ▸ hE₁', h ▸ hE₁'o, hE' ▸ subset_union_left⟩
    · exact ⟨E₂', h ▸ hE₂', h ▸ hE₂'o, hE' ▸ subset_union_right⟩
  -- the diagram between the two sweeps
  have hX : IsCurveDiagram M (K ∪ L \ (B \ C) ∪ Γ₁) :=
    isCurveDiagram_union_diff_union_arc hK hL.isCompact hKL.2 hKC.2 hB hBo hBM hLC
      hmove.transverse hΓ₁ hΓ₂ hΓ hint hKa hKb
  have hS : IsSweep M E₁ (K ∪ L \ (B \ C)) (L ∩ B) Γ₁ a b :=
    isSweep_of_crosscut hKc hLc hKL hKC.1 hB hBo hBM hLC hσ hΓ₁ hΓ₂.isClosed hΓ hint hE₁ hE₁o
      (hE ▸ subset_union_left) hX
  have hS' : IsSweep M E' (K ∪ L \ (B \ C)) (L' ∩ B) Γ₁ a b := by
    have h := isSweep_of_crosscut hKc hL'c hKL' hKC.1 hB hBo hBM hL'C hσ' hΓ₁ hΓ₂.isClosed hΓ
      hint hE'd hE'o hE'B (by rw [hdiff]; exact hX)
    rwa [hdiff] at h
  -- nothing enters the lenses at the corners
  have hcorner : ∀ (E : Set S) (c d : S), E ⊆ B → c ∉ K → ({c, d} : Set S) = {a, b} → c ≠ d →
      ∃ V ∈ 𝓝 c, (K ∪ L \ (B \ C)) ∩ E ∩ V ⊆ {c} := by
    intro E c d hEB hcK hcd hne
    refine ⟨Kᶜ ∩ {d}ᶜ, (hKc.isOpen_compl.inter isOpen_compl_singleton).mem_nhds ⟨hcK, hne⟩, ?_⟩
    rintro x ⟨⟨hxK₀, hxE⟩, hxK, hxd⟩
    have hxL : x ∈ L \ (B \ C) := hxK₀.resolve_left hxK
    have hxC : x ∈ C := by_contra fun hxC => hxL.2 ⟨hEB hxE, hxC⟩
    have hx : x ∈ ({c, d} : Set S) := hcd ▸ (hLC ▸ (⟨hxL.1, hxC⟩ : x ∈ L ∩ C))
    rcases hx with h | h
    · exact h
    · exact (hxd h).elim
  have hab : a ≠ b := hσ.ne
  have h1 : N (K ∪ L \ (B \ C) ∪ L ∩ B) = N (K ∪ L \ (B \ C) ∪ Γ₁) :=
    hsweep E₁ _ _ _ a b hS (fun _ => hcorner E₁ a b (hE ▸ subset_union_left) hKa rfl hab)
      (fun _ => hcorner E₁ b a (hE ▸ subset_union_left) hKb (pair_comm b a) hab.symm)
  have h2 : N (K ∪ L \ (B \ C) ∪ L' ∩ B) = N (K ∪ L \ (B \ C) ∪ Γ₁) :=
    hsweep E' _ _ _ a b hS' (fun _ => hcorner E' a b hE'B hKa rfl hab)
      (fun _ => hcorner E' b a hE'B hKb (pair_comm b a) hab.symm)
  have e1 : K ∪ L \ (B \ C) ∪ L ∩ B = K ∪ L := by
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto
  have e2 : K ∪ L \ (B \ C) ∪ L' ∩ B = K ∪ L' := by
    rw [← hdiff]
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto
  rw [← e1, ← e2, h1, h2]

end MarkedSurface
