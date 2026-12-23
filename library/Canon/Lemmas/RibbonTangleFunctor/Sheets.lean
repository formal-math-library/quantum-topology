/-
The components of a ribbon tangle as maps of the plane.
-/
import Canon.Lemmas.RibbonTangleFunctor.Edge
import Canon.Lemmas.RibbonTangleFunctor.Thickening

/-!
# The components of a ribbon tangle as maps of the plane

The bands and annuli of a ribbon tangle are restrictions of smooth maps of the plane.  These are
chosen so that a band goes on as a straight strip before its beginning and after its end, and that
the map of an annulus has the period `1` in the first parameter.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.IsSheetsOf`: maps of the plane that extend the components.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_isSheetsOf`
-/

open Set Function Filter Topology RibbonGraphB
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor

universe w

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiable maps that agree on a set have one differential at the points where the set has
unique differentials. -/
theorem fderiv_eq_of_eqOn {f g : ℝ × ℝ → E} {S : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hS : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (h : EqOn f g S) : fderiv ℝ f x = fderiv ℝ g x := by
  rw [← hf.fderivWithin (hS x hx), ← hg.fderivWithin (hS x hx), fderivWithin_congr h (h hx)]

/-- **Periodic extension.**  A smooth map of the plane that has the period `1` in the first
coordinate on some horizontal lines is changed outside these lines to a smooth map that has this
period everywhere. -/
theorem exists_periodic_extension {g : ℝ × ℝ → E} (hg : ContDiff ℝ ∞ g) {S : Set ℝ}
    (h : ∀ t, ∀ s ∈ S, g (t + 1, s) = g (t, s)) :
    ∃ G : ℝ × ℝ → E, ContDiff ℝ ∞ G ∧ (∀ t s, G (t + 1, s) = G (t, s)) ∧
      ∀ t, ∀ s ∈ S, G (t, s) = g (t, s) := by
  set B : ℝ × ℝ → E := fun x =>
    g x + Real.smoothTransition (3 * x.1 - 1) • (g (x.1 - 1, x.2) - g x) with hB
  have hBc : ContDiff ℝ ∞ B :=
    hg.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul
      ((hg.comp (by fun_prop)).sub hg))
  have hB0 : ∀ x : ℝ × ℝ, x.1 ≤ 1 / 3 → B x = g x := fun x hx => by
    simp only [hB]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  have hB1 : ∀ x : ℝ × ℝ, 2 / 3 ≤ x.1 → B x = g (x.1 - 1, x.2) := fun x hx => by
    simp only [hB]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]
  refine ⟨fun x => B (Int.fract x.1, x.2), contDiff_iff_contDiffAt.2 fun x => ?_,
    fun t s => by simp only [Int.fract_add_one], fun t s hs => ?_⟩
  · have hc : Continuous fun y : ℝ × ℝ => y.1 - ⌊x.1⌋ := by fun_prop
    have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ => B (y.1 - ⌊x.1⌋, y.2) := hBc.comp (by fun_prop)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
        (show (-1 / 3 : ℝ) < x.1 - ⌊x.1⌋ by linarith [Int.floor_le x.1])),
      hc.continuousAt.eventually (gt_mem_nhds
        (show x.1 - ⌊x.1⌋ < 1 by linarith [Int.lt_floor_add_one x.1]))] with y hy hy'
    change B (y.1 - ⌊y.1⌋, y.2) = B (y.1 - ⌊x.1⌋, y.2)
    rcases le_or_gt 0 (y.1 - ⌊x.1⌋) with h2 | h2
    · rw [show ⌊y.1⌋ = ⌊x.1⌋ from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
    · rw [show ⌊y.1⌋ = ⌊x.1⌋ - 1 from Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith),
        hB0 (y.1 - ⌊x.1⌋, y.2) (by simp only; linarith), hB1 _ (by push_cast; linarith)]
      push_cast
      exact congrArg g (Prod.ext (by ring) rfl)
  · have h1 : ∀ t, B (t, s) = g (t, s) := fun t => by
      have h2 := h (t - 1) s hs
      rw [sub_add_cancel] at h2
      simp only [hB, h2, sub_self, smul_zero, add_zero]
    change B (Int.fract t, s) = g (t, s)
    rw [h1]
    have h3 : Periodic (fun t => g (t, s)) 1 := fun t => h t s hs
    have h4 := h3.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h4

/-- A smooth map of the plane that agrees, on the square `[0, 1]²`, with smooth maps `E₀` and `E₁`
near the sides `t = 0` and `t = 1` is changed outside the square to a smooth map that agrees with
`E₀` and `E₁` near and beyond the lines `t = 0` and `t = 1`. -/
theorem exists_straight_extension {g E₀ E₁ : ℝ × ℝ → E} (hg : ContDiff ℝ ∞ g)
    (h₀ : ContDiff ℝ ∞ E₀) (h₁ : ContDiff ℝ ∞ E₁) {ε : ℝ} (hε : 0 < ε)
    (h₀' : ∀ x ∈ square, x.1 < ε → g x = E₀ x) (h₁' : ∀ x ∈ square, 1 - ε < x.1 → g x = E₁ x) :
    ∃ G : ℝ × ℝ → E, ContDiff ℝ ∞ G ∧ EqOn G g square ∧
      ∃ δ > 0, ∀ x, (x.1 < δ → G x = E₀ x) ∧ (1 - δ < x.1 → G x = E₁ x) := by
  set δ : ℝ := min ε 1 / 3 with hδ
  have hδ0 : 0 < δ := div_pos (lt_min hε one_pos) (by norm_num)
  have hδε : 3 * δ ≤ ε := by linarith [min_le_left ε 1]
  have hδ1 : 3 * δ ≤ 1 := by linarith [min_le_right ε 1]
  set u : ℝ → ℝ := fun t => Real.smoothTransition (2 - t / δ) with hu
  set v : ℝ → ℝ := fun t => Real.smoothTransition (2 - (1 - t) / δ) with hv
  have huv : ∀ t, v t = u (1 - t) := fun t => rfl
  have hu1 : ∀ t, t < δ → u t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    have := (div_lt_one hδ0).2 ht
    linarith)
  have hu0 : ∀ t, 2 * δ ≤ t → u t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have := (le_div_iff₀ hδ0).2 ht
    linarith)
  have huc : ContDiff ℝ ∞ fun x : ℝ × ℝ => u x.1 :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hvc : ContDiff ℝ ∞ fun x : ℝ × ℝ => v x.1 :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun x => g x + (u x.1 • (E₀ x - g x) + v x.1 • (E₁ x - g x)),
    hg.add ((huc.smul (h₀.sub hg)).add (hvc.smul (h₁.sub hg))), fun x hx => ?_, δ, hδ0,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have e1 : u x.1 • (E₀ x - g x) = 0 := by
      rcases lt_or_ge x.1 (2 * δ) with h | h
      · rw [h₀' x hx (by linarith), sub_self, smul_zero]
      · rw [hu0 _ h, zero_smul]
    have e2 : v x.1 • (E₁ x - g x) = 0 := by
      rcases lt_or_ge (1 - x.1) (2 * δ) with h | h
      · rw [h₁' x hx (by linarith), sub_self, smul_zero]
      · rw [huv, hu0 _ h, zero_smul]
    simp only [e1, e2, add_zero]
  · simp only [hu1 _ hx, huv, hu0 (1 - x.1) (by linarith), one_smul, zero_smul, add_zero,
      add_sub_cancel]
  · simp only [huv, hu1 (1 - x.1) (by linarith), hu0 x.1 (by linarith), one_smul, zero_smul,
      zero_add, add_sub_cancel]

end Extension

variable {Lab : Type w}

/-- The period of a component in the first parameter: `0` for a band and `1` for an annulus. -/
def period {n m : ℕ} : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- The straight strip at the beginning (`e = false`) or at the end (`e = true`) of the band `b`. -/
def endPiece (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  RibbonTangle.endStrip (T.endSlot b e) (T.endUp b e) (T.endTop b e) e

/-- The straight strip at an end of a band is smooth. -/
theorem contDiff_endPiece (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) :
    ContDiff ℝ ∞ (endPiece T b e) := by
  unfold endPiece RibbonTangle.endStrip
  fun_prop

/-- Two points of components with parameters in the square agree only if the components agree and
the parameters differ by a multiple of the period. -/
theorem eq_of_sheet_eq {T : RibbonTangle Lab} {c c' : Fin T.bands ⊕ Fin T.annuli} {x y : ℝ × ℝ}
    (hx : x ∈ square) (hy : y ∈ square) (h : T.sheet c x = T.sheet c' y) :
    c = c' ∧ ∃ k : ℤ, y = (x.1 + k * period c, x.2) := by
  have hI : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      projIcc 0 1 zero_le_one a = projIcc 0 1 zero_le_one b → a = b := fun ha hb hab => by
    rw [projIcc_of_mem _ ha, projIcc_of_mem _ hb] at hab
    exact congrArg Subtype.val hab
  rcases c with b | j <;> rcases c' with b' | j' <;> have h := T.isEmbedding.injective h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact ⟨congrArg _ h.1, 0, Prod.ext (by simp [hI hx.1 hy.1 h.2.1]) (hI hx.2 hy.2 h.2.2).symm⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.2.1
    refine ⟨congrArg _ h.1, -m, Prod.ext ?_ (hI hx.2 hy.2 h.2.2).symm⟩
    have h1 : 2 * Real.pi * (x.1 - y.1 - m) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'
    simp only [period, Sum.elim_inr]
    push_cast
    linarith

/-- The circle is run through once in the time `1`. -/
theorem exp_add_int (t : ℝ) (k : ℤ) :
    Circle.exp (2 * Real.pi * (t + k)) = Circle.exp (2 * Real.pi * t) :=
  Circle.exp_eq_exp.2 ⟨k, by ring⟩

/-- Maps `M c` of the plane that extend the components `c` of the ribbon tangle `T`.  They give
disjoint bands and annuli, and the bands are straight strips near and beyond their ends. -/
structure IsSheetsOf (T : RibbonTangle Lab)
    (M : Fin T.bands ⊕ Fin T.annuli → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop extends IsSheets period M where
  eqOn_sheet : ∀ c, EqOn (M c) (T.sheet c) (T.strip c)
  straight : ∃ ε > 0, ∀ b x, (x.1 < ε → M (.inl b) x = endPiece T b false x) ∧
    (1 - ε < x.1 → M (.inl b) x = endPiece T b true x)

/-- The components of a ribbon tangle extend to maps of the plane. -/
theorem exists_isSheetsOf (T : RibbonTangle Lab) :
    ∃ M : Fin T.bands ⊕ Fin T.annuli → ℝ × ℝ → ℝ × ℝ × ℝ, IsSheetsOf T M := by
  obtain ⟨ε, hε, hs, -⟩ := T.exists_sheet_eq_endStrip
  have hb : ∀ b : Fin T.bands, ∃ G : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ G ∧
      EqOn G (T.surf (.inl b)) square ∧ ∃ δ > 0, ∀ x, (x.1 < δ → G x = endPiece T b false x) ∧
        (1 - δ < x.1 → G x = endPiece T b true x) := fun b =>
    exists_straight_extension (T.contDiff_surf _) (contDiff_endPiece T b false)
      (contDiff_endPiece T b true) hε
      (fun x hx h => (T.surf_eq hx).trans (hs b false x hx (by
        simpa [level, abs_of_nonneg hx.1.1] using h)))
      (fun x hx h => (T.surf_eq hx).trans (hs b true x hx (by
        rw [level, if_pos rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.1.2)]
        linarith)))
  have ha : ∀ j : Fin T.annuli, ∃ G : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ G ∧
      (∀ t s, G (t + 1, s) = G (t, s)) ∧
      ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, G (t, s) = T.surf (.inr j) (t, s) := fun j =>
    exists_periodic_extension (T.contDiff_surf _) fun t s hs => by
      rw [T.surf_eq (c := .inr j) ⟨mem_univ _, hs⟩, T.surf_eq (c := .inr j) ⟨mem_univ _, hs⟩]
      have := exp_add_int t 1
      rw [Int.cast_one] at this
      simp only [RibbonTangle.sheet, this]
  choose Gb hb1 hb2 hb3 using hb
  choose Ga ha1 ha2 ha3 using ha
  have hδ : ∃ δ > 0, ∀ b x, (x.1 < δ → Gb b x = endPiece T b false x) ∧
      (1 - δ < x.1 → Gb b x = endPiece T b true x) := by
    choose δ h1 h2 using hb3
    obtain ⟨d, hd', hd⟩ := ((eventually_all.2 fun b => Ioo_mem_nhdsGT (h1 b)).and
      self_mem_nhdsWithin).exists
    exact ⟨d, hd, fun b x => ⟨fun h => (h2 b x).1 (h.trans (hd' b).2),
      fun h => (h2 b x).2 (by linarith [(hd' b).2])⟩⟩
  have hG : ∀ c, ContDiff ℝ ∞ (Sum.elim Gb Ga c) := by
    rintro (b | j)
    exacts [hb1 b, ha1 j]
  have he : ∀ c, EqOn (Sum.elim Gb Ga c) (T.surf c) (T.strip c) := by
    rintro (b | j)
    exacts [hb2 b, fun x hx => ha3 j x.1 x.2 hx.2]
  have hsq : ∀ c, square ⊆ T.strip c := fun c x hx => T.mem_strip_of_mem hx.1 hx.2
  refine ⟨Sum.elim Gb Ga, ⟨hG, ?_, fun c x hx => ?_, fun c c' x hx y hy h => ?_⟩,
    fun c x hx => (he c hx).trans (T.surf_eq hx), hδ⟩
  · rintro (b | j) t s
    exacts [by simp [period], ha2 j t s]
  · rw [fderiv_eq_of_eqOn ((hG c).differentiable (by simp) x)
      ((T.contDiff_surf c).differentiable (by simp) x) (T.uniqueDiffOn_strip c) (hsq c hx) (he c)]
    exact T.injective_fderiv_surf (hsq c hx)
  · rw [he c (hsq c hx), he c' (hsq c' hy), T.surf_eq (hsq c hx), T.surf_eq (hsq c' hy)] at h
    exact eq_of_sheet_eq hx hy h

end ComparisonTheorems.RibbonTangleFunctor

end
