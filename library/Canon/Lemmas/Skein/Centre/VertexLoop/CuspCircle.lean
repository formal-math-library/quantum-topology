/-
The round loop around a cusp of a glued space of ideal triangles is a peripheral loop.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChartSmooth
import Canon.Surface.Peripheral

/-!
# The round loop around a cusp is peripheral

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
every label is carried by exactly two sides, so that the glued space
`Surface.IdealRealization side` has no boundary.  In the flat structure in which every triangle
is equilateral, the points at distance `ρ < 1 / 4` from an ideal vertex `v` form a loop around
the cusp `v`.  The chart around the cusps (`Surface.IdealRealization.cuspMapC`) carries the
points at distance at most `ρ` from `v` onto a closed round disc without its centre, and the
loop onto the boundary circle: so the loop is a peripheral loop of the glued space.

## Main statements

* `Surface.IdealRealization.quot_cornerGlued_eq_iff_label_eq`: two corners are glued to the same
  ideal vertex if and only if they lie on the same cycle of the permutation of the corners.
* `Surface.IdealRealization.continuousAt_cuspMapC`: the complex chart around the cusps is
  continuous at the points of its domain.
* `Surface.IdealRealization.isPeripheralLoop_cuspCircle`: the round loop of radius `ρ < 1 / 4`
  around an ideal vertex is a peripheral loop.
-/

open Complex Function Topology Set

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} [Finite F]

/-- Two corners of a family of triangles glued without boundary are glued to the same ideal
vertex if and only if they carry the same label: the ideal vertices are the cycles of the
permutation of the corners. -/
theorem quot_cornerGlued_eq_iff_label_eq (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (p q : F × Fin 3) :
    Quot.mk (CornerGlued side) p = Quot.mk (CornerGlued side) q ↔
      CuspCycle.label (cornerPerm hs hb) p = CuspCycle.label (cornerPerm hs hb) q := by
  set σ := cornerPerm hs hb with hσ
  constructor
  · intro h
    have key : ∀ a b : F × Fin 3, CornerGlued side a b →
        CuspCycle.label σ a = CuspCycle.label σ b := by
      intro a b hab
      have hq : σ b = a := (cornerGlued_iff hs hb a b).1 hab
      rw [← hq, CuspCycle.label_apply]
    exact congrArg (Quot.lift (CuspCycle.label σ) key) h
  · intro h
    obtain ⟨n, -, hn⟩ := ((CuspCycle.label_eq_iff σ).1 h).exists_pow_eq'
    have hstep : ∀ c : F × Fin 3, Quot.mk (CornerGlued side) (σ c) = Quot.mk _ c := fun c =>
      Quot.sound ((cornerGlued_iff hs hb (σ c) c).2 rfl)
    have hpow : ∀ (n : ℕ) (c : F × Fin 3),
        Quot.mk (CornerGlued side) ((σ ^ n) c) = Quot.mk _ c := by
      intro n
      induction n with
      | zero => intro c; rfl
      | succ n ih =>
        intro c
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    rw [← hn, hpow]

variable [Nonempty F]

/-- The complex chart around the cusps is continuous at every point of its domain. -/
theorem continuousAt_cuspMapC (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    ContinuousAt (cuspMapC hs hb) z := by
  have : Fact (SideLeTwo side) := ⟨hs⟩
  have h1 : ContinuousAt (cuspMap hb) z := continuousAt_cuspMap hb hz
  have h2 : cuspMapC hs hb = fun z' : IdealRealization side =>
      Complex.orthonormalBasisOneI.repr.symm (cuspMap hb z').1 := by
    funext z'
    rw [coe_cuspMap, LinearIsometryEquiv.symm_apply_apply]
  rw [h2]
  exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    continuous_subtype_val).continuousAt.comp h1

/-- A point near the vertex `i` of the triangle `f` which the chart around the cusps sends to a
point at distance less than `1` from the centre of the cusp of a corner `c`: the corner `(f, i)`
has the label of `c`. -/
theorem label_eq_of_norm_cuspMapC_sub_lt (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) {f : F} {x : idealTriangle} {i : Fin 3}
    (hi : ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4) {c : F × Fin 3}
    (h : ‖cuspMapC hs hb (mk side f x) -
      cuspCentre (CuspCycle.label (cornerPerm hs hb) c)‖ < 1) :
    CuspCycle.label (cornerPerm hs hb) (f, i) = CuspCycle.label (cornerPerm hs hb) c := by
  by_contra hl
  have h3 := three_le_norm_cuspCentre_sub hl
  rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hi] at h
  have h4 := norm_sub_le
    (cuspCentre (CuspCycle.label (cornerPerm hs hb) (f, i)) +
      cuspModel (CuspCycle.per (cornerPerm hs hb) (f, i))
        (CuspCycle.idx (cornerPerm hs hb) (f, i)) (cornerCoord i x) -
      cuspCentre (CuspCycle.label (cornerPerm hs hb) c))
    (cuspModel (CuspCycle.per (cornerPerm hs hb) (f, i))
      (CuspCycle.idx (cornerPerm hs hb) (f, i)) (cornerCoord i x))
  rw [norm_cuspModel, add_sub_right_comm, add_sub_cancel_right] at h4
  rw [add_sub_right_comm] at h
  linarith

omit [Nonempty F] in
/-- **The round loop around a cusp is peripheral.**  In a glued space of finitely many ideal
triangles without boundary, the points at distance `ρ < 1 / 4` from an ideal vertex `v`, in the
flat structure in which the triangles are equilateral, form a peripheral loop: the chart around
the cusps identifies the points at distance at most `ρ` from `v` with a closed round disc
without its centre. -/
theorem isPeripheralLoop_cuspCircle (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (v : Quot (CornerGlued side)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 4) :
    IsPeripheralLoop {z : IdealRealization side | ∃ (f : F) (i : Fin 3) (x : idealTriangle),
      Quot.mk (CornerGlued side) (f, i) = v ∧ ‖cornerCoord i (x : Fin 3 → ℝ)‖ = ρ ∧
      mk side f x = z} := by
  obtain ⟨c₀, rfl⟩ := Quot.exists_rep v
  have : Nonempty F := ⟨c₀.1⟩
  set σ := cornerPerm hs hb with hσ
  set a : ℂ := cuspCentre (CuspCycle.label σ c₀) with ha
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hnorm : ∀ w : ℂ, ‖a + (ρ : ℂ) * w - a‖ = ρ * ‖w‖ := fun w => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hw1 : ∀ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), ‖(w : ℂ)‖ ≤ 1 := fun w =>
    mem_closedBall_zero_iff.1 w.2.1
  have hw0 : ∀ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), 0 < ‖(w : ℂ)‖ := fun w =>
    norm_pos_iff.2 fun h => w.2.2 h
  have hne : ∀ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), a + (ρ : ℂ) * (w : ℂ) ≠ a := fun w h => by
    have h1 := hnorm (w : ℂ)
    rw [h, sub_self, norm_zero] at h1
    have h2 := mul_pos hρ (hw0 w)
    linarith
  have hlt : ∀ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}),
      ‖a + (ρ : ℂ) * (w : ℂ) - a‖ < 1 / 4 := fun w => by
    rw [hnorm]
    have := mul_le_mul_of_nonneg_left (hw1 w) hρ.le
    linarith
  choose g hgdom hgval using fun w => exists_cuspMapC_eq hs hb c₀ (hne w) (hlt w)
  -- the distance to the vertices
  have hrad : ∀ w, cuspRadius side (g w) = ρ * ‖(w : ℂ)‖ := fun w => by
    have h1 : ‖cuspMapC hs hb (g w) - a‖ < 1 := by
      rw [hgval]
      linarith [hlt w]
    rw [← norm_cuspMapC_sub_eq hs hb (hgdom w) h1, hgval, hnorm]
  -- the map is injective
  have hinj : Injective g := fun w w' h => by
    have h1 : a + (ρ : ℂ) * (w : ℂ) = a + (ρ : ℂ) * (w' : ℂ) := by
      rw [← hgval w, ← hgval w', h]
    exact Subtype.ext (mul_left_cancel₀ hρ0 (add_left_cancel h1))
  -- its range
  have hrange : range g = {z | cuspRadius side z ≤ ρ} ∩
      cuspMapC hs hb ⁻¹' Metric.closedBall a ρ := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      have h1 := mul_le_mul_of_nonneg_left (hw1 w) hρ.le
      refine ⟨?_, ?_⟩
      · change cuspRadius side (g w) ≤ ρ
        rw [hrad]
        linarith
      · change cuspMapC hs hb (g w) ∈ Metric.closedBall a ρ
        rw [mem_closedBall_iff_norm, hgval, hnorm]
        linarith
    · rintro ⟨hz1, hz2⟩
      have hzd : z ∈ cuspDomain side := lt_of_le_of_lt hz1 hρ'
      have hz3 : ‖cuspMapC hs hb z - a‖ ≤ ρ := mem_closedBall_iff_norm.1 hz2
      have hz4 : ‖cuspMapC hs hb z - a‖ = cuspRadius side z :=
        norm_cuspMapC_sub_eq hs hb hzd (by linarith)
      have hz5 := cuspRadius_pos z
      have hmem : (cuspMapC hs hb z - a) / (ρ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
            div_le_one hρ]
          exact hz3
        · intro h0
          rcases div_eq_zero_iff.1 h0 with h | h
          · rw [h, norm_zero] at hz4
            linarith
          · exact hρ0 h
      refine ⟨⟨_, hmem⟩, injOn_cuspMapC hs hb (hgdom _) hzd ?_⟩
      rw [hgval]
      field_simp
      ring
  -- the chart is continuous on the points near the vertices
  have hcontOn : ContinuousOn (cuspMapC hs hb) {z | cuspRadius side z ≤ ρ} := fun z hz =>
    (continuousAt_cuspMapC hs hb (lt_of_le_of_lt hz hρ')).continuousWithinAt
  have hclosed : IsClosed (range g) := by
    rw [hrange]
    exact hcontOn.preimage_isClosed_of_isClosed
      (isClosed_le continuous_cuspRadius continuous_const) Metric.isClosed_closedBall
  have ht : Continuous fun w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) =>
      a + (ρ : ℂ) * (w : ℂ) :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  -- the map is continuous
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro w₀
    rw [ContinuousAt, tendsto_nhds]
    intro U hU hgU
    have hK : IsCompact ({z : IdealRealization side | ρ * (‖(w₀ : ℂ)‖ / 2) ≤ cuspRadius side z} ∩
        ({z | cuspRadius side z ≤ ρ} ∩ Uᶜ)) :=
      (isCompact_le_cuspRadius (mul_pos hρ (half_pos (hw0 w₀)))).inter_right
        ((isClosed_le continuous_cuspRadius continuous_const).inter hU.isClosed_compl)
    have hM : IsClosed (cuspMapC hs hb ''
        ({z : IdealRealization side | ρ * (‖(w₀ : ℂ)‖ / 2) ≤ cuspRadius side z} ∩
          ({z | cuspRadius side z ≤ ρ} ∩ Uᶜ))) :=
      (hK.image_of_continuousOn (hcontOn.mono fun z hz => hz.2.1)).isClosed
    have hnot : a + (ρ : ℂ) * (w₀ : ℂ) ∉ cuspMapC hs hb ''
        ({z : IdealRealization side | ρ * (‖(w₀ : ℂ)‖ / 2) ≤ cuspRadius side z} ∩
          ({z | cuspRadius side z ≤ ρ} ∩ Uᶜ)) := by
      rintro ⟨z, hz, hzv⟩
      have hzg : z = g w₀ := injOn_cuspMapC hs hb (lt_of_le_of_lt hz.2.1 hρ') (hgdom w₀)
        (hzv.trans (hgval w₀).symm)
      exact hz.2.2 (hzg ▸ hgU)
    have h1 : ∀ᶠ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) in 𝓝 w₀,
        a + (ρ : ℂ) * (w : ℂ) ∉ cuspMapC hs hb ''
        ({z : IdealRealization side | ρ * (‖(w₀ : ℂ)‖ / 2) ≤ cuspRadius side z} ∩
          ({z | cuspRadius side z ≤ ρ} ∩ Uᶜ)) :=
      ht.continuousAt.eventually (hM.isOpen_compl.mem_nhds hnot)
    have h2 : ∀ᶠ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) in 𝓝 w₀,
        ‖(w₀ : ℂ)‖ / 2 < ‖(w : ℂ)‖ :=
      continuous_subtype_val.norm.continuousAt.eventually
        (lt_mem_nhds (half_lt_self (hw0 w₀)))
    filter_upwards [h1, h2] with w hw hw'
    by_contra hwU
    have h3 := mul_le_mul_of_nonneg_left hw'.le hρ.le
    have h4 := mul_le_mul_of_nonneg_left (hw1 w) hρ.le
    refine hw ⟨g w, ⟨?_, ?_, hwU⟩, hgval w⟩
    · change ρ * (‖(w₀ : ℂ)‖ / 2) ≤ cuspRadius side (g w)
      rw [hrad]
      exact h3
    · change cuspRadius side (g w) ≤ ρ
      rw [hrad]
      linarith
  -- the map is a homeomorphism onto its image
  have hg₁ : Continuous fun w => (⟨g w, hgdom w⟩ : ↥(cuspDomain side)) := hcont.subtype_mk _
  have hF : Continuous fun z : ↥(cuspDomain side) => cuspMapC hs hb z :=
    continuousOn_iff_continuous_domRestrict.1 fun z hz =>
      (continuousAt_cuspMapC hs hb hz).continuousWithinAt
  have hcomp : IsInducing ((fun z : ↥(cuspDomain side) => cuspMapC hs hb z) ∘
      fun w => (⟨g w, hgdom w⟩ : ↥(cuspDomain side))) := by
    have e : ((fun z : ↥(cuspDomain side) => cuspMapC hs hb z) ∘
        fun w => (⟨g w, hgdom w⟩ : ↥(cuspDomain side))) =
        (Homeomorph.addLeft a ∘ Homeomorph.mulLeft₀ (ρ : ℂ) hρ0) ∘ Subtype.val :=
      funext fun w => hgval w
    rw [e]
    exact ((Homeomorph.addLeft a).isInducing.comp
      (Homeomorph.mulLeft₀ (ρ : ℂ) hρ0).isInducing).comp IsInducing.subtypeVal
  have hind : IsInducing g :=
    IsInducing.subtypeVal.comp (IsInducing.of_comp hg₁ hF hcomp)
  refine ⟨g, ⟨⟨hind, hinj⟩, hclosed⟩, ?_⟩
  -- the image of the unit circle
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    obtain ⟨f, x, hfx⟩ := exists_rep (g w)
    have hdom := hgdom w
    rw [← hfx] at hdom
    obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hdom
    have hlab : CuspCycle.label σ (f, i) = CuspCycle.label σ c₀ := by
      refine label_eq_of_norm_cuspMapC_sub_lt hs hb hi ?_
      rw [hfx, hgval]
      linarith [hlt w]
    refine ⟨f, i, x, (quot_cornerGlued_eq_iff_label_eq hs hb _ _).2 hlab, ?_, hfx⟩
    rw [← cuspRadiusFun_eq x.2 hi, ← cuspRadius_mk (side := side) f x, hfx, hrad, hw', mul_one]
  · rintro ⟨f, i, x, hv, hx, rfl⟩
    have hi : ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4 := by
      rw [hx]
      exact hρ'
    have hlab : CuspCycle.label σ (f, i) = CuspCycle.label σ c₀ :=
      (quot_cornerGlued_eq_iff_label_eq hs hb _ _).1 hv
    have hval : cuspMapC hs hb (mk side f x) = a + cuspModel (CuspCycle.per σ (f, i))
        (CuspCycle.idx σ (f, i)) (cornerCoord i x) := by
      rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hi, hlab]
    have hmn : ‖cuspModel (CuspCycle.per σ (f, i)) (CuspCycle.idx σ (f, i))
        (cornerCoord i x)‖ = ρ := by
      rw [norm_cuspModel, hx]
    have hn1 : ‖cuspModel (CuspCycle.per σ (f, i)) (CuspCycle.idx σ (f, i))
        (cornerCoord i x) / (ρ : ℂ)‖ = 1 := by
      rw [norm_div, hmn, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_self hρ.ne']
    have hmem : cuspModel (CuspCycle.per σ (f, i)) (CuspCycle.idx σ (f, i))
        (cornerCoord i x) / (ρ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := by
      refine ⟨mem_closedBall_zero_iff.2 hn1.le, fun h0 => ?_⟩
      rw [mem_singleton_iff.1 h0, norm_zero] at hn1
      exact zero_ne_one hn1
    refine ⟨⟨_, hmem⟩, hn1, injOn_cuspMapC hs hb (hgdom _) (mk_mem_cuspDomain_iff.2 ⟨i, hi⟩) ?_⟩
    rw [hgval, hval]
    field_simp

end IdealRealization

end Surface
