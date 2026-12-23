import Canon.Models.TangleStacking.CompactSupportVertical

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The bump `σ (Y - y²)`: `1` where `y² ≤ Y - 1`, `0` where `Y ≤ y²`. -/
def bumpY (Y y : ℝ) : ℝ := Real.smoothTransition (Y - y ^ 2)

/-- The weight `σ t · β (y)` lies in `[0, 1]`. -/
theorem weightY_mem (Y t y : ℝ) :
    0 ≤ Real.smoothTransition t * bumpY Y y ∧ Real.smoothTransition t * bumpY Y y ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The damped level isotopy: at time `t` the point `(x, y, h)` goes to
`((1 - c) x + c · K (x, h), y, h)` with `c = σ t · β (y)`. -/
def dampedLevel (K : ℝ × ℝ → ℝ) (Y : ℝ) (q : ℝ × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (blendK K (Real.smoothTransition q.1 * bumpY Y q.2.2.1) (q.2.1, q.2.2.2), q.2.2.1, q.2.2.2)

/-- The damped level isotopy is smooth. -/
theorem contDiff_dampedLevel {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    (Y : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dampedLevel K Y) := by
  have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun q : ℝ × (ℝ × ℝ × ℝ) => Real.smoothTransition q.1 * bumpY Y q.2.2.1 := by
    unfold bumpY
    exact (hσ.comp contDiff_fst).mul (hσ.comp (contDiff_const.sub (contDiff_snd.snd.fst.pow 2)))
  have hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.1 :=
    contDiff_snd.fst
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.2.2 :=
    contDiff_snd.snd.snd
  unfold dampedLevel blendK
  exact (((contDiff_const.sub hC).mul hx).add (hC.mul (hK.comp (hx.prodMk hh)))).prodMk
    (contDiff_snd.snd.fst.prodMk hh)

/-- At every time the damped level isotopy is a diffeomorphism: it has a smooth inverse. -/
theorem exists_inverse_dampedLevel {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    {m : ℝ} (hm : 0 < m) (hpos : ∀ p, m ≤ fderiv ℝ K p (1, 0)) (Y t : ℝ) :
    ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (dampedLevel K Y (t, p)) = p) ∧ ∀ p, dampedLevel K Y (t, ψ p) = p := by
  have hKd := differentiable_of_top hK
  have hm' : 0 < min 1 m := lt_min one_pos hm
  set Bh : ℝ × ℝ × ℝ → ℝ :=
    fun p => blendK K (Real.smoothTransition t * bumpY Y p.2.1) (p.1, p.2.2) with hBhdef
  have hBh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Bh := by
    have h1 := (contDiff_dampedLevel hK Y).comp (contDiff_const (c := t).prodMk contDiff_id)
    exact contDiff_fst.comp h1
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ × ℝ => dampedLevel K Y (t, p) :=
    (contDiff_dampedLevel hK Y).comp (contDiff_const.prodMk contDiff_id)
  have hVeq : (fun p : ℝ × ℝ × ℝ => dampedLevel K Y (t, p)) =
      fun p => (Bh p, p.2.1, p.2.2) := rfl
  have hslope : ∀ y h x, HasDerivAt (fun x' => blendK K (Real.smoothTransition t * bumpY Y y)
      (x', h)) (fderiv ℝ (blendK K (Real.smoothTransition t * bumpY Y y)) (x, h) (1, 0)) x ∧
      min 1 m ≤ fderiv ℝ (blendK K (Real.smoothTransition t * bumpY Y y)) (x, h) (1, 0) :=
    fun y h x => ⟨hasDerivAt_level (differentiable_of_top (contDiff_blendK hK _)) x h,
      le_fderiv_blendK hKd hpos (weightY_mem Y t y).1 (weightY_mem Y t y).2 (x, h)⟩
  have hmono : ∀ y h, StrictMono fun x' => blendK K (Real.smoothTransition t * bumpY Y y)
      (x', h) := fun y h => strictMono_of_deriv_pos fun x => by
    rw [(hslope y h x).1.deriv]
    exact lt_of_lt_of_le hm' (hslope y h x).2
  have hinj : Function.Injective fun p : ℝ × ℝ × ℝ => dampedLevel K Y (t, p) := by
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ hpp
    simp only [dampedLevel, Prod.mk.injEq] at hpp
    obtain ⟨hx, rfl, rfl⟩ := hpp
    rw [(hmono y h).injective hx]
  have hsurj : Function.Surjective fun p : ℝ × ℝ × ℝ => dampedLevel K Y (t, p) := by
    rintro ⟨u, y, h⟩
    obtain ⟨x, hx⟩ := surjective_of_le_deriv (fun x => (hslope y h x).1.differentiableAt) hm'
      (fun x => by rw [(hslope y h x).1.deriv]; exact (hslope y h x).2) u
    exact ⟨(x, y, h), Prod.ext hx rfl⟩
  have hder : ∀ p : ℝ × ℝ × ℝ, Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => dampedLevel K Y (t, p)) p) := by
    rintro ⟨x, y, h⟩
    have hL := ((differentiable_of_top hBh) (x, y, h)).hasFDerivAt.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, y, h) : ℝ × ℝ × ℝ))).fst.prodMk
        (hasFDerivAt_snd (p := ((x, y, h) : ℝ × ℝ × ℝ))).snd)
    rw [hVeq, hL.fderiv]
    have hline : HasDerivAt (fun x' : ℝ => Bh (x', y, h))
        (fderiv ℝ Bh (x, y, h) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) x := by
      have h1 : HasDerivAt (fun x' : ℝ => ((x', y, h) : ℝ × ℝ × ℝ))
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id' x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x h))
      exact ((differentiable_of_top hBh) _).hasFDerivAt.comp_hasDerivAt x h1
    have hval := hline.unique (hslope y h x).1
    have hpos' : 0 < fderiv ℝ Bh (x, y, h) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
      rw [hval]
      exact lt_of_lt_of_le hm' (hslope y h x).2
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a', b', d⟩ hv
    have hv' : (fderiv ℝ Bh (x, y, h) (a', b', d), b', d) =
        ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := hv
    simp only [Prod.mk.injEq] at hv'
    obtain ⟨hd', rfl, rfl⟩ := hv'
    have hsm : (a', (0 : ℝ), (0 : ℝ)) = a' • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by simp
    rw [hsm, map_smul, smul_eq_mul] at hd'
    rcases mul_eq_zero.1 hd' with e | e
    · rw [e]
      rfl
    · exact absurd e hpos'.ne'
  exact exists_smooth_inverse_of_bijective hV ⟨hinj, hsurj⟩ hder

/-- The level move of a tangle by a level map `K` that is the identity for `|x| ≥ L` (and near the
two planes) is isotopy with compact support: the damped level isotopy is the identity outside a
compact box and agrees at time one with the level map on the points of the tangle. -/
theorem isotopicCS_levelMove (T : RibbonTangle Lab) {K : ℝ × ℝ → ℝ}
    (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) {m : ℝ} (hm : 0 < m)
    (hpos : ∀ p, m ≤ fderiv ℝ K p (1, 0)) {ε : ℝ} (hε : 0 < ε)
    (hid : ∀ x h, h < ε ∨ 1 - ε < h → K (x, h) = x) {L : ℝ}
    (hL : ∀ x h, L ≤ |x| → K (x, h) = x) :
    IsotopicCS T (levelMove T hK hm hpos hε hid) := by
  obtain ⟨R, hR, hy⟩ := exists_abs_snd_fst_le T
  set Y := (R + 1) ^ 2 with hYdef
  refine isotopicCS_moveBy_of_points T _ _ _ _ _ _ _ _ (dampedLevel K Y)
    (contDiff_dampedLevel hK Y) (exists_inverse_dampedLevel hK hm hpos Y) (fun p => ?_)
    (fun t p hp => ?_) (fun x => ?_) ?_
  · obtain ⟨x, y, h⟩ := p
    show (blendK K (Real.smoothTransition 0 * bumpY Y y) (x, h), y, h) = (x, y, h)
    rw [Real.smoothTransition.zero, zero_mul]
    simp only [blendK, sub_zero, one_mul, zero_mul, add_zero]
  · obtain ⟨x, y, h⟩ := p
    show (blendK K _ (x, h), y, h) = (x, y, h)
    simp only [blendK, hid x h hp]
    congr 1
    ring
  · set p := T.toFun x with hpdef
    have hya := abs_le.1 (hy x)
    rw [← hpdef] at hya
    have e3 : 0 ≤ R - p.2.1 := by linarith
    have e4 : 0 ≤ p.2.1 + R := by linarith
    have hby : bumpY Y p.2.1 = 1 := by
      unfold bumpY
      apply Real.smoothTransition.one_of_one_le
      rw [hYdef]
      nlinarith [mul_nonneg e3 e4]
    show (blendK K (Real.smoothTransition 1 * bumpY Y p.2.1) (p.1, p.2.2), p.2.1, p.2.2) =
      (K (p.1, p.2.2), p.2.1, p.2.2)
    rw [Real.smoothTransition.one, hby, one_mul]
    simp only [blendK, sub_self, zero_mul, zero_add, one_mul]
  · refine ⟨Icc (-L) L ×ˢ (Icc (-(R + 1)) (R + 1) ×ˢ Icc ε (1 - ε)),
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), fun t p hp => ?_⟩
    obtain ⟨x, y, h⟩ := p
    show (blendK K (Real.smoothTransition t * bumpY Y y) (x, h), y, h) = (x, y, h)
    have key : bumpY Y y = 0 ∨ K (x, h) = x := by
      by_cases hxK : x ∈ Icc (-L) L
      · by_cases hyK : y ∈ Icc (-(R + 1)) (R + 1)
        · right
          have hhK : h ∉ Icc ε (1 - ε) := fun hm' => hp ⟨hxK, hyK, hm'⟩
          apply hid
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hhK
          rcases hhK with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by linarith)
        · left
          unfold bumpY
          apply Real.smoothTransition.zero_of_nonpos
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hyK
          rw [hYdef]
          rcases hyK with h' | h' <;> nlinarith
      · right
        apply hL
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxK
        rcases hxK with h' | h'
        · linarith [neg_le_abs x]
        · linarith [le_abs_self x]
    rcases key with k | k
    · rw [k, mul_zero]
      simp only [blendK, sub_zero, one_mul, zero_mul, add_zero]
    · simp only [blendK, k]
      congr 1
      ring

end TangleStacking
