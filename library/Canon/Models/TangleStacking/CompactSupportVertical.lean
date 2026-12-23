import Canon.Models.TangleStacking.CompactSupportMoves
import Canon.Models.TangleStacking.LevelMap

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A smooth bijection of a finite-dimensional real space whose derivative is injective at every
point has a smooth inverse. -/
theorem exists_smooth_inverse_of_bijective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → E}
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hbij : Function.Bijective V)
    (hinj : ∀ p, Function.Injective (fderiv ℝ V p)) :
    ∃ W : E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W ∧ (∀ p, W (V p) = p) ∧
      ∀ p, V (W p) = p := by
  let D : E → E ≃L[ℝ] E := fun p =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ V p : E →ₗ[ℝ] E) (hinj p)).toContinuousLinearEquiv
  have hD : ∀ p, (D p : E →L[ℝ] E) = fderiv ℝ V p := fun p =>
    ContinuousLinearMap.ext fun _ => rfl
  have hstrict : ∀ p, HasStrictFDerivAt V (D p : E →L[ℝ] E) p := fun p => by
    rw [hD]
    exact hV.contDiffAt.hasStrictFDerivAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have hopen : IsOpenMap V := isOpenMap_of_hasStrictFDerivAt_equiv hstrict
  let e : E ≃ E := Equiv.ofBijective V hbij
  let eh : E ≃ₜ E := e.toHomeomorphOfContinuousOpen hV.continuous hopen
  have hsymm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) eh.symm :=
    eh.contDiff_symm (f₀' := D) (fun p => (hstrict p).hasFDerivAt) hV
  exact ⟨eh.symm, hsymm, fun p => eh.symm_apply_apply p, fun p => eh.apply_symm_apply p⟩

/-- The blend `(1 - c) h + c · r h` of the identity and `r`, with weight `c`. -/
def blendC (r : ℝ → ℝ) (c h : ℝ) : ℝ := (1 - c) * h + c * r h

/-- The derivative of the blend in the height. -/
theorem hasDerivAt_blendC {r : ℝ → ℝ} (hr : Differentiable ℝ r) (c h : ℝ) :
    HasDerivAt (blendC r c) ((1 - c) + c * deriv r h) h := by
  have h1 : HasDerivAt (fun y => (1 - c) * y + c * r y) ((1 - c) * 1 + c * deriv r h) h :=
    ((hasDerivAt_id' h).const_mul (1 - c)).add ((hr h).hasDerivAt.const_mul c)
  rw [mul_one] at h1
  exact h1

/-- For a weight in `[0, 1]` and `r` with positive derivative, the blend has positive
derivative. -/
theorem blendC_deriv_pos {r : ℝ → ℝ} (hd : ∀ x, 0 < deriv r x) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (h : ℝ) : 0 < (1 - c) + c * deriv r h := by
  have h1 := hd h
  rcases eq_or_lt_of_le hc1 with e | e
  · rw [e]
    linarith
  · have := mul_nonneg hc0 h1.le
    linarith

/-- For a weight in `[0, 1]` the blend is strictly increasing. -/
theorem strictMono_blendC {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hd : ∀ x, 0 < deriv r x) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    StrictMono (blendC r c) :=
  strictMono_of_deriv_pos fun h => by
    rw [(hasDerivAt_blendC (differentiable_of_top hr) c h).deriv]
    exact blendC_deriv_pos hd hc0 hc1 h

/-- The blend is the identity where `r` is. -/
theorem blendC_of_eq {r : ℝ → ℝ} {h : ℝ} (hh : r h = h) (c : ℝ) : blendC r c h = h := by
  simp only [blendC, hh]
  ring

/-- When `r` is the identity outside `[a, b]`, the blend is onto. -/
theorem surjective_blendC {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r) {a b : ℝ}
    (hab : a ≤ b) (hid : ∀ h, h ≤ a ∨ b ≤ h → r h = h) (c : ℝ) :
    Function.Surjective (blendC r c) :=
  surjective_of_eq_id_outside ((continuous_const.mul continuous_id).add
    (continuous_const.mul hr.continuous)) hab fun h hh => blendC_of_eq (hid h hh) c

/-- The bump `σ (M - x²) · σ (M - y²)`: `1` where `x² ≤ M - 1` and `y² ≤ M - 1`, `0` where
`M ≤ x²` or `M ≤ y²`. -/
def bumpXY (M x y : ℝ) : ℝ :=
  Real.smoothTransition (M - x ^ 2) * Real.smoothTransition (M - y ^ 2)

/-- The bump lies in `[0, 1]`. -/
theorem bumpXY_mem (M x y : ℝ) : 0 ≤ bumpXY M x y ∧ bumpXY M x y ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The bump is `1` near the centre. -/
theorem bumpXY_eq_one {M x y : ℝ} (hx : x ^ 2 ≤ M - 1) (hy : y ^ 2 ≤ M - 1) :
    bumpXY M x y = 1 := by
  rw [bumpXY, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The bump is `0` far out in `x`. -/
theorem bumpXY_eq_zero_left {M x y : ℝ} (hx : M ≤ x ^ 2) : bumpXY M x y = 0 := by
  rw [bumpXY, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The bump is `0` far out in `y`. -/
theorem bumpXY_eq_zero_right {M x y : ℝ} (hy : M ≤ y ^ 2) : bumpXY M x y = 0 := by
  rw [bumpXY, Real.smoothTransition.zero_of_nonpos (x := M - y ^ 2) (by linarith), mul_zero]

/-- The weight `σ t · β (x, y)` lies in `[0, 1]`. -/
theorem weight_mem (M t x y : ℝ) :
    0 ≤ Real.smoothTransition t * bumpXY M x y ∧ Real.smoothTransition t * bumpXY M x y ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (bumpXY_mem M x y).1,
    mul_le_one₀ (Real.smoothTransition.le_one _) (bumpXY_mem M x y).1 (bumpXY_mem M x y).2⟩

/-- The damped vertical isotopy: at time `t` the point `(x, y, h)` goes to
`(x, y, (1 - c) h + c · r h)` with `c = σ t · β (x, y)`. -/
def dampedVert (r : ℝ → ℝ) (M : ℝ) (q : ℝ × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (q.2.1, q.2.2.1, blendC r (Real.smoothTransition q.1 * bumpXY M q.2.1 q.2.2.1) q.2.2.2)

/-- The weight is smooth in the time and the point. -/
theorem contDiff_weight (M : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    fun q : ℝ × (ℝ × ℝ × ℝ) => Real.smoothTransition q.1 * bumpXY M q.2.1 q.2.2.1 := by
  have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  unfold bumpXY
  exact (hσ.comp contDiff_fst).mul ((hσ.comp (contDiff_const.sub (contDiff_snd.fst.pow 2))).mul
    (hσ.comp (contDiff_const.sub (contDiff_snd.snd.fst.pow 2))))

/-- The damped vertical isotopy is smooth. -/
theorem contDiff_dampedVert {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r) (M : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dampedVert r M) := by
  have hC := contDiff_weight M
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.2.2 :=
    contDiff_snd.snd.snd
  unfold dampedVert blendC
  exact contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (((contDiff_const.sub hC).mul hh).add (hC.mul (hr.comp hh))))

/-- At every time the damped vertical isotopy is a diffeomorphism: it has a smooth inverse. -/
theorem exists_inverse_dampedVert {r : ℝ → ℝ} (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r)
    (hd : ∀ x, 0 < deriv r x) {a b : ℝ} (hab : a ≤ b) (hid : ∀ h, h ≤ a ∨ b ≤ h → r h = h)
    (M t : ℝ) : ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (dampedVert r M (t, p)) = p) ∧ ∀ p, dampedVert r M (t, ψ p) = p := by
  set Bv : ℝ × ℝ × ℝ → ℝ :=
    fun p => blendC r (Real.smoothTransition t * bumpXY M p.1 p.2.1) p.2.2 with hBvdef
  have hBv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Bv := by
    have h1 := (contDiff_dampedVert hr M).comp (contDiff_const (c := t).prodMk contDiff_id)
    exact contDiff_snd.snd.comp h1
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ × ℝ => dampedVert r M (t, p) :=
    (contDiff_dampedVert hr M).comp (contDiff_const.prodMk contDiff_id)
  have hVeq : (fun p : ℝ × ℝ × ℝ => dampedVert r M (t, p)) =
      fun p => (p.1, p.2.1, Bv p) := rfl
  have hinj : Function.Injective fun p : ℝ × ℝ × ℝ => dampedVert r M (t, p) := by
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ hpp
    simp only [dampedVert, Prod.mk.injEq] at hpp
    obtain ⟨rfl, rfl, hh⟩ := hpp
    obtain ⟨c0, c1⟩ := weight_mem M t x y
    rw [(strictMono_blendC hr hd c0 c1).injective hh]
  have hsurj : Function.Surjective fun p : ℝ × ℝ × ℝ => dampedVert r M (t, p) := by
    rintro ⟨x, y, u⟩
    obtain ⟨h, hh⟩ := surjective_blendC hr hab hid (Real.smoothTransition t * bumpXY M x y) u
    exact ⟨(x, y, h), Prod.ext rfl (Prod.ext rfl hh)⟩
  have hder : ∀ p : ℝ × ℝ × ℝ, Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ => dampedVert r M (t, p)) p) := by
    rintro ⟨x, y, h⟩
    have hL := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, y, h) : ℝ × ℝ × ℝ))).prodMk
      ((hasFDerivAt_snd (p := ((x, y, h) : ℝ × ℝ × ℝ))).fst.prodMk
        ((differentiable_of_top hBv) (x, y, h)).hasFDerivAt)
    rw [hVeq, hL.fderiv]
    have hline : HasDerivAt (fun h' : ℝ => Bv (x, y, h'))
        (fderiv ℝ Bv (x, y, h) ((0 : ℝ), (0 : ℝ), (1 : ℝ))) h := by
      have h1 : HasDerivAt (fun h' : ℝ => ((x, y, h') : ℝ × ℝ × ℝ))
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) h :=
        (hasDerivAt_const h x).prodMk ((hasDerivAt_const h y).prodMk (hasDerivAt_id' h))
      exact ((differentiable_of_top hBv) _).hasFDerivAt.comp_hasDerivAt h h1
    obtain ⟨c0, c1⟩ := weight_mem M t x y
    have hval := hline.unique (hasDerivAt_blendC (differentiable_of_top hr)
      (Real.smoothTransition t * bumpXY M x y) h)
    have hpos : 0 < fderiv ℝ Bv (x, y, h) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      rw [hval]
      exact blendC_deriv_pos hd c0 c1 h
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a', b', d⟩ hv
    have hv' : (a', b', fderiv ℝ Bv (x, y, h) (a', b', d)) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := hv
    simp only [Prod.mk.injEq] at hv'
    obtain ⟨rfl, rfl, hd'⟩ := hv'
    have hsm : ((0 : ℝ), (0 : ℝ), d) = d • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    rw [hsm, map_smul, smul_eq_mul] at hd'
    rcases mul_eq_zero.1 hd' with e | e
    · rw [e]
      rfl
    · exact absurd e hpos.ne'
  exact exists_smooth_inverse_of_bijective hV ⟨hinj, hsurj⟩ hder

/-- A tangle moved by a map `F` that agrees, on the points of the tangle, with the time-one map of
an isotopy with compact support is isotopic to it through that isotopy. -/
theorem isotopicCS_moveBy_of_points (T : RibbonTangle Lab) (F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGF : ∀ p, G (F p) = p) (ε : ℝ) (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)
    (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hinv : ∀ t : ℝ, ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ p, ψ (φ (t, p)) = p) ∧ ∀ p, φ (t, ψ p) = p)
    (h0 : ∀ p, φ (0, p) = p)
    (hfixφ : ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ (t, p) = p)
    (h1 : ∀ x, φ (1, T.toFun x) = F (T.toFun x)) (hcs : IsotopyHasCompactSupport φ) :
    IsotopicCS T (moveBy T F G hF hG hGF ε hε hfix) := by
  refine ⟨rfl, rfl, φ, Equiv.refl _, Equiv.refl _, fun _ => Homeomorph.refl _,
    fun _ => Homeomorph.refl _, hφ, hinv, h0, ⟨ε, hε, hfixφ⟩, fun c => ?_, fun b p => ?_,
    fun j p => ?_, fun j => ⟨fun z => rfl, ⟨ContinuousMap.fst, fun θ s => rfl, fun s => ?_⟩⟩,
    hcs⟩
  · cases c <;> rfl
  · exact h1 _
  · exact h1 _
  · exact (zero_add _).symm

/-- A bound for the depth coordinate of a tangle. -/
theorem exists_abs_snd_fst_le (T : RibbonTangle Lab) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, |(T.toFun x).2.1| ≤ R := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => (T.toFun x).2.1) ((continuous_fst.comp continuous_snd).comp
      T.toFun.continuous).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have := hC x (mem_univ _)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- The vertical move of a tangle is isotopy with compact support: the damped vertical isotopy
is the identity outside a compact box and agrees at time one with the vertical move on the
points of the tangle. -/
theorem isotopicCS_vertMove (T : RibbonTangle Lab) {r : ℝ → ℝ}
    (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r) (hd : ∀ x, 0 < deriv r x) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hid : ∀ h, h ≤ a ∨ b ≤ h → r h = h) :
    IsotopicCS T (vertMove T hr hd ha hab hb hid) := by
  obtain ⟨R₁, hR₁, hx⟩ := exists_abs_fst_le T
  obtain ⟨R₂, hR₂, hy⟩ := exists_abs_snd_fst_le T
  set R := R₁ + R₂ with hRdef
  set M := (R + 1) ^ 2 with hMdef
  have hR : 0 ≤ R := by positivity
  refine isotopicCS_moveBy_of_points T _ _ _ _ _ _ _ _ (dampedVert r M)
    (contDiff_dampedVert hr M) (exists_inverse_dampedVert hr hd hab hid M) (fun p => ?_)
    (fun t p hp => ?_) (fun x => ?_) ?_
  · obtain ⟨x, y, h⟩ := p
    show (x, y, blendC r (Real.smoothTransition 0 * bumpXY M x y) h) = (x, y, h)
    rw [Real.smoothTransition.zero, zero_mul]
    simp only [blendC, sub_zero, one_mul, zero_mul, add_zero]
  · obtain ⟨x, y, h⟩ := p
    have h1 := min_le_left a (1 - b)
    have h2 := min_le_right a (1 - b)
    have hh : h ≤ a ∨ b ≤ h := by
      rcases hp with hp | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    show (x, y, blendC r _ h) = (x, y, h)
    rw [blendC_of_eq (hid h hh)]
  · set p := T.toFun x with hpdef
    have hxa := abs_le.1 (hx x)
    have hya := abs_le.1 (hy x)
    rw [← hpdef] at hxa hya
    have e1 : 0 ≤ R₁ - p.1 := by linarith
    have e2 : 0 ≤ p.1 + R₁ := by linarith
    have e3 : 0 ≤ R₂ - p.2.1 := by linarith
    have e4 : 0 ≤ p.2.1 + R₂ := by linarith
    have hbx : p.1 ^ 2 ≤ M - 1 := by
      rw [hMdef, hRdef]
      nlinarith [mul_nonneg e1 e2, mul_nonneg hR₁ hR₂, mul_nonneg hR₂ hR₂]
    have hby : p.2.1 ^ 2 ≤ M - 1 := by
      rw [hMdef, hRdef]
      nlinarith [mul_nonneg e3 e4, mul_nonneg hR₁ hR₂, mul_nonneg hR₁ hR₁]
    show (p.1, p.2.1, blendC r (Real.smoothTransition 1 * bumpXY M p.1 p.2.1) p.2.2) =
      (p.1, p.2.1, r p.2.2)
    rw [Real.smoothTransition.one, bumpXY_eq_one hbx hby, one_mul]
    simp only [blendC, sub_self, zero_mul, zero_add, one_mul]
  · refine ⟨Icc (-(R + 1)) (R + 1) ×ˢ (Icc (-(R + 1)) (R + 1) ×ˢ Icc a b),
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), fun t p hp => ?_⟩
    obtain ⟨x, y, h⟩ := p
    show (x, y, blendC r (Real.smoothTransition t * bumpXY M x y) h) = (x, y, h)
    have key : bumpXY M x y = 0 ∨ r h = h := by
      by_cases hxK : x ∈ Icc (-(R + 1)) (R + 1)
      · by_cases hyK : y ∈ Icc (-(R + 1)) (R + 1)
        · right
          have hhK : h ∉ Icc a b := fun hm => hp ⟨hxK, hyK, hm⟩
          apply hid
          by_cases hha : h ≤ a
          · exact Or.inl hha
          · right
            by_contra hbh
            exact hhK ⟨(lt_of_not_ge hha).le, (lt_of_not_ge hbh).le⟩
        · left
          apply bumpXY_eq_zero_right
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hyK
          rw [hMdef]
          rcases hyK with h' | h' <;> nlinarith
      · left
        apply bumpXY_eq_zero_left
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxK
        rw [hMdef]
        rcases hxK with h' | h' <;> nlinarith
    rcases key with k | k
    · rw [k, mul_zero]
      simp only [blendC, sub_zero, one_mul, zero_mul, add_zero]
    · rw [blendC_of_eq k]

end TangleStacking
