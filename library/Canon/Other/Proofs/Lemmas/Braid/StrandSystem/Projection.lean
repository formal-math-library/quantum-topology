import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic

/-!
# The diagram of the link of a strand system

A strand system whose points agree in their first coordinate only in pairs, at one time for each
letter of a word, sweeps out a link that projects to the closure of that word.

## Main results

* `Canon.StrandSystem.exists_isProjectionVia_closureDiagram`: the link of such a strand system
  projects to the closure diagram of the word, each crossing on the sheets of its letter.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon.StrandSystem

variable {n : ℕ} (A : StrandSystem n)

/-- The curve point that a point of the system sweeps out at a time. -/
def sheetPoint (a : Fin n) (φ : ℝ) : EuclideanSpace ℝ (Fin 3) := sweep φ (A.point a φ)

/-- Whole turns of a component bring its chosen point back. -/
lemma perm_zpow_turnCount_mul (c : A.Component) (z : ℤ) :
    (A.perm ^ ((A.turnCount c : ℤ) * z)) c.out = c.out := by
  rw [zpow_mul]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
    (by rw [zpow_natCast]; exact A.perm_pow_turnCount c) z

/-- The shadow of a sheet over an angle. -/
def sheetShadow (a : Fin n) (φ : ℝ) : ℝ × ℝ := (A.sheetPoint a φ 0, A.sheetPoint a φ 1)

/-- The point of the link with the given component and parameter lies over the angle `φ` on the
sheet `a`. -/
def IsPlace (p : Fin A.toLink.numComponents × ℝ) (φ : ℝ) (a : Fin n) : Prop :=
  ∃ k : ℤ, (A.turnCount (A.componentEquiv.symm p.1) : ℝ) * p.2 = φ + k ∧
    a = (A.perm ^ k) (A.componentEquiv.symm p.1).out

/-- Every parameter lies over its angle in `[0, 1)` on some sheet. -/
theorem exists_isPlace (p : Fin A.toLink.numComponents × ℝ) :
    ∃ φ ∈ Ico (0 : ℝ) 1, ∃ a, A.IsPlace p φ a :=
  ⟨Int.fract ((A.turnCount (A.componentEquiv.symm p.1) : ℝ) * p.2),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, _,
    ⌊(A.turnCount (A.componentEquiv.symm p.1) : ℝ) * p.2⌋, (Int.fract_add_floor _).symm, rfl⟩

/-- Every sheet over every angle is the place of a parameter. -/
theorem exists_isPlace_of_sheet (φ : ℝ) (a : Fin n) : ∃ p, A.IsPlace p φ a := by
  let c : A.Component := Quotient.mk _ a
  obtain ⟨k, hk⟩ : A.perm.SameCycle c.out a := Quotient.exact (Quotient.out_eq c)
  refine ⟨(A.componentEquiv c, (φ + k) / A.turnCount c), k, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    field_simp [(A.turnCount_pos c).ne']
  · simpa only [Equiv.symm_apply_apply] using hk.symm

variable {A} {p q : Fin A.toLink.numComponents × ℝ} {φ : ℝ} {a b : Fin n}

/-- The point of the link at a place is the point of the sheet. -/
theorem IsPlace.curve_eq (h : A.IsPlace p φ a) : A.toLink.curve p.1 p.2 = A.sheetPoint a φ := by
  obtain ⟨k, hk, rfl⟩ := h
  show A.sweptCurve (A.componentEquiv.symm p.1) p.2 = _
  rw [sweptCurve, hk, A.point_add_intCast, sweep_add_int, sheetPoint]

/-- The shadow of the link at a place is that of the sheet. -/
theorem IsPlace.shadow_eq (h : A.IsPlace p φ a) : A.toLink.shadow p.1 p.2 = A.sheetShadow a φ := by
  simp only [Link.shadow, sheetShadow, h.curve_eq]

/-- Two parameters with one place differ by whole periods. -/
theorem IsPlace.sameParam (hp : A.IsPlace p φ a) (hq : A.IsPlace q φ a) : SameParam p q := by
  obtain ⟨hi, k, hk⟩ := A.toLink.eq_imp _ _ _ _ (hp.curve_eq.trans hq.curve_eq.symm)
  exact ⟨hi, k, hk⟩

/-- Parameters that differ by whole periods have the same places. -/
theorem IsPlace.of_sameParam (hp : A.IsPlace p φ a) (h : SameParam p q) :
    A.IsPlace q φ a := by
  obtain ⟨k, hk, rfl⟩ := hp
  obtain ⟨hi, z, hz⟩ := h
  refine ⟨k + A.turnCount (A.componentEquiv.symm q.1) * z, ?_, ?_⟩
  · rw [hz, ← hi]; push_cast; linear_combination hk
  · rw [← hi, zpow_add, Equiv.Perm.mul_apply, A.perm_zpow_turnCount_mul]

/-- Over one angle a parameter lies on one sheet only. -/
theorem IsPlace.unique (hp : A.IsPlace p φ a) (hp' : A.IsPlace p φ b) : a = b := by
  obtain ⟨k, hk, rfl⟩ := hp
  obtain ⟨l, hl, rfl⟩ := hp'
  obtain rfl : k = l := by exact_mod_cast (by linarith : (k : ℝ) = l)
  rfl

/-- Parameters with one shadow lie over one angle on sheets equally far from the axis. -/
theorem IsPlace.exists_of_shadow_eq (hp : A.IsPlace p φ a)
    (h : A.toLink.shadow q.1 q.2 = A.toLink.shadow p.1 p.2) :
    ∃ b, A.IsPlace q φ b ∧ (A.point b φ).1 = (A.point a φ).1 := by
  obtain ⟨φ', -, b', k, hk, rfl⟩ := A.exists_isPlace q
  have hq : A.IsPlace q φ' ((A.perm ^ k) (A.componentEquiv.symm q.1).out) := ⟨k, hk, rfl⟩
  rw [hp.shadow_eq, hq.shadow_eq] at h
  have hflat : sweep φ' ((A.point ((A.perm ^ k) (A.componentEquiv.symm q.1).out) φ').1, 0) =
      sweep φ ((A.point a φ).1, 0) := by
    simp only [sheetShadow, sheetPoint, sweep, Prod.ext_iff] at h
    simp at h
    simp [sweep, h.1, h.2]
  obtain ⟨hr, l, hl⟩ := sweep_eq_sweep hflat
  refine ⟨(A.perm ^ (k - l)) (A.componentEquiv.symm q.1).out, ⟨k - l, ?_, rfl⟩, ?_⟩
  · push_cast; linarith
  · have hr := congrArg Prod.fst hr
    simp only at hr
    rw [← hr, show φ' = φ + ((-l : ℤ) : ℝ) by push_cast; linarith, A.point_add_intCast,
      ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub]

/-- The velocity of the shadow of a sheet. -/
theorem hasDerivAt_sheetShadow (A : StrandSystem n) (a : Fin n) (φ : ℝ) :
    HasDerivAt (A.sheetShadow a)
      (exp (-(A.point a φ).1) * -deriv (fun s => (A.point a s).1) φ * cos (2 * π * φ) +
          exp (-(A.point a φ).1) * (-sin (2 * π * φ) * (2 * π)),
        exp (-(A.point a φ).1) * -deriv (fun s => (A.point a s).1) φ * sin (2 * π * φ) +
          exp (-(A.point a φ).1) * (cos (2 * π * φ) * (2 * π))) φ := by
  have hr := ((((A.contDiff a).fst).differentiable (by simp)) φ).hasDerivAt.fun_neg.exp
  have ha : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) φ := by
    simpa using (hasDerivAt_id φ).const_mul (2 * π)
  exact (hr.mul ha.cos).prodMk (hr.mul ha.sin)

/-- The velocity of the shadow of the link at a place is a positive multiple of that of the
sheet. -/
theorem IsPlace.deriv_shadow (h : A.IsPlace p φ a) : deriv (A.toLink.shadow p.1) p.2 =
    (A.turnCount (A.componentEquiv.symm p.1) : ℝ) • deriv (A.sheetShadow a) φ := by
  obtain ⟨k, hk, rfl⟩ := h
  set m : ℝ := (A.turnCount (A.componentEquiv.symm p.1) : ℝ) with hm
  have he : A.toLink.shadow p.1 = fun s =>
      A.sheetShadow ((A.perm ^ k) (A.componentEquiv.symm p.1).out) (m * s - k) := by
    funext s
    exact IsPlace.shadow_eq (p := (p.1, s)) ⟨k, by simp only [hm]; ring, rfl⟩
  have hφ : m * p.2 - k = φ := by linarith
  have hin : HasDerivAt (fun s => m * s - (k : ℝ)) m p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul m).sub_const (k : ℝ)
  rw [he, (hasDerivAt_sheetShadow A _ φ).deriv]
  exact (HasDerivAt.scomp_of_eq p.2 (hasDerivAt_sheetShadow A _ φ) hin hφ.symm).deriv

/-- Where two sheets are equally far from the axis, their shadows turn by the difference of their
velocities towards the axis. -/
theorem planeCross_deriv_sheetShadow (A : StrandSystem n) {a b : Fin n} {φ : ℝ}
    (h : (A.point b φ).1 = (A.point a φ).1) :
    Link.planeCross (deriv (A.sheetShadow a) φ) (deriv (A.sheetShadow b) φ) =
      exp (-(A.point a φ).1) ^ 2 * (2 * π) *
        (deriv (fun s => (A.point b s).1) φ - deriv (fun s => (A.point a s).1) φ) := by
  rw [(hasDerivAt_sheetShadow A a φ).deriv, (hasDerivAt_sheetShadow A b φ).deriv, h]
  simp only [Link.planeCross]
  linear_combination (exp (-(A.point a φ).1) ^ 2 * (2 * π) *
    (deriv (fun s => (A.point b s).1) φ - deriv (fun s => (A.point a s).1) φ)) *
      sin_sq_add_cos_sq (2 * π * φ)

/-- The turning of the link at two places with one shadow. -/
theorem IsPlace.planeCross_deriv (hp : A.IsPlace p φ a) (hq : A.IsPlace q φ b)
    (h : (A.point b φ).1 = (A.point a φ).1) :
    ∃ c > 0, Link.planeCross (deriv (A.toLink.shadow p.1) p.2) (deriv (A.toLink.shadow q.1) q.2) =
      c * (deriv (fun s => (A.point b s).1) φ - deriv (fun s => (A.point a s).1) φ) := by
  have hw : ∀ i, (0 : ℝ) < A.turnCount (A.componentEquiv.symm i) := fun i =>
    Nat.cast_pos.2 (A.turnCount_pos _)
  refine ⟨(A.turnCount (A.componentEquiv.symm p.1) : ℝ) * A.turnCount (A.componentEquiv.symm q.1) *
    (exp (-(A.point a φ).1) ^ 2 * (2 * π)), by
      have := hw p.1; have := hw q.1; positivity, ?_⟩
  rw [hp.deriv_shadow, hq.deriv_shadow, mul_assoc (_ * _), ← A.planeCross_deriv_sheetShadow h]
  simp [Link.planeCross]; ring

variable (A)

/-- The link of a strand system is braided about the axis. -/
theorem isBraided_toLink : A.toLink.IsBraided := by
  intro i t
  obtain ⟨φ, -, a, hp⟩ := A.exists_isPlace (i, t)
  have e : Link.planeCross (A.sheetShadow a φ) (deriv (A.sheetShadow a) φ) =
      exp (-(A.point a φ).1) ^ 2 * (2 * π) := by
    rw [(hasDerivAt_sheetShadow A a φ).deriv]
    simp only [Link.planeCross, sheetShadow, sheetPoint, sweep]
    simp
    linear_combination (exp (-(A.point a φ).1) ^ 2 * (2 * π)) * sin_sq_add_cos_sq (2 * π * φ)
  have hm : (0 : ℝ) < A.turnCount (A.componentEquiv.symm i) := Nat.cast_pos.2 (A.turnCount_pos _)
  rw [hp.shadow_eq (p := (i, t)), hp.deriv_shadow (p := (i, t))]
  have : 0 <
      (A.turnCount (A.componentEquiv.symm i) : ℝ) * (exp (-(A.point a φ).1) ^ 2 * (2 * π)) := by
    positivity
  rw [← e] at this
  simp [Link.planeCross] at this ⊢
  linarith

variable {A}

/-- The polar coordinates of the link at a place. -/
theorem IsPlace.turns_radius (hp : A.IsPlace p φ a) :
    (∃ k : ℤ, A.toLink.turns p.1 p.2 = φ + k) ∧
      A.toLink.radius p.1 p.2 = exp (-(A.point a φ).1) := by
  have h := congrArg (fun z : ℂ => (z.re, z.im))
    (A.isBraided_toLink.exp_logShadow p.1 p.2)
  simp only [Link.planePoint, hp.shadow_eq, sheetShadow, sheetPoint, sweep] at h
  simp [Complex.exp_re, Complex.exp_im, -Complex.ofReal_cos, -Complex.ofReal_sin, Prod.ext_iff] at h
  have e : sweep φ ((A.point a φ).1, 0) =
      sweep (A.toLink.turns p.1 p.2) (-(A.toLink.logShadow p.1 p.2).re, 0) := by
    have ht : 2 * π * A.toLink.turns p.1 p.2 = (A.toLink.logShadow p.1 p.2).im := by
      simp only [Link.turns]; field_simp [Real.pi_ne_zero]
    simp [sweep, ht, h.1, h.2]
  obtain ⟨hr, k, hk⟩ := sweep_eq_sweep e
  exact ⟨⟨k, hk⟩, by rw [Link.radius, congrArg Prod.fst hr, neg_neg]⟩

/-- A parameter lies on the component through its sheet. -/
theorem IsPlace.componentOf_eq (h : A.IsPlace p φ a) : A.componentOf a = p.1 := by
  obtain ⟨k, -, rfl⟩ := h
  refine (A.componentOf_eq_of_sameCycle
    (show A.perm.SameCycle _ _ from ⟨-k, ?_⟩)).trans
    ((A.componentOf_out _).trans (A.componentEquiv.apply_symm_apply _))
  rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

variable (A)

/-- Over a fixed angle the sheets of the braided link are the points of the strand system. -/
theorem exists_sheetEquiv (φ : ℝ) : ∃ e : A.isBraided_toLink.Sheet ≃ Fin n,
    ∀ s, A.isBraided_toLink.sheetRadius s φ = exp (-(A.point (e s) φ).1) := by
  set hb := A.isBraided_toLink
  have key : ∀ s, ∃ a, A.IsPlace (hb.pointAt s φ) φ a := fun s => by
    obtain ⟨φ', hφ', a, hp⟩ := A.exists_isPlace (hb.pointAt s φ)
    obtain ⟨⟨k, hk⟩, -⟩ := hp.turns_radius
    simp only [Link.IsBraided.pointAt, hb.turns_paramAt] at hk
    obtain ⟨l, hl, rfl⟩ := hp
    exact ⟨_, l + ((s.2 : ℕ) - k), by push_cast; linarith, rfl⟩
  choose f hf using key
  have hinj : Injective f := fun s s' h => hb.eq_of_sameParam ((hf s).sameParam (h ▸ hf s'))
  have hsurj : Surjective f := fun a => by
    obtain ⟨p, hp⟩ := A.exists_isPlace_of_sheet φ a
    obtain ⟨⟨k, hk⟩, -⟩ := hp.turns_radius
    obtain ⟨s, hs⟩ := hb.exists_sheet hk
    exact ⟨s, (hf s).unique (hp.of_sameParam hs.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun s => (hf s).turns_radius.2⟩

/-- The link of a strand system projects to the closure of the word `w` if the pairs of points
equally far from the axis are those given by `high` and `low`, one at each of the increasing times
`α`, the point `high j` being higher, as many points being further out as the position of the
letter, and `high j` moving outwards faster exactly when the exponent is positive. The crossing of
the letter `j` lies on the sheets `high j` and `low j`. -/
theorem exists_isProjectionVia_closureDiagram (w : BraidWord n) (α : Fin w.length → ℝ)
    (high low : Fin w.length → Fin n) (hα : StrictMono α) (hmem : ∀ j, α j ∈ Ico (0 : ℝ) 1)
    (hne : ∀ j, high j ≠ low j)
    (hrad : ∀ j, (A.point (high j) (α j)).1 = (A.point (low j) (α j)).1)
    (honly : ∀ φ ∈ Ico (0 : ℝ) 1, ∀ a b, a ≠ b → (A.point a φ).1 = (A.point b φ).1 →
      ∃ j, φ = α j ∧ ((a = high j ∧ b = low j) ∨ (a = low j ∧ b = high j)))
    (hheight : ∀ j, (A.point (low j) (α j)).2 < (A.point (high j) (α j)).2)
    (hlevel : ∀ j, (Finset.univ.filter fun a =>
      (A.point a (α j)).1 < (A.point (high j) (α j)).1).card = ((w.get j).1 : ℕ))
    (htrans : ∀ j, deriv (fun s => (A.point (high j) s).1) (α j) ≠
      deriv (fun s => (A.point (low j) s).1) (α j))
    (hsign : ∀ j, (w.get j).2 = true ↔
      deriv (fun s => (A.point (high j) s).1) (α j) <
        deriv (fun s => (A.point (low j) s).1) (α j)) :
    A.toLink.IsGeneric ∧ ∃ place, w.closureDiagram.IsProjectionVia A.toLink place ∧
      ∀ (j : Fin w.length) (b : Bool),
        A.IsPlace (place (j, b)) (α j) (if b then high j else low j) := by
  classical
  set hb := A.isBraided_toLink
  -- the pair of sheets under a double point
  have pair : ∀ p q : Fin A.toLink.numComponents × ℝ, ¬ SameParam p q →
      A.toLink.shadow q.1 q.2 = A.toLink.shadow p.1 p.2 → ∃ j,
        (A.IsPlace p (α j) (high j) ∧ A.IsPlace q (α j) (low j)) ∨
        (A.IsPlace p (α j) (low j) ∧ A.IsPlace q (α j) (high j)) := by
    intro p q hpq h
    obtain ⟨φ, hφ, a, hp⟩ := A.exists_isPlace p
    obtain ⟨b, hq, hr⟩ := hp.exists_of_shadow_eq h
    obtain ⟨j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      honly φ hφ a b (fun e => hpq (hp.sameParam (e ▸ hq))) hr.symm
    exacts [⟨j, .inl ⟨hp, hq⟩⟩, ⟨j, .inr ⟨hp, hq⟩⟩]
  have hgen : A.toLink.IsGeneric := by
    refine ⟨fun i t h => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne' hpq => ?_⟩
    · simpa [h, Link.planeCross] using hb i t
    · by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨h₁, h₂, h₃⟩ := hcon
      have key : ∀ x y : Fin A.toLink.numComponents × ℝ, x.2 ∈ Ico (0 : ℝ) 1 →
          y.2 ∈ Ico (0 : ℝ) 1 → x ≠ y → ¬ SameParam x y := fun x y hx hy hxy h =>
        hxy (A.toLink.eq_of_sameParam_of_mem hx hy h)
      obtain ⟨φ, hφ, a, hpa⟩ := A.exists_isPlace p
      obtain ⟨b, hqb, hab⟩ := hpa.exists_of_shadow_eq hpq.symm
      obtain ⟨c, hrc, hac⟩ := hpa.exists_of_shadow_eq hpr.symm
      have nab : a ≠ b := fun e => key p q hp hq h₁ (hpa.sameParam (e ▸ hqb))
      have nac : a ≠ c := fun e => key p r hp hr h₂ (hpa.sameParam (e ▸ hrc))
      have nbc : b ≠ c := fun e => key q r hq hr h₃ (hqb.sameParam (e ▸ hrc))
      obtain ⟨j, rfl, hj⟩ := honly φ hφ a b nab hab.symm
      obtain ⟨l, hl, hl'⟩ := honly _ hφ a c nac hac.symm
      obtain rfl := hα.injective hl
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hl' with ⟨e, rfl⟩ | ⟨e, rfl⟩
      all_goals first
        | exact nbc rfl
        | exact hne _ e
        | exact hne _ e.symm
    · obtain ⟨j, ⟨hp', hq'⟩ | ⟨hp', hq'⟩⟩ := pair p q
        (fun h => hne' (A.toLink.eq_of_sameParam_of_mem hp hq h)) hpq.symm
      · obtain ⟨c, hc, e⟩ := hp'.planeCross_deriv hq' (hrad j).symm
        rw [e]; exact mul_ne_zero hc.ne' (sub_ne_zero.2 (htrans j).symm)
      · obtain ⟨c, hc, e⟩ := hp'.planeCross_deriv hq' (hrad j)
        rw [e]; exact mul_ne_zero hc.ne' (sub_ne_zero.2 (htrans j))
  obtain ⟨D, -, strand, hs⟩ := hgen.exists_isProjectionOf
  have hV := hs.isVisitPlacement
  -- the letter of each crossing, its higher branch lying on the sheet `high`
  have hcross : ∀ c, ∃ j, A.IsPlace (strand (c, true)) (α j) (high j) ∧
      A.IsPlace (strand (c, false)) (α j) (low j) := by
    intro c
    obtain ⟨j, hj | hj⟩ := pair (strand (c, true)) (strand (c, false))
      (hV.not_sameParam_other (c, true)) (hV.shadow_eq c).symm
    · exact ⟨j, hj⟩
    · have hz := (hs.2.2.1 c).2.1
      rw [hj.1.curve_eq, hj.2.curve_eq] at hz
      simp [sheetPoint, sweep] at hz
      exact absurd hz (hheight j).not_gt
  choose f hf using hcross
  have hfinj : Injective f := fun c d h =>
    congrArg Prod.fst (hV.eq_of_sameParam ((hf c).1.sameParam (h ▸ (hf d).1)))
  have hfsurj : Surjective f := fun j => by
    obtain ⟨p, hp⟩ := A.exists_isPlace_of_sheet (α j) (high j)
    obtain ⟨q, hq⟩ := A.exists_isPlace_of_sheet (α j) (low j)
    have hsh : A.toLink.shadow q.1 q.2 = A.toLink.shadow p.1 p.2 := by
      rw [hp.shadow_eq, hq.shadow_eq]
      simp only [sheetShadow, sheetPoint, sweep, hrad j]
      simp
    have hpq : ¬ SameParam p q := fun h => hne j ((hp.of_sameParam h).unique hq)
    obtain ⟨⟨c, b⟩, hx⟩ := hV.exists_visit
      (A.toLink.isDoublePoint_of_eq hsh fun h => hpq (SameParam.symm h))
    have hp' : A.IsPlace (strand (c, b)) (α j) (high j) :=
      hx ▸ hp.of_sameParam (A.toLink.sameParam_fract' p).symm
    refine ⟨c, ?_⟩
    obtain ⟨k, hk, -⟩ := hp'
    obtain ⟨l, hl, -⟩ := show A.IsPlace (strand (c, b)) (α (f c))
        (if b then high (f c) else low (f c)) by
      cases b
      exacts [(hf c).2, (hf c).1]
    have hαe : α (f c) - α j = ((k - l : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨h₀, h₁⟩ := hmem (f c)
    obtain ⟨h₂, h₃⟩ := hmem j
    have : k - l = 0 := by
      have a₁ : ((-1 : ℤ) : ℝ) < (k - l : ℤ) := by rw [← hαe]; push_cast; linarith
      have a₂ : ((k - l : ℤ) : ℝ) < (1 : ℤ) := by rw [← hαe]; push_cast; linarith
      have := Int.cast_lt.1 a₁
      have := Int.cast_lt.1 a₂
      omega
    rw [this, Int.cast_zero, sub_eq_zero] at hαe
    exact hα.injective hαe
  let e : Fin D.numCrossings ≃ Fin w.length := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hangle : ∀ c, A.toLink.crossingAngle strand c = α (f c) := fun c => by
    obtain ⟨⟨k, hk⟩, -⟩ := (hf c).1.turns_radius
    rw [Link.crossingAngle, hk, Int.fract_add_intCast, Int.fract_eq_self]
    exact hmem _
  have hlev : ∀ c, hb.level strand c = ((w.get (f c)).1 : ℕ) := fun c => by
    obtain ⟨g, hg⟩ := A.exists_sheetEquiv (α (f c))
    rw [← hlevel, Link.IsBraided.level, Link.IsBraided.numOuter, hangle, Link.crossingRadius,
      ((hf c).1.turns_radius).2]
    exact Finset.card_equiv g fun s => by simp [hg]
  have hpos : ∀ c, D.isPositive c = (w.get (f c)).2 := fun c => by
    obtain ⟨z, hz, he⟩ := (hf c).1.planeCross_deriv (hf c).2 (hrad _).symm
    rw [Bool.eq_iff_iff, hV.isPositive_iff, hsign, he, mul_pos_iff_of_pos_left hz, sub_pos]
  have hn : Fintype.card hb.Sheet = n := by
    simpa using Fintype.card_congr (A.exists_sheetEquiv 0).choose
  have hlen : D.numCrossings = w.length := by simpa using Fintype.card_congr e
  obtain ⟨hlist, hletter⟩ : (hb.braidWord hV).map (fun l => ((l.1 : ℕ), l.2)) =
      w.map (fun l => ((l.1 : ℕ), l.2)) ∧ ∀ c, (hb.letterEquiv hV c : ℕ) = f c := by
    have hsort : ∀ x, f (Tuple.sort (A.toLink.crossingAngle strand) x) = Fin.cast hlen x := by
      have hmono : Monotone (A.toLink.crossingAngle strand ∘ ((finCongr hlen).trans e.symm)) :=
        fun x y h => by
          simp only [Function.comp_apply, hangle]
          refine hα.monotone ?_
          show f (e.symm _) ≤ f (e.symm _)
          erw [Equiv.ofBijective_apply_symm_apply f, Equiv.ofBijective_apply_symm_apply f]
          exact h
      intro x
      have h := congrFun (Tuple.unique_monotone
        (Tuple.monotone_sort (A.toLink.crossingAngle strand)) hmono) x
      simp only [Function.comp_apply, hangle] at h
      rw [hα.injective h]
      exact Equiv.ofBijective_apply_symm_apply f ⟨hfinj, hfsurj⟩ _
    refine ⟨List.ext_getElem (by simpa [Link.IsBraided.length_braidWord] using hlen)
      fun x h₁ h₂ => ?_, fun c => ?_⟩
    · simp only [Link.IsBraided.braidWord, List.getElem_map, List.getElem_ofFn]
      simp [hlev, hpos, hsort]
    · have h := hsort ((Tuple.sort (A.toLink.crossingAngle strand)).symm c)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
      rfl
  have key : ∀ (m : ℕ) (u : BraidWord m) (g : Fin D.numCrossings ≃ Fin u.length), m = n →
      u.map (fun l => ((l.1 : ℕ), l.2)) = w.map (fun l => ((l.1 : ℕ), l.2)) →
      (∀ c, (g c : ℕ) = f c) → D.numFreeCircles = u.closureDiagram.numFreeCircles →
      (∀ c, u.closureDiagram.isPositive (g c) = D.isPositive c) →
      (∀ x, Prod.map g id (D.edge x) = u.closureDiagram.edge (Prod.map g id x)) →
      D.numFreeCircles = w.closureDiagram.numFreeCircles ∧
        (∀ c, w.closureDiagram.isPositive (e c) = D.isPositive c) ∧
        ∀ x, Prod.map e id (D.edge x) = w.closureDiagram.edge (Prod.map e id x) := by
    rintro m u g rfl hl hg h₁ h₂ h₃
    obtain rfl : u = w := List.map_injective_iff.2 (fun a b h => by
      simpa [Prod.ext_iff, Fin.ext_iff] using h) hl
    obtain rfl : g = e := Equiv.ext fun c => Fin.ext (hg c)
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨h₁, h₂, h₃⟩ := key _ _ (hb.letterEquiv hV) hn hlist hletter
    (hs.2.2.2.2.trans (hb.card_untouched hV hgen).symm)
    (fun c => (hb.get_letterEquiv hV c).2) (hb.map_edge_letterEquiv hgen hs)
  refine ⟨hgen, _, hs.reindex h₁ e h₂ h₃, fun j b => ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective j
  show A.IsPlace (strand (e.symm (e c), b)) (α (f c)) (if b then high (f c) else low (f c))
  rw [Equiv.symm_apply_apply]
  cases b
  exacts [(hf c).2, (hf c).1]

end Canon.StrandSystem
