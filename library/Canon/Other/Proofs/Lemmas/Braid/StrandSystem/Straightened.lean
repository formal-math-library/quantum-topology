import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.LoopProfiles
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.MonotoneArc
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending

/-!
# Removing an innermost monotone loop

Let one strand of a system on `k + 2` points make an extra turn inside all the others, with
increasing height, and let a system on `k + 1` points do the same without the turn. The link of
the first is isotopic to that of the second: the loop is a monotone arc in a disc about the axis
which the rest avoids.

## Main results

* `Canon.StrandSystem.Straightened.isIsotopicMatching`: the two links are isotopic, component by
  component.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace Canon.StrandSystem

variable {k : ℕ} {P : StrandSystem (k + 1)} {Q : StrandSystem (k + 2)} {ε θ₁ θ₂ : ℝ}

/-- The point that takes the place of the innermost one after a unit of time. -/
abbrev loopStart (P : StrandSystem (k + 1)) : Fin (k + 1) := P.perm.symm (Fin.last k)

/-- The system `Q` is `P` with an innermost loop: the strand that starts at `loopStart P` goes
inside the others at time `θ₁`, turns once and comes back at time `1 + θ₂`, its height a multiple
of the changed time. -/
structure Straightened (P : StrandSystem (k + 1)) (Q : StrandSystem (k + 2)) (ε θ₁ θ₂ : ℝ) :
    Prop where
  ε_ne : ε ≠ 0
  pos : 0 < θ₁
  lt : θ₁ < θ₂
  lt_one : θ₂ < 1
  perm_castSucc : ∀ p, p ≠ loopStart P → Q.perm p.castSucc = (P.perm p).castSucc
  perm_loop : Q.perm (loopStart P).castSucc = Fin.last (k + 1)
  perm_last : Q.perm (Fin.last (k + 1)) = (Fin.last k).castSucc
  same : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, p ≠ loopStart P ∨ t ≤ θ₁ →
    Q.point p.castSucc t = P.point p t
  height_loop : ∀ s ∈ Icc θ₁ (1 + θ₂), ∀ᶠ x in 𝓝 s,
    (Q.point (loopStart P).castSucc x).2 = ε * loopTime θ₁ θ₂ x
  height : ∀ s ∈ Icc θ₁ θ₂, ∀ᶠ x in 𝓝 s, (P.point (loopStart P) x).2 = ε * x
  tail : ∀ s ∈ Icc (1 + θ₂) 2, Q.point (loopStart P).castSucc s = P.point (loopStart P) (s - 1)
  loop_gt : ∀ s ∈ Ioo θ₁ (1 + θ₂), (k : ℝ) + 1 < (Q.point (loopStart P).castSucc s).1
  gt : ∀ s ∈ Ioo θ₁ θ₂, (k : ℝ) + 1 < (P.point (loopStart P) s).1
  of_gt : ∀ r, ∀ t ∈ Ico (0 : ℝ) 1, (k : ℝ) + 1 < (Q.point r t).1 →
    r = (loopStart P).castSucc ∧ θ₁ < t ∨ r = Fin.last (k + 1) ∧ t < θ₂

/-- The open cylinder about the axis swept by the plane points with first coordinate over `x`. -/
def cylinder (x : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ^ 2 + v 1 ^ 2 < Real.exp (-x) ^ 2}

/-- The open cylinder is convex. -/
lemma convex_cylinder (x : ℝ) : Convex ℝ (cylinder x) := by
  intro u hu v hv a b ha hb hab
  have hu' : u 0 ^ 2 + u 1 ^ 2 < Real.exp (-x) ^ 2 := hu
  have hv' : v 0 ^ 2 + v 1 ^ 2 < Real.exp (-x) ^ 2 := hv
  obtain rfl : b = 1 - a := by linarith
  show (a • u + (1 - a) • v) 0 ^ 2 + (a • u + (1 - a) • v) 1 ^ 2 < _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hv'
  · nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 1 - v 1)), mul_lt_mul_of_pos_left hu' ha',
      mul_le_mul_of_nonneg_left hv'.le hb]

/-- A swept point is in the cylinder exactly when its first coordinate is over the bound. -/
lemma sweep_mem_cylinder {x θ : ℝ} {v : ℝ × ℝ} : sweep θ v ∈ cylinder x ↔ x < v.1 := by
  show sweep θ v 0 ^ 2 + sweep θ v 1 ^ 2 < _ ↔ _
  rw [show sweep θ v 0 ^ 2 + sweep θ v 1 ^ 2 = Real.exp (-v.1) ^ 2 by
    simp [sweep]
    linear_combination Real.exp (-v.1) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * θ),
    pow_lt_pow_iff_left₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero, Real.exp_lt_exp,
    neg_lt_neg_iff]

/-- A point after a natural number of units of time. -/
lemma point_add_iterate {n : ℕ} (S : StrandSystem n) (p : Fin n) (t : ℝ) (j : ℕ) :
    S.point p (t + j) = S.point ((⇑S.perm)^[j] p) t := by
  rw [S.point_add_natCast, Equiv.Perm.iterate_eq_pow]

/-- Points of one cycle have one period. -/
lemma minimalPeriod_eq_of_sameCycle {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : σ.SameCycle a b) : minimalPeriod σ a = minimalPeriod σ b := by
  obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow, minimalPeriod_apply_iterate (σ.injective.mem_periodicPts a)]

/-- The height of a swept point, as a linear function scaled by `ε`. -/
def heightFunctional (ε : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ε • EuclideanSpace.proj 2

/-- A curve at the height `ε * f`, `f` increasing, increases in the scaled height. -/
lemma pos_heightFunctional_deriv (hε : ε ≠ 0) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (hf' : 0 < f')
    (h : (fun x => γ x 2) =ᶠ[𝓝 t] fun x => ε * f x) :
    0 < heightFunctional ε (deriv γ t) := by
  have h₂ : HasDerivAt (fun x => γ x 2) ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (deriv γ t))
      t := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt
  rw [show heightFunctional ε (deriv γ t) = ε * (ε * f') by
    rw [h₂.unique ((hf.const_mul ε).congr_of_eventuallyEq h) |>.symm]; rfl, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hε) hf'

namespace Straightened

variable (h : Straightened P Q ε θ₁ θ₂)

/-- The sheet of `P` under a sheet of `Q`. -/
def project : Fin (k + 2) → Fin (k + 1) := Fin.lastCases (Fin.last k) id

/-- An old sheet lies over itself. -/
@[simp] lemma project_castSucc (p : Fin (k + 1)) : project p.castSucc = p :=
  Fin.lastCases_castSucc ..

/-- The new sheet lies over the innermost one. -/
@[simp] lemma project_last : project (Fin.last (k + 1)) = Fin.last k := Fin.lastCases_last ..

include h in
/-- Sheets of one component lie over sheets of one component. -/
lemma sameCycle_project {r r' : Fin (k + 2)} (hr : Q.perm.SameCycle r r') :
    P.perm.SameCycle (project r) (project r') := by
  obtain ⟨j, rfl⟩ := hr.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow]
  clear hr
  induction j with
  | zero => exact .refl _ _
  | succ j ih =>
    rw [iterate_succ_apply']
    refine ih.trans ?_
    generalize (⇑Q.perm)^[j] r = x
    induction x using Fin.lastCases with
    | last => rw [h.perm_last]; simpa using Equiv.Perm.SameCycle.refl P.perm _
    | cast p =>
      rcases eq_or_ne p (loopStart P) with rfl | hp
      · rw [h.perm_loop]
        exact ⟨1, by simp⟩
      · rw [h.perm_castSucc p hp]
        exact ⟨1, by simp⟩

include h in
/-- Sheets of one component stay in one component. -/
lemma sameCycle_castSucc {p p' : Fin (k + 1)} (hp : P.perm.SameCycle p p') :
    Q.perm.SameCycle p.castSucc p'.castSucc := by
  obtain ⟨j, rfl⟩ := hp.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow]
  clear hp
  induction j with
  | zero => exact .refl _ _
  | succ j ih =>
    rw [iterate_succ_apply']
    refine ih.trans ?_
    generalize (⇑P.perm)^[j] p = x
    rcases eq_or_ne x (loopStart P) with rfl | hx
    · exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h.perm_loop, h.perm_last]; simp⟩
    · exact ⟨1, by simp [h.perm_castSucc x hx]⟩

/-- The components of the two systems correspond. -/
def componentMap : P.Component ≃ Q.Component where
  toFun := Quotient.map Fin.castSucc fun _ _ hp => h.sameCycle_castSucc hp
  invFun := Quotient.map project fun _ _ hr => h.sameCycle_project hr
  left_inv c := Quotient.inductionOn c fun p => by simp
  right_inv c := Quotient.inductionOn c fun r => by
    induction r using Fin.lastCases with
    | last =>
      refine Quotient.sound (s := Equiv.Perm.SameCycle.setoid Q.perm) ?_
      rw [project_last, ← h.perm_last]
      exact (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
    | cast p => simp

include h in
/-- A sheet outside the component of the loop stays clear of it. -/
lemma zpow_castSucc {p : Fin (k + 1)} (hp : ¬ P.perm.SameCycle p (Fin.last k)) (z : ℤ) :
    (Q.perm ^ z) p.castSucc = ((P.perm ^ z) p).castSucc := by
  have hb : ∀ z : ℤ, (P.perm ^ z) p ≠ loopStart P := fun z e =>
    hp ⟨1 + z, by rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, e]; simp⟩
  induction z using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show (j : ℤ) + 1 = 1 + j by ring, zpow_one_add, Equiv.Perm.mul_apply, ih,
      h.perm_castSucc _ (hb _), zpow_one_add, Equiv.Perm.mul_apply]
  | pred j ih =>
    apply Q.perm.injective
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih, h.perm_castSucc _ (hb _),
      ← Equiv.Perm.mul_apply P.perm, ← zpow_one_add, add_sub_cancel]

include h in
/-- Outside the component of the loop the two systems agree. -/
lemma point_castSucc {p : Fin (k + 1)} (hp : ¬ P.perm.SameCycle p (Fin.last k)) (t : ℝ) :
    Q.point p.castSucc t = P.point p t := by
  rw [← Int.fract_add_floor t, Q.point_add_intCast, P.point_add_intCast, h.zpow_castSucc hp]
  exact h.same _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    (.inl fun e => hp ⟨1 + ⌊t⌋, by rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, e]; simp⟩)

include h in
/-- A component away from the loop keeps its number of turns. -/
lemma minimalPeriod_castSucc {p : Fin (k + 1)} (hp : ¬ P.perm.SameCycle p (Fin.last k)) :
    minimalPeriod Q.perm p.castSucc = minimalPeriod P.perm p := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun j => ?_
  simp only [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, ← zpow_natCast,
    h.zpow_castSucc hp, Fin.castSucc_inj]

variable {m : ℕ} (hm : minimalPeriod P.perm (Fin.last k) = m + 1)

include hm in
/-- The innermost point reaches `loopStart` on its last turn. -/
lemma iterate_last : (⇑P.perm)^[m] (Fin.last k) = loopStart P := by
  rw [Equiv.eq_symm_apply, ← iterate_succ_apply' (⇑P.perm)]
  show (⇑P.perm)^[m + 1] (Fin.last k) = _
  rw [← hm]
  exact iterate_minimalPeriod

include hm in
/-- It is not there on an earlier turn. -/
lemma iterate_ne {j : ℕ} (hj : j < m) : (⇑P.perm)^[j] (Fin.last k) ≠ loopStart P := fun e => by
  rw [← iterate_last hm] at e
  exact hj.ne (iterate_injOn_Iio_minimalPeriod (by rw [mem_Iio, hm]; omega)
    (by rw [mem_Iio, hm]; omega) e)

include h hm in
/-- Up to the loop the turns of the two systems agree. -/
lemma iterate_castSucc {j : ℕ} (hj : j ≤ m) :
    (⇑Q.perm)^[j] (Fin.last k).castSucc = ((⇑P.perm)^[j] (Fin.last k)).castSucc := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega), h.perm_castSucc _ (iterate_ne hm (by omega)),
      iterate_succ_apply']

include h hm in
/-- The turn after those is the new sheet. -/
lemma iterate_succ_m : (⇑Q.perm)^[m + 1] (Fin.last k).castSucc = Fin.last (k + 1) := by
  rw [iterate_succ_apply', h.iterate_castSucc hm le_rfl, iterate_last hm, h.perm_loop]

include h hm in
/-- The component of the loop makes one turn more. -/
lemma minimalPeriod_loop : minimalPeriod Q.perm (Fin.last k).castSucc = m + 2 := by
  have hper : IsPeriodicPt Q.perm (m + 2) (Fin.last k).castSucc := by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply', h.iterate_succ_m hm, h.perm_last]
  refine (hper.minimalPeriod_le (by omega)).antisymm (not_lt.1 fun hlt => ?_)
  obtain ⟨j, hj⟩ : ∃ j, minimalPeriod Q.perm (Fin.last k).castSucc = j + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (hper.minimalPeriod_pos (by omega))).symm⟩
  have hfix : (⇑Q.perm)^[j + 1] (Fin.last k).castSucc = (Fin.last k).castSucc := by
    rw [← hj]; exact iterate_minimalPeriod
  rcases Nat.lt_or_ge (j + 1) (m + 1) with hjm | hjm
  · rw [h.iterate_castSucc hm (by omega), Fin.castSucc_inj] at hfix
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega) hfix
  · rw [show j + 1 = m + 1 by omega, h.iterate_succ_m hm] at hfix
    exact Fin.castSucc_ne_last _ hfix.symm

include h hm in
/-- The loop seen from the innermost position. -/
lemma point_loop (x : ℝ) :
    Q.point (Fin.last k).castSucc (x + m) = Q.point (loopStart P).castSucc x := by
  rw [point_add_iterate, h.iterate_castSucc hm le_rfl, iterate_last hm]

include hm in
/-- The straightened strand seen from the innermost position. -/
lemma point_straight (x : ℝ) : P.point (Fin.last k) (x + m) = P.point (loopStart P) x := by
  rw [point_add_iterate, iterate_last hm]

include h hm in
/-- Before and after the loop the two curves agree. -/
lemma sweep_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (m + θ₁) ∪ Icc ((m : ℝ) + 1 + θ₂) (m + 2)) :
    sweep s (Q.point (Fin.last k).castSucc s) =
      sweep (loopTime θ₁ θ₂ (s - m) + m) (P.point (Fin.last k) (loopTime θ₁ θ₂ (s - m) + m)) := by
  rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [loopTime_of_le h.lt (by linarith), sub_add_cancel]
    congr 1
    obtain ⟨j, t, ht, hjt, rfl⟩ : ∃ (j : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
        (j < m ∨ j = m ∧ t ≤ θ₁) ∧ s = t + j := by
      rcases lt_or_ge s (m : ℝ) with hs | hs
      · exact ⟨⌊s⌋₊, s - ⌊s⌋₊, ⟨sub_nonneg.2 (Nat.floor_le h0),
          by linarith [Nat.lt_floor_add_one s]⟩, .inl ((Nat.floor_lt h0).2 hs), by ring⟩
      · exact ⟨m, s - m, ⟨sub_nonneg.2 hs, by linarith [h.lt, h.lt_one]⟩,
          .inr ⟨rfl, by linarith⟩, by ring⟩
    rw [point_add_iterate, point_add_iterate,
      h.iterate_castSucc hm (hjt.elim le_of_lt fun e => e.1.le)]
    exact h.same _ t ht (hjt.imp (fun hj => iterate_ne hm hj) fun e => e.2)
  · rw [loopTime_of_ge h.lt (by linarith), ← sweep_add_int _ 1 (P.point _ _)]
    have e : s = (s - m) + m := by ring
    rw [show ((s - m - 1 + m : ℝ)) + ((1 : ℤ) : ℝ) = s by push_cast; ring, point_straight hm,
      ← h.tail _ ⟨by linarith, by linarith⟩, ← h.point_loop hm, ← e]

include h in
/-- The two links are isotopic, the component through an old point going to the component through
that point. -/
theorem isIsotopicMatching :
    Q.toLink.IsIsotopicMatching P.toLink (Q.componentOf ∘ Fin.castSucc) P.componentOf := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, minimalPeriod P.perm (Fin.last k) = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (minimalPeriod_pos_of_mem_periodicPts
      (P.perm.injective.mem_periodicPts _))).symm⟩
  obtain ⟨g, hg⟩ := exists_circleReparam_loopTime h.pos h.lt h.lt_one m
  let cq : P.Component := Quotient.mk _ (Fin.last k)
  let start : P.Component → Fin (k + 1) := fun c => if c = cq then Fin.last k else c.out
  have hstart : ∀ c, P.perm.SameCycle c.out (start c) := fun c => by
    rcases eq_or_ne c cq with rfl | hc
    · simp only [start, if_true]
      exact Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid P.perm) (Fin.last k)
    · simp only [start, if_neg hc]; exact .refl _ _
  have hother : ∀ c, c ≠ cq → ¬ P.perm.SameCycle c.out (Fin.last k) := fun c hc e =>
    hc (by rw [← Quotient.out_eq c]; exact Quotient.sound e)
  have hcyc : ∀ c, Q.perm.SameCycle (h.componentMap c).out (start c).castSucc := fun c => by
    refine Quotient.exact (s := Equiv.Perm.SameCycle.setoid Q.perm) ?_
    rw [Quotient.out_eq]
    conv_lhs => rw [← Quotient.out_eq c]
    exact congrArg h.componentMap (Quotient.sound (hstart c))
  choose z hz using hcyc
  let sh : Fin Q.toLink.numComponents → CircleReparam := fun i =>
    CircleReparam.shift (z (h.componentMap.symm (Q.componentEquiv.symm i)) /
      Q.turnCount (Q.componentEquiv.symm i))
  obtain ⟨L₁, -, e₁, he₁⟩ := Q.toLink.exists_isIsotopic_reparam sh
  let e : P.Component ≃ Fin L₁.numComponents :=
    h.componentMap.trans (Q.componentEquiv.trans e₁)
  have hcurve : ∀ c t, L₁.curve (e c) t = sweep (Q.turnCount (h.componentMap c) * t)
      (Q.point (start c).castSucc (Q.turnCount (h.componentMap c) * t)) := fun c t => by
    have hT : (Q.turnCount (h.componentMap c) : ℝ) ≠ 0 := by
      exact_mod_cast (Q.turnCount_pos _).ne'
    refine (he₁ (Q.componentEquiv (h.componentMap c)) t).trans ?_
    rw [Q.curve_componentEquiv]
    simp only [sh, Equiv.symm_apply_apply, CircleReparam.shift, sweptCurve, mul_add,
      mul_div_cancel₀ _ hT, sweep_add_int, Q.point_add_intCast, hz]
  have hTq : (Q.turnCount (h.componentMap cq) : ℝ) = m + 2 := by
    have e : minimalPeriod Q.perm (h.componentMap cq).out = m + 2 := by
      rw [minimalPeriod_eq_of_sameCycle ⟨z cq, hz cq⟩]
      simp only [start, if_true]
      exact h.minimalPeriod_loop hm
    exact_mod_cast e
  set N : ℝ := (m : ℝ) + 2 with hN
  have hN₀ : 0 < N := by positivity
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpos := h.pos
  have hlt := h.lt
  have hlt1 := h.lt_one
  have hcq : ∀ t, L₁.curve (e cq) t = sweep (N * t) (Q.point (Fin.last k).castSucc (N * t)) :=
    fun t => by rw [hcurve, hTq]; simp [start]
  let D : ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    sweep (((m : ℝ) + 1) * x) (P.point (Fin.last k) (((m : ℝ) + 1) * x))
  have hDper : Periodic D 1 := fun x => by
    simp only [D, mul_add, mul_one]
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, point_add_iterate, ← hm,
      iterate_minimalPeriod, hm, show (((m + 1 : ℕ) : ℝ)) = (((m + 1 : ℕ) : ℤ) : ℝ) by simp,
      sweep_add_int]
  have hDs : ContDiff ℝ ∞ D := contDiff_sweep (by fun_prop) ((P.contDiff _).comp (by fun_prop))
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => D (g.toFun t)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = sweep (loopTime θ₁ θ₂ (N * t - m) + m)
      (P.point (Fin.last k) (loopTime θ₁ θ₂ (N * t - m) + m)) := fun t ht => by
    simp only [γ, D, hg t ht, hN]
  have hwin : ∀ t, t ∈ Icc (((m : ℝ) + θ₁) / N) (((m : ℝ) + 1 + θ₂) / N) →
      N * t - m ∈ Icc θ₁ (1 + θ₂) ∧ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    have h1 := (div_le_iff₀ hN₀).1 ht.1
    have h2 := (le_div_iff₀ hN₀).1 ht.2
    exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩
  have harc : L₁.IsMonotoneArc (e cq) (heightFunctional ε) (cylinder ((k : ℝ) + 1))
      (((m : ℝ) + θ₁) / N) (((m : ℝ) + 1 + θ₂) / N) γ := by
    refine ⟨hDs.comp g.smooth, fun t => by simp only [γ, g.map_add_one, hDper _], ?_, ?_, ?_, ?_,
      ?_, convex_cylinder _, ?_⟩
    · gcongr ?_ / _; linarith
    · rw [div_add_one hN₀.ne', div_lt_div_iff_of_pos_right hN₀]; linarith
    · intro t ht
      have h1 : (m : ℝ) + 1 + θ₂ ≤ N * t := by have := (div_le_iff₀ hN₀).1 ht.1; linarith
      have h2 : N * (t - 1) ≤ m + θ₁ := by
        have := (le_div_iff₀ hN₀).1 (show t - 1 ≤ ((m : ℝ) + θ₁) / N by linarith [ht.2])
        linarith
      rcases le_or_gt t 1 with ht1 | ht1
      · rw [hγ t ⟨by nlinarith, ht1⟩, hcq]
        exact (h.sweep_eq hm (.inr ⟨h1, by nlinarith⟩)).symm
      · have p1 : γ t = γ (t - 1) := by
          conv_lhs => rw [show t = t - 1 + 1 by ring]
          simp only [γ, g.map_add_one, hDper _]
        have p2 : L₁.curve (e cq) t = L₁.curve (e cq) (t - 1) := by
          conv_lhs => rw [show t = t - 1 + 1 by ring]
          exact L₁.periodic _ _
        rw [p1, p2, hγ _ ⟨by linarith, by nlinarith⟩, hcq]
        exact (h.sweep_eq hm (.inl ⟨by nlinarith, h2⟩)).symm
    · intro t ht
      have h1 := (div_lt_iff₀ hN₀).1 ht.1
      have h2 := (lt_div_iff₀ hN₀).1 ht.2
      obtain ⟨hx, ht'⟩ := hwin t ⟨ht.1.le, ht.2.le⟩
      refine ⟨?_, ?_⟩
      · rw [hcq, sweep_mem_cylinder, show N * t = (N * t - m) + m by ring, h.point_loop hm]
        exact h.loop_gt _ ⟨by linarith, by linarith⟩
      · rw [hγ t ⟨ht'.1.le, ht'.2.le⟩, sweep_mem_cylinder, point_straight hm]
        refine h.gt _ ⟨?_, ?_⟩
        · calc θ₁ = loopTime θ₁ θ₂ θ₁ := (loopTime_of_le hlt le_rfl).symm
            _ < _ := strictMono_loopTime hlt (by linarith)
        · calc _ < loopTime θ₁ θ₂ (1 + θ₂) := strictMono_loopTime hlt (by linarith)
            _ = θ₂ := by rw [loopTime_of_ge hlt le_rfl]; ring
    · intro t ht
      obtain ⟨hx, ht'⟩ := hwin t ht
      have hf : HasDerivAt (fun s => loopTime θ₁ θ₂ (N * s - m))
          (deriv (loopTime θ₁ θ₂) (N * t - m) * (N * 1)) t :=
        ((contDiff_loopTime.differentiable (by simp)) _).hasDerivAt.comp t
          (((hasDerivAt_id' t).const_mul N).sub_const _)
      have hf' : 0 < deriv (loopTime θ₁ θ₂) (N * t - m) * (N * 1) :=
        mul_pos (deriv_loopTime_pos hlt _) (by linarith)
      refine ⟨pos_heightFunctional_deriv h.ε_ne (L₁.smooth _) hf hf' ?_,
        pos_heightFunctional_deriv h.ε_ne (hDs.comp g.smooth) hf hf' ?_⟩
      · filter_upwards [(show Continuous fun s => N * s - m by fun_prop).continuousAt.eventually
          (h.height_loop _ hx)] with s hs
        rw [hcq, show (N * s) = (N * s - m) + m by ring, h.point_loop hm]
        simpa [sweep] using hs
      · have hmem : loopTime θ₁ θ₂ (N * t - m) ∈ Icc θ₁ θ₂ := by
          constructor
          · exact (loopTime_of_le hlt le_rfl).ge.trans ((strictMono_loopTime hlt).monotone hx.1)
          · refine ((strictMono_loopTime hlt).monotone hx.2).trans ?_
            rw [loopTime_of_ge hlt le_rfl]; linarith
        filter_upwards [(show Continuous fun s => loopTime θ₁ θ₂ (N * s - m) from
          contDiff_loopTime.continuous.comp (by fun_prop)).continuousAt.eventually
            (h.height _ hmem), Ioo_mem_nhds ht'.1 ht'.2] with s hs hs'
        show γ s 2 = _
        rw [hγ s ⟨hs'.1.le, hs'.2.le⟩, point_straight hm]
        simpa [sweep] using hs
    · intro i t ht
      obtain ⟨c, rfl⟩ := e.surjective i
      have hper : L₁.curve (e c) t = L₁.curve (e c) (Int.fract t) := by
        have := (L₁.periodic (e c)).int_mul ⌊t⌋ (Int.fract t)
        rwa [mul_one, Int.fract_add_floor] at this
      rw [hper, hcurve, sweep_mem_cylinder] at ht
      set T := Q.turnCount (h.componentMap c) with hT
      have hT₀ : (0 : ℝ) < T := by exact_mod_cast Q.turnCount_pos _
      set s := (T : ℝ) * Int.fract t with hs
      have hs₀ : 0 ≤ s := mul_nonneg hT₀.le (Int.fract_nonneg t)
      have hjT : ⌊s⌋₊ < T := (Nat.floor_lt hs₀).2 (mul_lt_of_lt_one_right hT₀ (Int.fract_lt_one t))
      rw [show s = (s - ⌊s⌋₊) + ⌊s⌋₊ by ring, point_add_iterate] at ht
      set f := s - ⌊s⌋₊ with hf
      have hfmem : f ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 (Nat.floor_le hs₀), by linarith [Nat.lt_floor_add_one s]⟩
      have hcase := h.of_gt _ f hfmem ht
      obtain rfl : c = cq := by
        by_contra hc
        have hnc : start c = c.out := if_neg hc
        rw [hnc, Equiv.Perm.iterate_eq_pow, ← zpow_natCast, h.zpow_castSucc (hother c hc)] at hcase
        rcases hcase with ⟨hr, -⟩ | ⟨hr, -⟩
        · exact hother c hc ⟨1 + (⌊s⌋₊ : ℤ), by
            rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Fin.castSucc_inj.1 hr]; simp⟩
        · exact Fin.castSucc_ne_last _ hr
      refine ⟨rfl, -⌊t⌋, ?_⟩
      rw [show t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t by push_cast; rw [Int.fract]; ring]
      have hinj : ∀ j, j < m + 2 → (⇑Q.perm)^[⌊s⌋₊] (Fin.last k).castSucc =
          (⇑Q.perm)^[j] (Fin.last k).castSucc → ⌊s⌋₊ = j := fun j hj hr => by
        have hjT' : ⌊s⌋₊ < m + 2 := (Nat.cast_lt (α := ℝ)).1 (by
          push_cast
          rw [← hN, ← hTq]
          exact_mod_cast hjT)
        exact iterate_injOn_Iio_minimalPeriod (by rw [mem_Iio, h.minimalPeriod_loop hm]; exact hjT')
          (by rw [mem_Iio, h.minimalPeriod_loop hm]; exact hj) hr
      have hsN : s = N * Int.fract t := by rw [hs, hT, hTq]
      simp only [start, if_true] at hcase
      rw [mem_Ioo, div_lt_iff₀ hN₀, lt_div_iff₀ hN₀, mul_comm _ N, ← hsN]
      rcases hcase with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
      · have := hinj m (by omega) (hr.trans (by rw [h.iterate_castSucc hm le_rfl, iterate_last hm]))
        rw [hf, this] at hr' hfmem
        constructor <;> linarith [hfmem.2]
      · have := hinj (m + 1) (by omega) (hr.trans (h.iterate_succ_m hm).symm)
        rw [hf, this] at hr' hfmem
        push_cast at hr' hfmem
        constructor <;> linarith [hfmem.1]
  obtain ⟨L₂, e₂, hi₂, hj₂⟩ := harc.exists_link
  obtain ⟨L₃, -, e₃, he₃⟩ := L₂.exists_isIsotopic_reparam fun i =>
    if i = e₂ (e cq) then g.symm else .id
  refine ((Link.isIsotopicMatching_reparam sh e₁ he₁).comp (Q.componentOf ∘ Fin.castSucc)).trans
    (((harc.isIsotopicMatching e₂ hi₂ hj₂).comp (e ∘ Quotient.mk _)).trans
      (((Link.isIsotopicMatching_reparam _ e₃ he₃).comp (e₂ ∘ e ∘ Quotient.mk _)).trans ?_))
  refine (P.isIsotopicMatching_toLink (e.trans (e₂.trans e₃)) start hstart fun c t => ?_).comp
    (Quotient.mk _)
  simp only [Equiv.trans_apply, he₃]
  rcases eq_or_ne c cq with rfl | hc
  · have hT : P.turnCount cq = m + 1 := by
      rw [turnCount, minimalPeriod_eq_of_sameCycle (hstart cq)]
      simpa [start] using hm
    rw [if_pos rfl, hi₂, hT]
    simp only [start, if_true, γ, D, Nat.cast_add, Nat.cast_one,
      show g.toFun (g.symm.toFun t) = t from g.toFun_symm t]
  · have hne : e c ≠ e cq := e.injective.ne hc
    have hT : Q.turnCount (h.componentMap c) = P.turnCount c := by
      have hs : start c = c.out := if_neg hc
      rw [turnCount, minimalPeriod_eq_of_sameCycle ⟨z c, hz c⟩, hs,
        h.minimalPeriod_castSucc (hother c hc)]
      rfl
    rw [if_neg (e₂.injective.ne hne), hj₂ _ hne, hcurve, hT]
    simp only [CircleReparam.id, start, if_neg hc, h.point_castSucc (hother c hc)]

end Straightened

end Canon.StrandSystem
