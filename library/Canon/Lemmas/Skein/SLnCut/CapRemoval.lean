/-
An arc turning back at a wall with consecutive negatively ordered ends is a scalar.
-/
import Canon.Lemmas.Skein.SLnCut.LegTangle
import Canon.Lemmas.Skein.SLnCut.WallPictures
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SLnCut.PlugMove

/-!
# Removing an arc turning back at a wall

An arc turning back whose ends are in negative order, with no other end between their heights, is
isotopic inside its strip to a trivial arc in a small half-box, so it is the wall constant.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_turn_neg`: the arc is removed with the factor of a trivial arc.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WebPicture

/-- The position of the trivial arc `Skein.WebPicture.capAtWall` at the time `u`. -/
def capPoint (u : ℝ) : ModelVec :=
  (!₂[1 / 4 - u ^ 2, u], u)

/-- Its velocity. -/
def capVelocity (u : ℝ) : ModelVec :=
  (!₂[-(2 * u), 1], 1)

/-- The trivial arc has the velocity `capVelocity`. -/
theorem hasDerivAt_capPoint (u : ℝ) : HasDerivAt capPoint (capVelocity u) u := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_id u)
  have h0 : HasDerivAt (fun u : ℝ => 1 / 4 - u ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub (1 / 4 : ℝ)
  have h : HasDerivAt (fun w : ℝ => ![1 / 4 - w ^ 2, w]) ![-(2 * u), 1] u :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h0, hasDerivAt_id u⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt u h

/-- The trivial arc is smooth. -/
theorem contDiff_capPoint : ContDiff ℝ ∞ capPoint := by
  refine ContDiff.prodMk ?_ contDiff_id
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.sub (contDiff_id.pow 2)
  · exact contDiff_id

/-- The trivial arc lies in the box. -/
theorem capPoint_mem_box {u : ℝ} (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    capPoint u ∈ WallTangle.box := by
  refine ⟨show 0 ≤ 1 / 4 - u ^ 2 by nlinarith [hu.1, hu.2], fun l => ?_, ?_⟩
  · fin_cases l
    · show |1 / 4 - u ^ 2| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith [hu.1, hu.2]
    · show |u| ≤ 3
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
  · show |u| ≤ 3
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]

/-- The cap at the wall is the set of upward framed pairs along the trivial arc, oriented by the
end. -/
theorem oriented_capAtWall (b : Bool) :
    capAtWall b = ⋃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      upPairs (capPoint u) ((bif b then (1 : ℝ) else -1) • capVelocity u) := by
  have h : framedPoints (halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) fun t => t)
      (Icc (-1 / 2 : ℝ) (1 / 2)) =
      ⋃ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), upPairs (capPoint u) (capVelocity u) :=
    framedPoints_modelCurve_up (g := capPoint)
      (fun u _ => (hasDerivAt_capPoint u).hasDerivWithinAt)
      (fun u hu => (capPoint_mem_box hu).1) (uniqueDiffOn_Icc (by norm_num))
  ext x
  rw [capAtWall, h, mem_oriented_iff]
  simp only [mem_iUnion, ← oriented_upPairs, mem_oriented_iff]

end WebPicture

namespace WallTangle

open WebPicture

/-- The factor of a trivial arc at a wall with the state `i` at the lower and `j` at the higher
end. -/
def capWeight {n : ℕ} {R : Type*} [CommRing R] (v : Rˣ) (i j : Fin n) : R :=
  if i = Fin.rev j then (SLnSkein.wallConst v i : R) else 0

/-- The sign of the arc from `a` to `b`. -/
def arcSign (a b : ℝ) : ℝ :=
  if a < b then 1 else -1

/-- The sign of an arc times the difference of its heights is the absolute difference. -/
theorem arcSign_mul (a b : ℝ) : arcSign a b * (b - a) = |b - a| := by
  rcases lt_or_ge a b with h | h
  · rw [arcSign, if_pos h, one_mul, abs_of_pos (sub_pos.2 h)]
  · rw [arcSign, if_neg h.not_gt, abs_of_nonpos (by linarith)]
    ring

/-- The small half-box inside the strip of an arc from `a` at the height `hA` to `b` at `hB`. -/
def capBox {a b hA hB : ℝ} (hab : a ≠ b) (hne : hA ≠ hB) (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (hA3 : |hA| ≤ 3) (hB3 : |hB| ≤ 3) : SubBox where
  lam := 1 / 2
  mu := |b - a| / 6
  nu := |hB - hA| / 6
  y₀ := (a + b) / 2
  h₀ := (hA + hB) / 2
  lam_pos := by norm_num
  mu_pos := by have := abs_pos.2 (sub_ne_zero.2 hab.symm); linarith
  nu_pos := by have := abs_pos.2 (sub_ne_zero.2 hne.symm); linarith
  lam_lt := by norm_num
  mu_le := by
    rw [abs_le] at ha hb
    rcases abs_cases (b - a) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases abs_cases ((a + b) / 2) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith
  nu_le := by
    rw [abs_le] at hA3 hB3
    rcases abs_cases (hB - hA) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases abs_cases ((hA + hB) / 2) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] <;> linarith

variable {n k : ℕ} {side : Fin k → Bool} {line h : Fin k → ℝ} {a b hA hB : ℝ}

/-- A number within half the distance from the midpoint of `a` and `b` lies between them. -/
theorem mem_uIcc_of_abs {a b y : ℝ} (h : |y - (a + b) / 2| ≤ |b - a| / 2) : y ∈ uIcc a b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab]
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at h1 h2
    constructor <;> linarith
  · rw [uIcc_of_ge hab]
    rw [abs_of_nonpos (sub_nonpos.2 hab)] at h1 h2
    constructor <;> linarith

/-- An arc runs monotonely from one end to the other. -/
theorem turnY_monotone (a b : ℝ) : Monotone fun t => arcSign a b * turnY a b t := by
  intro s t hst
  simp only [turnY, mul_add, ← mul_assoc, arcSign_mul]
  have := mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (show (s + 1) / 2 ≤ (t + 1) / 2 by linarith)) (abs_nonneg (b - a))
  linarith

/-- The velocity of an arc along the wall has the sign of the arc or vanishes. -/
theorem arcSign_mul_deriv_turnY_nonneg (a b t : ℝ) : 0 ≤ arcSign a b * deriv (turnY a b) t := by
  rw [deriv_turnY, ← mul_assoc, arcSign_mul]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- An arc turning back whose ends are in negative order, with no end between their heights, is
the factor of a trivial arc with the states of its lower and of its higher end. -/
theorem IsBase.mk_plug_turn_neg (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {st : Fin k → Fin n} {sA sB : Fin n}
    (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line) (hh : ∀ i, |h i| ≤ 3)
    (hinj : Function.Injective h) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hA3 : |hA| ≤ 3)
    (hB3 : |hB| ≤ 3) (hab : a ≠ b) (hne : hA ≠ hB) (hord : a < b ↔ hA < hB)
    (hgap : ∀ i, line i ∉ uIcc a b) (hcons : ∀ i, h i ∉ uIcc hA hB)
    (hT : IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line h a b hA hB st sA sB))
    (hL : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line line h st)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) =
      (if a < b then capWeight v sA sB else capWeight v sB sA) •
        StatedSLnSkein.mk o R v (hbase.plug s hL) := by
  classical
  set side : Fin k → Bool := fun i => (loc i).2
  set Λ := capBox hab hne ha hb hA3 hB3
  set σ := arcSign a b with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by
    rw [hσ, arcSign]
    split_ifs <;> simp
  have hσh : σ * (hB - hA) = |hB - hA| := by
    rcases lt_or_ge hA hB with h1 | h1
    · rw [hσ, arcSign, if_pos (hord.2 h1), one_mul, abs_of_pos (sub_pos.2 h1)]
    · rw [hσ, arcSign, if_neg fun h => (hord.1 h).not_ge h1, abs_of_nonpos (by linarith)]
      ring
  let cap : ℝ → ModelVec := fun t => Λ.toModel (capPoint (σ * t / 3))
  let cap' : ℝ → ModelVec := fun t => (σ / 3) • Λ.linear (capVelocity (σ * t / 3))
  have hu : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), σ * t / 3 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun t ht => by
    rcases hσ1 with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  have hcd : ∀ t, HasDerivAt cap (cap' t) t := fun t => by
    have h1 : HasDerivAt (fun t => σ * t / 3) (σ / 3) t := by
      simpa using ((hasDerivAt_id t).const_mul σ).div_const 3
    have h2 : DifferentiableAt ℝ Λ.toModel (capPoint (σ * t / 3)) :=
      ((Λ.contDiff_toPlane.differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
        ((differentiableAt_snd.const_mul Λ.nu).const_add Λ.h₀)
    have h3 := h2.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_capPoint (σ * t / 3))
    rw [Λ.fderiv_toModel] at h3
    exact h3.scomp t h1
  have hcs : ContDiff ℝ ∞ cap := by
    have h1 : ContDiff ℝ ∞ Λ.toModel :=
      (Λ.contDiff_toPlane.comp contDiff_fst).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_snd))
    exact h1.comp (contDiff_capPoint.comp ((contDiff_const.mul contDiff_id).div_const 3))
  let g : ℝ → ℝ → ModelVec := fun r t => (1 - r) • turnPoint a b hA hB t + r • cap t
  let g' : ℝ → ℝ → ModelVec := fun r t => (1 - r) • turnVelocity a b hA hB t + r • cap' t
  have hgd : ∀ r t, HasDerivAt (g r) (g' r t) t := fun r t =>
    ((hasDerivAt_turnPoint a b hA hB t).const_smul (1 - r)).add ((hcd t).const_smul r)
  have hgs : ∀ r, ContDiff ℝ ∞ (g r) := fun r =>
    ((contDiff_turnPoint a b hA hB).const_smul (1 - r)).add (hcs.const_smul r)
  have hgbox : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), g r t ∈ box := by
    intro r hr t ht
    obtain ⟨p0, pl, ph⟩ := turnPoint_mem_box ha hb hA3 hB3 ht
    obtain ⟨⟨q0, ql, qh⟩, -⟩ := Λ.toModel_mem_box (capPoint_mem_box (hu t ht))
    refine ⟨?_, fun l => ?_, ?_⟩
    · show 0 ≤ (1 - r) * (turnPoint a b hA hB t).1 0 + r * (cap t).1 0
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) p0) (mul_nonneg hr.1 q0)
    · show |(1 - r) * (turnPoint a b hA hB t).1 l + r * (cap t).1 l| ≤ 3
      exact abs_interp_le (pl l) (ql l) hr
    · exact abs_interp_le ph qh hr
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-3 / 2 : ℝ) (3 / 2), 0 < (g r t).1 0 := by
    intro r hr t ht
    show 0 < (1 - r) * turnX t + r * (1 / 2 * (1 / 4 - (σ * t / 3) ^ 2))
    have h1 := turnX_pos ht
    have h2 : 0 < 1 / 4 - (σ * t / 3) ^ 2 := by
      rcases hσ1 with h | h <;> rw [h] <;> nlinarith [ht.1, ht.2]
    rcases hr.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h1)
        (mul_nonneg hr.1 (mul_nonneg (by norm_num) h2.le))
    · rw [h, sub_self, zero_mul, zero_add, one_mul]
      linarith
  have hY : ∀ r t, (g r t).1 1 =
      (1 - r) * turnY a b t + r * ((a + b) / 2 + |b - a| / 6 * (σ * t / 3)) := fun r t => rfl
  have hH : ∀ r t, (g r t).2 =
      (1 - r) * turnH hA hB t + r * ((hA + hB) / 2 + |hB - hA| / 6 * (σ * t / 3)) := fun r t => rfl
  have hYmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
      (g r t).1 1 ∈ uIcc a b := by
    intro r hr t ht
    rw [hY]
    refine (convex_uIcc a b) (turnY_mem t) (mem_uIcc_of_abs ?_) (sub_nonneg.2 hr.2) hr.1 (by ring)
    rw [add_sub_cancel_left, abs_mul, abs_div, abs_abs, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
    have := abs_le.2 ⟨(show -(1 / 2 : ℝ) ≤ σ * t / 3 by linarith [(hu t ht).1]), (hu t ht).2⟩
    nlinarith [abs_nonneg (b - a), abs_nonneg (σ * t / 3)]
  have hAB : ∀ r, g r (-3 / 2) = (!₂[0, (g r (-3 / 2)).1 1], (g r (-3 / 2)).2) ∧
      g r (3 / 2) = (!₂[0, (g r (3 / 2)).1 1], (g r (3 / 2)).2) := by
    intro r
    have hx : ∀ t : ℝ, turnX t = 0 → 1 / 4 - (σ * t / 3) ^ 2 = 0 →
        g r t = (!₂[0, (g r t).1 1], (g r t).2) := fun t h1 h2 => by
      refine Prod.ext ?_ rfl
      ext l
      fin_cases l
      · show (1 - r) * turnX t + r * (1 / 2 * (1 / 4 - (σ * t / 3) ^ 2)) = 0
        rw [h1, h2]
        ring
      · rfl
    constructor <;> refine hx _ ?_ ?_
    · norm_num [turnX, turnProfile_of_le]
    · rcases hσ1 with h | h <;> rw [h] <;> norm_num
    · norm_num [turnX, turnProfile_of_ge]
    · rcases hσ1 with h | h <;> rw [h] <;> norm_num
  have hHA : ∀ r, (g r (-3 / 2)).2 =
      (1 - r) * hA + r * ((hA + hB) / 2 - σ * |hB - hA| / 12) := fun r => by
    rw [hH]
    norm_num [turnH, smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le]
    exact Or.inl (by ring)
  have hHB : ∀ r, (g r (3 / 2)).2 =
      (1 - r) * hB + r * ((hA + hB) / 2 + σ * |hB - hA| / 12) := fun r => by
    rw [hH]
    norm_num [turnH, smoothTransition.zero_of_nonpos, smoothTransition.one_of_one_le]
    exact Or.inl (by ring)
  have hHmem : ∀ r ∈ Icc (0 : ℝ) 1,
      (g r (-3 / 2)).2 ∈ uIcc hA hB ∧ (g r (3 / 2)).2 ∈ uIcc hA hB := by
    intro r hr
    rw [hHA, hHB]
    refine ⟨(convex_uIcc hA hB) left_mem_uIcc (mem_uIcc_of_abs ?_) (sub_nonneg.2 hr.2) hr.1
      (by ring), (convex_uIcc hA hB) right_mem_uIcc (mem_uIcc_of_abs ?_) (sub_nonneg.2 hr.2) hr.1
      (by ring)⟩ <;> rcases hσ1 with h | h <;> rw [h, abs_le] <;>
      constructor <;> linarith [abs_nonneg (hB - hA)]
  have hTg : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle side line (arcTangle side line h (g r) st sA sB) := by
    intro r hr
    refine isTangle_arc hl hline hh (hgd r) (hgs r) (fun t ht => ?_) (hgbox r hr) (hpos r hr) ?_
      (fun i t ht he => hgap i (he ▸ hYmem r hr t ht)) (hAB r).1 (hAB r).2 ?_
    · rcases hr.1.lt_or_eq with h0 | h0
      swap
      · subst h0
        simpa [g'] using turnVelocity_fst_ne (hA := hA) (hB := hB) (u := t) hab
      intro hz
      have h1 : (1 - r) * deriv (turnY a b) t + r * (σ / 3 * (|b - a| / 6 * 1)) = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hz
      have h2 := arcSign_mul_deriv_turnY_nonneg a b t
      have h3 : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
      rw [← hσ] at h2
      have h4 : (1 - r) * (σ * deriv (turnY a b) t) + r * (σ * σ) * (|b - a| / 18) = 0 := by
        linear_combination σ * h1
      have h5 : σ * σ = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
      rw [h5] at h4
      nlinarith [mul_nonneg (sub_nonneg.2 hr.2) h2, mul_pos h0 h3]
    · rcases hr.1.lt_or_eq with h0 | h0
      swap
      · subst h0
        intro p hp q hq he
        exact turnPoint_injOn hab hp hq (by simpa [g] using he)
      have hmono : StrictMono fun t => σ * (g r t).1 1 := fun p q hpq => by
        simp only [hY]
        have h1 := turnY_monotone a b hpq.le
        simp only [← hσ] at h1
        have h5 : σ * σ = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
        have h3 : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hab.symm)
        have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr.2)
        have h6 : σ * (r * (|b - a| / 6 * (σ * q / 3))) - σ * (r * (|b - a| / 6 * (σ * p / 3))) =
            r * |b - a| / 18 * (q - p) := by
          linear_combination (r * |b - a| / 18 * (q - p)) * h5
        nlinarith [mul_pos (mul_pos h0 h3) (sub_pos.2 hpq)]
      exact fun p _ q _ he => hmono.injective (by rw [he])
    · obtain ⟨hm1, hm2⟩ := hHmem r hr
      have hne' : (g r (-3 / 2)).2 ≠ (g r (3 / 2)).2 := fun he => by
        rw [hHA, hHB] at he
        have h3 : 0 < |hB - hA| := abs_pos.2 (sub_ne_zero.2 hne.symm)
        have h4 : (1 - r) * (σ * (hB - hA)) + r * (σ * σ) * |hB - hA| / 6 = 0 := by
          linear_combination -σ * he
        have h5 : σ * σ = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
        rw [h5, hσh] at h4
        nlinarith [hr.1, hr.2, mul_nonneg hr.1 h3.le, mul_nonneg (sub_nonneg.2 hr.2) h3.le]
      intro i j hij
      induction i using Fin.addCases with
      | left i => induction j using Fin.addCases with
        | left j => simp at hij; rw [hinj hij]
        | right j =>
          refine absurd ?_ (hcons i)
          fin_cases j <;> simp at hij <;> rw [hij] <;> assumption
      | right i => induction j using Fin.addCases with
        | left j =>
          refine absurd ?_ (hcons j)
          fin_cases i <;> simp at hij <;> rw [← hij] <;> assumption
        | right j =>
          fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; first
            | exact absurd hij hne' | exact absurd hij.symm hne')
  -- the interpolation is an isotopy
  have hTu := hbase.deformation_plug s hTg (fun p => ?_) (fun p => continuousOn_const) rfl
  swap
  · rcases p with i | q
    · exact ((hT.smooth (.inl i)).comp contDiffOn_snd fun x hx => hx.2)
    · refine ContDiff.contDiffOn ?_
      have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 * p.2 - 3 / 2 :=
        (contDiff_const.mul contDiff_snd).sub contDiff_const
      exact ((contDiff_const.sub contDiff_fst).smul ((contDiff_turnPoint a b hA hB).comp ht)).add
        (contDiff_fst.smul (hcs.comp ht))
  have h0 : arcTangle side line h (g 0) st sA sB = turnTangle side line h a b hA hB st sA sB := by
    rw [turnTangle]
    congr 1
    funext t
    simp [g]
  have hiso : StatedSLnSkein.mk o R v (hbase.plug s hT) =
      StatedSLnSkein.mk o R v (hbase.plug s (hTg 1 ⟨zero_le_one, le_rfl⟩)) := by
    refine StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ ?_)
    convert hTu using 2
    exact h0.symm
  have hT0 : IsTangle side line
      (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) :=
    isTangle_near hl hline hh hinj
  have hn0 : ∀ i, nearH (h i) 0 = h i := fun i => by
    norm_num [nearH, smoothTransition.one_of_one_le]
  have hlevel : StatedSLnSkein.mk o R v (hbase.plug s hT0) =
      StatedSLnSkein.mk o R v (hbase.plug s hL) :=
    hbase.mk_plug_near_level s hl hline hh hinj hT0 hL
  -- the move in the small half-box
  set K := Λ.map '' standardHalfBall
  have hK : ∀ p : ModelVec, 0 ≤ p.1 0 → modelPoint p ∈ K →
      p.1 1 ∈ uIcc a b ∧ p.2 ∈ uIcc hA hB := by
    intro p hp hpK
    obtain ⟨q, ⟨-, hql, hqh⟩, rfl⟩ := (Λ.modelPoint_mem_iff hp).1 hpK
    constructor <;> refine mem_uIcc_of_abs ?_
    · show |(a + b) / 2 + |b - a| / 6 * q.1 1 - (a + b) / 2| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_div, abs_abs, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      nlinarith [hql 1, abs_nonneg (b - a)]
    · show |(hA + hB) / 2 + |hB - hA| / 6 * q.2 - (hA + hB) / 2| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_div, abs_abs, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      nlinarith [abs_nonneg (hB - hA)]
  set Lg := ⋃ i, ⋃ x ∈ Icc (0 : ℝ) 4,
    upPairs (stagePoint (fun _ => line i) (nearH (h i)) (line i) x)
      ((bif side i then (-1 : ℝ) else 1) •
        stageVelocity (fun _ => line i) (nearH (h i)) (line i) x)
  have hLg : ∀ y ∈ Lg, y.1 ∉ K := by
    intro y hy hyK
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    rw [fst_of_mem_upPairs hy] at hyK
    refine hgap i ?_
    have := (hK _ (by exact hx.1) hyK).1
    simpa [stagePoint, stageY] using this
  set capB : Bool := decide (a < b)
  have hcb : (bif capB then (1 : ℝ) else -1) = σ := by
    by_cases hlt : a < b <;> simp [capB, hσ, arcSign, hlt]
  have hcapimg : (⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), upPairs (g 1 t) (g' 1 t)) =
      tangentPairMap Λ.map '' (capAtWall capB ∩ pairsOver standardHalfBall) := by
    have hupper : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), upPairs (g 1 t) (g' 1 t) =
        tangentPairMap Λ.map '' upPairs (capPoint (σ * t / 3))
          (σ • capVelocity (σ * t / 3)) := fun t ht => by
      rw [Λ.image_upPairs (capPoint_mem_box (hu t ht)).1]
      have e1 : Λ.linear (σ • capVelocity (σ * t / 3)) =
          σ • Λ.linear (capVelocity (σ * t / 3)) := by
        refine Prod.ext ?_ (by simp [SubBox.linear, mul_left_comm])
        ext l
        fin_cases l <;> simp [SubBox.linear, mul_left_comm]
      rw [e1, ← upPairs_smul (Λ.toModel _) (σ • Λ.linear _) (show (0 : ℝ) < 1 / 3 by norm_num),
        smul_smul, show (1 / 3 : ℝ) * σ = σ / 3 by ring]
      simp [g, g', cap, cap']
    rw [oriented_capAtWall, hcb]
    ext y
    simp only [mem_iUnion, exists_prop, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨t, ht, hy⟩
      rw [hupper t ht] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      refine ⟨z, ⟨⟨_, hu t ht, hz⟩, ?_⟩, rfl⟩
      show z.1 ∈ standardHalfBall
      rw [fst_of_mem_upPairs hz]
      obtain ⟨q0, ql, qh⟩ := capPoint_mem_box (hu t ht)
      refine ⟨fun l => ?_, abs_le.1 qh⟩
      rw [show (modelPoint (capPoint (σ * t / 3))).1.1 = (capPoint (σ * t / 3)).1 from
        congrArg Prod.fst (coe_modelPoint q0)]
      exact ql l
    · rintro ⟨z, ⟨⟨w, hw, hz⟩, -⟩, rfl⟩
      have hw' : 3 * σ * w ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by
        rcases hσ1 with h | h <;> rw [h] <;> constructor <;> linarith [hw.1, hw.2]
      have he : σ * (3 * σ * w) / 3 = w := by
        rcases hσ1 with h | h <;> rw [h] <;> ring
      refine ⟨_, hw', ?_⟩
      rw [hupper _ hw', he]
      exact mem_image_of_mem _ hz
  have hf1 : frames (arcTangle side line h (g 1) st sA sB) =
      Lg ∪ tangentPairMap Λ.map '' (capAtWall capB ∩ pairsOver standardHalfBall) := by
    rw [frames_arc (hgd 1) (hgbox 1 ⟨zero_le_one, le_rfl⟩), hcapimg]
  have hf0 : frames (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) = Lg :=
    frames_staged (fun _ => contDiff_const) fun i => contDiff_nearH (h i)
  have hcapK : ∀ y ∈ tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Λ.map ''
      (capAtWall capB ∩ pairsOver standardHalfBall),
      y.1 ∈ K := by
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
    exact ⟨z.1, hz, rfl⟩
  have hs0 : ∀ q, states side
      (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) q =
        {p | ∃ i, st i = q ∧ p = modelPoint (!₂[0, line i], h i)} := fun q => by
    simp only [states_staged, hn0]
  have hlegK : ∀ i, modelPoint (!₂[0, line i], h i) ∉ K := fun i hK' =>
    hgap i (hK _ le_rfl hK').1
  have hend : ∀ e : Bool, modelPoint (bif e then g 1 (3 / 2) else g 1 (-3 / 2)) =
      Λ.map (wallPoint (bif e then σ / 2 else -(σ / 2))) := by
    intro e
    have key : ∀ t : ℝ, ∀ u : ℝ, σ * t / 3 = u → u ^ 2 = 1 / 4 →
        modelPoint (g 1 t) = Λ.map (wallPoint u) := fun t u h1 h2 => by
      have : g 1 t = Λ.toModel (capPoint u) := by simp [g, cap, h1]
      rw [this, ← Λ.map_modelPoint (show 0 ≤ (capPoint u).1 0 by simp [capPoint, h2])]
      congr 1
      simp [capPoint, wallPoint, halfPoint, modelPoint, h2]
    have h2 : (σ / 2) ^ 2 = 1 / 4 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
    cases e
    · exact key _ _ (by show σ * (-3 / 2) / 3 = -(σ / 2); ring)
        (by show (-(σ / 2)) ^ 2 = 1 / 4; rw [neg_sq, h2])
    · exact key _ _ (by show σ * (3 / 2) / 3 = σ / 2; ring) h2
  let m : Fin 2 → ℕ := ![1, 0]
  let T : ∀ w : Fin 2, Data n k (m w) := Fin.cons (arcTangle side line h (g 1) st sA sB)
    (Fin.cons (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) finZeroElim)
  have hTw : ∀ w, IsTangle side line (T w) :=
    Fin.forall_fin_two.2 ⟨hTg 1 ⟨zero_le_one, le_rfl⟩, hT0⟩
  have hv1 : vertices side (arcTangle side line h (g 1) st sA sB) = ∅ :=
    vertices_arc (hAB 1).1 (hAB 1).2
  have hv : ∀ w, vertices side (T w) = ∅ := Fin.forall_fin_two.2 ⟨hv1, vertices_staged⟩
  have hs1 : ∀ q, states side (arcTangle side line h (g 1) st sA sB) q =
      {p | ∃ i, st i = q ∧ p = modelPoint (!₂[0, line i], h i)} ∪
        Λ.map '' wallStates ![if a < b then sA else sB, if a < b then sB else sA] q := by
    intro q
    ext p
    rw [wallStates]
    simp only [mem_union, mem_ofPred_eq, mem_image, Fin.exists_fin_two]
    constructor
    · rintro ⟨⟨d, e⟩, he, -, rfl, rfl⟩
      rcases d with i | d
      · obtain rfl : e = side i := he
        exact .inl ⟨i, rfl, by rw [endPos_arc_inl]⟩
      · right
        rw [endPos_arc_inr]
        refine ⟨_, ?_, (hend e).symm⟩
        by_cases hlt : a < b <;> cases e <;>
          simp [hσ, arcSign, hlt, strandPos, arcTangle, vertical] <;> norm_num
    · rintro (⟨i, rfl, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨(.inl i, side i), rfl, by rw [endPos_arc_inl]; rfl, by rw [endPos_arc_inl], rfl⟩
      · have hx0 : ∀ e : Bool, (bif e then g 1 (3 / 2) else g 1 (-3 / 2)).1 0 = 0 := by
          intro e
          cases e
          · rw [cond_false, (hAB 1).1]; rfl
          · rw [cond_true, (hAB 1).2]; rfl
        have fin : ∀ e : Bool, (bif e then sB else sA) = q →
            z = wallPoint (bif e then σ / 2 else -(σ / 2)) →
            Λ.map z ∈ states side (arcTangle side line h (g 1) st sA sB) q :=
          fun e hq hz' => ⟨(.inr 0, e), trivial, by rw [endPos_arc_inr]; exact hx0 e,
            by rw [endPos_arc_inr, hend, hz'], hq⟩
        by_cases hlt : a < b <;> rcases hz with ⟨hq, rfl⟩ | ⟨hq, rfl⟩ <;>
          simp [hlt] at hq
        · exact fin false hq (by norm_num [hσ, arcSign, hlt, strandPos])
        · exact fin true hq (by norm_num [hσ, arcSign, hlt, strandPos])
        · exact fin true hq (by norm_num [hσ, arcSign, hlt, strandPos])
        · exact fin false hq (by norm_num [hσ, arcSign, hlt, strandPos])
  have hP : ∀ q, wallStates ![if a < b then sA else sB, if a < b then sB else sA] q ∩
      standardHalfBall = wallStates ![if a < b then sA else sB, if a < b then sB else sA] q := by
    intro q
    refine inter_eq_left.2 ?_
    rintro _ ⟨w, -, rfl⟩
    refine ⟨fun l => ?_, ?_⟩
    · rw [show (wallPoint (strandPos 2 w)).1.1 = (!₂[0, strandPos 2 w] : EuclideanSpace ℝ (Fin 2))
        from congrArg Prod.fst (coe_modelPoint
          (x := (!₂[0, strandPos 2 w], strandPos 2 w)) le_rfl)]
      fin_cases l <;> fin_cases w <;> norm_num [strandPos, abs_le]
    · fin_cases w <;> norm_num [strandPos, wallPoint]
  have hmove := hbase.isWallMove_plug s hTw Λ (A := ![capAtWall capB, ∅]) (V := fun _ => ∅)
    (P := ![wallStates ![if a < b then sA else sB, if a < b then sB else sA], fun _ => ∅])
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (fun w => ?_)
    (Fin.forall_fin_two.2 ⟨fun q => ?_, fun q => ?_⟩) ?_ (fun w w' => ?_) ?_ ?_
  · have h := StatedSLnSkein.mk_capAtWall (R := R) (v := v) (W := fun w => hbase.plug s (hTw w))
      hmove
    rw [hiso, ← hlevel]
    refine h.trans ?_
    by_cases hlt : a < b <;> simp only [hlt, if_true, if_false] <;> rfl
  · show frames (arcTangle side line h (g 1) st sA sB) ∩ _ = _
    rw [hf1, union_inter_distrib_right]
    exact (union_eq_right.2 fun y hy => absurd hy.2 (hLg y hy.1)).trans
      (inter_eq_left.2 hcapK)
  · show frames (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) ∩ _ = _
    rw [hf0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, empty_inter, image_empty]
    exact eq_empty_iff_forall_notMem.2 fun y hy => hLg y hy.1 hy.2
  · rw [show vertices _ (T w) = ∅ from hv w]
    simp
  · show states side (arcTangle side line h (g 1) st sA sB) q ∩ _ = _
    rw [hs1, union_inter_distrib_right]
    simp only [Matrix.cons_val_zero, hP]
    refine (union_eq_right.2 ?_).trans (inter_eq_left.2 ?_)
    · rintro _ ⟨⟨i, -, rfl⟩, hiK⟩
      exact absurd hiK (hlegK i)
    · rintro _ ⟨z, hz, rfl⟩
      rw [← hP] at hz
      exact ⟨z, hz.2, rfl⟩
  · show states side (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) q ∩ _ =
      _
    rw [hs0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, empty_inter, image_empty]
    exact eq_empty_iff_forall_notMem.2 fun p ⟨⟨i, _, hp⟩, hpK⟩ => hlegK i (hp ▸ hpK)
  · have key : frames (arcTangle side line h (g 1) st sA sB) \ pairsOver K =
        frames (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) \
          pairsOver K := by
      rw [hf1, hf0, union_sdiff_distrib]
      exact union_eq_left.2 fun y hy => absurd (hcapK y hy.1) hy.2
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, key⟩,
      Fin.forall_fin_two.2 ⟨key.symm, rfl⟩⟩
  · rw [show vertices _ (T w) = ∅ from hv w, show vertices _ (T w') = ∅ from hv w']
  · have key : ∀ q, states side (arcTangle side line h (g 1) st sA sB) q \ K =
        states side (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) q \
          K := by
      intro q
      rw [hs1, hs0, union_sdiff_distrib]
      refine union_eq_left.2 ?_
      rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
      rw [← hP] at hz
      exact absurd ⟨z, hz.2, rfl⟩ hzK
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, key⟩,
      Fin.forall_fin_two.2 ⟨fun q => (key q).symm, fun _ => rfl⟩⟩
  · have hr : Icc (Λ.toHeight (-1)) (Λ.toHeight 1) ⊆ uIcc hA hB := fun y hy => by
      refine mem_uIcc_of_abs ?_
      simp only [Λ, capBox, SubBox.toHeight] at hy
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, abs_nonneg (hB - hA)]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show ∀ z : (Fin k ⊕ Fin 1) × Bool, InnerEnd side z →
        ((arcTangle side line h (g 1) st sA sB).endPos z).1 0 = 0 →
          modelPoint ((arcTangle side line h (g 1) st sA sB).endPos z) ∈ K ∨
            ((arcTangle side line h (g 1) st sA sB).endPos z).2 ∉
              Icc (Λ.toHeight (-1)) (Λ.toHeight 1)
      rintro ⟨i | d, e⟩ he -
      · obtain rfl : e = side i := he
        refine .inr fun hm => hcons i (hr ?_)
        rw [endPos_arc_inl] at hm
        exact hm
      · refine .inl ?_
        show modelPoint ((arcTangle side line h (g 1) st sA sB).endPos (.inr d, e)) ∈ K
        rw [endPos_arc_inr, hend]
        refine ⟨_, ⟨fun l => ?_, ?_⟩, rfl⟩
        · rw [show (wallPoint (bif e then σ / 2 else -(σ / 2))).1.1 =
            (!₂[0, bif e then σ / 2 else -(σ / 2)] : EuclideanSpace ℝ (Fin 2)) from
            congrArg Prod.fst (coe_modelPoint
              (x := (!₂[0, bif e then σ / 2 else -(σ / 2)], (0 : ℝ))) le_rfl)]
          fin_cases l <;> cases e <;> rcases hσ1 with h | h <;> norm_num [h, abs_le]
        · cases e <;> rcases hσ1 with h | h <;> norm_num [h, wallPoint]
    · show ∀ z : (Fin k ⊕ Fin 0) × Bool, InnerEnd side z →
        ((stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st).endPos z).1 0 = 0 →
          modelPoint ((stagedTangle side line (fun i _ => line i) (fun i => nearH (h i))
            st).endPos z) ∈ K ∨
            ((stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st).endPos z).2 ∉
              Icc (Λ.toHeight (-1)) (Λ.toHeight 1)
      rintro ⟨i | d, e⟩ he -
      · obtain rfl : e = side i := he
        refine .inr fun hm => hcons i (hr ?_)
        simpa [stagedTangle, vertical, Data.endPos, depth_endTime, stagePoint,
          stageH_of_le (show (0 : ℝ) ≤ 3 / 2 by norm_num), hn0] using hm
      · exact d.elim0

end WallTangle

end Skein
