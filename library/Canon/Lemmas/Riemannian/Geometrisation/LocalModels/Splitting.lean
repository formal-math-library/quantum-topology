/-
The Euclidean factor of a non-negatively curved space and the isometries that preserve it.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Line
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maximal Euclidean factors

`LocalModels.EuclideanFactor X o k` says that `X` is, by a coordinate `P` with values in `ℝᵏ` and
a projection `π` to the fibre `{P = 0}`, the metric product of `ℝᵏ` and that fibre.

* `LocalModels.exists_euclideanFactor_no_line`: a factor exists whose fibre has no line.
* `LocalModels.EuclideanFactor.dist_P_smul`, `LocalModels.EuclideanFactor.dist_π_smul`: isometries
  preserve such a factor, acting by isometries on both parts.
* `LocalModels.EuclideanFactor.exists_fiber_bound`: if a group of isometries acts cocompactly,
  the fibre is bounded.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X]

/-- A closed subset of a proper space is proper. -/
theorem properSpace_of_isClosed [ProperSpace X] {s : Set X} (hs : IsClosed s) : ProperSpace s :=
  ⟨fun x r => hs.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall (x : X) r)⟩

/-- A splitting of `X` as the metric product of `ℝᵏ` and a fibre through `o`. -/
structure EuclideanFactor (X : Type*) [MetricSpace X] (o : X) (k : ℕ) where
  /-- The Euclidean coordinate. -/
  P : X → EuclideanSpace ℝ (Fin k)
  /-- The projection to the fibre. -/
  π : X → X
  P_base : P o = 0
  P_π : ∀ x, P (π x) = 0
  π_of_P_eq_zero : ∀ x, P x = 0 → π x = x
  dist_sq : ∀ x y, dist x y ^ 2 = dist (P x) (P y) ^ 2 + dist (π x) (π y) ^ 2
  surj : ∀ x v, ∃ y, P y = v ∧ π y = π x

namespace EuclideanFactor

variable {o : X} {k : ℕ} (F : EuclideanFactor X o k)

/-- The fibre of the splitting. -/
def fiber : Set X := {x | F.P x = 0}

/-- Both coordinates shorten distances. -/
theorem dist_le (x y : X) : dist (F.P x) (F.P y) ≤ dist x y ∧ dist (F.π x) (F.π y) ≤ dist x y := by
  constructor <;> refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_ <;>
    nlinarith [F.dist_sq x y]

/-- A point is determined by its two coordinates. -/
theorem ext {x y : X} (hP : F.P x = F.P y) (hπ : F.π x = F.π y) : x = y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, F.dist_sq, hP, hπ]
  simp

/-- The Euclidean coordinate is continuous. -/
theorem continuous_P : Continuous F.P :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using (F.dist_le x y).1).continuous

/-- The fibre is closed. -/
theorem isClosed_fiber : IsClosed F.fiber := isClosed_eq F.continuous_P continuous_const

/-- The fibre contains its base point. -/
theorem base_mem_fiber : o ∈ F.fiber := F.P_base

/-- The fibre is convex. -/
theorem isGeodConvex_fiber : IsGeodConvex F.fiber := by
  intro γ x hx y hy hγ t ht
  have hx' : F.P x = 0 := hx
  have hy' : F.P y = 0 := hy
  have h1 := F.dist_sq x (γ t)
  have h2 := F.dist_sq (γ t) y
  rw [hx', hγ.dist_left ht, dist_zero_left] at h1
  rw [hy', hγ.dist_right ht, dist_zero_right] at h2
  have h3 : dist x y = dist (F.π x) (F.π y) := by
    rw [F.π_of_P_eq_zero x hx', F.π_of_P_eq_zero y hy']
  have h4 := dist_triangle (F.π x) (F.π (γ t)) (F.π y)
  have h5 : dist (F.π x) (F.π (γ t)) ≤ t * dist x y :=
    hγ.dist_left ht ▸ (F.dist_le x (γ t)).2
  have h6 : dist (F.π (γ t)) (F.π y) ≤ (1 - t) * dist x y :=
    hγ.dist_right ht ▸ (F.dist_le (γ t) y).2
  rw [show dist (F.π x) (F.π (γ t)) = t * dist x y by linarith] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- Every space has a factor of dimension zero. -/
def zero (o : X) : EuclideanFactor X o 0 where
  P _ := 0
  π := id
  P_base := rfl
  P_π _ := rfl
  π_of_P_eq_zero _ _ := rfl
  dist_sq x y := by simp
  surj x v := ⟨x, Subsingleton.elim _ _, rfl⟩

/-- A line in the fibre enlarges the Euclidean factor by one dimension. -/
theorem exists_succ [ProperSpace X] (hX : IsNonnegCurved X) {σ : ℝ → X} (hσ : Isometry σ)
    (hmem : ∀ t, σ t ∈ F.fiber) : Nonempty (EuclideanFactor X o (k + 1)) := by
  have : ProperSpace F.fiber := properSpace_of_isClosed F.isClosed_fiber
  have hσ' : Isometry fun t => (⟨σ t, hmem t⟩ : F.fiber) :=
    Isometry.of_dist_eq fun s t => hσ.dist_eq s t
  obtain ⟨b, p, hb0, hbp, hp, hd, hs⟩ :=
    exists_splitting_of_line (hX.subtype F.isGeodConvex_fiber) hσ' ⟨o, F.base_mem_fiber⟩
  let q : X → F.fiber := fun x => ⟨F.π x, F.P_π x⟩
  let e : ∀ {m : ℕ}, (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) := fun f => WithLp.toLp 2 f
  have hq : ∀ y : F.fiber, q y = y := fun y => Subtype.ext (F.π_of_P_eq_zero _ y.2)
  have hP : ∀ y : F.fiber, F.P (y : X) = 0 := fun y => y.2
  refine ⟨{
    P := fun x => e (Fin.cons (b (q x)) (F.P x).ofLp)
    π := fun x => p (q x)
    P_base := ?_
    P_π := fun x => ?_
    π_of_P_eq_zero := fun x hx => ?_
    dist_sq := fun x y => ?_
    surj := fun x v => ?_ }⟩
  · ext i
    simp only [e, hq ⟨o, F.base_mem_fiber⟩, hb0, F.P_base]
    induction i using Fin.cases <;> simp
  · ext i
    simp only [e, hq, hbp, hP]
    induction i using Fin.cases <;> simp
  · have h0 : b (q x) = 0 := by simpa [e] using congrArg (fun v => v.ofLp 0) hx
    have h1 : F.P x = 0 := by
      ext i
      simpa [e] using congrArg (fun v => v.ofLp i.succ) hx
    rw [hp _ h0]
    exact F.π_of_P_eq_zero x h1
  · have h := hd (q x) (q y)
    rw [Subtype.dist_eq, Subtype.dist_eq] at h
    rw [F.dist_sq x y, show dist (F.π x) (F.π y) ^ 2 = _ from h, EuclideanSpace.dist_sq_eq,
      EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
    simp [e, Real.dist_eq, sq_abs]
    ring
  · obtain ⟨n, hn1, hn2⟩ := hs (q x) (v.ofLp 0)
    obtain ⟨y, hy1, hy2⟩ := F.surj (n : X) (e fun i => v.ofLp i.succ)
    have hqy : q y = n := Subtype.ext (hy2.trans (F.π_of_P_eq_zero _ n.2))
    refine ⟨y, ?_, by simp only [hqy, hn2]⟩
    ext i
    simp only [e, hqy, hn1, hy1]
    induction i using Fin.cases <;> simp

include F in
/-- The dimension of a Euclidean factor is bounded by a cover of the unit ball by small balls. -/
theorem le_card_of_cover {t : Finset X}
    (ht : closedBall o 1 ⊆ ⋃ c ∈ t, ball c (1 / 2)) : k ≤ t.card := by
  classical
  choose y hyP hyπ using fun i : Fin k => F.surj o (EuclideanSpace.single i (1 : ℝ))
  have hd : ∀ i, dist (y i) o = 1 := fun i => by
    have h := F.dist_sq (y i) o
    rw [hyP, hyπ, F.P_base, dist_zero_right, PiLp.norm_single, norm_one, dist_self] at h
    exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).1 (by linarith)
  have hc : ∀ i, ∃ c ∈ t, dist (y i) c < 1 / 2 := fun i => by
    simpa using mem_iUnion₂.1 (ht (mem_closedBall.2 (hd i).le))
  choose c hct hcd using hc
  refine (Fintype.card_fin k).symm.trans_le (Finset.card_le_card_of_injOn c
    (fun i _ => hct i) fun i _ j _ hij => ?_)
  by_contra hne
  have h1 : dist (y i) (y j) < 1 := by
    have h := dist_triangle (y i) (c i) (y j)
    rw [show dist (c i) (y j) = dist (y j) (c j) by rw [hij, dist_comm]] at h
    linarith [hcd i, hcd j]
  have h2 := F.dist_sq (y i) (y j)
  rw [hyP, hyP, hyπ, hyπ, dist_self, EuclideanSpace.dist_sq_eq] at h2
  have h3 : (1 : ℝ) ≤ ∑ l, dist ((EuclideanSpace.single i (1 : ℝ)).ofLp l)
      ((EuclideanSpace.single j (1 : ℝ)).ofLp l) ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ i))
    simp [Ne.symm hne]
  nlinarith [dist_nonneg (x := y i) (y := y j)]

end EuclideanFactor

/-- **Maximal Euclidean factor.**  A proper non-negatively curved space is the product of a
Euclidean space and a fibre without lines. -/
theorem exists_euclideanFactor_no_line [ProperSpace X] (hX : IsNonnegCurved X) (o : X) :
    ∃ (k : ℕ) (F : EuclideanFactor X o k),
      ¬ ∃ σ : ℝ → X, Isometry σ ∧ ∀ t, σ t ∈ F.fiber := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ k, Nonempty (EuclideanFactor X o k) := fun k => by
    induction k with
    | zero => exact ⟨EuclideanFactor.zero o⟩
    | succ k ih =>
      obtain ⟨F⟩ := ih
      obtain ⟨σ, hσ, hmem⟩ := hcon k F
      exact F.exists_succ hX hσ hmem
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall o 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨F⟩ := hall (htf.toFinset.card + 1)
  have := F.le_card_of_cover (t := htf.toFinset) (by simpa using ht)
  omega

namespace EuclideanFactor

variable {o : X} {k : ℕ} (F : EuclideanFactor X o k)
  (hF : ¬ ∃ σ : ℝ → X, Isometry σ ∧ ∀ t, σ t ∈ F.fiber)
include hF

/-- If the fibre has no line then every line lies in one copy of the Euclidean factor. -/
theorem π_line_eq {σ : ℝ → X} (hσ : Isometry σ) (s t : ℝ) : F.π (σ s) = F.π (σ t) := by
  set D : ℝ → ℝ → ℝ := fun s t => dist (F.π (σ s)) (F.π (σ t))
  have key : ∀ a b c, a < b → b < c →
      D a b * (c - b) = D b c * (b - a) ∧ D a c = D a b + D b c := fun a b c hab hbc => by
    have h1 := F.dist_sq (σ a) (σ b)
    have h2 := F.dist_sq (σ b) (σ c)
    have h3 := F.dist_sq (σ a) (σ c)
    rw [hσ.dist_eq, Real.dist_eq, sq_abs] at h1 h2 h3
    change _ = _ + D a b ^ 2 at h1
    change _ = _ + D b c ^ 2 at h2
    change _ = _ + D a c ^ 2 at h3
    have h4 : D a c ≤ D a b + D b c := dist_triangle _ _ _
    have h5 := dist_triangle (F.P (σ a)) (F.P (σ b)) (F.P (σ c))
    set p := dist (F.P (σ a)) (F.P (σ b))
    set q := dist (F.P (σ b)) (F.P (σ c))
    set r := dist (F.P (σ a)) (F.P (σ c))
    set A := D a b
    set B := D b c
    have h4' : D a c ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ dist_nonneg h4 2
    have h5' : r ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ dist_nonneg h5 2
    have hu := sub_pos.2 hab
    have hv := sub_pos.2 hbc
    have hge : (b - a) * (c - b) ≤ p * q + A * B := by linarith
    have hsum : (A * (c - b) - B * (b - a)) ^ 2 + (p * (c - b) - q * (b - a)) ^ 2 =
        2 * ((b - a) * (c - b)) * ((b - a) * (c - b) - (p * q + A * B)) := by
      linear_combination (-(c - b) ^ 2) * h1 + (-(b - a) ^ 2) * h2
    have hz : (A * (c - b) - B * (b - a)) ^ 2 + (p * (c - b) - q * (b - a)) ^ 2 ≤ 0 := by
      rw [hsum]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hge)
    have z1 := sq_nonneg (A * (c - b) - B * (b - a))
    have z2 := sq_nonneg (p * (c - b) - q * (b - a))
    refine ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) z1)), ?_⟩
    have heq : p * q + A * B = (b - a) * (c - b) := by
      have h0 : 2 * ((b - a) * (c - b)) * ((b - a) * (c - b) - (p * q + A * B)) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 (by positivity)
      · linarith
    refine (pow_left_inj₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg) two_ne_zero).1 ?_
    linarith
  set c := D 0 1
  have lin : ∀ a b : ℝ, a < b → D a b = c * (b - a) := by
    have step : ∀ a b d, a < b → b < d →
        D a b * (d - a) = D a d * (b - a) ∧ D b d * (d - a) = D a d * (d - b) :=
      fun a b d hab hbd => by
      obtain ⟨e1, e2⟩ := key a b d hab hbd
      constructor <;> rw [e2] <;> linarith
    intro a b hab
    set w := min a 0 - 1
    set z := max b 1 + 1
    have hwa : w < a := by linarith [min_le_left a 0]
    have hw0 : w < 0 := by linarith [min_le_right a (0 : ℝ)]
    have hbz : b < z := by linarith [le_max_left b 1]
    have h1z : (1 : ℝ) < z := by linarith [le_max_right b (1 : ℝ)]
    have a1 := (step w a z hwa (hab.trans hbz)).2
    have a2 := (step a b z hab hbz).1
    have c1 := (step w 0 z hw0 (by linarith)).2
    have c2 := (step 0 1 z zero_lt_one h1z).1
    have e1 : D a b * (z - w) = D w z * (b - a) := by
      refine mul_left_cancel₀ (sub_pos.2 (hab.trans hbz)).ne' ?_
      linear_combination (z - w) * a2 + (b - a) * a1
    have e2 : c * (z - w) = D w z := by
      refine mul_left_cancel₀ (sub_pos.2 (by linarith : (0 : ℝ) < z)).ne' ?_
      linear_combination (z - w) * c2 + c1
    refine mul_right_cancel₀ (sub_pos.2 (by linarith : w < z)).ne' ?_
    rw [e1, ← e2]; ring
  have lin' : ∀ a b, D a b = c * |b - a| := fun a b => by
    rcases lt_trichotomy a b with h | rfl | h
    · rw [lin a b h, abs_of_pos (sub_pos.2 h)]
    · simp [D]
    · rw [show D a b = D b a from dist_comm _ _, lin b a h, abs_sub_comm,
        abs_of_pos (sub_pos.2 h)]
  rcases (dist_nonneg : 0 ≤ c).lt_or_eq with hc | hc
  · refine absurd ⟨fun t => F.π (σ (t / c)), Isometry.of_dist_eq fun s t => ?_, fun t => F.P_π _⟩ hF
    show D (s / c) (t / c) = _
    rw [lin', Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne',
      abs_sub_comm]
  · exact dist_eq_zero.1 (by show D s t = 0; rw [lin', show c = 0 from hc.symm, zero_mul])

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [IsIsometricSMul Γ X]

/-- An isometry carries copies of the Euclidean factor into such copies. -/
theorem π_smul_congr (g : Γ) {x y : X} (h : F.π x = F.π y) : F.π (g • x) = F.π (g • y) := by
  rcases eq_or_ne (F.P x) (F.P y) with hP | hP
  · rw [F.ext hP h]
  have hn : 0 < ‖F.P y - F.P x‖ := norm_pos_iff.2 (sub_ne_zero.2 hP.symm)
  set e := ‖F.P y - F.P x‖⁻¹ • (F.P y - F.P x)
  choose σ hσP hσπ using fun s : ℝ => F.surj x (F.P x + s • e)
  have hσ : Isometry σ := Isometry.of_dist_eq fun s t => by
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [F.dist_sq, hσπ, hσπ, dist_self, hσP, hσP, dist_add_left, dist_eq_norm, ← sub_smul,
      norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', Real.dist_eq,
      Real.norm_eq_abs]
    ring
  have h0 : σ 0 = x := F.ext (by rw [hσP]; simp) (hσπ 0)
  have h1 : σ ‖F.P y - F.P x‖ = y := F.ext
    (by rw [hσP]; simp only [e, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel])
    ((hσπ _).trans h)
  have := F.π_line_eq hF ((isometry_smul X g).comp hσ) 0 ‖F.P y - F.P x‖
  simpa [h0, h1] using this

/-- An isometry keeps the distances of the projections. -/
theorem dist_π_smul (g : Γ) (x y : X) :
    dist (F.π (g • x)) (F.π (g • y)) = dist (F.π x) (F.π y) := by
  have key : ∀ (g : Γ) (x y : X), dist (F.π x) (F.π y) ≤ dist (F.π (g • x)) (F.π (g • y)) := by
    intro g x y
    obtain ⟨z, hzP, hzπ⟩ := F.surj (g • y) (F.P (g • x))
    have h1 : F.π (g⁻¹ • z) = F.π y := by
      have := F.π_smul_congr hF g⁻¹ hzπ
      rwa [inv_smul_smul] at this
    have h2 := F.dist_sq x (g⁻¹ • z)
    rw [← dist_smul g x, smul_inv_smul, F.dist_sq, hzP, hzπ, h1, dist_self] at h2
    refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    nlinarith [sq_nonneg (dist (F.P x) (F.P (g⁻¹ • z)))]
  refine le_antisymm ?_ (key g x y)
  simpa [inv_smul_smul] using key g⁻¹ (g • x) (g • y)

/-- An isometry keeps the distances of the Euclidean coordinates. -/
theorem dist_P_smul (g : Γ) (x y : X) :
    dist (F.P (g • x)) (F.P (g • y)) = dist (F.P x) (F.P y) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  have h := F.dist_sq (g • x) (g • y)
  rw [dist_smul, F.dist_π_smul hF, F.dist_sq] at h
  linarith

/-- A cocompact action has a bounded fibre. -/
theorem exists_fiber_bound [ProperSpace X] (hX : IsNonnegCurved X) {R : ℝ}
    (hR : ∀ x, ∃ g : Γ, dist (g • o) x ≤ R) : ∃ D : ℝ, ∀ x ∈ F.fiber, dist o x ≤ D := by
  by_contra hcon
  push Not at hcon
  have : ProperSpace F.fiber := properSpace_of_isClosed F.isClosed_fiber
  let f : Γ → F.fiber → F.fiber := fun g x => ⟨F.π (g • (x : X)), F.P_π _⟩
  have hff : ∀ (g : Γ) (x : F.fiber), f g⁻¹ (f g x) = x := fun g x => Subtype.ext (by
    show F.π (g⁻¹ • F.π (g • (x : X))) = x
    rw [F.π_smul_congr hF g⁻¹ (F.π_of_P_eq_zero _ (F.P_π (g • (x : X)))), inv_smul_smul,
      F.π_of_P_eq_zero _ x.2])
  let f' : Γ → F.fiber ≃ᵢ F.fiber := fun g =>
    { toEquiv := ⟨f g, f g⁻¹, hff g, fun x => by simpa using hff g⁻¹ x⟩
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        show dist (F.π (g • (x : X))) (F.π (g • (y : X))) = _
        rw [F.dist_π_smul hF, F.π_of_P_eq_zero _ x.2, F.π_of_P_eq_zero _ y.2]
        rfl }
  obtain ⟨σ, hσ⟩ := exists_line_of_unbounded (hX.subtype F.isGeodConvex_fiber).exists_seg
    (⟨o, F.base_mem_fiber⟩ : F.fiber) (R := R)
    (fun x => by
      obtain ⟨g, hg⟩ := hR x
      refine ⟨f' g, ?_⟩
      show dist (F.π (g • o)) (x : X) ≤ R
      rw [← F.π_of_P_eq_zero _ x.2]
      exact (F.dist_le _ _).2.trans hg)
    (fun D => by
      obtain ⟨x, hx, hD⟩ := hcon D
      exact ⟨⟨x, hx⟩, hD⟩)
  exact hF ⟨fun t => σ t, isometry_subtype_coe.comp hσ, fun t => (σ t).2⟩

end EuclideanFactor

end LocalModels
