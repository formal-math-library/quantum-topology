/-
Artin's formula for the action of a half turn on the loops round the punctures of the plane.
-/
import Canon.Lemmas.Surface.PunctureLoops
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The half turn of two punctures

A self-map of the punctured plane that turns a disc with the punctures `j` and `j + 1` anticlockwise
through a half turn, and moves no point far from this disc, sends the loop round `j` to the loop
round `j + 1`, and the loop round `j + 1` to the loop round `j` conjugated by the one round `j + 1`.

## Main results

* `Surface.mapOfEq_halfTurn`: **Artin's formula**.
-/

open Set Complex

noncomputable section

namespace Surface

variable {n : ℕ}

/-- A self-map of the punctured plane sends the class of a loop to the class of its image. -/
theorem mapOfEq_planeClass {f : C(↥(punctures n)ᶜ, ↥(punctures n)ᶜ)}
    (hb : f ⟨-I, neg_I_mem n⟩ = ⟨-I, neg_I_mem n⟩) {h : ℂ → ℂ} (hf : ∀ z, (f z : ℂ) = h z)
    {l l' : Path (-I) (-I)} (hl : ∀ t, l t ∈ (punctures n)ᶜ) (hl' : ∀ t, l' t ∈ (punctures n)ᶜ)
    (e : ∀ t, l' t = h (l t)) :
    FundamentalGroup.mapOfEq f hb (planeClass l hl) = planeClass l' hl' := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => Subtype.ext ((hf _).trans (e t).symm)))

/-- The image of a composite path is composed of the images. -/
theorem trans_apply_eq {f : ℂ → ℂ} {a b c a' b' c' : ℂ} {p : Path a b} {q : Path b c}
    {p' : Path a' b'} {q' : Path b' c'} (hp : ∀ t, p' t = f (p t)) (hq : ∀ t, q' t = f (q t))
    (t : unitInterval) : p'.trans q' t = f (p.trans q t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- A reflection in a point sends segments to segments. -/
theorem segment_reflect {c a b a' b' : ℂ} (ha : a' = 2 * c - a) (hb : b' = 2 * c - b)
    (t : unitInterval) : Path.segment a' b' t = 2 * c - Path.segment a b t := by
  subst ha hb
  simp only [Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul]
  ring

/-- A closed path with four corners. -/
def quadrilateral (a b c d : ℂ) : Path a a :=
  ((Path.segment a b).trans (Path.segment b c)).trans
    ((Path.segment c d).trans (Path.segment d a))

/-- **Artin's formula** for the half turn: a map that turns the disc round the midpoint of the
punctures `j` and `j + 1` anticlockwise through a half turn sends the loop round `j` to the loop
round `j + 1`, the loop round `j + 1` to the loop round `j` conjugated by that round `j + 1`, and
fixes the other loops.  The angle of the turn goes down from `π` to `0` outside the disc. -/
theorem mapOfEq_halfTurn {j : ℕ} (hj : j + 1 < n) {θ : ℝ → ℝ} (hθ : ∀ u, θ u ∈ Icc 0 Real.pi)
    (hnear : ∀ u ≤ 2 / 5, θ u = Real.pi) (hfar : ∀ u, 4 / 5 ≤ u → θ u = 0)
    {f : C(↥(punctures n)ᶜ, ↥(punctures n)ᶜ)} (hf : ∀ z : ↥(punctures n)ᶜ, (f z : ℂ) =
      (j + 1 / 2) + (z - (j + 1 / 2)) * exp (θ (normSq (z - (j + 1 / 2))) * I))
    (hb : f ⟨-I, neg_I_mem n⟩ = ⟨-I, neg_I_mem n⟩) :
    FundamentalGroup.mapOfEq f hb (punctureClass ⟨j, by omega⟩) = punctureClass ⟨j + 1, hj⟩ ∧
      FundamentalGroup.mapOfEq f hb (punctureClass ⟨j + 1, hj⟩) = (punctureClass ⟨j + 1, hj⟩)⁻¹ *
        punctureClass ⟨j, by omega⟩ * punctureClass ⟨j + 1, hj⟩ ∧
      ∀ k : Fin n, (k : ℕ) ≠ j → (k : ℕ) ≠ j + 1 →
        FundamentalGroup.mapOfEq f hb (punctureClass k) = punctureClass k := by
  obtain ⟨F⟩ := nonempty_crossingFunction n
  let c : ℂ := j + 1 / 2
  let h (z : ℂ) : ℂ := c + (z - c) * exp (θ (normSq (z - c)) * I)
  -- near the midpoint the map is the reflection, and far from it the identity
  have near {z : ℂ} (hz : normSq (z - c) ≤ 2 / 5) : h z = 2 * c - z := by
    simp only [h, hnear _ hz, exp_pi_mul_I]
    ring
  have far {z : ℂ} (hz : 4 / 5 ≤ normSq (z - c)) : h z = z := by
    simp only [h, hfar _ hz, ofReal_zero, zero_mul, exp_zero]
    ring
  have below {z : ℂ} (hz : z.im = -1) : 4 / 5 ≤ normSq (z - c) := by
    rw [normSq_apply, sub_im, hz]
    norm_num [c]
    nlinarith [mul_self_nonneg (z.re - (j + 1 / 2))]
  -- the path from the base point into the disc, and its image
  let P (x y : ℝ) : ℂ := ⟨j + x, y⟩
  have hPc (x y : ℝ) : normSq (P x y - c) = (x - 1 / 2) ^ 2 + y ^ 2 := by
    simp [normSq_apply, P, c]
    ring
  have hPr (x y : ℝ) : P (1 - x) (-y) = 2 * c - P x y := by
    apply Complex.ext <;> simp [P, c]
    ring
  have hq : h (P (1 / 2) (-1)) = P (1 / 2) (-1) := far (by rw [hPc]; norm_num)
  have hp : h (P (1 / 2) (-(3 / 5))) = P (1 / 2) (3 / 5) := by
    rw [near (by rw [hPc]; norm_num), ← hPr, neg_neg]
    norm_num
  have hv : F.HasValue (Path.segment (P (1 / 2) (-1)) (P (1 / 2) (-(3 / 5)))) 1 :=
    F.hasValue_below (by norm_num [P]) (by norm_num [P])
  let δ : Path (P (1 / 2) (-1)) (P (1 / 2) (3 / 5)) :=
    ⟨⟨fun t => f ⟨_, hv.1 t⟩, continuous_subtype_val.comp
      (f.continuous.comp ((Path.segment _ _).continuous.subtype_mk _))⟩,
      (hf _).trans ((congrArg h (Path.source _)).trans hq),
      (hf _).trans ((congrArg h (Path.target _)).trans hp)⟩
  have hδ (t : unitInterval) : δ t ∈ slitRegion (j + 1) := by
    obtain ⟨a, ha, e⟩ : ∃ a ∈ Icc 0 Real.pi, δ t =
        c + (Path.segment (P (1 / 2) (-1)) (P (1 / 2) (-(3 / 5))) t - c) * exp (a * I) :=
      ⟨_, hθ _, hf _⟩
    have hz : Path.segment (P (1 / 2) (-1)) (P (1 / 2) (-(3 / 5))) t - c =
        (-(1 - t * (2 / 5)) : ℝ) * I := by
      rw [Path.segment_apply]
      apply Complex.ext <;> simp [AffineMap.lineMap_apply, P, c]
      ring
    have hr : 3 / 5 ≤ 1 - (t : ℝ) * (2 / 5) ∧ 1 - (t : ℝ) * (2 / 5) ≤ 1 :=
      ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    rw [hz, exp_mul_I, ← ofReal_cos, ← ofReal_sin] at e
    generalize 1 - (t : ℝ) * (2 / 5) = r at e hr
    have hs := Real.sin_nonneg_of_mem_Icc ha
    have e' : δ t = ⟨j + 1 / 2 + r * Real.sin a, -(r * Real.cos a)⟩ := by
      rw [e]
      apply Complex.ext <;> simp [c, -ofReal_sin, -ofReal_cos]
    rw [e']
    refine ⟨?_, fun h0 => ?_⟩
    · push_cast
      nlinarith [Real.sin_le_one a]
    · have hc : Real.cos a = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left (by linarith)
      have hs' : Real.sin a = 1 := by nlinarith [Real.sin_sq_add_cos_sq a]
      rw [hs']
      push_cast
      linarith
  let α : Path (-I) (P (1 / 2) (-(3 / 5))) :=
    (Path.segment (-I) (P (1 / 2) (-1))).trans (Path.segment _ _)
  let α' : Path (-I) (P (1 / 2) (3 / 5)) := (Path.segment (-I) (P (1 / 2) (-1))).trans δ
  have hbase (t : unitInterval) : Path.segment (-I) (P (1 / 2) (-1)) t ∈
      {z | z.im = -1} ∩ {z : ℂ | z.re < j + 1} :=
    segment_mem ((convex_hyperplane imLm.isLinear (-1)).inter
      (convex_halfSpace_lt reLm.isLinear _)) ⟨by simp, by simp; positivity⟩
      ⟨rfl, by norm_num [P]⟩ t
  have hα (t : unitInterval) : α' t = h (α t) :=
    trans_apply_eq (fun t => (far (below (hbase t).1)).symm) (fun _ => hf _) t
  have hαv : F.HasValue α (1 * 1) :=
    (F.hasValue_below (by simp) (by norm_num [P])).trans hv
  have hα'v : F.HasValue α' (.op (.of ⟨j + 1, hj⟩)) :=
    F.hasValue_of_slitRegion ⟨j + 1, hj⟩ α' (Path.trans_mem (fun t => by
      have h1 := hbase t
      refine ⟨h1.2.trans (by push_cast; linarith), fun h0 => ?_⟩
      have h2 := h1.1.symm.trans h0
      norm_num at h2) hδ)
      (.inl (by simp)) (by norm_num [P]) (by norm_num [P]) (by norm_num [P])
  -- the loops that run round a puncture inside the disc
  have key (k k' : Fin n) {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ} {g g' : (FreeGroup (Fin n))ᵐᵒᵖ}
      (h₁ : (x₁ - 1 / 2) ^ 2 + y₁ ^ 2 ≤ 2 / 5) (h₂ : (x₂ - 1 / 2) ^ 2 + y₂ ^ 2 ≤ 2 / 5)
      (h₃ : (x₃ - 1 / 2) ^ 2 + y₃ ^ 2 ≤ 2 / 5) (hQ : F.HasValue
        (quadrilateral (P (1 / 2) (-(3 / 5))) (P x₁ y₁) (P x₂ y₂) (P x₃ y₃)) g)
      (hQ' : F.HasValue (quadrilateral (P (1 / 2) (3 / 5)) (P (1 - x₁) (-y₁)) (P (1 - x₂) (-y₂))
        (P (1 - x₃) (-y₃))) g') (hg : g = .op (.of k)) (hg' : g' = .op (.of k')) :
      FundamentalGroup.mapOfEq f hb (punctureClass k) =
        (punctureClass ⟨j + 1, hj⟩)⁻¹ * punctureClass k' * punctureClass ⟨j + 1, hj⟩ := by
    have side {u v u' v' : ℂ} (hu : normSq (u - c) ≤ 2 / 5) (hv : normSq (v - c) ≤ 2 / 5)
        (hu' : u' = 2 * c - u) (hv' : v' = 2 * c - v) (t : unitInterval) :
        Path.segment u' v' t = h (Path.segment u v t) := by
      have hD {z : ℂ} : z ∈ Metric.closedBall c √(2 / 5) ↔ normSq (z - c) ≤ 2 / 5 := by
        rw [Metric.mem_closedBall, dist_eq, normSq_eq_norm_sq, Real.le_sqrt (norm_nonneg _)
          (by norm_num)]
      exact (segment_reflect hu' hv' t).trans
        (near (hD.1 (segment_mem (convex_closedBall _ _) (hD.2 hu) (hD.2 hv) t))).symm
    rw [← hPc] at h₁ h₂ h₃
    have h₀ : normSq (P (1 / 2) (-(3 / 5)) - c) ≤ 2 / 5 := by
      rw [hPc]
      norm_num
    have h₀' : P (1 / 2) (3 / 5) = 2 * c - P (1 / 2) (-(3 / 5)) := hp.symm.trans (near h₀)
    have e := trans_apply_eq (trans_apply_eq hα (trans_apply_eq
      (trans_apply_eq (side h₀ h₁ h₀' (hPr _ _)) (side h₁ h₂ (hPr _ _) (hPr _ _)))
      (trans_apply_eq (side h₂ h₃ (hPr _ _) (hPr _ _)) (side h₃ h₀ (hPr _ _) h₀'))))
      (q := α.symm) (q' := α'.symm) fun t => hα _
    have hl := (hαv.trans hQ).trans hαv.symm
    have hl' := (hα'v.trans hQ').trans hα'v.symm
    have e1 : punctureClass k = planeClass _ hl.1 := F.equiv.injective <| by
      rw [F.equiv_punctureClass, hl.equiv_planeClass, hg]
      simp
    refine F.equiv.injective ?_
    rw [e1, mapOfEq_planeClass hb hf hl.1 hl'.1 e, hl'.equiv_planeClass, map_mul, map_mul, map_inv,
      F.equiv_punctureClass, F.equiv_punctureClass, hg']
    simp [mul_assoc]
  have low {x y x' y' : ℝ} (h : y < 0) (h' : y' < 0) :
      F.HasValue (Path.segment (P x y) (P x' y')) 1 := F.hasValue_below h h'
  have btw (i : ℤ) {x y x' y' : ℝ} (h : i < x ∧ x < i + 1) (h' : i < x' ∧ x' < i + 1) :
      F.HasValue (Path.segment (P x y) (P x' y')) 1 :=
    F.hasValue_between (j + i) (by simp [P, h]) (by simp [P, add_assoc, h]) (by simp [P, h'])
      (by simp [P, add_assoc, h'])
  have top (k : Fin n) (i : ℕ) (hk : (k : ℕ) = j + i) {x y x' y' : ℝ} (hy : 0 < y)
      (h : i < x ∧ x < i + 1) (hy' : 0 < y') (h' : i - 1 < x' ∧ x' < i) :
      F.HasValue (Path.segment (P x y) (P x' y')) (.op (.of k)) :=
    F.hasValue_above k hy (by simp [P, hk, h]) (by simp [P, hk, add_assoc, h]) hy'
      (by simp [P, hk, add_sub_assoc, h']) (by simp [P, hk, h'])
  refine ⟨?_, ?_, fun k hk hk' => ?_⟩
  · refine (key ⟨j, by omega⟩ ⟨j + 1, hj⟩ (x₁ := 1 / 10) (y₁ := 1 / 10) (x₂ := -1 / 10)
      (y₂ := 1 / 10) (x₃ := -1 / 10) (y₃ := -1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (((btw 0 ?_ ?_).trans (top ⟨j, by omega⟩ 0 rfl ?_ ?_ ?_ ?_)).trans
        ((btw (-1) ?_ ?_).trans (low ?_ ?_)))
      (((btw 0 ?_ ?_).trans (low ?_ ?_)).trans
        ((btw 1 ?_ ?_).trans (top ⟨j + 1, hj⟩ 1 rfl ?_ ?_ ?_ ?_))) ?_ ?_).trans ?_
    all_goals norm_num
  · refine key ⟨j + 1, hj⟩ ⟨j, by omega⟩ (x₁ := 11 / 10) (y₁ := -1 / 10) (x₂ := 11 / 10)
      (y₂ := 1 / 10) (x₃ := 9 / 10) (y₃ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (((low ?_ ?_).trans (btw 1 ?_ ?_)).trans
        ((top ⟨j + 1, hj⟩ 1 rfl ?_ ?_ ?_ ?_).trans (btw 0 ?_ ?_)))
      (((top ⟨j, by omega⟩ 0 rfl ?_ ?_ ?_ ?_).trans (btw (-1) ?_ ?_)).trans
        ((low ?_ ?_).trans (btw 0 ?_ ?_))) ?_ ?_
    all_goals norm_num
  · have hk'' : (k : ℝ) + 1 ≤ j ∨ (j : ℝ) + 2 ≤ k := by
      rcases lt_or_gt_of_ne hk with h0 | h0
      · exact .inl (by exact_mod_cast h0)
      · exact .inr (by exact_mod_cast (by omega : j + 2 ≤ (k : ℕ)))
    have across {x y x' y' : ℝ} (hx : |x| ≤ 1 / 4) (hx' : |x'| ≤ 1 / 4) (t : unitInterval) :
        Path.segment (⟨k + x, y⟩ : ℂ) ⟨k + x', y'⟩ t ∈ {z | 4 / 5 ≤ normSq (z - c)} := by
      rw [abs_le] at hx hx'
      have h1 : (Path.segment (⟨k + x, y⟩ : ℂ) ⟨k + x', y'⟩ t).re ∈
          Icc ((k : ℝ) - 1 / 4) (k + 1 / 4) :=
        segment_mem (s := {z | z.re ∈ Icc ((k : ℝ) - 1 / 4) (k + 1 / 4)})
          ((convex_halfSpace_ge reLm.isLinear _).inter (convex_halfSpace_le reLm.isLinear _))
          ⟨by simp only; linarith, by simp only; linarith⟩
          ⟨by simp only; linarith, by simp only; linarith⟩ t
      generalize Path.segment (⟨k + x, y⟩ : ℂ) ⟨k + x', y'⟩ t = z at h1
      have h2 : 1 ≤ (z.re - (j + 1 / 2)) * (z.re - (j + 1 / 2)) := by
        rcases hk'' with h0 | h0
        · nlinarith [h1.1, h1.2]
        · nlinarith [h1.1, h1.2]
      rw [mem_ofPred_eq, normSq_apply]
      norm_num [c]
      nlinarith [mul_self_nonneg z.im]
    have up {x : ℝ} (hx : |x| ≤ 1 / 4) (t : unitInterval) :
        besidePath k x t ∈ {z | 4 / 5 ≤ normSq (z - c)} := by
      refine Path.trans_mem (fun t => below ?_) (across hx hx) t
      exact segment_mem (s := {z | z.im = -1}) (convex_hyperplane imLm.isLinear _) (by simp) rfl t
    refine mapOfEq_planeClass hb hf _ _ fun t => (far (Path.trans_mem (Path.trans_mem (up ?_)
      (across ?_ ?_)) (Path.symm_mem (up ?_)) t)).symm
    all_goals norm_num [abs_le]

end Surface

end
