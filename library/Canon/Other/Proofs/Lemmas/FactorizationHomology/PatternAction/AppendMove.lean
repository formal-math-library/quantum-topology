import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternAppend
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternMove
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.ListAppend

/-!
# Small moves of a family with the marked point appended

Squeezing contracts horizontally and fixes cocores and what they land on. So a small move of a
family is one of the family with the marked point appended: that point does not jump and is listed
last, and the others make the same jumps and are listed as before.

## Main results

* `Canon.GluingPattern.keyList_landing_appendLast`: the lists at all landings.
* `Canon.GluingPattern.jumps_appendLast`: the jumps.
-/

open Set Complex

noncomputable section

namespace Canon

/-- Squeezing does not increase distances on the line. -/
theorem abs_squeezeRight_one_sub_le (b x y : ℝ) :
    |squeezeRight b 1 x - squeezeRight b 1 y| ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hm := (strictMono_squeezeRight b zero_le_one le_rfl).monotone h
  rw [abs_of_nonneg (sub_nonneg.2 hm), abs_of_nonneg (sub_nonneg.2 h)]
  have key : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u / (1 + u) - v / (1 + v) ≤ u - v := by
    intro u v hv huv
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀
      (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_nonneg (sub_nonneg.2 huv) hv, mul_nonneg (sub_nonneg.2 huv) (hv.trans huv),
      mul_nonneg (mul_nonneg (sub_nonneg.2 huv) hv) (hv.trans huv)]
  have := key _ _ (le_max_left 0 (y - b)) (max_le_max le_rfl (sub_le_sub_right h b))
  simp only [squeezeRight, sub_self, zero_mul, one_mul, zero_add]
  rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, sub_nonpos, sub_nonneg, hx,
      hy] at this ⊢ <;> linarith

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- Squeezing does not increase distances in the plane. -/
theorem dist_squeezePlane_one_le (z w : ℂ) :
    dist (squeezePlane n 1 z) (squeezePlane n 1 w) ≤ dist z w := by
  have h := abs_squeezeRight_one_sub_le (4 * n + 1) z.re w.re
  simp only [dist_eq_re_im, squeezePlane]
  exact Real.sqrt_le_sqrt (add_le_add_left (sq_le_sq.2 h) _)

/-- The marked point aside, positions are squeezed. -/
theorem position_appendLast_succ (c : P.PointFamily r) (i : Fin r) :
    P.position ((P.appendLast r c).point i.succ) = squeezePlane n 1 (P.position (c.point i)) :=
  P.position_squeezeBy 1 _

/-- The same jumps can be made. -/
theorem canLand_appendLast_iff (c : P.PointFamily r) (i : Fin r) (o : Option (Fin n)) :
    P.CanLand (P.appendLast r c) i.succ o ↔ P.CanLand c i o := by
  cases o with
  | none => exact Iff.rfl
  | some p => exact P.squeezeBy_mem_cocore_iff 1 _ p

/-- The marked point does not jump, and the others can. -/
theorem canLand_cons_appendLast {c : P.PointFamily r} {o : Fin r → Option (Fin n)}
    (ho : ∀ i, P.CanLand c i (o i)) (i : Fin (r + 1)) :
    P.CanLand (P.appendLast r c) i ((Fin.cons none o : Fin (r + 1) → Option (Fin n)) i) := by
  induction i using Fin.cases with
  | zero => trivial
  | succ i => exact (P.canLand_appendLast_iff c i _).2 (ho i)

/-- Landings are squeezed. -/
theorem landing_appendLast_succ {c : P.PointFamily r} {i : Fin r} {o : Option (Fin n)}
    (h : P.CanLand c i o) :
    P.landing (P.appendLast r c) i.succ o = squeezePlane n 1 (P.landing c i o) := by
  cases o with
  | none => exact P.position_appendLast_succ c i
  | some p =>
    obtain ⟨-, -, h₁⟩ := P.position_of_mem_cocore h
    obtain ⟨-, -, h₂⟩ := P.landing_some_bounds h
    have h₃ : ((P.fst p : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.fst p).2
    have h₄ : ((P.snd p : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (P.snd p).2
    rw [squeezePlane_of_le _ (by linarith), landing, landing, position_appendLast_succ,
      squeezePlane_of_le _ (by linarith)]

/-- The marked point is listed last at all landings, and the others keep their order. -/
theorem keyList_landing_appendLast {c : P.PointFamily r} {o : Fin r → Option (Fin n)}
    (ho : ∀ i, P.CanLand c i (o i)) :
    keyList (fun i => lexKey (P.landing (P.appendLast r c) i
        ((Fin.cons none o : Fin (r + 1) → Option (Fin n)) i))) =
      appendZero (keyList fun i => lexKey (P.landing c i (o i))) := by
  refine keyList_eq_appendZero (lexKey_injective.comp (P.injective_landing ho))
    (lexKey_injective.comp (P.injective_landing (P.canLand_cons_appendLast ho)))
    (fun i j h => ?_) fun i => ?_
  · simp only [Fin.cons_succ]
    rw [P.landing_appendLast_succ (ho i), P.landing_appendLast_succ (ho j)]
    have hm := strictMono_squeezeRight (4 * (n : ℝ) + 1) zero_le_one le_rfl
    simpa only [lexKey_lt_lexKey, squeezePlane, hm.lt_iff_lt, hm.injective.eq_iff] using h
  · simp only [Fin.cons_succ, Fin.cons_zero]
    rw [P.landing_appendLast_succ (ho i)]
    refine lexKey_lt_lexKey.2 (.inl ?_)
    generalize P.landing c i (o i) = z
    have := squeezeRight_one_lt (4 * n + 1) z.re
    simp only [landing, PointFamily.point, appendLast_zero, position_markedPoint, squeezePlane]
    simp
    linarith

/-- The marked point is listed last, and the others keep their order. -/
theorem keyList_key_appendLast (c : P.PointFamily r) :
    keyList (P.key (P.appendLast r c)) = appendZero (keyList (P.key c)) := by
  have h := P.keyList_landing_appendLast (c := c) (o := fun _ => none) fun _ => trivial
  rwa [show (Fin.cons none (fun _ => none) : Fin (r + 1) → Option (Fin n)) = fun _ => none from
    funext (Fin.cases rfl fun _ => rfl)] at h

variable {P}

/-- The marked point does not jump, and the others jump as before. -/
theorem jumps_appendLast {c y : P.PointFamily r} (hy : y ∈ P.moveNhd c)
    (hy' : P.appendLast r y ∈ P.moveNhd (P.appendLast r c)) :
    P.jumps (P.appendLast r c) (P.appendLast r y) = Fin.cons none (P.jumps c y) := by
  have q := (P.isRadius_radius (P.appendLast r c)).le_quarter
  funext i
  induction i using Fin.cases with
  | zero =>
    refine jumps_eq hy' (o := none) trivial ?_
    simp only [landing, PointFamily.point, appendLast_zero, dist_self]
    linarith
  | succ i =>
    obtain ⟨h, hd⟩ := canLand_jumps hy i
    refine jumps_eq hy' ((P.canLand_appendLast_iff c i _).2 h) ?_
    rw [Fin.cons_succ, P.landing_appendLast_succ h, position_appendLast_succ]
    have := dist_squeezePlane_one_le (n := n) (P.position (y.point i))
      (P.landing c i (P.jumps c y i))
    have := (P.isRadius_radius c).le_quarter
    linarith

end GluingPattern

end Canon

end
