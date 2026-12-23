/-
What the closing map of a plat allows above and below a place.
-/
import Canon.Lemmas.StrandChord.SlicedPlat.Subgroups
import Canon.Lemmas.StrandChord.PlatClosure
import Canon.Lemmas.StrandChord.PlatRegularise
import Canon.Lemmas.StrandChord.Completed

/-!
# The closing map of a plat on products

A linear map on the formal sums of chord diagrams on `2 n` strands, labelled by their top places,
closes a plat with permutation `τ` (`StrandChord.SlicedPlat.IsClosing`) when an upper factor
cabled along the two strands of a cap, or a lower factor cabled along the two strands of a cup,
may lose these strands, and the exponentials of the chords of caps on top and of cups at the
bottom are not seen.  For such a map the values at products in the semidirect product with the
permutations obey the rules used to lay a sliced diagram down as a plat.

* `StrandChord.Plat.isClosing_kappaC`: the closing map of a plat closes the plat.
* `IsClosing.map_of_fibres_top`, `IsClosing.map_of_fibres_bot`: upper (lower) factors cabled
  along whole caps (cups).
* `IsClosing.map_birth`, `IsClosing.map_death`: a factor with a doubled strand just under a new
  cap, or just over a last cup.
* `IsClosing.map_drop_dead`: factors below finished cups do not see their strands.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct

variable {R : Type*} [CommRing R]

/-- The element `R` cabled along a map that gives one of the two strands no copy is `1`. -/
theorem pullU_rMatrix_eq_one [Algebra ℚ R] {κ : Type*} [DecidableEq κ] [Fintype κ]
    (f : κ → Option (Fin 2)) (j : Fin 2) (hj : ∀ c, f c ≠ some j) :
    pullU R f (rMatrix R (0 : Fin 2) 1) = 1 := by
  apply Units.ext
  show pull R f (rMatrix R (0 : Fin 2) 1).val = 1
  have h0 : pull R f (halfChord R (0 : Fin 2) 1) = 0 := by
    apply GradedCompletion.ext
    intro d
    rw [component_pull, component_halfChord, map_zero]
    split_ifs
    · have he : Finset.univ.filter (fun c => f c = some j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c _ => hj c
      rw [map_smul, ChordAlgebra.pull_of_chord R f (by decide)]
      fin_cases j
      · rw [show Finset.univ.filter (fun c => f c = some (0 : Fin 2)) = ∅ from he,
          Finset.sum_empty, smul_zero]
      · simp only [show Finset.univ.filter (fun c => f c = some (1 : Fin 2)) = ∅ from he,
          Finset.sum_empty, Finset.sum_const_zero, smul_zero]
    · exact map_zero _
  rw [pull_rMatrix, h0, GradedCompletion.exp_zero]

namespace SlicedPlat

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module R V]

/-- A map of strands with the strands `a` and `b` deleted. -/
def dropPair {κ ι : Type*} [DecidableEq κ] (a b : κ) (f : κ → Option ι) : κ → Option ι := fun c =>
  if c = a ∨ c = b then none else f c

variable [Algebra ℚ R]

open Plat in
/-- A linear map that closes a plat with permutation `τ`, the strands labelled by their top
places. -/
structure IsClosing (K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V)
    (τ : Equiv.Perm (Fin (2 * n))) : Prop where
  /-- An upper factor cabled along the two strands of a cap may lose them. -/
  cap : ∀ (j : Fin n) {ι : Type} [DecidableEq ι] (f : Fin (2 * n) → Option ι),
    f (even j) = f (odd j) → ∀ (y : (CompletedChordAlgebra R ι)ˣ) (X),
      K ((pullU R f y).val * X) = K ((pullU R (dropPair (even j) (odd j) f) y).val * X)
  /-- A lower factor cabled along the two strands of a cup may lose them. -/
  cup : ∀ (j : Fin n) {ι : Type} [DecidableEq ι] (f : Fin (2 * n) → Option ι),
    f (τ (even j)) = f (τ (odd j)) → ∀ (y : (CompletedChordAlgebra R ι)ˣ) (X),
      K (X * (pullU R f y).val) = K (X * (pullU R (dropPair (τ (even j)) (τ (odd j)) f) y).val)
  /-- The exponential of the chord of a cap on top is not seen. -/
  capChord : ∀ (j : Fin n) X, K ((rMatrix R (even j) (odd j)).val * X) = K X
  /-- The exponential of the chord of a cup at the bottom is not seen. -/
  cupChord : ∀ (j : Fin n) X, K (X * (rMatrix R (τ (even j)) (τ (odd j))).val) = K X

variable {K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V} {τ : Equiv.Perm (Fin (2 * n))}

open Plat in
/-- An upper factor cabled so that each of the first `p` caps lies over one strand may lose the
strands of these caps. -/
theorem IsClosing.map_of_fibres_top (hK : IsClosing K τ) {ι : Type} [DecidableEq ι] (p : ℕ)
    (hp : p ≤ n) (f : Fin (2 * n) → Option ι)
    (hf : ∀ j : Fin n, j.val < p → f (even j) = f (odd j)) (y : (CompletedChordAlgebra R ι)ˣ)
    (X : CompletedChordAlgebra R (Fin (2 * n))) :
    K ((pullU R f y).val * X) =
      K ((pullU R (fun c => if c.val < 2 * p then none else f c) y).val * X) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ih (by omega) (fun j hj => hf j (by omega)),
      hK.cap ⟨p, by omega⟩ _ ?_]
    · refine congrArg (fun g => K ((pullU R g y).val * X)) (funext fun c => ?_)
      unfold dropPair
      simp only [Fin.ext_iff, val_even, val_odd]
      split_ifs <;> first | rfl | (exfalso; omega)
    · rw [if_neg (by rw [val_even, not_lt]), if_neg (by rw [val_odd, not_lt]; exact Nat.le_succ _)]
      exact hf _ (by simp)

open Plat in
/-- A lower factor cabled so that each of the first `p` cups lies over one strand may lose the
strands of these cups. -/
theorem IsClosing.map_of_fibres_bot (hK : IsClosing K τ) {ι : Type} [DecidableEq ι] (p : ℕ)
    (hp : p ≤ n) (f : Fin (2 * n) → Option ι)
    (hf : ∀ j : Fin n, j.val < p → f (τ (even j)) = f (τ (odd j)))
    (y : (CompletedChordAlgebra R ι)ˣ) (X : CompletedChordAlgebra R (Fin (2 * n))) :
    K (X * (pullU R f y).val) =
      K (X * (pullU R (fun c => if (τ.symm c).val < 2 * p then none else f c) y).val) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ih (by omega) (fun j hj => hf j (by omega)),
      hK.cup ⟨p, by omega⟩ _ ?_]
    · refine congrArg (fun g => K (X * (pullU R g y).val)) (funext fun c => ?_)
      unfold dropPair
      simp only [← Equiv.symm_apply_eq τ, Fin.ext_iff, val_even, val_odd]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [Equiv.symm_apply_apply]
      rw [if_neg (by rw [val_even, not_lt]), if_neg (by rw [val_odd, not_lt]; exact Nat.le_succ _)]
      exact hf _ (by simp)

omit [Algebra ℚ R] in
/-- The diagrams of a product with a middle factor `inl x`. -/
theorem left_mul_inl_mul (G X : Strands R (2 * n)) (x : (CompletedChordAlgebra R (Fin (2 * n)))ˣ) :
    (G * inl x * X).left = G.left * permAut R (Fin (2 * n)) G.right x *
      permAut R (Fin (2 * n)) G.right X.left := by
  simp only [mul_left, mul_right, left_inl, right_inl, mul_one]

open Plat in
/-- **Under a new cap.** Below an element of `low M` with `M = 2 j`, a factor cabled so that the
two strands of the new cap `j` lie over one strand may lose these strands. -/
theorem IsClosing.map_birth (hK : IsClosing K τ) (j : Fin n) {G : Strands R (2 * n)}
    (hG : G ∈ low R (2 * j.val)) {ι : Type} [DecidableEq ι] (f : Fin (2 * n) → Option ι)
    (hf : f (even j) = f (odd j)) (y : (CompletedChordAlgebra R ι)ˣ)
    (hy : pullU R (dropPair (even j) (odd j) f) y = 1) (X : Strands R (2 * n)) :
    K (G * inl (pullU R f y) * X).left.val = K (G * X).left.val := by
  have e0 : ∀ c : Fin (2 * n), c = even j ∨ c = odd j →
      keepBelow (2 * n) (2 * j.val) c = none ∧ G.right.symm c = c := by
    intro c hc
    have : 2 * j.val ≤ c.val := by
      rcases hc with rfl | rfl
      · exact le_rfl
      · exact Nat.le_succ _
    exact ⟨if_neg (by omega), symm_eq_of_fix (hG.1 c this)⟩
  set f' : Fin (2 * n) → Option ι := fun c => f (G.right.symm c) with hf'
  -- the merging map of the new cap
  set g : Fin (2 * n) → Option (Fin (2 * n)) := fun c => some (if c = odd j then even j else c)
  have hg : ∀ c, (g c).bind (keepBelow (2 * n) (2 * j.val)) = keepBelow (2 * n) (2 * j.val) c := by
    intro c
    show keepBelow _ _ (if c = odd j then even j else c) = _
    split_ifs with h
    · rw [h, (e0 _ (Or.inl rfl)).1, (e0 _ (Or.inr rfl)).1]
    · rfl
  have hg' : ∀ c, (g c).bind f' = f' c := by
    intro c
    show f' (if c = odd j then even j else c) = _
    split_ifs with h
    · rw [h, hf']
      show f (G.right.symm (even j)) = f (G.right.symm (odd j))
      rw [(e0 _ (Or.inl rfl)).2, (e0 _ (Or.inr rfl)).2, hf]
    · rfl
  have hdrop : ∀ c, (dropPair (even j) (odd j) g c).bind (keepBelow (2 * n) (2 * j.val)) =
      keepBelow (2 * n) (2 * j.val) c := by
    intro c
    unfold dropPair
    by_cases h : c = even j ∨ c = odd j
    · rw [if_pos h, (e0 c h).1]
      rfl
    · rw [if_neg h]
      exact hg c
  have hdrop' : ∀ c, (dropPair (even j) (odd j) g c).bind f' =
      dropPair (even j) (odd j) f (G.right.symm c) := by
    intro c
    unfold dropPair
    by_cases h : c = even j ∨ c = odd j
    · rw [if_pos h, if_pos (by rw [(e0 c h).2]; exact h)]
      rfl
    · rw [if_neg h, if_neg, hg' c]
      intro h'
      apply h
      rcases h' with h' | h'
      · exact Or.inl ((Equiv.symm_apply_eq _).mp (h'.trans (e0 _ (Or.inl rfl)).2.symm) |>.trans
          (Equiv.apply_symm_apply _ _))
      · exact Or.inr ((Equiv.symm_apply_eq _).mp (h'.trans (e0 _ (Or.inr rfl)).2.symm) |>.trans
          (Equiv.apply_symm_apply _ _))
  rw [left_mul_inl_mul, mul_left, permAut_pullU R]
  have e1 : G.left * pullU R f' y =
      pullU R g (pullU R (keepBelow (2 * n) (2 * j.val)) G.left * pullU R f' y) := by
    rw [map_mul, pullU_pullU_eq R _ _ _ hg, pullU_pullU_eq R _ _ _ hg', hG.2]
  have e2 : pullU R (dropPair (even j) (odd j) g)
      (pullU R (keepBelow (2 * n) (2 * j.val)) G.left * pullU R f' y) = G.left := by
    rw [map_mul, pullU_pullU_eq R _ _ _ hdrop, pullU_pullU_eq R _ _ _ hdrop', hG.2,
      ← permAut_pullU R, hy, map_one, mul_one]
  rw [Units.val_mul (G.left * _), e1, hK.cap j g ?_, e2, ← Units.val_mul]
  show some (if even j = odd j then even j else even j) = some (if odd j = odd j then even j else odd j)
  simp

open Plat in
/-- **Over a cup.** Above an element that fixes the places of the pair `j` and has no end points
there, a factor cabled so that the two strands at these places lie over one strand may lose
these strands. -/
theorem IsClosing.map_over_cup (hK : IsClosing K τ) (j : Fin n) {G X : Strands R (2 * n)}
    (keep : Fin (2 * n) → Option (Fin (2 * n))) (hkeep : pullU R keep X.left = X.left)
    (hnone : keep (even j) = none ∧ keep (odd j) = none)
    (hfix : X.right (even j) = even j ∧ X.right (odd j) = odd j) (hτ : (G * X).right = τ)
    {ι : Type} [DecidableEq ι] (f : Fin (2 * n) → Option ι) (hf : f (even j) = f (odd j))
    (y : (CompletedChordAlgebra R ι)ˣ)
    (hy : pullU R (dropPair (even j) (odd j) f) y = 1) :
    K (G * inl (pullU R f y) * X).left.val = K (G * X).left.val := by
  have eτ : τ (even j) = G.right (even j) ∧ τ (odd j) = G.right (odd j) := by
    rw [← hτ]
    exact ⟨congrArg G.right hfix.1, congrArg G.right hfix.2⟩
  set g : Fin (2 * n) → Option (Fin (2 * n)) := fun c =>
    some (if c = τ (odd j) then τ (even j) else c)
  set f' : Fin (2 * n) → Option ι := fun c => f (G.right.symm c) with hf'
  set x' : Fin (2 * n) → Option (Fin (2 * n)) := fun c => keep (G.right.symm c) with hx'
  have hne : ∀ c, (c = τ (even j) ∨ c = τ (odd j)) ↔
      (G.right.symm c = even j ∨ G.right.symm c = odd j) := by
    intro c
    rw [eτ.1, eτ.2, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  have hg : ∀ c, (g c).bind x' = x' c := by
    intro c
    show x' (if c = τ (odd j) then τ (even j) else c) = _
    split_ifs with h
    · rw [hx', h, eτ.1, eτ.2]
      simp only [Equiv.symm_apply_apply]
      rw [hnone.1, hnone.2]
    · rfl
  have hg' : ∀ c, (g c).bind f' = f' c := by
    intro c
    show f' (if c = τ (odd j) then τ (even j) else c) = _
    split_ifs with h
    · rw [hf', h, eτ.1, eτ.2]
      simp only [Equiv.symm_apply_apply]
      exact hf
    · rfl
  have hdrop : ∀ c, (dropPair (τ (even j)) (τ (odd j)) g c).bind x' = x' c := by
    intro c
    unfold dropPair
    by_cases h : c = τ (even j) ∨ c = τ (odd j)
    · rw [if_pos h, hx']
      rcases (hne c).mp h with e | e <;> simp only [e, hnone.1, hnone.2, Option.bind_none]
    · rw [if_neg h]
      exact hg c
  have hdrop' : ∀ c, (dropPair (τ (even j)) (τ (odd j)) g c).bind f' =
      dropPair (even j) (odd j) f (G.right.symm c) := by
    intro c
    unfold dropPair
    by_cases h : c = τ (even j) ∨ c = τ (odd j)
    · rw [if_pos h, if_pos ((hne c).mp h)]
      rfl
    · rw [if_neg h, if_neg (fun h' => h ((hne c).mpr h')), hg' c]
  have eX : permAut R (Fin (2 * n)) G.right X.left = pullU R x' X.left := by
    conv_lhs => rw [← hkeep]
    exact permAut_pullU R _ _ _
  rw [left_mul_inl_mul, mul_left, permAut_pullU R, eX, mul_assoc]
  have e1 : pullU R f' y * pullU R x' X.left =
      pullU R g (pullU R f' y * pullU R x' X.left) := by
    rw [map_mul, pullU_pullU_eq R _ _ _ hg, pullU_pullU_eq R _ _ _ hg']
  have e2 : pullU R (dropPair (τ (even j)) (τ (odd j)) g)
      (pullU R f' y * pullU R x' X.left) = pullU R x' X.left := by
    rw [map_mul, pullU_pullU_eq R _ _ _ hdrop, pullU_pullU_eq R _ _ _ hdrop',
      ← permAut_pullU R, hy, map_one, one_mul]
  rw [Units.val_mul, e1, hK.cup j g ?_, e2, ← Units.val_mul]
  show some (if τ (even j) = τ (odd j) then τ (even j) else τ (even j)) =
    some (if τ (odd j) = τ (odd j) then τ (even j) else τ (odd j))
  simp

open Plat in
/-- **Over a last cup.** Above an element of `above (2 j + 2)`, a factor cabled so that the two
strands that end at the pair `j` lie over one strand may lose these strands. -/
theorem IsClosing.map_death (hK : IsClosing K τ) (j : Fin n) {G X : Strands R (2 * n)}
    (hX : X ∈ above R (2 * j.val + 2)) (hτ : (G * X).right = τ) {ι : Type} [DecidableEq ι]
    (f : Fin (2 * n) → Option ι) (hf : f (even j) = f (odd j))
    (y : (CompletedChordAlgebra R ι)ˣ)
    (hy : pullU R (dropPair (even j) (odd j) f) y = 1) :
    K (G * inl (pullU R f y) * X).left.val = K (G * X).left.val :=
  hK.map_over_cup j (keepAbove (2 * n) (2 * j.val + 2)) hX.2
    ⟨if_pos (by rw [val_even]; omega), if_pos (by rw [val_odd]; omega)⟩
    ⟨hX.1 _ (by rw [val_even]; omega), hX.1 _ (by rw [val_odd]; omega)⟩ hτ f hf y hy

open Plat in
/-- **Below finished cups.** Above an element of `above (2 d)`, a factor cabled so that the places
below `2 d` lie over one strand may lose the strands at these places. -/
theorem IsClosing.map_drop_dead (hK : IsClosing K τ) (d : ℕ) (hd : d ≤ n)
    {G X : Strands R (2 * n)} (hX : X ∈ above R (2 * d)) (hτ : (G * X).right = τ)
    {x : (CompletedChordAlgebra R (Fin (2 * n)))ˣ}
    (hx : x ∈ (pullU R (collapse (2 * n) (2 * d))).range) :
    K (G * inl x * X).left.val =
      K (G * inl (pullU R (keepAbove (2 * n) (2 * d)) x) * X).left.val := by
  obtain ⟨y, hy⟩ := Subgroup.mul_mem _ hx (mem_range_collapse_of_keepAbove hX.2)
  set f : Fin (2 * n) → Option (Option (Fin (2 * n))) := fun c =>
    collapse (2 * n) (2 * d) (G.right.symm c)
  have e0 : ∀ c : Fin (2 * n), c.val < 2 * d → G.right c = τ c := by
    intro c hc
    rw [← hτ]
    show G.right c = G.right (X.right c)
    rw [hX.1 c hc]
  rw [left_mul_inl_mul, left_mul_inl_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  conv_lhs => rw [← hy, permAut_pullU R]
  conv_rhs => rw [← hX.2, ← map_mul, ← hy, pullU_pullU, permAut_pullU R]
  rw [Units.val_mul, Units.val_mul, hK.map_of_fibres_bot d hd f ?_ y]
  · refine congrArg (fun g => K (G.left.val * (pullU R g y).val)) (funext fun c => ?_)
    by_cases hc : (G.right.symm c).val < 2 * d
    · rw [if_pos]
      · simp only [keepAbove, if_pos hc, Option.bind_none]
      · have := e0 _ hc
        rw [Equiv.apply_symm_apply] at this
        rwa [show τ.symm c = G.right.symm c from (Equiv.symm_apply_eq τ).mpr this]
    · rw [if_neg]
      · simp only [keepAbove, if_neg hc, Option.bind_some]
        rfl
      · intro h
        have := e0 _ h
        rw [Equiv.apply_symm_apply] at this
        rw [← this, Equiv.symm_apply_apply] at hc
        exact hc h
  · intro i hi
    show collapse _ _ (G.right.symm (τ (even i))) = collapse _ _ (G.right.symm (τ (odd i)))
    rw [← e0 _ (show (even i).val < 2 * d by rw [val_even]; omega),
      ← e0 _ (show (odd i).val < 2 * d by rw [val_odd]; omega),
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    unfold collapse
    rw [if_pos (by rw [val_even]; omega), if_pos (by rw [val_odd]; omega)]

end SlicedPlat

namespace Plat

open SlicedPlat GradedCompletion

variable [Algebra ℚ R] {n k : ℕ} (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n)

/-- The closing map of a plat closes the plat. -/
theorem isClosing_kappaC : IsClosing (kappaC R τ f) τ where
  cap j ι _ g hg y X := by
    funext d
    refine Subtype.ext ?_
    rw [kappaC_apply, kappaC_apply, component_mul, component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [val_pullU, val_pullU, component_pull, component_pull]
    exact kappa_cap R τ f j hg _ _
  cup j ι _ g hg y X := by
    funext d
    refine Subtype.ext ?_
    rw [kappaC_apply, kappaC_apply, component_mul, component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [val_pullU, val_pullU, component_pull, component_pull]
    exact kappa_cup R τ f j hg _ _
  capChord j X := by
    funext d
    refine Subtype.ext ?_
    rw [kappaC_apply, kappaC_apply]
    refine map_component_exp_mul _ (component_zero_halfChord R _ _)
      (map_component_mul_eq_zero_of_left _ (fun e he => ?_) fun a => ?_) X d
    · rw [component_halfChord, if_neg he]
    · rw [component_halfChord, if_pos rfl, smul_mul_assoc, map_smul, kappa_chord_top, smul_zero]
  cupChord j X := by
    funext d
    refine Subtype.ext ?_
    rw [kappaC_apply, kappaC_apply]
    refine map_component_mul_exp _ (component_zero_halfChord R _ _)
      (map_component_mul_eq_zero_of_right _ (fun e he => ?_) fun a => ?_) X d
    · rw [component_halfChord, if_neg he]
    · rw [component_halfChord, if_pos rfl, mul_smul_comm, map_smul, kappa_chord_bot, smul_zero]

end Plat

end StrandChord
