import Canon.Lemmas.StateCircles.CableCut
import Canon.Lemmas.StateCircles.CableFaces

/-!
# The faces between the parallel copies of an arc of a cable

Setting of `Canon.Lemmas.StateCircles.CableCut` and `Canon.Lemmas.StateCircles.CableFaces`: the
`m` parallel copies of an arc of the base diagram are numbered from a fixed side of the oriented
strand, and the faces of the cable are the cycles of "follow an arc, then turn to the next dart
counterclockwise".  The face between two neighbouring copies is a quadrilateral: seen from the
end `d` of the arc at which the oriented strand leaves its crossing, two face steps from the
start of the copy `j` lead to the other end of the copy `j - 1`, and two more lead back
(`StateCircles.Cable.facePerm_facePerm_strandDart_of_out`,
`StateCircles.Cable.facePerm_pow_four_strandDart`).  These quadrilaterals are different faces
(`StateCircles.Cable.not_sameCycle_facePerm_strandDart`).
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ)
  {out : H → Bool} (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)

include h ho_α ho_ab

/-- One face step from the start of the `j`-th copy of an arc at a dart `d` at which the
oriented strand leaves its crossing. -/
theorem facePerm_strandDart_of_out (d : H) (ho : out d = true) (j : Fin m) :
    facePerm h m (strandDart t out m (d, j)) =
      (if t (α d) then a (α d) else b (α d),
        if t (α d) then ⟨0, j.pos⟩ else (⟨0, j.pos⟩ : Fin m).rev, j) := by
  have ho' : out (α d) = false := by rw [ho_α, ho]; rfl
  rw [facePerm_apply, edge_strandDart h m ho_α ho_ab]
  unfold rot strandDart strandIdx
  cases ht : t (α d)
  · simp [ho', pairB]
  · simp [ho', pairA]

/-- One face step from the start of the `j`-th copy of an arc at a dart `d` at which the
oriented strand arrives at its crossing. -/
theorem facePerm_strandDart_of_not_out (d : H) (ho : out d = false) (j : Fin m) :
    facePerm h m (strandDart t out m (d, j)) =
      (if t (α d) then a (α d) else b (α d),
        if t (α d) then ⟨0, j.pos⟩ else (⟨0, j.pos⟩ : Fin m).rev, j.rev) := by
  have ho' : out (α d) = true := by rw [ho_α, ho]; rfl
  rw [facePerm_apply, edge_strandDart h m ho_α ho_ab]
  unfold rot strandDart strandIdx
  cases ht : t (α d)
  · simp [ho', pairB]
  · simp [ho', pairA]

/-- **The face on the right of a copy of an arc, seen along the oriented strand.**  Two face
steps from the start of the `j`-th copy of the arc at a dart `d` at which the oriented strand
leaves its crossing lead to the other end of the copy before it. -/
theorem facePerm_facePerm_strandDart_of_out (d : H) (ho : out d = true) (j : Fin m)
    (hj : 0 < (j : ℕ)) :
    facePerm h m (facePerm h m (strandDart t out m (d, j))) =
      strandDart t out m (α d, ⟨j - 1, by omega⟩) := by
  have ho' : out (α d) = false := by rw [ho_α, ho]; rfl
  have hjm := j.isLt
  rw [facePerm_strandDart_of_out h m ho_α ho_ab d ho j]
  unfold strandDart strandIdx
  cases ht : t (α d)
  · simp only [Bool.false_eq_true, if_false]
    rw [facePerm_of_ne_zero_of_true h m (b (α d)) _ j (by omega) (by rw [h.t_b, ht]; rfl),
      h.b_b]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp [ho']
      omega
    · simp
  · simp only [if_true]
    rw [facePerm_of_ne_zero_of_false h m (a (α d)) _ j (by omega) (by rw [h.t_a, ht]; rfl),
      h.a_a]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp [ho']
    · simp

/-- **The face on the right of a copy of an arc, seen against the oriented strand.**  Two face
steps from the start of the `j`-th copy of the arc at a dart `d` at which the oriented strand
arrives at its crossing lead to the other end of the copy after it. -/
theorem facePerm_facePerm_strandDart_of_not_out (d : H) (ho : out d = false) (j : Fin m)
    (hj : (j : ℕ) + 1 < m) :
    facePerm h m (facePerm h m (strandDart t out m (d, j))) =
      strandDart t out m (α d, ⟨j + 1, hj⟩) := by
  have ho' : out (α d) = true := by rw [ho_α, ho]; rfl
  rw [facePerm_strandDart_of_not_out h m ho_α ho_ab d ho j]
  unfold strandDart strandIdx
  cases ht : t (α d)
  · simp only [Bool.false_eq_true, if_false]
    rw [facePerm_of_ne_zero_of_true h m (b (α d)) _ j.rev (by simp only [Fin.val_rev]; omega)
      (by rw [h.t_b, ht]; rfl), h.b_b]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp [ho']
      omega
    · simp
  · simp only [if_true]
    rw [facePerm_of_ne_zero_of_false h m (a (α d)) _ j.rev (by simp only [Fin.val_rev]; omega)
      (by rw [h.t_a, ht]; rfl), h.a_a]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp [ho']
      omega
    · simp

/-- **The face between two neighbouring copies of an arc is a quadrilateral.**  Four face
steps from the start of the `j`-th copy of the arc at a dart `d` at which the oriented strand
leaves its crossing lead back to it, if `j > 0`. -/
theorem facePerm_pow_four_strandDart (d : H) (ho : out d = true) (j : Fin m)
    (hj : 0 < (j : ℕ)) :
    (facePerm h m ^ 4) (strandDart t out m (d, j)) = strandDart t out m (d, j) := by
  have ho' : out (α d) = false := by rw [ho_α, ho]; rfl
  have hjm := j.isLt
  rw [pow_four_apply, facePerm_facePerm_strandDart_of_out h m ho_α ho_ab d ho j hj,
    facePerm_facePerm_strandDart_of_not_out h m ho_α ho_ab (α d) ho' _ (by simp only; omega),
    h.α_α]
  congr 2
  exact Fin.ext (by simp only; omega)

/-- **The faces between the copies of an arc are different faces.**  Let `d` be a dart at which
the oriented strand leaves its crossing.  The starts of the `j`-th and the `i`-th copy of the
arc at `d`, for `j > 0` and `i ≠ j`, do not lie on one face of the cable: the face on the right
of the `j`-th copy is the quadrilateral between the copies `j - 1` and `j`. -/
theorem not_sameCycle_facePerm_strandDart (d : H) (ho : out d = true) {i j : Fin m}
    (hj : 0 < (j : ℕ)) (hij : i ≠ j) :
    ¬ (facePerm h m).SameCycle (strandDart t out m (d, j)) (strandDart t out m (d, i)) := by
  have ho' : out (α d) = false := by rw [ho_α, ho]; rfl
  have hjm := j.isLt
  have h4 := facePerm_pow_four_strandDart h m ho_α ho_ab d ho j hj
  rintro ⟨n, hn⟩
  have hn' : (facePerm h m ^ (n % 4)) (strandDart t out m (d, j)) =
      strandDart t out m (d, i) := by
    have e1 : facePerm h m ^ n = facePerm h m ^ (n % 4) * (facePerm h m ^ 4) ^ (n / 4) := by
      rw [← zpow_natCast (facePerm h m) 4, ← zpow_mul, ← zpow_add]
      congr 1
      have := Int.emod_add_mul_ediv n 4
      push_cast
      omega
    rw [e1, Perm.mul_apply, Perm.zpow_apply_eq_self_of_apply_eq_self h4] at hn
    exact hn
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · rw [hr, zpow_zero] at hn'
    exact hij (strandDart_injective m d hn').symm
  · rw [hr, zpow_one, facePerm_strandDart_of_out h m ho_α ho_ab d ho j] at hn'
    have e2 := congrArg (fun z => (z.2.2 : ℕ)) hn'
    simp only [strandDart] at e2
    omega
  · rw [hr, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, Perm.mul_apply,
      facePerm_facePerm_strandDart_of_out h m ho_α ho_ab d ho j hj] at hn'
    exact h.α_ne d (congrArg Prod.fst hn')
  · rw [hr, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ', pow_two,
      Perm.mul_apply, Perm.mul_apply,
      facePerm_facePerm_strandDart_of_out h m ho_α ho_ab d ho j hj,
      facePerm_strandDart_of_not_out h m ho_α ho_ab (α d) ho'] at hn'
    have e2 := congrArg (fun z => (z.2.2 : ℕ)) hn'
    simp only [strandDart, Fin.val_rev] at e2
    omega

end Cable

end StateCircles
