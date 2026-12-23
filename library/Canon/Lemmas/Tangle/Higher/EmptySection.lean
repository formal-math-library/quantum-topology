import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sections of the projection of framed tangles to their intervals

A tangle avoids every interval in the delooping directions, and a point between two intervals is
covered by an interval inserted between them.  So when there is a delooping direction, a map of
multi-simplicial spaces that puts a tangle over every family of intervals, compatibly with the
selection of intervals, puts the empty tangle over each: the base point of the space of framed
tangles is the only one.

## Main definitions

* `HigherBord.IntSimplex.insertBetween`: two intervals with an interval interpolated between them.

## Main results

* `HigherTangle.Tang.eq_empty_of_comp_intervals`: for `e > 0` the inclusion of the empty tangles
  is the only section of the projection to the intervals.
-/

open CategoryTheory Opposite Simplicial

namespace HigherBord

/-- Two intervals with the interpolation `(1 - t) I_0 + t I_1` inserted between them. -/
def IntSimplex.insertBetween {l : ℕ} (J : IntSimplex 1 l) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IntSimplex 2 l where
  a := ![J.a 0, fun s => (1 - t) * J.a 0 s + t * J.a 1 s, J.a 1]
  b := ![J.b 0, fun s => (1 - t) * J.b 0 s + t * J.b 1 s, J.b 1]
  smooth_a := by
    intro j
    fin_cases j
    · exact J.smooth_a 0
    · exact ((ExtSimplex.isSmooth_const (1 - t)).mul (J.smooth_a 0)).add
        ((ExtSimplex.isSmooth_const t).mul (J.smooth_a 1))
    · exact J.smooth_a 1
  smooth_b := by
    intro j
    fin_cases j
    · exact J.smooth_b 0
    · exact ((ExtSimplex.isSmooth_const (1 - t)).mul (J.smooth_b 0)).add
        ((ExtSimplex.isSmooth_const t).mul (J.smooth_b 1))
    · exact J.smooth_b 1
  lt j s := by
    fin_cases j
    · exact J.lt 0 s
    · change (1 - t) * J.a 0 s + t * J.a 1 s < (1 - t) * J.b 0 s + t * J.b 1 s
      rcases h0.eq_or_lt with rfl | ht
      · simpa using J.lt 0 s
      · nlinarith [mul_pos ht (sub_pos.2 (J.lt 1 s)),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (J.lt 0 s).le)]
    · exact J.lt 1 s
  a_mono i j h s := by
    have := J.a_mono 0 1 (Fin.zero_le _) s
    fin_cases i <;> fin_cases j <;>
      simp [Fin.le_def] at h ⊢ <;> nlinarith
  b_mono i j h s := by
    have := J.b_mono 0 1 (Fin.zero_le _) s
    fin_cases i <;> fin_cases j <;>
      simp [Fin.le_def] at h ⊢ <;> nlinarith

end HigherBord

namespace HigherTangle

open HigherBord

variable {r e n : ℕ}

/-- When there is a delooping direction, the inclusion of the empty tangles is the only map from
the families of intervals to the framed tangles that keeps the intervals: no tangle other than
the empty one is compatible with every selection and insertion of intervals. -/
theorem Tang.eq_empty_of_comp_intervals (he : 0 < e) (s : IntN (e + n) ⟶ Tang r e n)
    (hs : s ≫ Tang.intervals r e n = 𝟙 (IntN (e + n))) : s = Tang.empty r e n := by
  have hI : ∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (I : ((IntN (e + n)).obj K).obj L), ((s.app K).app L I).I = I := fun K L I =>
    congrArg (fun φ : IntN (e + n) ⟶ IntN (e + n) => (φ.app K).app L I) hs
  ext K L : 5
  funext I
  refine (TangSimplex.eq_empty_of_M_eq_empty _ ?_).trans
    (congrArg (TangSimplex.empty r) (hI K L I))
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  set σ := (s.app K).app L I with hσ
  have hbox := σ.subset_box x hx
  have havoid := fun (i : Fin (e + n)) (hi : (i : ℕ) < e) j => σ.not_mem_interval i hi j hx
  set i₀ : Fin (e + n) := ⟨0, by omega⟩ with hi₀
  set m := (K.unop i₀).len
  set p := x.2.2
  set y := x.2.1 i₀
  -- the last interval before the point and the first one after it
  have hb0 : (σ.I i₀).b 0 p < y := not_le.1 fun h => havoid i₀ he 0 ⟨(hbox i₀).1.le, h⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j : Fin (m + 1) => (σ.I i₀).b j p < y) id ⟨0, by simpa using hb0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj hmax
  have hjm : (j : ℕ) < m := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => ?_
    rw [show j = Fin.last m from Fin.ext h] at hj
    exact lt_irrefl _ (hj.trans (hbox i₀).2)
  let j' : Fin (m + 1) := ⟨j + 1, Nat.succ_lt_succ hjm⟩
  have hb' : y ≤ (σ.I i₀).b j' p := not_lt.1 fun h => by
    have h' : (j : ℕ) + 1 ≤ (j : ℕ) := hmax j' h
    omega
  have ha' : y < (σ.I i₀).a j' p := not_le.1 fun h => havoid i₀ he j' ⟨h, hb'⟩
  have haj : (σ.I i₀).a j p < y := ((σ.I i₀).lt j p).trans hj
  -- cut down to two intervals in every direction
  let lo : ∀ b : Fin (e + n), Fin ((K.unop b).len + 1) := fun b =>
    if h : b = i₀ then Fin.cast (by rw [h]) j else 0
  let hi : ∀ b : Fin (e + n), Fin ((K.unop b).len + 1) := fun b =>
    if h : b = i₀ then Fin.cast (by rw [h]) j' else Fin.last _
  have hlohi : ∀ b, lo b ≤ hi b := fun b => by
    by_cases h : b = i₀
    · subst h
      simp [lo, hi, j', Fin.le_def]
    · simp [lo, hi, h]
  let K₁ : (Fin (e + n) → SimplexCategory)ᵒᵖ := op fun _ => ⦋1⦌
  let g : K ⟶ K₁ := Quiver.Hom.op fun b => SimplexCategory.mkOfLe (lo b) (hi b) (hlohi b)
  set J := ((IntN (e + n)).map g).app L I with hJ
  have hτ : ((Tang r e n).map g).app L σ = (s.app K₁).app L J :=
    (congrArg (fun φ => φ.app L I) (s.naturality g)).symm
  have hx₁ : x ∈ ((s.app K₁).app L J).M := by
    rw [← hτ]
    refine ⟨hx, fun b => ?_⟩
    change (σ.I b).a (lo b) p < x.2.1 b ∧ x.2.1 b < (σ.I b).b (hi b) p
    by_cases h : b = i₀
    · subst h
      simp only [lo, hi, dif_pos, Fin.cast_eq_self]
      exact ⟨haj, lt_of_lt_of_le ha' ((σ.I i₀).lt j' p).le⟩
    · simp only [lo, hi, dif_neg h]
      exact hbox b
  -- insert an interval that covers the point
  have hJa : (J i₀).a 0 p = (σ.I i₀).a j p ∧ (J i₀).a 1 p = (σ.I i₀).a j' p ∧
      (J i₀).b 0 p = (σ.I i₀).b j p ∧ (J i₀).b 1 p = (σ.I i₀).b j' p := by
    rw [hI K L I]
    refine ⟨show (I i₀).a (lo i₀) p = _ from ?_, show (I i₀).a (hi i₀) p = _ from ?_,
      show (I i₀).b (lo i₀) p = _ from ?_, show (I i₀).b (hi i₀) p = _ from ?_⟩ <;>
      simp [lo, hi]
  let t : Fin (e + n) → ℝ := fun b => if b = i₀ then
    (y - (σ.I i₀).a j p) / ((σ.I i₀).a j' p - (σ.I i₀).a j p) else 0
  have hd : 0 < (σ.I i₀).a j' p - (σ.I i₀).a j p := by linarith
  have ht : ∀ b, 0 ≤ t b ∧ t b ≤ 1 := fun b => by
    by_cases h : b = i₀
    · simp only [t, if_pos h]
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    · simp [t, h]
  let K₂ : (Fin (e + n) → SimplexCategory)ᵒᵖ := op fun _ => ⦋2⦌
  let d : K₂ ⟶ K₁ := Quiver.Hom.op fun _ => SimplexCategory.δ 1
  let J₂ : ((IntN (e + n)).obj K₂).obj L := fun b =>
    (J b).insertBetween (t b) (ht b).1 (ht b).2
  have hd₂ : ((IntN (e + n)).map d).app L J₂ = J := by
    funext b
    refine IntSimplex.ext (funext fun q => ?_) (funext fun q => ?_) <;>
      fin_cases q <;> rfl
  have hρ : ((Tang r e n).map d).app L ((s.app K₂).app L J₂) = (s.app K₁).app L J := by
    rw [← hd₂]
    exact (congrArg (fun φ => φ.app L J₂) (s.naturality d)).symm
  rw [← hρ] at hx₁
  have hnot := TangSimplex.not_mem_interval ((s.app K₂).app L J₂) i₀ he 1 hx₁.1
  rw [hI K₂ L J₂] at hnot
  apply hnot
  change (1 - t i₀) * (J i₀).a 0 p + t i₀ * (J i₀).a 1 p ≤ y ∧
    y ≤ (1 - t i₀) * (J i₀).b 0 p + t i₀ * (J i₀).b 1 p
  rw [hJa.1, hJa.2.1, hJa.2.2.1, hJa.2.2.2]
  have hmid : (1 - t i₀) * (σ.I i₀).a j p + t i₀ * (σ.I i₀).a j' p = y := by
    simp only [t, if_pos]
    field_simp
    ring
  refine ⟨hmid.le, ?_⟩
  have h0 := (ht i₀).1
  have h1 := (ht i₀).2
  nlinarith [(σ.I i₀).lt j p, (σ.I i₀).lt j' p]

end HigherTangle
