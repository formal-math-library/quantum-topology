/-
Vectors with no short image in a quasiconvex matrix group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.Horocycle
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Vectors with no short image

For a group with a lift to matrices of determinant one, proper and with segments between orbit
points near the orbit, a vector is deep if its images are not much shorter than it.  These are the
directions off the limit set: their images are as long as the matrices, so the action on them is
proper, they form an open set, and each has an image that is shortest.

## Main definitions and results

* `LowDimensionalTopology.Lerf.PlaneVec.Lift`: the setting.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.Deep`, `IsDeep`: deep vectors.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_matNorm_le`: images are as long as the matrices.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.eq_one_of_act_eq_smul`: no deep vector is fixed.
-/

open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec

/-- A proper lift of a group to matrices, up to sign, with segments from `i` to orbit points near
the orbit. -/
structure Lift (G : Type*) [Group G] where
  /-- The matrix of an element. -/
  mat : G → SL(2, ℝ)
  mat_mul : ∀ g h, mat (g * h) = mat g * mat h ∨ mat (g * h) = -(mat g * mat h)
  finite : ∀ C : ℝ, {g | matNorm (mat g) ≤ C}.Finite
  near : ∃ R, ∀ g, ∀ x : ℍ, parabolaPoint x ∈
    segment ℝ (parabolaPoint UpperHalfPlane.I) (parabolaPoint (point (mat g))) →
      ∃ h, dist x (point (mat h)) ≤ R

namespace Lift

variable {G : Type*} [Group G] (L : Lift G) {v w : ℝ × ℝ} {ε : ℝ}

theorem exists_sign (g h : G) : ∃ s : ℝ, s ^ 2 = 1 ∧
    ∀ v, act (L.mat (g * h)) v = s • act (L.mat g) (act (L.mat h) v) := by
  rcases L.mat_mul g h with e | e
  · exact ⟨1, one_pow 2, fun v => by rw [e, act_mul, one_smul]⟩
  · exact ⟨-1, by norm_num, fun v => by rw [e, act_neg, act_mul, neg_one_smul]⟩

theorem mat_one : L.mat 1 = 1 ∨ L.mat 1 = -1 := by
  rcases L.mat_mul 1 1 with h | h <;> rw [mul_one] at h
  · exact Or.inl (mul_left_cancel (a := L.mat 1) (by rw [mul_one]; exact h.symm))
  · right
    have h1 : L.mat 1 * L.mat 1 = L.mat 1 * -1 := by
        rw [mul_neg, mul_one]; exact (neg_eq_iff_eq_neg.1 h.symm)
    exact mul_left_cancel h1

theorem sqNorm_act_mul (g h : G) (v : ℝ × ℝ) :
    sqNorm (act (L.mat (g * h)) v) = sqNorm (act (L.mat g) (act (L.mat h) v)) := by
  obtain ⟨s, hs, e⟩ := L.exists_sign g h
  rw [e, sqNorm_smul, hs, one_mul]

theorem sqNorm_act_one (v : ℝ × ℝ) : sqNorm (act (L.mat 1) v) = sqNorm v := by
  rcases L.mat_one with h | h <;> rw [h]
  · rw [act_one]
  · rw [act_neg, sqNorm_neg, act_one]

theorem sqNorm_inv_act (g : G) (v : ℝ × ℝ) :
    sqNorm (act (L.mat g⁻¹) (act (L.mat g) v)) = sqNorm v := by
  rw [← L.sqNorm_act_mul, inv_mul_cancel, L.sqNorm_act_one]

/-- The images of the vector are at least `√ε` times as long as it. -/
def Deep (ε : ℝ) (v : ℝ × ℝ) : Prop :=
  v ≠ 0 ∧ ∀ g, ε * sqNorm v ≤ sqNorm (act (L.mat g) v)

/-- A vector with no very short image. -/
def IsDeep (v : ℝ × ℝ) : Prop := ∃ ε, 0 < ε ∧ L.Deep ε v

variable {L}

theorem Deep.sqNorm_pos (h : L.Deep ε v) : 0 < sqNorm v :=
  (sqNorm_nonneg v).lt_of_ne fun e => h.1 (sqNorm_eq_zero.1 e.symm)

theorem Deep.mono {ε' : ℝ} (h : L.Deep ε v) (hle : ε' ≤ ε) : L.Deep ε' v :=
  ⟨h.1, fun g => (mul_le_mul_of_nonneg_right hle (sqNorm_nonneg v)).trans (h.2 g)⟩

theorem Deep.smul {t : ℝ} (h : L.Deep ε v) (ht : t ≠ 0) : L.Deep ε (t • v) :=
  ⟨smul_ne_zero ht h.1, fun g => by
    rw [act_smul, sqNorm_smul, sqNorm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.2 g) (sq_nonneg t)⟩

variable (L)

/-- The images of deep vectors are as long as the matrices. -/
theorem exists_matNorm_le (hε : 0 < ε) : ∃ κ, 0 < κ ∧ ∀ v, L.Deep ε v → ∀ g,
    κ * matNorm (L.mat g) * sqNorm v ≤ sqNorm (act (L.mat g) v) := by
  obtain ⟨R, hR⟩ := L.near
  refine ⟨ε ^ 2 / (16 * Real.cosh R ^ 2), by positivity, fun v hv g => ?_⟩
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := exists_short_image (L.mat g) hv.1 (S := Set.range L.mat)
    fun x hx => let ⟨h, hh⟩ := hR g x hx; ⟨_, ⟨h, rfl⟩, hh⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hv.sqNorm_pos
  calc ε ^ 2 * matNorm (L.mat g) * sqNorm v * sqNorm v
      = (ε * sqNorm v) ^ 2 * matNorm (L.mat g) := by ring
    _ ≤ sqNorm (act (L.mat h) v) ^ 2 * matNorm (L.mat g) := by
        gcongr
        · linarith [two_le_matNorm (L.mat g)]
        · exact mul_nonneg hε.le (sqNorm_nonneg v)
        · exact hv.2 h
    _ ≤ _ := hh
    _ = _ := by ring

/-- Deep vectors have boundedly many images of bounded length. -/
theorem finite_sqNorm_act_le (hε : 0 < ε) (C : ℝ) :
    {g | ∃ v, L.Deep ε v ∧ sqNorm (act (L.mat g) v) ≤ C * sqNorm v}.Finite := by
  obtain ⟨κ, hκ, h⟩ := L.exists_matNorm_le hε
  refine (L.finite (C / κ)).subset fun g ⟨v, hv, hle⟩ => ?_
  show matNorm (L.mat g) ≤ C / κ
  rw [le_div_iff₀ hκ, mul_comm]
  exact le_of_mul_le_mul_right ((h v hv g).trans hle) hv.sqNorm_pos

/-- Finitely many elements carry a deep vector to a deep vector, both of one depth. -/
theorem finite_deep_deep (hε : 0 < ε) :
    {g | ∃ v, L.Deep ε v ∧ L.Deep ε (act (L.mat g) v)}.Finite := by
  refine (L.finite_sqNorm_act_le hε (1 / ε)).subset fun g ⟨v, hv, hgv⟩ => ⟨v, hv, ?_⟩
  have := hgv.2 g⁻¹
  rw [L.sqNorm_inv_act] at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hε, mul_comm]
  exact this

theorem Deep.act {L : Lift G} (hv : L.Deep ε v) (hε : 0 ≤ ε) (g : G) :
    L.Deep (ε / matNorm (L.mat g)) (PlaneVec.act (L.mat g) v) := by
  have hN : 0 < matNorm (L.mat g) := lt_of_lt_of_le two_pos (two_le_matNorm _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := L.sqNorm_inv_act g v
    rw [h, show PlaneVec.act (L.mat g⁻¹) (0 : ℝ × ℝ) = 0 by simp [PlaneVec.act]] at this
    exact hv.1 (sqNorm_eq_zero.1 (this.symm.trans (sqNorm_eq_zero.2 rfl)))
  · rw [← L.sqNorm_act_mul, div_mul_eq_mul_div, div_le_iff₀ hN]
    calc ε * sqNorm (PlaneVec.act (L.mat g) v) ≤ ε * (matNorm (L.mat g) * sqNorm v) :=
          mul_le_mul_of_nonneg_left (sqNorm_act_le _ v) hε
      _ = ε * sqNorm v * matNorm (L.mat g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv.2 _) hN.le

theorem IsDeep.act {L : Lift G} (hv : L.IsDeep v) (g : G) :
    L.IsDeep (PlaneVec.act (L.mat g) v) := by
  obtain ⟨ε, hε, hd⟩ := hv
  exact ⟨_, div_pos hε (lt_of_lt_of_le two_pos (two_le_matNorm _)), hd.act hε.le g⟩

/-- Vectors near a deep vector are deep. -/
theorem exists_deep_nhds (hε : 0 < ε) : ∃ η, 0 < η ∧ ∃ ε', 0 < ε' ∧ ∀ v u, L.Deep ε v →
    sqNorm (u - v) ≤ η * sqNorm v → L.Deep ε' u := by
  obtain ⟨κ, hκ, h⟩ := L.exists_matNorm_le hε
  set η := min (1 / 4) (κ / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  refine ⟨η, hη0, κ / 8, by linarith, fun v u hv hle => ?_⟩
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ κ / 4 := min_le_right _ _
  have hσ := hv.sqNorm_pos
  have hu : sqNorm u ≤ 4 * sqNorm v := by
    have := sqNorm_le_two_mul u (v - u)
    rw [show u + (v - u) = v by abel, show v - u = -(u - v) by abel, sqNorm_neg] at this
    nlinarith
  have hne : u ≠ 0 := by
    rintro rfl
    rw [zero_sub, sqNorm_neg] at hle
    nlinarith
  refine ⟨hne, fun g => ?_⟩
  have h1 := h v hv g
  have h2 := sqNorm_le_two_mul (act (L.mat g) v) (act (L.mat g) (u - v))
  rw [← act_add, show v + (u - v) = u by abel] at h2
  have h3 := sqNorm_act_le (L.mat g) (u - v)
  have h4 := two_le_matNorm (L.mat g)
  nlinarith [mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hη2 hσ.le))
    (by linarith : 0 ≤ matNorm (L.mat g)), mul_le_mul_of_nonneg_left h4 (mul_pos hκ hσ).le]

/-- Every deep vector has an image of depth one. -/
theorem IsDeep.exists_deep_one {L : Lift G} (hv : L.IsDeep v) :
    ∃ g, L.Deep 1 (PlaneVec.act (L.mat g) v) := by
  obtain ⟨ε, hε, hd⟩ := hv
  have hfin : {g | sqNorm (PlaneVec.act (L.mat g) v) ≤ sqNorm v}.Finite :=
    (L.finite_sqNorm_act_le hε 1).subset fun g hg => ⟨v, hd, by rw [one_mul]; exact hg⟩
  obtain ⟨g, hg, hmin⟩ := Set.exists_min_image _ (fun g => sqNorm (PlaneVec.act (L.mat g) v)) hfin
    ⟨1, (L.sqNorm_act_one v).le⟩
  refine ⟨g, ((hd.act hε.le g).1), fun h => ?_⟩
  rw [one_mul, ← L.sqNorm_act_mul]
  rcases le_total (sqNorm (PlaneVec.act (L.mat (h * g)) v)) (sqNorm v) with h1 | h1
  · exact hmin _ h1
  · exact hg.trans h1

/-- In a torsion-free group no element but the identity fixes the direction of a deep vector. -/
theorem eq_one_of_act_eq_smul (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) {g : G}
    {t : ℝ} (hv : L.IsDeep v) (h : act (L.mat g) v = t • v) : g = 1 := by
  obtain ⟨ε, hε, hd⟩ := hv
  have hσ := hd.sqNorm_pos
  have hpow : ∀ n : ℕ, sqNorm (act (L.mat (g ^ n)) v) = (t ^ 2) ^ n * sqNorm v := by
    intro n
    induction n with
    | zero => rw [pow_zero, L.sqNorm_act_one, pow_zero, one_mul]
    | succ n ih => rw [pow_succ, L.sqNorm_act_mul, h, act_smul, sqNorm_smul, ih, pow_succ]; ring
  have hone : t ^ 2 = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
      have := hd.2 (g ^ n)
      rw [hpow] at this
      nlinarith
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
        (show (t ^ 2)⁻¹ < 1 from inv_lt_one_of_one_lt₀ hgt)
      have hinv : sqNorm (act (L.mat (g ^ n)⁻¹) v) * (t ^ 2) ^ n = sqNorm v := by
        have hlin : ∀ m : ℕ, ∃ c : ℝ, c ^ 2 = (t ^ 2) ^ m ∧ act (L.mat (g ^ m)) v = c • v := by
          intro m
          induction m with
          | zero =>
            rcases L.mat_one with h1 | h1
            · exact ⟨1, by simp, by rw [pow_zero, h1, act_one, one_smul]⟩
            · exact ⟨-1, by simp, by rw [pow_zero, h1, act_neg, act_one, neg_one_smul]⟩
          | succ m ih =>
            obtain ⟨c, hc, e⟩ := ih
            obtain ⟨s, hs, e'⟩ := L.exists_sign (g ^ m) g
            refine ⟨s * (t * c), ?_, ?_⟩
            · rw [mul_pow, mul_pow, hs, hc, pow_succ]; ring
            · rw [pow_succ, e', h, act_smul, e, smul_smul, smul_smul, mul_assoc]
        obtain ⟨c, hc, e1⟩ := hlin n
        have := L.sqNorm_inv_act (g ^ n) v
        rw [e1, act_smul, sqNorm_smul, hc, mul_comm] at this
        exact this
      have hd' := hd.2 (g ^ n)⁻¹
      rw [inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)] at hn
      nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (t ^ 2) ^ n)]
  obtain ⟨i, j, hne, hij⟩ : ∃ i j : ℕ, i ≠ j ∧ g ^ i = g ^ j := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    refine Set.infinite_univ.not_finite (((L.finite_sqNorm_act_le hε 1).preimage
      (f := fun n : ℕ => g ^ n) ?_).subset fun n _ => ⟨v, hd, by rw [hpow, hone, one_pow]⟩)
    intro a _ b _ hab
    by_contra hne
    exact hcon a b hne hab
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (by omega)
  refine htor g (j - i) (by omega) ?_
  rw [pow_sub g hlt.le, hij, mul_inv_cancel]

end Lift

end LowDimensionalTopology.Lerf.PlaneVec
