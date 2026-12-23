import Canon.Other.Proofs.Category.GradedProjective.Rank

/-!
# Graded dimensions of maps between shifted modules
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥)

/-- Shifting both modules keeps the maps. -/
def shiftHomEquiv (n : ℤ) (X Y : GradedProjective 𝒜) :
    (X ⟶ Y) ≃ₗ[k] ((shift n).obj X ⟶ (shift n).obj Y) where
  toFun f := (shift n).map f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := homMk (X := X) (Y := Y) (matrix (X := (shift n).obj X) (Y := (shift n).obj Y) g)
    (fun i j => (add_sub_add_right_eq_sub (X.deg i) (Y.deg j) n) ▸
      matrix_mem (X := (shift n).obj X) (Y := (shift n).obj Y) g i j)
    (idem_mul_matrix (X := (shift n).obj X) (Y := (shift n).obj Y) g)
    (matrix_mul_idem (X := (shift n).obj X) (Y := (shift n).obj Y) g)
  left_inv _ := hom_ext rfl
  right_inv _ := hom_ext rfl

lemma coeff_single_one_mul (n m : ℤ) (f : LaurentSeries ℤ) :
    (HahnSeries.single n (1 : ℤ) * f).coeff m = f.coeff (m - n) := by
  conv_lhs => rw [← sub_add_cancel m n]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

/-- A shift of the source multiplies the graded dimension of the maps by a power of `q`. -/
lemma homRank_shift_left (n : ℤ) (X Y : GradedProjective 𝒜) :
    homRank hbdd ((shift n).obj X) Y = HahnSeries.single (-n) 1 * homRank hbdd X Y := by
  ext m
  rw [coeff_single_one_mul, coeff_homRank, coeff_homRank]
  exact congrArg Nat.cast
    (Linear.homCongr k (shiftShiftIso X n m _ (by ring)) (Iso.refl Y)).finrank_eq

/-- A shift of the target multiplies the graded dimension of the maps by a power of `q`. -/
lemma homRank_shift_right (n : ℤ) (X Y : GradedProjective 𝒜) :
    homRank hbdd X ((shift n).obj Y) = HahnSeries.single n 1 * homRank hbdd X Y := by
  ext m
  rw [coeff_single_one_mul, coeff_homRank, coeff_homRank]
  exact congrArg Nat.cast (((shiftHomEquiv n ((shift (m - n)).obj X) Y).trans
    (Linear.homCongr k (shiftShiftIso X (m - n) n m (by ring))
      (Iso.refl ((shift n).obj Y)))).finrank_eq).symm

end Canon.GradedProjective

end
