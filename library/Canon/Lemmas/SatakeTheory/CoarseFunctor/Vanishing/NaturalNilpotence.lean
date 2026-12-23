import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Nilpotence

/-!
# Natural maps that vanish on homology are nilpotent

Let `u n : X ⟶ P n X` be natural maps to a sequence of endofunctors of a triangulated category that
keep compact objects, each `u n` through the earlier ones. If each element of the homology of a
compact object is killed by some `u n`, then on each compact object a power of some `u n` is zero.

* `SatakeTheory.CoarseFunctor.exists_toIterate_eq_zero`: the statement.
-/

universe w v u t t'

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C]

/-- The iterates of an endofunctor on an object. -/
def iterateObj (P : C ⥤ C) (y : C) : ℕ → C
  | 0 => y
  | n + 1 => P.obj (iterateObj P y n)

/-- The map from an object to the iterates of an endofunctor under the identity. -/
def toIterate {P : C ⥤ C} (u : 𝟭 C ⟶ P) (y : C) : ∀ n, y ⟶ iterateObj P y n
  | 0 => 𝟙 y
  | n + 1 => toIterate u y n ≫ u.app (iterateObj P y n)

variable {P : ℕ → C ⥤ C} (u : ∀ n, 𝟭 C ⟶ P n) (y : C)

variable (P) in
/-- The iterates of an object under a sequence of endofunctors. -/
def chainObj : ℕ → C
  | 0 => y
  | n + 1 => (P n).obj (chainObj n)

/-- The steps between the iterates. -/
def chainStep (n : ℕ) : chainObj P y n ⟶ chainObj P y (n + 1) :=
  (u n).app (chainObj P y n)

variable [Preadditive C] (hu : ∀ ⦃k n⦄, k ≤ n → ∃ m : P k ⟶ P n, u k ≫ m = u n)

include hu in
/-- The iterates under a sequence of endofunctors map to those under a later term. -/
theorem exists_stepTo_comp_eq_toIterate {k n : ℕ} (h : k ≤ n) :
    ∃ κ : chainObj P y k ⟶ iterateObj (P n) y k,
      stepTo (chainObj P y) (chainStep u y) 0 k ≫ κ = toIterate (u n) y k := by
  induction k with
  | zero => exact ⟨𝟙 y, (Category.comp_id _).trans (stepTo_self _ _ _)⟩
  | succ k ih =>
    obtain ⟨κ, hκ⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨m, hm⟩ := hu (Nat.le_of_succ_le h)
    let m' : chainObj P y (k + 1) ⟶ (P n).obj (chainObj P y k) := m.app _
    have h₁ : chainStep u y k ≫ m' = (u n).app (chainObj P y k) := congr(($hm).app _)
    have h₂ := congrArg (stepTo (chainObj P y) (chainStep u y) 0 k ≫ ·) h₁
    rw [← Category.assoc, stepTo_comp _ _ k.zero_le] at h₂
    refine ⟨m' ≫ (P n).map κ, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)⟩
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((u n).naturality κ).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (u n).app _) hκ)

variable [HasCoproducts.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

include hu in
/-- **Natural maps that vanish on homology are nilpotent on compact objects.** -/
theorem exists_toIterate_eq_zero {ι : Type t'} (H : ι → C ⥤ AddCommGrpCat.{t})
    [∀ i, (H i).IsHomological] [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]
    (hH : ∀ Z, (∀ i, IsZero ((H i).obj Z)) → IsZero Z)
    (hP : ∀ n M, factorsFiniteSums.{w} C M → factorsFiniteSums.{w} C ((P n).obj M))
    (hz : ∀ i M, factorsFiniteSums.{w} C M → ∀ z : (H i).obj M, ∃ n, (H i).map ((u n).app M) z = 0)
    {y : C} (hy : factorsFiniteSums.{w} C y) : ∃ n, toIterate (u n) y n = 0 := by
  have hW (n : ℕ) : factorsFiniteSums.{w} C (chainObj P y n) := by
    induction n with
    | zero => exact hy
    | succ n ih => exact hP n _ ih
  have hs i n (z : (H i).obj (chainObj P y n)) :
      ∃ m, n ≤ m ∧ (H i).map (stepTo (chainObj P y) (chainStep u y) n m) z = 0 := by
    obtain ⟨j, hj⟩ := hz i _ (hW n) z
    refine ⟨max n j + 1, (le_max_left n j).trans (Nat.le_succ _), ?_⟩
    obtain ⟨m, hm⟩ := hu (le_max_right n j)
    let u' : chainObj P y n ⟶ (P j).obj (chainObj P y n) := (u j).app _
    let g : (P j).obj (chainObj P y n) ⟶ chainObj P y (max n j + 1) :=
      m.app _ ≫ (P (max n j)).map (stepTo (chainObj P y) (chainStep u y) n (max n j))
    have h : stepTo (chainObj P y) (chainStep u y) n (max n j + 1) = u' ≫ g := by
      refine (stepTo_comp _ _ (le_max_left n j)).symm.trans (((u (max n j)).naturality
        (stepTo (chainObj P y) (chainStep u y) n (max n j))).trans ?_)
      exact (congrArg (· ≫ _) congr(($hm).app _)).symm.trans (Category.assoc _ _ _)
    rw [h, (H i).map_comp, ConcreteCategory.comp_apply]
    exact (congrArg _ hj).trans (map_zero _)
  obtain ⟨n, hn⟩ := exists_comp_stepTo_eq_zero (chainObj P y) (chainStep u y) H hH hy hs (𝟙 y)
  obtain ⟨κ, hκ⟩ := exists_stepTo_comp_eq_toIterate u y hu (le_refl n)
  exact ⟨n, hκ.symm.trans ((congrArg (· ≫ κ) ((Category.id_comp _).symm.trans hn)).trans
    zero_comp)⟩

end SatakeTheory.CoarseFunctor
