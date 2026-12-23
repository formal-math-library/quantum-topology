import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The joins of a simplex with a fixed one

The join of `⦋m⦌` with `⦋n⦌` is `⦋m + n + 1⦌`, the first `m + 1` vertices on the left. A
position in `⦋l⦌ ⋆ ⦋n⦌` for each vertex of `⦋l⦌` collapses the cylinder on a product onto the join.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.RelativeJoin

variable {n : ℕ}

/-- The join of `a` with `⦋n⦌`. -/
abbrev joinObj (n : ℕ) (a : SimplexCategory) : SimplexCategory := ⦋a.len + n + 1⦌

/-- A vertex on the left. -/
def left {m : ℕ} (i : Fin (m + 1)) : Fin (m + n + 1 + 1) := ⟨i, by omega⟩

/-- A vertex on the right. -/
def right {m : ℕ} (i : Fin (n + 1)) : Fin (m + n + 1 + 1) := ⟨m + 1 + i, by omega⟩

theorem left_le_right {m : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (left i : Fin (m + n + 1 + 1)) ≤ right j := by
  rw [Fin.le_def]; show (i : ℕ) ≤ m + 1 + j; omega

theorem left_le_left {m : ℕ} {i j : Fin (m + 1)} (h : i ≤ j) :
    (left i : Fin (m + n + 1 + 1)) ≤ left j := h

theorem right_le_right {m : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (right i : Fin (m + n + 1 + 1)) ≤ right j := by
  rw [Fin.le_def] at h ⊢; show m + 1 + (i : ℕ) ≤ m + 1 + j; omega

theorem left_ne_right {m : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (left i : Fin (m + n + 1 + 1)) ≠ right j := by
  rw [Ne, Fin.ext_iff]; show (i : ℕ) ≠ m + 1 + j; omega

theorem right_injective {m : ℕ} :
    Function.Injective (right : Fin (n + 1) → Fin (m + n + 1 + 1)) := fun i j h ↦ by
  have := congrArg Fin.val h
  exact Fin.ext (by simp only [right] at this; omega)

/-- The vertices of a join are on the left or on the right. -/
theorem exists_left_or_right {m : ℕ} (k : Fin (m + n + 1 + 1)) :
    (∃ i, k = left i) ∨ ∃ j, k = right j := by
  by_cases h : (k : ℕ) < m + 1
  · exact Or.inl ⟨⟨k, h⟩, rfl⟩
  · exact Or.inr ⟨⟨k - (m + 1), by omega⟩, Fin.ext (by simp [right]; omega)⟩

/-- The join of a monotone map with the identity of `⦋n⦌`, on vertices. -/
def joinFun {a b : SimplexCategory} (f : a ⟶ b) (k : Fin (a.len + n + 1 + 1)) :
    Fin (b.len + n + 1 + 1) :=
  if h : (k : ℕ) < a.len + 1 then left (f.toOrderHom ⟨k, h⟩)
  else right ⟨k - (a.len + 1), by omega⟩

theorem joinFun_left {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    joinFun (n := n) f (left i) = left (f.toOrderHom i) :=
  dif_pos i.isLt

theorem joinFun_right {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (n + 1)) :
    joinFun f (right j) = right j := by
  rw [joinFun, dif_neg (by simp [right])]
  exact congrArg right (Fin.ext (by simp [right]))

variable (n) in
/-- The join of a monotone map with the identity of `⦋n⦌`. -/
def joinMap {a b : SimplexCategory} (f : a ⟶ b) : joinObj n a ⟶ joinObj n b :=
  SimplexCategory.Hom.mk ⟨joinFun f, fun x y h ↦ by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) x <;>
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := n) y
    · rw [joinFun_left, joinFun_left]
      exact left_le_left (f.toOrderHom.monotone h)
    · rw [joinFun_left, joinFun_right]
      exact left_le_right _ _
    · exact absurd (le_antisymm h (left_le_right _ _)) (left_ne_right _ _).symm
    · rw [joinFun_right, joinFun_right]
      refine right_le_right ?_
      rw [Fin.le_def] at h ⊢
      simp only [right] at h
      omega⟩

theorem hom_ext {a b : SimplexCategory} {f g : a ⟶ b}
    (h : ∀ i, f.toOrderHom i = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

theorem joinMap_id (a : SimplexCategory) : joinMap n (𝟙 a) = 𝟙 (joinObj n a) :=
  hom_ext fun k ↦ by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) k
    exacts [joinFun_left _ i, joinFun_right _ i]

theorem joinMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    joinMap n (f ≫ g) = joinMap n f ≫ joinMap n g :=
  hom_ext fun k ↦ by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) k
    · exact (joinFun_left _ i).trans ((congrArg (joinFun g) (joinFun_left f i)).trans
        (joinFun_left g _)).symm
    · exact (joinFun_right _ i).trans ((congrArg (joinFun g) (joinFun_right f i)).trans
        (joinFun_right g i)).symm

variable (n) in
/-- Joining with `⦋n⦌` on the right. -/
def joinFunctor : SimplexCategory ⥤ SimplexCategory where
  obj := joinObj n
  map f := joinMap n f
  map_id := joinMap_id
  map_comp := joinMap_comp

variable (n) in
/-- The inclusion of the left part. -/
def leftIncl (a : SimplexCategory) : a ⟶ joinObj n a :=
  SimplexCategory.Hom.mk ⟨left, fun _ _ h ↦ left_le_left h⟩

variable (n) in
/-- The inclusion of the right part. -/
def rightIncl (a : SimplexCategory) : ⦋n⦌ ⟶ joinObj n a :=
  SimplexCategory.Hom.mk ⟨right, fun _ _ h ↦ right_le_right h⟩

theorem leftIncl_comp {a b : SimplexCategory} (f : a ⟶ b) :
    leftIncl n a ≫ joinMap n f = f ≫ leftIncl n b :=
  hom_ext fun i ↦ joinFun_left f i

theorem rightIncl_comp {a b : SimplexCategory} (f : a ⟶ b) :
    rightIncl n a ≫ joinMap n f = rightIncl n b :=
  hom_ext fun i ↦ joinFun_right f i

/-- The collapse of the cylinder: where `t` is `0` the vertex itself on the left, where it is `1`
the value of `s` on the right. -/
def collapse {a : SimplexCategory} (s : a ⟶ ⦋n⦌) (t : a ⟶ ⦋1⦌) : a ⟶ joinObj n a :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ if t.toOrderHom i = 0 then left i else right (s.toOrderHom i), fun i j h ↦ by
      dsimp only
      split_ifs with hi hj hj
      · exact left_le_left h
      · exact left_le_right _ _
      · exact absurd (le_antisymm (hj ▸ t.toOrderHom.monotone h) (Fin.zero_le _)) hi
      · exact right_le_right (s.toOrderHom.monotone h)⟩

theorem collapse_naturality {a b : SimplexCategory} (f : a ⟶ b) (s : b ⟶ ⦋n⦌) (t : b ⟶ ⦋1⦌) :
    collapse (f ≫ s) (f ≫ t) ≫ joinMap n f = f ≫ collapse s t :=
  hom_ext fun i ↦ by
    show joinFun f (if t.toOrderHom (f.toOrderHom i) = 0 then left i
        else right (s.toOrderHom (f.toOrderHom i))) =
      if t.toOrderHom (f.toOrderHom i) = 0 then left (f.toOrderHom i)
        else right (s.toOrderHom (f.toOrderHom i))
    split_ifs
    exacts [joinFun_left f i, joinFun_right f _]

theorem collapse_zero {a : SimplexCategory} (s : a ⟶ ⦋n⦌) :
    collapse s (SimplexCategory.const a ⦋1⦌ 0) = leftIncl n a :=
  hom_ext fun i ↦ by
    show (if (0 : Fin 2) = 0 then left i else right (s.toOrderHom i)) = left i
    exact if_pos rfl

theorem collapse_one {a : SimplexCategory} (s : a ⟶ ⦋n⦌) :
    collapse s (SimplexCategory.const a ⦋1⦌ 1) = s ≫ rightIncl n a :=
  hom_ext fun i ↦ by
    show (if (1 : Fin 2) = 0 then left i else right (s.toOrderHom i)) = right (s.toOrderHom i)
    exact if_neg (by decide)

end Canon.RelativeJoin
