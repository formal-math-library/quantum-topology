/-
General facts about presentations of planar algebras on labelled tangles.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.WordMoves
import Canon.Lemmas.PlanarAlgebra.PresentedWords

/-!
# Presentations: surrounding by annular tangles is well defined

The value of a presentation on a tangle surrounded by an annular tangle depends only on the
value on the tangle.  Closing the last string around the right and closing the first string
around the left behind a new first string are such operations.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u}

/-- Closing the first string around the left behind a new first string is the action of an
annular tangle: the hole, two strings to the right, between a cap and a cup. -/
theorem AnnularTangle.exists_act_eq_capLeft (k : ℕ) :
    ∃ A : AnnularTangle L (k + 1) (k + 1), ∀ X, A.act X = TangleB.capLeft X := by
  have hv : Valid (L := Holed L) false (k + 1)
      [Slice.cap 1, (2, Sum.inr ⟨k + 1, none⟩), Slice.cup 1] (k + 1) ∧
      holes (L := L) [Slice.cap 1, (2, Sum.inr ⟨k + 1, none⟩), Slice.cup 1] = [k + 1] := by
    refine ⟨⟨?_, ⟨?_, rfl⟩, ?_, ?_⟩, rfl⟩
    · show 1 ≤ k + 1
      omega
    · show 2 + (k + 1) ≤ k + 1 - 0 + 2
      omega
    · show 1 + 2 ≤ k + 1 - 0 + 2 - (k + 1) + (k + 1)
      omega
    · show k + 1 - 0 + 2 - (k + 1) + (k + 1) - 2 + 0 = k + 1
      omega
  refine ⟨AnnularTangle.ofWord _ hv, ?_⟩
  rintro ⟨x⟩
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show fill x.1 [Slice.cap 1, (2, Sum.inr ⟨k + 1, none⟩), Slice.cup 1] =
    Slice.cap 1 :: (x.1.map (Slice.shift 2) ++ [Slice.cup 1])
  simp [fill, Slice.fill, Slice.cap, Slice.cup]

/-- Closing the last string commutes with multiplication on the top by a tangle with an added
string. -/
theorem TangleB.closeRight_addStrand_mul {s : Bool} {k : ℕ} (U : TangleB L s k k)
    (T : TangleB L s (k + 1) (k + 1)) : (U.addStrand * T).closeRight = U * T.closeRight := by
  obtain ⟨u, hu, rfl⟩ := U.exists_ofWord
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  have h₁ : Valid s k (Slice.cap k :: (u ++ t ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k, ((hu.add_right 1).append ht |>.add_right 1).append
      ⟨Nat.le_refl (k + 2), rfl⟩⟩
  have h₂ : Valid s k (u ++ Slice.cap k :: (t ++ [Slice.cup k])) k :=
    hu.append ⟨Nat.le_refl k, (ht.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩⟩
  have e₁ : u ++ Slice.cap k :: (t ++ [Slice.cup k])
      = [] ++ (u ++ [(Slice.cap 0 : Slice L)].map (Slice.shift k)) ++ (t ++ [Slice.cup k]) := by
    simp [Slice.shift, Slice.cap]
  have e₂ : [] ++ ([(Slice.cap 0 : Slice L)].map (Slice.shift k) ++ u) ++ (t ++ [Slice.cup k])
      = Slice.cap k :: (u ++ t ++ [Slice.cup k]) := by
    simp [Slice.shift, Slice.cap]
  have key := IsotopicB.block_up_list (s := s) (a := k) (b := k) u hu [Slice.cap 0] []
    (t ++ [Slice.cup k])
  rw [← e₁, e₂] at key
  exact ((key h₂).ofWord_eq h₂ h₁).symm

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

namespace Presentation

/-- Surrounding by an annular tangle is well defined on the presented algebra: combinations of
tangles with the same image have the same image after they are surrounded. -/
theorem toFun_mapDomain_act_congr (Φ : Presentation K L P incl) {j k : ℕ}
    (A : AnnularTangle L j k) {x y : MonoidAlgebra K (TangleB L false j j)}
    (h : Φ.toFun j x = Φ.toFun j y) :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act x) = Φ.toFun k (MonoidAlgebra.mapDomain A.act y) := by
  have h0 : Φ.toFun j (x + -y) = 0 := by rw [map_add, map_neg, h, add_neg_cancel]
  have h1 := Φ.annular j k A (x + -y) h0
  have e : MonoidAlgebra.mapDomain A.act x =
      MonoidAlgebra.mapDomain A.act (x + -y) + MonoidAlgebra.mapDomain A.act y := by
    rw [← MonoidAlgebra.mapDomain_add, add_assoc, neg_add_cancel, add_zero]
  rw [e, map_add, h1, zero_add]

/-- Tangles with the same image have the same image after they are surrounded by an annular
tangle. -/
theorem toFun_act_congr (Φ : Presentation K L P incl) {j k : ℕ} (A : AnnularTangle L j k)
    {T T' : TangleB L false j j}
    (h : Φ.toFun j (MonoidAlgebra.of K _ T) = Φ.toFun j (MonoidAlgebra.of K _ T')) :
    Φ.toFun k (MonoidAlgebra.of K _ (A.act T)) = Φ.toFun k (MonoidAlgebra.of K _ (A.act T')) := by
  have h' := Φ.toFun_mapDomain_act_congr A h
  simpa [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] using h'

/-- Tangles with the same image have the same image after their last string is closed around
the right. -/
theorem toFun_closeRight_congr (Φ : Presentation K L P incl) {k : ℕ}
    {T T' : TangleB L false (k + 1) (k + 1)}
    (h : Φ.toFun (k + 1) (MonoidAlgebra.of K _ T) = Φ.toFun (k + 1) (MonoidAlgebra.of K _ T')) :
    Φ.toFun k (MonoidAlgebra.of K _ T.closeRight) =
      Φ.toFun k (MonoidAlgebra.of K _ T'.closeRight) := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closeRight (L := L) k
  rw [← hA, ← hA]
  exact Φ.toFun_act_congr A h

/-- Tangles with the same image have the same image after their first string is closed around
the left behind a new first string. -/
theorem toFun_capLeft_congr (Φ : Presentation K L P incl) {k : ℕ}
    {T T' : TangleB L false (k + 1) (k + 1)}
    (h : Φ.toFun (k + 1) (MonoidAlgebra.of K _ T) = Φ.toFun (k + 1) (MonoidAlgebra.of K _ T')) :
    Φ.toFun (k + 1) (MonoidAlgebra.of K _ T.capLeft) =
      Φ.toFun (k + 1) (MonoidAlgebra.of K _ T'.capLeft) := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_capLeft (L := L) k
  rw [← hA, ← hA]
  exact Φ.toFun_act_congr A h

/-- The presenting map is multiplicative on tangles. -/
theorem toFun_of_mul (Φ : Presentation K L P incl) {k : ℕ} (T T' : TangleB L false k k) :
    Φ.toFun k (MonoidAlgebra.of K _ (T * T')) =
      Φ.toFun k (MonoidAlgebra.of K _ T) * Φ.toFun k (MonoidAlgebra.of K _ T') := by
  rw [map_mul (MonoidAlgebra.of K (TangleB L false k k)), map_mul]

/-- The presenting map takes the identity tangle to the unit. -/
theorem toFun_of_one (Φ : Presentation K L P incl) (k : ℕ) :
    Φ.toFun k (MonoidAlgebra.of K _ (1 : TangleB L false k k)) = 1 := by
  rw [map_one (MonoidAlgebra.of K (TangleB L false k k)), map_one]

end Presentation

end PlanarAlgebraB
