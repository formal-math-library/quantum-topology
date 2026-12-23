/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PairData.ChartClasses

/-!
# Products of classes as inverse images along the projections

The product of two classes out of the functions of the point is the inverse image of the first along
the first projection, followed by the second, and the inverse image of the second along the second
projection, followed by the first, up to signs.

## Main results

* `SatakeTheory.exists_pointBox_fst`, `SatakeTheory.exists_pointBox_snd`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake Finset

namespace SatakeTheory

section Signs

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {A B : C}

/-- A family with the signs of its degrees. -/
def gradedSign (x : ∀ n, Ext.{w} A B n) : ∀ n, Ext.{w} A B n := fun n => (-1 : ℤ) ^ n • x n

/-- The part of a family in the degrees of a parity. -/
def gradedParity (e : Prop) [Decidable e] (x : ∀ n, Ext.{w} A B n) : ∀ n, Ext.{w} A B n :=
  fun n => if Even n ↔ e then x n else 0

theorem gradedParity_add (x : ∀ n, Ext.{w} A B n) :
    gradedParity True x + gradedParity False x = x := by
  funext n
  by_cases hn : Even n <;> simp [gradedParity, hn]

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasExt.{w} C₁] [EnoughInjectives C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasExt.{w} C₂] [EnoughInjectives C₂] (F : C₁ ⥤ C₂ ⥤ C)
  [∀ X, (F.obj X).Additive] [∀ X, PreservesFiniteLimits (F.obj X)]
  [∀ X, PreservesFiniteColimits (F.obj X)] [∀ Y, (F.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (F.flip.obj Y)] [∀ Y, PreservesFiniteColimits (F.flip.obj Y)]

/-- Families in the two variables commute up to signs when one of them is odd. -/
theorem gradedMap_interchange_of_odd {X X' : C₁} {Y Y' : C₂} {x : ∀ i, Ext.{w} X X' i}
    (hx : ∀ n, Even n → x n = 0) (y : ∀ j, Ext.{w} Y Y' j) :
    gradedComp (gradedMap (F.flip.obj Y) x) (gradedMap (F.obj X') y) =
      gradedComp (gradedMap (F.obj X) (gradedSign y)) (gradedMap (F.flip.obj Y') x) := by
  funext n
  rw [gradedComp_eq, gradedComp_eq]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => by simpa [add_comm] using hp)
    (fun p hp => by simpa [add_comm] using hp) (fun _ _ => rfl) (fun _ _ => rfl) fun p hp => ?_
  rcases p with ⟨i, j⟩
  have hij : i + j = n := mem_antidiagonal.1 hp
  simp only [compIn, gradedMap, Prod.fst_swap, Prod.snd_swap, dif_pos hij,
    dif_pos ((add_comm j i).trans hij)]
  by_cases hi : Even i
  · simp [hx i hi]
  · have h₁ : ((-1 : ℤ) ^ (i * j)) = (-1) ^ j := by
      rw [pow_mul, Odd.neg_one_pow (Nat.not_even_iff_odd.1 hi)]
    have h₂ : (gradedSign y j).mapExactFunctor (F.obj X) =
        (-1 : ℤ) ^ j • (y j).mapExactFunctor (F.obj X) :=
      map_zsmul ((F.obj X).mapExtAddHom Y Y' j) _ _
    rw [ExtExternal.interchange F hij (x i) (y j), h₁, h₂, ExtExternal.zsmul_comp]

end Signs

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} {N : AssociatorSystem E} (U : PointProducts N)
  {J A : V}

/-- A class of the first factor, times the functions of the second, is its inverse image. -/
theorem exists_gradedPre_iota_fst {p : (E.tensor.obj J).obj A ⟶ J} (h : FstUnitAlong U p)
    (B : M J) :
    ∃ κ : (Φ.pull p).obj B ⟶ ((E.ext J A).obj B).obj ((Φ.pull (U.terminal.from A)).obj U.O),
      ∀ {K : M ((E.tensor.obj J).obj A)}
        (l : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from J)).obj U.O) B n)
        (ψ : ∀ n, Ext.{w} (((E.ext J A).obj B).obj ((Φ.pull (U.terminal.from A)).obj U.O)) K n),
        gradedPre (U.iota J A) (gradedComp (gradedMap ((E.ext J A).flip.obj _) l) ψ) =
          Φ.actClasses U.O p (U.terminal.from J) (U.terminal.from _) (U.terminal.hom_ext _ _)
            (gradedPre κ ψ) l := by
  obtain ⟨kap, hkap⟩ := h
  refine ⟨kap.hom.app B, fun {K} l ψ => ?_⟩
  change _ = gradedComp (gradedPre _ (gradedMap (Φ.pull p) l)) (gradedPre _ ψ)
  rw [← hkap, ← gradedPre_gradedPre, gradedPre_gradedComp, ← gradedPost_gradedComp,
    gradedMap_naturality kap.hom l, gradedPre_gradedComp]

/-- A class of the second factor, times the functions of the first, is its inverse image. -/
theorem exists_gradedPre_iota_snd {p : (E.tensor.obj J).obj A ⟶ A} (h : SndUnitAlong U p)
    (B : M A) :
    ∃ κ : (Φ.pull p).obj B ⟶ ((E.ext J A).obj ((Φ.pull (U.terminal.from J)).obj U.O)).obj B,
      ∀ {K : M ((E.tensor.obj J).obj A)}
        (v : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n)
        (ψ : ∀ n, Ext.{w} (((E.ext J A).obj ((Φ.pull (U.terminal.from J)).obj U.O)).obj B) K n),
        gradedPre (U.iota J A) (gradedComp (gradedMap ((E.ext J A).obj _) v) ψ) =
          Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _) (U.terminal.hom_ext _ _)
            (gradedPre κ ψ) v := by
  obtain ⟨lam, hlam⟩ := h
  refine ⟨lam.hom.app B, fun {K} v ψ => ?_⟩
  change _ = gradedComp (gradedPre _ (gradedMap (Φ.pull p) v)) (gradedPre _ ψ)
  rw [← hlam, ← gradedPre_gradedPre, gradedPre_gradedComp, ← gradedPost_gradedComp,
    gradedMap_naturality lam.hom v, gradedPre_gradedComp]

/-- **The product of two classes is an inverse image of the first.** -/
theorem exists_pointBox_fst {p : (E.tensor.obj J).obj A ⟶ J} (h : FstUnitAlong U p) (B : M J)
    {B' : M A} (v : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B' n) :
    ∃ ψ : ∀ n, Ext.{w} ((Φ.pull p).obj B) (((E.ext J A).obj B).obj B') n,
      ∀ l : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from J)).obj U.O) B n,
        E.pointBox (U.iota J A) l v =
          Φ.actClasses U.O p (U.terminal.from J) (U.terminal.from _) (U.terminal.hom_ext _ _) ψ l :=
  (exists_gradedPre_iota_fst U h B).elim fun κ hκ =>
    ⟨gradedPre κ (gradedMap ((E.ext J A).obj B) v), fun l => hκ l _⟩

/-- **The product of two classes is an inverse image of the second**, up to signs. -/
theorem exists_pointBox_snd {p : (E.tensor.obj J).obj A ⟶ A} (h : SndUnitAlong U p) {B : M J}
    (B' : M A) (l : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from J)).obj U.O) B n) :
    ∃ ψ ψ' : ∀ n, Ext.{w} ((Φ.pull p).obj B') (((E.ext J A).obj B).obj B') n,
      ∀ v : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B' n,
        E.pointBox (U.iota J A) l v =
          Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _) (U.terminal.hom_ext _ _) ψ v +
            Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _) (U.terminal.hom_ext _ _) ψ'
              (gradedSign v) := by
  obtain ⟨κ, hκ⟩ := exists_gradedPre_iota_snd U h B'
  refine ⟨gradedPre κ (gradedMap ((E.ext J A).flip.obj B') (gradedParity True l)),
    gradedPre κ (gradedMap ((E.ext J A).flip.obj B') (gradedParity False l)), fun v => ?_⟩
  have h₀ : IsEven (gradedParity True l) := fun n hn => by
    simp [gradedParity, Nat.not_even_iff_odd.2 hn]
  have h₁ : ∀ n, Even n → gradedParity False l n = 0 := fun n hn => by simp [gradedParity, hn]
  rw [← hκ, ← hκ, ← gradedMap_interchange (E.ext J A) (Or.inl h₀),
    ← gradedMap_interchange_of_odd (E.ext J A) h₁, ← gradedPre_add, ← add_gradedComp,
    ← gradedMap_add, gradedParity_add]
  rfl

end SatakeTheory

end
