import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.PointedMorita.DisjointIntervals
import Mathlib.Data.EReal.Basic

/-!
# The category of disjoint covers

A cover of the coordinate axes of `ℝⁿ` consists of a multi-index `K` of length `n + 1 + m` and, in
every direction `d < n`, of `K d + 1` disjoint open intervals in increasing order. A map of covers
takes each interval of the target into an interval of the source, along a map of multi-indices in
the other direction. The covers over a multi-index, and the lifts of a map of multi-indices with a
given source, are ordered sets with weakly contractible nerves. So a diagram of simplicial sets on
multi-indices is determined by its restriction to covers, up to natural weak equivalence.

## Main definitions

* `PointedMorita.Cover`: the covers, with their maps.
* `PointedMorita.Cover.toIndex`: the multi-index of a cover.

## Main results

* `PointedMorita.Cover.hasContractibleLifts_toIndex`
-/

open CategoryTheory HigherCat Opposite

namespace PointedMorita

variable {n m : ℕ}

/-- A *cover* of the coordinate axes of `ℝⁿ`: a multi-index of length `n + 1 + m` and, in every
direction `d < n`, a system of disjoint open intervals in increasing order, one more than the entry
`d` of the multi-index. The ends of the intervals may be infinite. -/
structure Cover (n m : ℕ) where
  /-- The multi-index. -/
  index : Fin (n + 1 + m) → SimplexCategory
  /-- The left and right ends of the intervals. -/
  ends : ∀ d : Fin n, Fin ((index (Fin.castAdd m d.castSucc)).len + 1) → ERealᵒᵈ × EReal
  /-- The intervals are disjoint and increase. -/
  isDisjointSystem : ∀ d, IsDisjointSystem (ends d)

namespace Cover

/-- A map from a cover `R` to a cover `R'` is a map `α` from the multi-index of `R'` to that of `R`
such that the interval `j` of `R'` lies in the interval `α j` of `R`. -/
instance : SmallCategory (Cover n m) where
  Hom R R' := {α : R'.index ⟶ R.index // ∀ d j, R'.ends d j ≤ R.ends d ((α _).toOrderHom j)}
  id R := ⟨𝟙 _, fun _ _ => le_rfl⟩
  comp f g := ⟨g.1 ≫ f.1, fun _ _ => (g.2 _ _).trans (f.2 _ _)⟩

variable (n m) in
/-- The multi-index of a cover. -/
def toIndex : Cover n m ⥤ (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ where
  obj R := op R.index
  map f := f.1.op

/-- The functor from covers to multi-indices has contractible lifts. -/
theorem hasContractibleLifts_toIndex : HasContractibleLifts (toIndex n m) := by
  intro K
  let k (d : Fin n) : ℕ := (K.unop (Fin.castAdd m d.castSucc)).len
  let P := {S : ∀ d, Fin (k d + 1) → ERealᵒᵈ × EReal // ∀ d, IsDisjointSystem (S d)}
  let c (S : P) : Cover n m := ⟨K.unop, S.1, S.2⟩
  let Φ : Pᵒᵖ ⥤ CostructuredArrow (toIndex n m) K :=
    { obj := fun S => CostructuredArrow.mk (Y := c S.unop) (𝟙 K : (toIndex n m).obj (c S.unop) ⟶ K)
      map := fun {S S'} f => CostructuredArrow.homMk
        (⟨𝟙 _, fun d j => leOfHom f.unop d j⟩ : c S.unop ⟶ c S'.unop) (Category.comp_id _)
      map_id := fun _ => rfl
      map_comp := fun _ _ => CostructuredArrow.hom_ext _ _ (Subtype.ext (Category.comp_id _).symm) }
  have key (R : ∀ d, Fin (k d + 1) → ERealᵒᵈ × EReal)
      (h₁ : ∀ d, Monotone fun j => (R d j).1.ofDual) (h₂ : ∀ d, Monotone fun j => (R d j).2)
      (hR : ∀ d j, (R d j).1.ofDual < (R d j).2) : HasContractibleNerve {S : P // S.1 ≤ R} :=
    .of_galoisConnection (l := fun S : ∀ d, {S // IsDisjointSystem S ∧ S ≤ R d} =>
        ⟨⟨fun d => (S d).1, fun d => (S d).2.1⟩, fun d => (S d).2.2⟩)
      (r := fun S d => ⟨S.1.1 d, S.1.2 d, S.2 d⟩) (fun _ _ => Iff.rfl)
      (.pi fun d => hasContractibleNerve_disjointSystems (h₁ d) (h₂ d) (hR d))
  refine ⟨Pᵒᵖ, inferInstance, Φ, fun _ => (inferInstance : IsIso (𝟙 K)), ?_, fun X => ?_⟩
  · exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_op (A := P)
      (HasContractibleNerve.of_galoisConnection (l := fun S : {S : P // S.1 ≤ ⊤} => S.1)
        (r := fun S => ⟨S, le_top⟩) (fun _ _ => Iff.rfl)
          (key ⊤ (fun _ => monotone_const) (fun _ => monotone_const) fun _ _ => bot_lt_top))
  · let β : K.unop ⟶ X.left.index := X.hom.unop
    let R : ∀ d, Fin (k d + 1) → ERealᵒᵈ × EReal :=
      fun d j => X.left.ends d ((β _).toOrderHom j)
    have hR := key R (fun d j k h => (X.left.isDisjointSystem d).monotone_left
        ((β _).toOrderHom.monotone h)) (fun d j k h => (X.left.isDisjointSystem d).monotone_right
          ((β _).toOrderHom.monotone h)) fun d j => (X.left.isDisjointSystem d).1 _
    have hα (a : StructuredArrow X Φ) : a.hom.left.1 = β :=
      Quiver.Hom.op_inj ((Category.comp_id _).symm.trans (CostructuredArrow.w a.hom))
    let G : StructuredArrow X Φ ⥤ {S : P // S.1 ≤ R}ᵒᵖ :=
      { obj := fun a => op ⟨a.right.unop, fun d j => by
          have := a.hom.left.2 d j
          rwa [hα a] at this⟩
        map := fun f => (homOfLE (leOfHom f.right.unop)).op }
    have : G.Faithful := ⟨fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    have : G.Full := ⟨fun {a b} f => ⟨StructuredArrow.homMk (homOfLE (leOfHom f.unop)).op
      (CostructuredArrow.hom_ext _ _ (Subtype.ext
        ((Category.id_comp _).trans ((hα a).trans (hα b).symm)))), Subsingleton.elim _ _⟩⟩
    have : G.EssSurj := ⟨fun S => ⟨StructuredArrow.mk (Y := op S.unop.1)
      (CostructuredArrow.homMk ⟨β, S.unop.2⟩ (Category.comp_id _)), ⟨Iso.refl _⟩⟩⟩
    have : G.IsEquivalence := { }
    exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence G.asEquivalence
      (FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_op hR)

end Cover

end PointedMorita
