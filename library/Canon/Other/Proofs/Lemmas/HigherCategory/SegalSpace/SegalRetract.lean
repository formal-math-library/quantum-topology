import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract

/-!
# Retracts of Segal spaces up to weak equivalence

When maps to and back from a homotopy pullback square compose to weak equivalences at each of the
four corners, the square is a homotopy pullback. So a simplicial space with Kan levels which has
maps to and back from a Segal space composing to a levelwise weak equivalence is a Segal space,
and the same holds for the Segal maps of diagrams over finite pointed sets.

## Main results

* `Canon.SimplicialSpace.IsSegalSpace.of_weakRetract`
* `Canon.GammaSpace.isWeakEquivalence_segalMap_of_weakRetract`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace Canon

variable {W X Y Z W' X' Y' Z' : SSet.{0}} [SSet.KanComplex Z] [SSet.KanComplex Z'] {f : X ⟶ Z}
  {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The map to the homotopy fibre product is natural in the square. -/
theorem homotopyFiberProduct.lift_natural {p : W ⟶ X} {q : W ⟶ Y} {p' : W' ⟶ X'} {q' : W' ⟶ Y'}
    {w : p ≫ f = q ≫ g} {w' : p' ≫ f' = q' ≫ g'} {d : W ⟶ W'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    {c : Z ⟶ Z'} (wp : p ≫ a = d ≫ p') (wq : q ≫ b = d ≫ q') (w₁ : f ≫ c = a ≫ f')
    (w₂ : g ≫ c = b ≫ g') :
    homotopyFiberProduct.lift p q w ≫ hofibMap w₁ w₂ =
      d ≫ homotopyFiberProduct.lift p' q' w' := by
  rw [homotopyFiberProduct.lift_hofibMap, homotopyFiberProduct.comp_lift]
  exact homotopyFiberProduct.lift_congr wp wq

/-- A square with maps to and back from a homotopy pullback square composing to weak equivalences
at the corners is a homotopy pullback square. -/
theorem IsHomotopyPullback.of_weakRetract [SSet.KanComplex X] [SSet.KanComplex Y]
    {p : W ⟶ X} {q : W ⟶ Y} {p' : W' ⟶ X'} {q' : W' ⟶ Y'} {w : p ≫ f = q ≫ g}
    {w' : p' ≫ f' = q' ≫ g'} {iW : W ⟶ W'} {rW : W' ⟶ W} {iX : X ⟶ X'} {rX : X' ⟶ X}
    {iY : Y ⟶ Y'} {rY : Y' ⟶ Y} {iZ : Z ⟶ Z'} {rZ : Z' ⟶ Z}
    (hp : p ≫ iX = iW ≫ p') (hp' : p' ≫ rX = rW ≫ p) (hq : q ≫ iY = iW ≫ q')
    (hq' : q' ≫ rY = rW ≫ q) (hf : f ≫ iZ = iX ≫ f') (hf' : f' ≫ rZ = rX ≫ f)
    (hg : g ≫ iZ = iY ≫ g') (hg' : g' ≫ rZ = rY ≫ g) (hW : IsWeakEquivalence (iW ≫ rW))
    (hX : IsWeakEquivalence (iX ≫ rX)) (hY : IsWeakEquivalence (iY ≫ rY))
    (hZ : IsWeakEquivalence (iZ ≫ rZ)) (h : IsHomotopyPullback p' q' w') :
    IsHomotopyPullback p q w := by
  have v₁ : f ≫ iZ ≫ rZ = (iX ≫ rX) ≫ f := by
    rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc]
  have v₂ : g ≫ iZ ≫ rZ = (iY ≫ rY) ≫ g := by
    rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc]
  refine IsWeakEquivalence.of_weakRetract (i := iW) (r := rW) (i' := hofibMap hf hg)
    (r' := hofibMap hf' hg') hW ?_ (homotopyFiberProduct.lift_natural hp hq hf hg).symm
    (homotopyFiberProduct.lift_natural hp' hq' hf' hg').symm h
  rw [hofibMap_comp hf hg hf' hg']
  exact isWeakEquivalence_hofibMap v₁ v₂ hX hY hZ

/-- A simplicial space with Kan levels with maps to and back from a Segal space composing to a
levelwise weak equivalence is a Segal space. -/
theorem SimplicialSpace.IsSegalSpace.of_weakRetract {S T : SimplicialSpace.{0}} (i : S ⟶ T)
    (r : T ⟶ S) (hir : IsLevelwiseWeakEquivalence (i ≫ r)) (hS : ∀ a, SSet.KanComplex (S.obj a))
    (hT : T.IsSegalSpace) : S.IsSegalSpace := by
  refine ⟨hS, fun m l ↦ ?_⟩
  have := hT.isKan (op ⦋0⦌)
  have := hS (op ⦋0⦌)
  have := hS (op ⦋m⦌)
  have := hS (op ⦋l⦌)
  exact IsHomotopyPullback.of_weakRetract (i.naturality _) (r.naturality _) (i.naturality _)
    (r.naturality _) (i.naturality _) (r.naturality _) (i.naturality _) (r.naturality _) (hir _)
    (hir _) (hir _) (hir _) (hT.segal m l)

omit [SSet.KanComplex Z] [SSet.KanComplex Z'] in
/-- A Segal map is a weak equivalence when maps to and back from another Segal map which is one,
commuting with the projections, compose to weak equivalences. -/
theorem GammaSpace.isWeakEquivalence_segalMap_of_weakRetract {n n' : ℕ} {A : GammaSpace.{0} n}
    {B : GammaSpace.{0} n'} {m : ℕ} {k : (MultiSimplex n)ᵒᵖ} {k' : (MultiSimplex n')ᵒᵖ}
    {i : (A.level m).obj k ⟶ (B.level m).obj k'} {r : (B.level m).obj k' ⟶ (A.level m).obj k}
    {i₁ : (A.level 1).obj k ⟶ (B.level 1).obj k'} {r₁ : (B.level 1).obj k' ⟶ (A.level 1).obj k}
    (hi : ∀ β, (A.levelMap (SegalGamma.proj m β)).app k ≫ i₁ =
      i ≫ (B.levelMap (SegalGamma.proj m β)).app k')
    (hr : ∀ β, (B.levelMap (SegalGamma.proj m β)).app k' ≫ r₁ =
      r ≫ (A.levelMap (SegalGamma.proj m β)).app k)
    (hir : IsWeakEquivalence (i ≫ r)) (hir₁ : IsWeakEquivalence (i₁ ≫ r₁))
    (h : IsWeakEquivalence (B.segalMap m k')) : IsWeakEquivalence (A.segalMap m k) := by
  refine IsWeakEquivalence.of_weakRetract (i' := Limits.Pi.map fun _ ↦ i₁)
    (r' := Limits.Pi.map fun _ ↦ r₁) hir ?_ ?_ ?_ h
  · rw [Limits.Pi.map_comp_map]
    exact isWeakEquivalence_piMap _ fun _ ↦ hir₁
  all_goals
    refine Pi.hom_ext _ _ fun β ↦ ?_
    simp [GammaSpace.segalMap, hi, hr]

end Canon
