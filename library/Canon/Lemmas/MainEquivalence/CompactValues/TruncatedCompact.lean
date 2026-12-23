import Canon.Lemmas.CategoryTheory.Triangulated.CompactElements
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Maps that factor through truncated compact objects

Let `F` be an exact functor that preserves coproducts on a compactly generated triangulated
category with a t-structure, and `X` an object of degrees at least `b`.  Then a map to `F X` from
an object that compact objects approximate up to low degrees factors through `F` of the truncation
of a compact object.

## Main results

* `factorsThrough_of_truncGE`.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick Opposite

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  {ι : Type w} {G : ι → C} (s : TStructure C) (t : TStructure D)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)

include hG hgen in
/-- **Maps to the value of an object of degrees at least `b`** factor through the value of the
truncation of a compact object, if compact objects approximate their source. -/
theorem factorsThrough_of_truncGE (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {S R : ObjectProperty D} {a b : ℤ}
    (hS : ∀ M, S M → ∃ (P N : D) (p : P ⟶ M) (q : M ⟶ N) (δ : N ⟶ P⟦(1 : ℤ)⟧),
      Triangle.mk p q δ ∈ distTriang D ∧ factorsFiniteSums.{w} D P ∧ t.le a N)
    (hF : ∀ X, s.ge b X → t.ge (a + 2) (F.obj X))
    (hR : ∀ K, factorsFiniteSums.{w} C K → R (F.obj ((s.truncGE b).obj K)))
    {X : C} (hX : s.ge b X) : factorsThrough S R (F.obj X) := by
  intro M hM f
  obtain ⟨P, N, p, q, δ, hT, hP, hN⟩ := hS M hM
  have hN' : t.IsLE N a := ⟨hN⟩
  have hX' : s.IsGE X b := ⟨hX⟩
  have hge (Y : C) [hY : s.IsGE Y b] : t.IsGE (F.obj Y) (a + 2) := ⟨hF Y hY.ge⟩
  have hfin (J : Type w) (W : J → C) (x : P ⟶ F.obj (∐ W)) :
      ∃ s : Finset J, x = ∑ i ∈ s, x ≫ F.map (sigmaProj W i ≫ Sigma.ι W i) := by
    obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict F W hP x
    refine ⟨s, hs.symm.trans ?_⟩
    rw [sigmaRestrict, F.map_sum, Preadditive.comp_sum]
  obtain ⟨K, hK, g, z, hz⟩ : ∃ K, factorsFiniteSums.{w} C K ∧
      ∃ (g : K ⟶ X) (z : P ⟶ F.obj K), z ≫ F.map g = p ≫ f :=
    exists_compact_element (h := F ⋙ preadditiveCoyoneda.obj (op P)) hfin G hG hgen X (p ≫ f)
  obtain ⟨g', rfl⟩ : ∃ g' : (s.truncGE b).obj K ⟶ X, g = (s.truncGEπ b).app K ≫ g' :=
    Triangle.yoneda_exact₂ _ (s.triangleLTGE_distinguished b K) g (s.zero _ (b - 1) b)
  have hT' := hge ((s.truncGE b).obj K)
  obtain ⟨f', hf'⟩ : ∃ f' : M ⟶ F.obj ((s.truncGE b).obj K),
      z ≫ F.map ((s.truncGEπ b).app K) = p ≫ f' := by
    have hN₁ : t.IsLE (N⟦(-1 : ℤ)⟧) (a + 1) := t.isLE_shift N a (-1) (a + 1)
    exact Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _
      (t.zero (X := N⟦(-1 : ℤ)⟧) _ (a + 1) (a + 2))
  obtain ⟨r, hr⟩ : ∃ r : N ⟶ F.obj X, f' ≫ F.map g' - f = q ≫ r :=
    Triangle.yoneda_exact₂ _ hT (f' ≫ F.map g' - f) (by
      change p ≫ (f' ≫ F.map g' - f) = 0
      rw [Preadditive.comp_sub, ← Category.assoc, ← hf', Category.assoc, ← F.map_comp, hz,
        sub_self])
  have hX'' := hge X
  refine ⟨_, f', F.map g', hR K hK, sub_eq_zero.1 ?_⟩
  rw [hr, t.zero r a (a + 2), comp_zero]

end SatakeTheory.MainEquivalence
