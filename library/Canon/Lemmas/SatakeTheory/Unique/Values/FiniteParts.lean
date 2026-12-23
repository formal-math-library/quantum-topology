import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Homology of coproducts is seen on finite parts

Let `H` be a homological functor to abelian groups whose elements at coproducts are supported on
finitely many summands.  A map from a coproduct to an object `B` has a cone on which `H` vanishes as
soon as this is true of its restrictions to arbitrarily large finite parts.

## Main results

* `SatakeTheory.isZero_map_shift_of_finiteParts`.
-/

universe w v' v u

open CategoryTheory Limits Pretriangulated Triangulated CompactLocalizing

noncomputable section

namespace SatakeTheory

/-- Finite supports at coproducts pass to functors that preserve coproducts. -/
theorem exists_eq_sum_map_comp {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (H : C ⥤ AddCommGrpCat.{v'}) (F : C ⥤ C) [F.Additive] {J : Type w}
    [PreservesColimitsOfShape (Discrete J) F] (T : J → C)
    (hs : ∀ x : H.obj (∐ fun j => F.obj (T j)),
      ∃ s : Finset J, x = ∑ i ∈ s, H.map (proj _ i ≫ Sigma.ι _ i) x)
    (x : H.obj (F.obj (∐ T))) :
    ∃ s : Finset J, x = ∑ i ∈ s, H.map (F.map (proj T i ≫ Sigma.ι T i)) x := by
  let c := sigmaComparison F T
  have hc (i : J) : (proj (fun j => F.obj (T j)) i ≫ Sigma.ι (fun j => F.obj (T j)) i) ≫ c =
      c ≫ F.map (proj T i ≫ Sigma.ι T i) := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [Category.assoc, ι_comp_sigmaComparison, ← Category.assoc, ← Category.assoc,
      ι_comp_sigmaComparison, ← F.map_comp, ← Category.assoc]
    obtain rfl | hj := eq_or_ne j i
    · rw [ι_proj_self, ι_proj_self, Category.id_comp, Category.id_comp]
    · rw [ι_proj_of_ne _ hj, ι_proj_of_ne _ hj, zero_comp, zero_comp, F.map_zero]
  obtain ⟨x, rfl⟩ : ∃ x', H.map c x' = x := ⟨H.map (inv c) x, by
    rw [← ConcreteCategory.comp_apply, ← H.map_comp, IsIso.inv_hom_id, H.map_id,
      ConcreteCategory.id_apply]⟩
  obtain ⟨s, hs⟩ := hs x
  refine ⟨s, (congrArg (H.map c) hs).trans ((map_sum (H.map c).hom _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_))⟩
  exact ConcreteCategory.congr_hom
    ((H.map_comp _ _).symm.trans ((congrArg H.map (hc i)).trans (H.map_comp _ _))) x

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (H : C ⥤ AddCommGrpCat.{v'}) [H.IsHomological]

/-- A homological functor is exact on shifts of triangles. -/
theorem exists_map_shift_eq {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang C) (n : ℤ) (y : H.obj (Y⟦n⟧))
    (hy : H.map (g⟦n⟧' ) y = 0) : ∃ x, H.map (f⟦n⟧' ) x = y := by
  have h : H.map (n.negOnePow • g⟦n⟧' ) y = 0 → ∃ x, H.map (n.negOnePow • f⟦n⟧' ) x = y :=
    (ShortComplex.ab_exact_iff _).1
      (H.map_distinguished_exact _ (Triangle.shift_distinguished _ hT n)) y
  obtain hn | hn := Int.units_eq_one_or n.negOnePow
  · simp only [hn, one_smul] at h
    exact h hy
  · simp only [hn, Units.neg_smul, one_smul, H.map_neg] at h
    obtain ⟨x, hx⟩ := h (neg_eq_zero.2 hy)
    exact ⟨-x, (map_neg (H.map (f⟦n⟧' )).hom x).trans hx⟩

/-- **Coproducts are seen on finite parts.**  Let the elements of a homological functor at
coproducts be supported on finitely many summands.  It vanishes at a shift of the cone of a map from
a coproduct if each finite set of summands lies in a larger one for whose coproduct this is true. -/
theorem isZero_map_shift_of_finiteParts [HasCoproducts.{w} C] {J : Type w}
    (hsupp : ∀ (Y : J → C) (x : H.obj (∐ Y)),
      ∃ s : Finset J, x = ∑ i ∈ s, H.map (proj Y i ≫ Sigma.ι Y i) x)
    {T : J → C} {B D : C} (φ : ∀ j, T j ⟶ B) {g : B ⟶ D} {δ : D ⟶ (∐ T)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (Sigma.desc φ) g δ ∈ distTriang C) (n : ℤ)
    (h : ∀ s : Finset J, ∃ t, s ⊆ t ∧ ∀ (C' D' : C) (c : ∀ j : t, T j ⟶ C') (ψ : C' ⟶ B)
      (g' : B ⟶ D') (δ' : D' ⟶ C'⟦(1 : ℤ)⟧), Nonempty (IsColimit (Cofan.mk C' c)) →
        (∀ j, c j ≫ ψ = φ j) → Triangle.mk ψ g' δ' ∈ distTriang C → IsZero (H.obj (D'⟦n⟧))) :
    IsZero (H.obj (D⟦n⟧)) := by
  have map_comp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (z : H.obj (X⟦n⟧)) :
      H.map ((f ≫ g)⟦n⟧' ) z = H.map (g⟦n⟧' ) (H.map (f⟦n⟧' ) z) := by
    rw [Functor.map_comp, H.map_comp, ConcreteCategory.comp_apply]
  have map_zero' {X Y : C} {f : X ⟶ Y} (hf : f = 0) (z : H.obj (X⟦n⟧)) : H.map (f⟦n⟧' ) z = 0 := by
    rw [hf, Functor.map_zero, H.map_zero]; rfl
  have map_neg' {X Y : C} (f : X ⟶ Y) (z : H.obj (X⟦n⟧)) :
      H.map ((-f)⟦n⟧' ) z = -H.map (f⟦n⟧' ) z := by
    rw [Functor.map_neg, H.map_neg]; rfl
  refine AddCommGrpCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x => ?_)
  obtain ⟨s, hs⟩ := exists_eq_sum_map_comp H (shiftFunctor C (1 : ℤ) ⋙ shiftFunctor C n) T
    (hsupp _) (H.map (δ⟦n⟧' ) x)
  obtain ⟨t, hst, ht⟩ := h s
  let T' : t → C := fun j => T j
  let a : ∐ T' ⟶ ∐ T := Sigma.desc fun j => Sigma.ι T j
  have ha (j) : Sigma.ι T' j ≫ a = Sigma.ι T j := Sigma.ι_desc _ _
  obtain ⟨D', g', δ', hT'⟩ := distinguished_cocone_triangle (a ≫ Sigma.desc φ)
  have hz := AddCommGrpCat.isZero_iff_subsingleton.1 (ht (∐ T') D' (Sigma.ι T') (a ≫ Sigma.desc φ)
    g' δ' ⟨colimit.isColimit _⟩ (fun j => by rw [← Category.assoc, ha, Sigma.ι_desc]) hT')
  let p : ∐ T ⟶ ∐ T' := ∑ i : s, proj T i ≫ Sigma.ι T' ⟨i, hst i.2⟩
  have hp : p ≫ a = ∑ i ∈ s, proj T i ≫ Sigma.ι T i := by
    rw [Preadditive.sum_comp, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, ha]
  have hy : H.map (a⟦(1 : ℤ)⟧' ⟦n⟧' ) (H.map (p⟦(1 : ℤ)⟧' ⟦n⟧' ) (H.map (δ⟦n⟧' ) x)) =
      H.map (δ⟦n⟧' ) x := by
    rw [← map_comp', ← Functor.map_comp, hp]
    let e : (∐ T ⟶ ∐ T) →+ H.obj ((∐ T)⟦(1 : ℤ)⟧⟦n⟧) := AddMonoidHom.mk'
      (fun f => H.map (f⟦(1 : ℤ)⟧' ⟦n⟧' ) (H.map (δ⟦n⟧' ) x)) fun f g => by
        simp only [Functor.map_add]; rfl
    exact (map_sum e _ s).trans hs.symm
  obtain ⟨x', hx'⟩ := exists_map_shift_eq H (rot_of_distTriang _ (rot_of_distTriang _ hT')) n
    (H.map (p⟦(1 : ℤ)⟧' ⟦n⟧' ) (H.map (δ⟦n⟧' ) x)) (by
      have h₁ : H.map ((a ≫ Sigma.desc φ)⟦(1 : ℤ)⟧' ⟦n⟧' )
          (H.map (p⟦(1 : ℤ)⟧' ⟦n⟧' ) (H.map (δ⟦n⟧' ) x)) = 0 := by
        rw [Functor.map_comp, map_comp', hy, ← map_comp']
        exact map_zero' (comp_distTriang_mor_zero₃₁ _ hT) x
      exact (map_neg' _ _).trans (neg_eq_zero.2 h₁))
  have hδ : H.map (δ⟦n⟧' ) x = 0 := by
    rw [← hy, ← hx', hz.elim x' 0]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  obtain ⟨b, rfl⟩ := exists_map_shift_eq H (rot_of_distTriang _ hT) n x hδ
  obtain ⟨c, rfl⟩ := exists_map_shift_eq H hT' n b (hz.elim _ _)
  refine (map_comp' _ _ _).symm.trans (map_zero' ?_ c)
  exact (Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)

end SatakeTheory
