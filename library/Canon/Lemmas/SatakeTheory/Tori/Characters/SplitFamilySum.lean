import Canon.Lemmas.SatakeTheory.Tori.Characters.SplitFamily
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Sums of the parts in a category that splits

Let functors `Φ i` split a triangulated category and let their right adjoints preserve coproducts,
as for the weights of a torus.  Then an object is the sum of its parts: morphisms `Φ i (E i) ⟶ V`
through which all morphisms from values of `Φ i` to `V` factor uniquely make `V` a coproduct.

## Main results

* `SatakeTheory.Tori.IsSplitFamily.bijective_comp_inj`: the parts of a sum.
* `SatakeTheory.Tori.IsSplitFamily.nonempty_isColimit`: an object is the sum of its parts.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace SatakeTheory.Tori

variable {A B : Type*} [Category* A] [Category* B] {I : Type*}

/-- A coproduct whose other terms are zero is the remaining term. -/
theorem isIso_inj_of_isZero {X : I → B} {Q : B} {j : ∀ i, X i ⟶ Q} (hQ : IsColimit (Cofan.mk Q j))
    (i : I) (h : ∀ l, l ≠ i → IsZero (X l)) : IsIso (j i) := by
  classical
  let s : ∀ l, X l ⟶ X i := fun l =>
    if hl : l = i then eqToHom (congrArg X hl) else (h l hl).to_ _
  have hs : s i = 𝟙 _ := by simp [s]
  have hfac := Cofan.IsColimit.fac hQ s
  refine ⟨Cofan.IsColimit.desc hQ s, (hfac i).trans hs, Cofan.IsColimit.hom_ext hQ _ _ fun l => ?_⟩
  by_cases hl : l = i
  · subst hl
    refine (Category.assoc _ _ _).symm.trans ?_
    refine ((congrArg (· ≫ _) ((hfac l).trans hs)).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm
  · exact (h l hl).eq_of_src _ _

variable {Φ : I → A ⥤ B} {R : I → B ⥤ A} (adj : ∀ i, Φ i ⊣ R i)
  [∀ i, PreservesColimitsOfShape (Discrete I) (R i)] {E : I → A}

include adj in
/-- **The parts of a sum** of values of the functors are the given ones. -/
theorem IsSplitFamily.bijective_comp_inj (hΦ : IsSplitFamily Φ) [HasZeroObject A] {Q : B}
    {j : ∀ i, (Φ i).obj (E i) ⟶ Q} (hQ : IsColimit (Cofan.mk Q j)) (i : I) (N : A) :
    Function.Bijective fun f : N ⟶ E i => (Φ i).map f ≫ j i := by
  have := hΦ.full i
  have := hΦ.faithful i
  let _ := HasZeroObject.zeroMorphismsOfZeroObject (C := A)
  have h₀ : IsIso ((R i).map (j i)) :=
    isIso_inj_of_isZero (isColimitCofanMkObjOfIsColimit (R i) _ _ hQ) i fun l hl =>
      (IsZero.iff_id_eq_zero _).2 (((adj i).homEquiv _ _).subsingleton_congr.1
        (hΦ.subsingleton_hom hl.symm _ _) |>.elim _ _)
  have h₁ : IsIso ((adj i).unit.app (E i)) := inferInstance
  let e : E i ≅ (R i).obj Q := asIso ((adj i).unit.app (E i) ≫ (R i).map (j i))
  have h := ((adj i).homEquiv N Q).symm.bijective.comp (e.homToEquiv (Z := N)).bijective
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_)) h
  simp [e, Adjunction.homEquiv_counit]

variable [HasShift B ℤ] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive] [HasShift A ℤ]

/-- If morphisms out of the values of `F` are determined by their composites with `f`, those to the
shift are determined by their composites with the shift of `f`. -/
theorem eq_zero_of_comp_shift_eq_zero {F : A ⥤ B} [F.CommShift ℤ] {Q V : B} {f : Q ⟶ V}
    (hf : ∀ N, Function.Injective fun g : F.obj N ⟶ Q => g ≫ f) {N : A}
    (v : F.obj N ⟶ Q⟦(1 : ℤ)⟧) (hv : v ≫ f⟦(1 : ℤ)⟧' = 0) : v = 0 := by
  let i := shiftFunctorCompIsoId B (1 : ℤ) (-1) (by omega)
  let c := (F.commShiftIso (-1 : ℤ)).hom.app N
  have h : (c ≫ v⟦(-1 : ℤ)⟧' ≫ i.hom.app Q) ≫ f = 0 ≫ f := by
    have hi : i.hom.app Q ≫ f = ((shiftFunctor B (1 : ℤ)).map f)⟦(-1 : ℤ)⟧' ≫ i.hom.app V :=
      (i.hom.naturality f).symm
    rw [Category.assoc, Category.assoc, hi, ← Functor.map_comp_assoc, hv, Functor.map_zero,
      zero_comp, comp_zero, zero_comp]
  have h₀ : c ≫ v⟦(-1 : ℤ)⟧' ≫ i.hom.app Q = 0 := hf _ h
  refine (shiftFunctor B (-1 : ℤ)).map_injective ?_
  rw [Functor.map_zero]
  exact (cancel_mono (i.hom.app Q)).1 ((cancel_epi c).1 (by rw [h₀, zero_comp, comp_zero]))

include adj in
/-- **An object is the sum of its parts.** -/
theorem IsSplitFamily.nonempty_isColimit (hΦ : IsSplitFamily Φ) [HasZeroObject A] [HasZeroObject B]
    [Pretriangulated B] [∀ i, (Φ i).CommShift ℤ] [HasCoproduct fun i => (Φ i).obj (E i)] {V : B}
    (a : ∀ i, (Φ i).obj (E i) ⟶ V)
    (ha : ∀ i N, Function.Bijective fun f : N ⟶ E i => (Φ i).map f ≫ a i) :
    Nonempty (IsColimit (Cofan.mk V a)) := by
  refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk V a)).2 ?_
  let f := Sigma.desc a
  have hf : ∀ i N, Function.Bijective
      fun g : (Φ i).obj N ⟶ ∐ (fun i => (Φ i).obj (E i)) => g ≫ f := fun i N => by
    refine (Function.Bijective.of_comp_iff _ (hΦ.bijective_comp_inj adj
      (coproductIsCoproduct fun i => (Φ i).obj (E i)) i N)).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) (ha i N)
    exact (congrArg _ (Sigma.ι_desc a i).symm).trans (Category.assoc _ _ _).symm
  obtain ⟨C, g, d, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hΦ.isZero C fun i M => ⟨fun u v => ?_⟩)
  have key : ∀ u : (Φ i).obj M ⟶ C, u = 0 := fun u => by
    have hd : u ≫ d = 0 := eq_zero_of_comp_shift_eq_zero (fun N => (hf i N).1) _ (by
      rw [Category.assoc, show d ≫ f⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT,
        comp_zero])
    obtain ⟨w, rfl⟩ := Triangle.coyoneda_exact₃ _ hT u hd
    obtain ⟨w', rfl⟩ := (hf i M).2 w
    exact (Category.assoc _ _ _).trans ((congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans
      comp_zero)
  rw [key u, key v]

end SatakeTheory.Tori
