import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Universal arrows out of bounded complexes of finite projective modules

Arrows in the derived category out of a bounded above complex of projective objects are classes of
cocycles. So let `G` be an exact functor from complexes of `R`-modules to complexes of `S`-modules
that preserves sums and takes the free module to a module `T`, and let `X` be a bounded complex of
finite projective `S`-modules. If the cohomology of the maps from `X` to `T` is finitely generated
over `R`, which acts on `T` from the right, there is a universal arrow from `X` to a value of `G`,
at a complex built from the free module. For D-modules and inverse image, `T` is the transfer
module.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.cocycleArrow`: the arrow of a cocycle.
* `SatakeTheory.CoarseFunctor.Spencer.prop_Q_of_terms`: complexes are built from their terms.
* `SatakeTheory.CoarseFunctor.Spencer.exists_universalArrow_of_span`: the universal arrow.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated DerivedCategory CochainComplex.HomComplex
open MulOpposite (op)

universe w v u

namespace SatakeTheory.CoarseFunctor.Spencer

section Cocycle

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (X L : CochainComplex C ℤ) (n : ℤ)

/-- The arrow of the derived category that a cocycle gives. -/
def cocycleArrow : Cocycle X L n →+ (Q.obj X ⟶ (Q.obj L)⟦n⟧) :=
  (Preadditive.rightComp (Q.obj X) ((Q.commShiftIso n).hom.app L)).comp
    (Q.mapAddHom.comp (Cocycle.equivHomShift (K := X) (L := L) (n := n)).symm.toAddMonoidHom)

variable {X L n}

theorem cocycleArrow_apply (z : Cocycle X L n) :
    cocycleArrow X L n z = Q.map (Cocycle.equivHomShift.symm z) ≫ (Q.commShiftIso n).hom.app L :=
  rfl

/-- The arrows are natural in the target. -/
theorem cocycleArrow_postcomp (z : Cocycle X L n) {L' : CochainComplex C ℤ} (g : L ⟶ L') :
    cocycleArrow X L' n (z.postcomp g) = cocycleArrow X L n z ≫ (Q.map g)⟦n⟧' := by
  rw [cocycleArrow_apply, cocycleArrow_apply, Cocycle.equivHomShift_symm_postcomp,
    Functor.map_comp, assoc, assoc]
  exact congrArg (_ ≫ ·) ((Q.commShiftIso n).hom.naturality g)

/-- Out of a K-projective complex every arrow comes from a cocycle. -/
theorem surjective_cocycleArrow [X.IsKProjective] : Function.Surjective (cocycleArrow X L n) := by
  intro f
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective X
    ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))).2
    ((quotientCompQhIso C).hom.app X ≫ f ≫ (Q.commShiftIso n).inv.app L ≫
      (quotientCompQhIso C).inv.app (L⟦n⟧))
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g
  refine ⟨Cocycle.equivHomShift g, ?_⟩
  rw [cocycleArrow_apply, AddEquiv.symm_apply_apply, ← cancel_epi ((quotientCompQhIso C).hom.app X),
    ← quotientCompQhIso_hom_naturality_assoc, hg]
  simp

/-- Out of a K-projective complex a cocycle gives the zero arrow exactly if it is a coboundary. -/
theorem cocycleArrow_eq_zero_iff [X.IsKProjective] {z : Cocycle X L n} :
    cocycleArrow X L n z = 0 ↔ z ∈ coboundaries X L n := by
  rw [← CohomologyClass.toHom_mk_eq_zero_iff, CohomologyClass.toHom_mk,
    ← (CochainComplex.IsKProjective.Qh_map_bijective X _).1.eq_iff, Functor.map_zero,
    ← cancel_mono ((quotientCompQhIso C).hom.app (L⟦n⟧)), quotientCompQhIso_hom_naturality,
    zero_comp, Preadditive.IsIso.comp_left_eq_zero, cocycleArrow_apply]
  exact Preadditive.IsIso.comp_right_eq_zero _ _

/-- If cocycles span the cohomology of the maps from a K-projective complex to an object, with
endomorphisms of that object for coefficients, their arrows span the arrows to its translates. -/
theorem exists_arrow_span [X.IsKProjective] {R : Type*} {M : C} (t : R → (M ⟶ M)) {i : ℤ}
    (hi : i + n = 0) {m : ℕ} {z : Fin m → (X.X i ⟶ M)} (hz : ∀ j, X.d (i - 1) i ≫ z j = 0)
    (hspan : ∀ f : X.X i ⟶ M, X.d (i - 1) i ≫ f = 0 →
      ∃ (r : Fin m → R) (g : X.X (i + 1) ⟶ M), f = ∑ j, z j ≫ t (r j) + X.d i (i + 1) ≫ g) :
    ∃ y : Fin m → (Q.obj X ⟶ ((singleFunctor C 0).obj M)⟦n⟧),
      ∀ x, ∃ r : Fin m → R, x = ∑ j, y j ≫ ((singleFunctor C 0).map (t (r j)))⟦n⟧' := by
  let S := CochainComplex.singleFunctor C 0
  let c (f : X.X i ⟶ M) (hf : X.d (i - 1) i ≫ f = 0) : Cocycle X (S.obj M) n :=
    Cocycle.toSingleMk f hi (i - 1) (by omega) hf
  let v : Cocycle X (S.obj M) n →+ (X.X i ⟶ M) :=
    (Cochain.toSingleEquiv hi).toAddMonoidHom.comp (Cocycle.toCochainAddMonoidHom _ _ _)
  have hv (f : X.X i ⟶ M) (hf : X.d (i - 1) i ≫ f = 0) : v (c f hf) = f :=
    Cochain.toSingleEquiv_toSingleMk f hi
  refine ⟨fun j => cocycleArrow X (S.obj M) n (c (z j) (hz j)), fun x => ?_⟩
  obtain ⟨w, rfl⟩ := surjective_cocycleArrow (L := S.obj M) x
  obtain ⟨f, hf, rfl⟩ := Cocycle.toSingleMk_surjective w i hi (i - 1) (by omega)
  obtain ⟨r, g, h⟩ := hspan f hf
  refine ⟨r, ?_⟩
  have hg : X.d (i - 1) i ≫ X.d i (i + 1) ≫ g = 0 := by simp
  have hsum : c f hf = ∑ j, (c (z j) (hz j)).postcomp (S.map (t (r j))) + c _ hg := by
    refine (show Function.Injective v from
      (Cochain.toSingleEquiv hi).injective.comp Subtype.val_injective) ?_
    rw [map_add, map_sum, hv, hv, h]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Cocycle.toSingleMk_postcomp]
    exact (hv _ _).symm
  refine (congrArg (cocycleArrow X (S.obj M) n) hsum).trans ?_
  rw [map_add, map_sum, cocycleArrow_eq_zero_iff.2
    ((Cocycle.toSingleMk_mem_coboundaries_iff _ hi _ _ hg (i + 1) rfl).2 ⟨g, rfl⟩), add_zero]
  exact Finset.sum_congr rfl fun j _ => cocycleArrow_postcomp _ _

end Cocycle

section Bounded

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- A triangulated class that contains the terms of a bounded complex contains the complex. -/
theorem prop_Q_of_terms {a b : ℤ} (X : CochainComplex C ℤ) [X.IsStrictlyGE a] [X.IsStrictlyLE b]
    (hX : ∀ n, P ((singleFunctor C 0).obj (X.X n))) : P (Q.obj X) := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, b < a + l := ⟨(b - a + 1).toNat, by omega⟩
  induction l generalizing b X with
  | zero =>
    refine P.prop_of_isZero (Q.map_isZero ?_)
    rw [IsZero.iff_id_eq_zero]
    ext n
    refine IsZero.eq_of_src ?_ _ _
    rcases lt_or_ge b n with h | h
    · exact X.isZero_of_isStrictlyLE b n h
    · exact X.isZero_of_isStrictlyGE a n (by omega)
  | succ l ih =>
    let f : (HomologicalComplex.single C (.up ℤ) b).obj (X.X b) ⟶ X :=
      HomologicalComplex.mkHomFromSingle (𝟙 _) fun j hj =>
        (X.isZero_of_isStrictlyLE b j (by change b + 1 = j at hj; omega)).eq_of_tgt _ _
    have hb : IsIso (f.f b) := by
      rw [HomologicalComplex.mkHomFromSingle_f]
      infer_instance
    have hn : ∀ n ≠ b, IsZero (((HomologicalComplex.single C (.up ℤ) b).obj (X.X b)).X n) :=
      fun n hn => HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
    have hf : Mono f := HomologicalComplex.mono_of_mono_f f fun n => by
      by_cases h : n = b
      · subst h
        infer_instance
      · exact (hn n h).mono _
    let e (n : ℤ) : (cokernel f).X n ≅ cokernel (f.f n) :=
      PreservesCokernel.iso (HomologicalComplex.eval C (.up ℤ) n) f
    have hcb : IsZero ((cokernel f).X b) := (isZero_cokernel_of_epi (f.f b)).of_iso (e b)
    have hcn : ∀ n ≠ b, Nonempty ((cokernel f).X n ≅ X.X n) := fun n h =>
      ⟨e n ≪≫ cokernelIsoOfEq ((hn n h).eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget⟩
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      .mk' (ShortComplex.exact_cokernel f) hf inferInstance
    refine P.ext_of_isTriangulatedClosed₂ _ (triangleOfSES_distinguished hS) ?_ ?_
    · exact P.prop_of_iso (((singleFunctors C).shiftIso (-b) b 0 (by omega)).app (X.X b))
        (P.le_shift (-b) _ (hX b))
    · have : CochainComplex.IsStrictlyLE (cokernel f) (b - 1) := by
        refine (CochainComplex.isStrictlyLE_iff _ _).2 fun n h => ?_
        by_cases h' : n = b
        · rw [h']
          exact hcb
        · exact (X.isZero_of_isStrictlyLE b n (by omega)).of_iso (hcn n h').some
      have : CochainComplex.IsStrictlyGE (cokernel f) a := by
        refine (CochainComplex.isStrictlyGE_iff _ _).2 fun n h => ?_
        by_cases h' : n = b
        · rw [h']
          exact hcb
        · exact (X.isZero_of_isStrictlyGE a n (by omega)).of_iso (hcn n h').some
      refine ih (b := b - 1) (cokernel f) (fun n => ?_) (by omega)
      by_cases h' : n = b
      · rw [h']
        exact P.prop_of_isZero ((singleFunctor C 0).map_isZero hcb)
      · exact P.prop_of_iso ((singleFunctor C 0).mapIso (hcn n h').some.symm) (hX n)

end Bounded

section Modules

variable {R S : Type u} [Ring R] [Ring S] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  [HasDerivedCategory.{u} (ModuleCat.{u} S)]

/-- A bounded complex of finite projective modules is built from the free module. -/
theorem prop_Q_of_finite_projective (P : ObjectProperty (DerivedCategory (ModuleCat.{u} S)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (hP : P (freeObject S)) {a b : ℤ} (X : CochainComplex (ModuleCat.{u} S) ℤ) [X.IsStrictlyGE a]
    [X.IsStrictlyLE b] [∀ i, Module.Finite S (X.X i)] [∀ i, Module.Projective S (X.X i)] :
    P (Q.obj X) := by
  refine prop_Q_of_terms (a := a) (b := b) P X fun i => ?_
  let F := singleFunctor (ModuleCat.{u} S) 0
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' S (X.X i)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine P.prop_of_retract (Retract.map (Y := ModuleCat.of S (Fin r → S))
    ⟨ModuleCat.ofHom s, ModuleCat.ofHom (Y := X.X i) f, ModuleCat.hom_ext hs⟩ F) ?_
  exact P.prop_of_iso (F.mapIso (ModuleCat.biproductIsoPi fun _ : Fin r => ModuleCat.of S S))
    (P.prop_of_iso (Functor.mapBiproduct F fun _ : Fin r => ModuleCat.of S S).symm
      (P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_product fun _ => hP)))

variable (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S))
  [G.CommShift ℤ] [G.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
  {T : ModuleCat.{u} S} (t : R → (T ⟶ T)) (e : G.obj (freeObject R) ≅ (singleFunctor _ 0).obj T)
  (he : ∀ r : R, G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
    e.hom ≫ (singleFunctor _ 0).map (t r))

include he in
/-- **A universal arrow out of a bounded complex of finite projective modules**, when the cohomology
of its maps to the value of the functor on the free module is finitely generated. -/
theorem exists_universalArrow_of_span [IsNoetherianRing Rᵐᵒᵖ] {N : ℕ}
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M],
      HasProjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ M) N)
    {a b : ℤ} (X : CochainComplex (ModuleCat.{u} S) ℤ) [X.IsStrictlyGE a] [X.IsStrictlyLE b]
    [∀ i, Module.Finite S (X.X i)] [∀ i, Module.Projective S (X.X i)]
    (hspan : ∀ i, ∃ (m : ℕ) (z : Fin m → (X.X i ⟶ T)), (∀ j, X.d (i - 1) i ≫ z j = 0) ∧
      ∀ f : X.X i ⟶ T, X.d (i - 1) i ≫ f = 0 → ∃ (r : Fin m → R) (g : X.X (i + 1) ⟶ T),
        f = ∑ j, z j ≫ t (r j) + X.d i (i + 1) ≫ g) :
    ∃ (A : DerivedCategory (ModuleCat.{u} R)) (η : Q.obj X ⟶ G.obj A), G.IsUniversalArrowTo η ∧
      ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
        [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts], P (freeObject R) → P A := by
  have (i : ℤ) : Projective (X.X i) := (IsProjective.iff_projective _).1 inferInstance
  have : X.IsKProjective := CochainComplex.isKProjective_of_projective X b
  let ε (j : ℤ) : G.obj ((freeObject R)⟦j⟧) ≅ ((singleFunctor _ 0).obj T)⟦j⟧ :=
    (G.commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso e
  have hε (j : ℤ) (r : R) : G.map ((shiftFunctor _ j).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r)))) ≫ (ε j).hom =
      (ε j).hom ≫ (shiftFunctor _ j).map ((singleFunctor _ 0).map (t r)) := by
    simp only [ε, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    erw [← assoc, G.commShiftIso_hom_naturality]
    rw [assoc, assoc, ← Functor.map_comp, he, Functor.map_comp]
  have hzero (j : ℤ) (hj : IsZero (X.X (-j))) (x : Q.obj X ⟶ G.obj ((freeObject R)⟦j⟧)) :
      x = 0 := by
    obtain ⟨y, hy⟩ := exists_arrow_span t (neg_add_cancel j) (m := 0) (z := Fin.elim0)
      (fun i => i.elim0) fun f _ => ⟨Fin.elim0, 0, hj.eq_of_src _ _⟩
    obtain ⟨r, hr⟩ := hy (x ≫ (ε j).hom)
    exact (cancel_mono (ε j).hom).1 ((hr.trans (Fin.sum_univ_zero _)).trans zero_comp.symm)
  have hfin (j : ℤ) : ∃ (m : ℕ) (y : Fin m → (Q.obj X ⟶ G.obj ((freeObject R)⟦j⟧))),
      ∀ x, ∃ r : Fin m → R, x = ∑ i, y i ≫ G.map ((shiftFunctor _ j).map
        ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op (r i))))) := by
    obtain ⟨m, z, hz, hspan⟩ := hspan (-j)
    obtain ⟨y, hy⟩ := exists_arrow_span t (neg_add_cancel j) hz hspan
    refine ⟨m, fun i => y i ≫ (ε j).inv, fun x => ?_⟩
    obtain ⟨r, hr⟩ := hy (x ≫ (ε j).hom)
    refine ⟨r, ?_⟩
    rw [← cancel_mono (ε j).hom, hr, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [assoc, assoc, hε, Iso.inv_hom_id_assoc]
  let compact := CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} S))
  have : compact.IsStableUnderRetracts := ⟨fun h hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (h.r ≫ f)
    exact ⟨s, by rw [← cancel_epi h.r, ← assoc, hs]⟩⟩
  obtain ⟨A, η, hη, -, hA⟩ := exists_perfect_universal G hR
    (prop_Q_of_finite_projective (a := a) (b := b) compact factorsFiniteSums_free X) hfin (-b) (-a)
    (fun j hj => hzero j (X.isZero_of_isStrictlyLE b _ (by omega)))
    fun j hj => hzero j (X.isZero_of_isStrictlyGE a _ (by omega))
  exact ⟨A, η, hη, hA⟩

end Modules

end SatakeTheory.CoarseFunctor.Spencer

end
