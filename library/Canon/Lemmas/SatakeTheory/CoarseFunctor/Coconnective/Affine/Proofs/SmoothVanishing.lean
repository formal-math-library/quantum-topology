import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OperatorVanishing
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmallFamily
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SupportedBounds

/-!
# Maps to crystals in high degrees on smooth affine schemes

On a smooth affine scheme with coordinates there are no maps from a crystal bounded at smooth charts
to crystals with homology in high degrees only, and how high does not depend on the scheme.
Conversely a crystal without maps to these has no homology in high degrees.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_of_hasChartBound`: the vanishing of maps.
* `SatakeTheory.CoarseFunctor.chartsVanish_of_subsingleton_hom`: the converse.
-/

universe u v w

open CategoryTheory Limits ZeroObject Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint DerivedCategory
open DerivedGeometry.SmoothCrystals (openSections openSectionsAdjunction isIso_of_openSections)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Derived

/-- An equivalence of abelian categories is bijective on maps of complexes. -/
theorem bijective_mapDerivedCategory_map {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.IsEquivalence]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K L : DerivedCategory A) :
    Function.Bijective (F.mapDerivedCategory.map : (K ⟶ L) → _) := by
  let adj : F.inv ⊣ F := F.asEquivalence.symm.toAdjunction
  have : F.inv.Additive := adj.left_adjoint_additive
  have : IsIso adj.counit := inferInstanceAs (IsIso F.asEquivalence.symm.counit)
  have := isIso_mapDerived_counit adj
  exact adj.mapDerived.fullyFaithfulROfIsIsoCounit.map_bijective K L

/-- Complexes without maps to complexes in low degrees have no cohomology in low degrees. -/
theorem isGE_of_subsingleton_hom {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{w} C] {K : DerivedCategory C} {b : ℤ}
    (h : ∀ N : DerivedCategory C, N.IsLE b → Subsingleton (K ⟶ N)) : K.IsGE (b + 1) := by
  obtain ⟨K', ⟨e⟩⟩ : ∃ K', Nonempty (K ≅ Q.obj K') :=
    ⟨Q.objPreimage K, ⟨(Q.objObjPreimageIso K).symm⟩⟩
  have hI (j : ℤ) : ∃ (I : C) (f : K'.homology j ⟶ I), Injective I ∧ (j ≤ b → Mono f) ∧
      (b < j → IsZero I) := by
    by_cases hj : j ≤ b
    · exact ⟨_, Injective.ι _, inferInstance, fun _ => inferInstance, fun h => by lia⟩
    · exact ⟨0, 0, inferInstance, fun h => by lia, fun _ => isZero_zero C⟩
  choose I f hI hf hz using hI
  let E : CochainComplex C ℤ := { X := I, d := fun _ _ => 0 }
  have : ∀ j, Injective (E.X j) := hI
  obtain ⟨φ, hφ⟩ := exists_hom_of_homology K' E (fun _ _ => rfl) f
  have hE : (Q.obj E).IsLE b := (DerivedCategory.isLE_iff _ _).2 fun j hj => by
    obtain ⟨ε, -⟩ := hφ j
    exact ((hz j hj).of_iso ε).of_iso ((homologyFunctorFactors C j).app E)
  have h₀ : Q.map φ = 0 := (cancel_epi e.hom).1 ((h _ hE).elim _ _)
  refine (DerivedCategory.isGE_iff _ _).2 fun j hj => ?_
  obtain ⟨ε, hε⟩ := hφ j
  have := hf j (by lia)
  have h₁ := (homologyFunctorFactors C j).hom.naturality φ
  rw [Functor.comp_map, h₀, Functor.map_zero, zero_comp] at h₁
  have h₂ : HomologicalComplex.homologyMap φ j = 0 :=
    (cancel_epi ((homologyFunctorFactors C j).hom.app K')).1 (h₁.symm.trans comp_zero.symm)
  exact ((IsZero.of_mono_eq_zero (f j) (by rw [← hε, h₂, zero_comp])).of_iso
    ((homologyFunctorFactors C j).app K')).of_iso ((homologyFunctor C j).mapIso e)

end Derived

attribute [local instance] DerivedGeometry.sectionsAlgebra smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- D-modules on an affine scheme are modules over the operators. -/
theorem isEquivalence_openSections {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [X.left.IsSeparated] (hX : IsAffineOpen (⊤ : X.left.Opens)) :
    (openSections hX).IsEquivalence := by
  let adj := openSectionsAdjunction hX
  have : IsIso adj.counit := inferInstance
  have : IsIso adj.unit := by
    have (M : DModule X) : IsIso (adj.unit.app M) :=
      isIso_of_openSections (fun _ : Unit => hX) (fun _ => ⟨(), trivial⟩) _ fun _ => by
        have h := adj.left_triangle_components M
        have : IsIso (adj.counit.app ((openSections hX).obj M)) := inferInstance
        rw [← IsIso.eq_comp_inv, Category.id_comp] at h
        rw [h]
        infer_instance
    exact NatIso.isIso_of_isIso_app _
  exact adj.toEquivalence.isEquivalence_functor

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}
  {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} {b : ℤ}

/-- **Crystals without maps to crystals in high degrees** have no homology in high degrees. -/
theorem chartsVanish_of_subsingleton_hom
    (h : ∀ G : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌,
      (∀ n < b, ChartsVanish G n) → Subsingleton (hoObj F ⟶ hoObj G)) {n : ℤ} (hn : b ≤ n) :
    ChartsVanish F n := by
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison_unit X
  have := hE.isEquivalence
  have := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have := isGE_of_subsingleton_hom (K := E.objPreimage (hoObj F)) (b := -b) fun N hN => by
    have h₁ : Subsingleton (hoObj F ⟶ E.obj N) := h (E.obj N).as.as fun n hn =>
      (hE.chartsVanish_iff (Iso.refl (E.obj N)) n).2
        ((DerivedCategory.isLE_iff N _).1 hN _ (by lia))
    exact (((E.objObjPreimageIso (hoObj F)).homCongr (Iso.refl _)).symm.trans
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).symm.subsingleton
  exact (hE.chartsVanish_iff (E.objObjPreimageIso (hoObj F)) n).2
    ((DerivedCategory.isGE_iff _ _).1 this _ (by lia))

/-- **Vanishing on smooth affine schemes with coordinates**: there are no maps from a crystal
bounded at smooth charts to one in high degrees. -/
theorem subsingleton_hom_of_hasChartBound [IsAlgClosed k]
    (hX : IsAffineOpen (⊤ : X.obj.left.Opens)) {d : ℕ}
    (c : CoordinateSystem k Γ(X.obj.left, ⊤) (Fin d))
    {G : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}
    (hF : HasChartBound (schemePrestack X.obj) s F) (hG : ∀ n < b, ChartsVanish G n)
    (h : s + 1 < b) : Subsingleton (hoObj F ⟶ hoObj G) := by
  have : Algebra.Smooth k Γ(X.obj.left, ⊤) := SmoothCrystals.smooth_functions (k := k) hX
  have : X.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType X.property
  let := HasDerivedCategory.standard (DModule X.obj)
  let := HasDerivedCategory.standard (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, ⊤)))
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison_unit X
  have := hE.isEquivalence
  let K := E.objPreimage (hoObj F)
  let N := E.objPreimage (hoObj G)
  have hK : K.IsGE (d - s) :=
    (hE.hasChartBound_iff (E.objObjPreimageIso (hoObj F)) (U := ⊥)
      (fun x _ => le_dimensionLocus_of_coordinateSystem hX c (Set.mem_univ x))
      (fun n V hV h => by
        obtain rfl := le_bot_iff.1 h
        have : Subsingleton (differentialOperators k Γ(X.obj.left, ⊥)) := inferInstance
        have := Module.subsingleton (differentialOperators k Γ(X.obj.left, ⊥))
          ((openSections hV).obj ((homologyFunctor _ n).obj K))
        exact ModuleCat.isZero_of_subsingleton _) s).1 hF
  have hN : N.IsLE (-b) := (DerivedCategory.isLE_iff _ _).2 fun i hi => by
    have h := (hE.chartsVanish_iff (E.objObjPreimageIso (hoObj G)) (-i)).1 (hG _ (by lia))
    rwa [neg_neg] at h
  let S := openSections hX
  have := isEquivalence_openSections hX
  have : (S.mapDerivedCategory.obj K).IsGE (d - s) := (DerivedCategory.isGE_iff _ _).2 fun i hi =>
    (S.map_isZero ((DerivedCategory.isGE_iff K _).1 hK i hi)).of_iso
      ((S.mapDerivedHomologyIso i).app K)
  have : (S.mapDerivedCategory.obj N).IsLE (-b) := (DerivedCategory.isLE_iff _ _).2 fun i hi =>
    (S.map_isZero ((DerivedCategory.isLE_iff N _).1 hN i hi)).of_iso
      ((S.mapDerivedHomologyIso i).app N)
  have h₀ := subsingleton_hom_differentialOperators c (S.mapDerivedCategory.obj K)
    (S.mapDerivedCategory.obj N) (a := d - s) (b := -b) (i := 0) (by lia)
  have h₁ : Subsingleton (K ⟶ N) := (((Equiv.ofBijective _
    (bijective_mapDerivedCategory_map S K N)).trans ((Iso.refl _).homCongr
      ((shiftFunctorZero _ ℤ).app _).symm)).subsingleton_congr).2 h₀
  exact (((E.objObjPreimageIso (hoObj F)).homCongr (E.objObjPreimageIso (hoObj G))).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton

end SatakeTheory.CoarseFunctor

end
