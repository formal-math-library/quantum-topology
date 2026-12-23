import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.InjectiveDimension
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors

/-!
# Crystals embed into crystals of injective modules

A crystal in degrees at least zero on the scheme of a point with a smooth algebra maps to the
crystal of an injective module over the operators, with cone in degrees at least zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_triangle_injective`: the statement for complexes.
* `SatakeTheory.MainEquivalence.exists_injectiveCrystal`
-/

noncomputable section

universe w' v u

open CategoryTheory DerivedGeometry ClassicalLanglands LanglandsStatement
open Limits Triangulated Pretriangulated SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

section Complexes

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]

/-- A map of complexes that is a monomorphism on homology. -/
private theorem mono_homologyFunctor_map {N E : CochainComplex C ℤ} (φ : N ⟶ E) {j : ℤ} {X : C}
    (ε : E.homology j ≅ X) (h : Mono (HomologicalComplex.homologyMap φ j ≫ ε.hom)) :
    Mono ((homologyFunctor C j).map (Q.map φ)) := by
  have : Mono (HomologicalComplex.homologyMap φ j) := mono_of_mono _ ε.hom
  have : Mono ((HomologicalComplex.homologyFunctor C _ j).map φ) := this
  rw [show (homologyFunctor C j).map (Q.map φ) = _ from
    (NatIso.naturality_2 (homologyFunctorFactors C j) φ).symm]
  infer_instance

/-- A complex in degrees at least `n` maps to an injective object in degree `n`, with cone in
degrees at least `n`. -/
theorem exists_triangle_injective [EnoughInjectives C] (N : DerivedCategory C) (n : ℤ) [N.IsGE n] :
    ∃ J : C, Injective J ∧ ∃ (Z : DerivedCategory C) (φ : N ⟶ (singleFunctor C n).obj J)
      (g : (singleFunctor C n).obj J ⟶ Z) (δ : Z ⟶ N⟦(1 : ℤ)⟧),
        Triangle.mk φ g δ ∈ distTriang (DerivedCategory C) ∧ Z.IsGE n := by
  obtain ⟨N', ⟨e⟩⟩ : ∃ N', Nonempty (N ≅ Q.obj N') :=
    ⟨Q.objPreimage N, ⟨(Q.objObjPreimageIso N).symm⟩⟩
  let J := Injective.under (N'.homology n)
  let E := (CochainComplex.singleFunctor C n).obj J
  have hE (j : ℤ) : Injective (E.X j) ∧ ∃ f : N'.homology j ⟶ E.X j, j = n → Mono f := by
    by_cases hj : j = n
    · subst hj
      let i : E.X j ≅ J := HomologicalComplex.singleObjXSelf (.up ℤ) j J
      exact ⟨Injective.of_iso i.symm inferInstance, Injective.ι _ ≫ i.inv, fun _ => inferInstance⟩
    · exact ⟨(HomologicalComplex.isZero_single_obj_X (.up ℤ) n J j hj).injective, 0, (hj · |>.elim)⟩
  choose _ f hf using hE
  obtain ⟨φ, hφ⟩ := exists_hom_of_homology N' E
    (fun _ _ => HomologicalComplex.single_obj_d ..) f
  let ψ : N ⟶ (singleFunctor C n).obj J := e.hom ≫ Q.map φ
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle ψ
  refine ⟨J, inferInstance, Z, ψ, g, δ, hT, (Z.isGE_iff n).2 fun j hj => ?_⟩
  have hm : Mono ((homologyFunctor C (j + 1)).map ψ) := by
    obtain hj' | hj' := (show j + 1 ≤ n by omega).lt_or_eq
    · exact (N.isZero_of_isGE n (j + 1) hj').mono _
    · obtain ⟨ε, hε⟩ := hφ (j + 1)
      have := mono_homologyFunctor_map φ ε (hε ▸ hf _ hj')
      rw [show (homologyFunctor C (j + 1)).map ψ = _ from Functor.map_comp _ _ _]
      exact mono_comp' inferInstance this
  have : Epi ((homologyFunctor C j).map g) := (HomologySequence.epi_homologyMap_mor₂_iff _ hT j
    (j + 1)).2 ((HomologySequence.mono_homologyMap_mor₁_iff _ hT j (j + 1)).1 hm)
  exact IsZero.of_epi ((homologyFunctor C j).map g)
    (((singleFunctor C n).obj J).isZero_of_isGE n j hj)

end Complexes

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (w : V.obj) [Algebra.Smooth k (V.p.obj w)]

/-- **Crystals in degrees at least zero embed into crystals of injective modules.** -/
theorem exists_injectiveCrystal {t : TStructure (PointCrystals w)}
    (ht : ∀ n M, t.ge n M ↔ ∀ i, i < n → IsZero ((pointCohomology w i).obj M))
    {M : PointCrystals w} (hM : t.ge 0 M) :
    ∃ (E Y : PointCrystals w) (f : M ⟶ E) (p : E ⟶ Y) (q : Y ⟶ M⟦(1 : ℤ)⟧),
      IsInjectiveCrystal w E ∧ t.ge 0 E ∧ t.ge 0 Y ∧
        Triangle.mk f p q ∈ distTriang (PointCrystals w) := by
  let F : DerivedCategory (ModuleCat.{u} (differentialOperators k (V.p.obj w))) ⥤
    PointCrystals w := crystal k (V.p.obj w)
  have : F.IsEquivalence := isEquivalence_crystal k (V.p.obj w)
  have hF (K) (n : ℤ) : Nonempty (F.obj (K⟦n⟧) ≅ (F.obj K)⟦n⟧) :=
    nonempty_crystal_shift_iso k (V.p.obj w) K n
  let c (Z : PointCrystals w) : F.obj ((toComplex w).obj Z) ≅ Z :=
    F.asEquivalence.counitIso.app Z
  have hge (n : ℤ) (Z : PointCrystals w) : t.ge n Z ↔ ((toComplex w).obj Z).IsGE n :=
    (ht n Z).trans (DerivedCategory.isGE_iff _ n).symm
  let N := (toComplex w).obj (M⟦(-1 : ℤ)⟧)
  have : N.IsGE 1 := (hge _ _).1 (t.ge_shift 0 (-1) 1 (by norm_num) _ hM)
  obtain ⟨J, hJ, Z, φ, g, δ, hT, hZ⟩ := exists_triangle_injective N 1
  obtain ⟨Q, q, d, hQ⟩ := distinguished_cocone_triangle (F.map φ)
  have hQ1 : t.ge 1 Q := (hge _ _).2
    (isGE_of_distTriang_map DerivedCategory.TStructure.t F (fun K => hF K _) hT hZ hQ (c Q))
  let K := (DerivedCategory.singleFunctor
    (ModuleCat.{u} (differentialOperators k (V.p.obj w))) 1).obj J
  have hK : t.ge 1 (F.obj K) := by
    have e : K ≅ (toComplex w).obj (F.obj K) := F.asEquivalence.unitIso.app K
    exact (hge _ _).2 (DerivedCategory.TStructure.t.isGE_of_iso e 1)
  let T := (CategoryTheory.shiftFunctor (Triangle (PointCrystals w)) (1 : ℤ)).obj
    (Triangle.mk (F.map φ) q d)
  have hT : T ∈ distTriang _ := Triangle.shift_distinguished _ hQ 1
  let a : M ≅ T.obj₁ :=
    ((shiftFunctorCompIsoId (PointCrystals w) (-1 : ℤ) 1 (by norm_num)).app M).symm ≪≫
      (shiftFunctor (PointCrystals w) (1 : ℤ)).mapIso (c (M⟦(-1 : ℤ)⟧)).symm
  refine ⟨T.obj₂, T.obj₃, a.hom ≫ T.mor₁, T.mor₂, T.mor₃ ≫ a.inv⟦(1 : ℤ)⟧' , ⟨J, hJ, ?_⟩,
    t.ge_shift 1 1 0 (by norm_num) _ hK, t.ge_shift 1 1 0 (by norm_num) _ hQ1,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ a (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · obtain ⟨i⟩ := hF K 1
    exact ⟨i.symm ≪≫
      F.mapIso (((DerivedCategory.singleFunctors _).shiftIso 1 0 1 (by norm_num)).app J)⟩
  · exact Category.comp_id _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (T.mor₃ ≫ ·)
      ((shiftFunctor (PointCrystals w) (1 : ℤ)).mapIso a).inv_hom_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))

end SatakeTheory.MainEquivalence

end
