import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.ExtensionDual
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DualityLevel
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.SimpleObjects

/-!
# Intersection cohomology modules are self-dual

Duality is an exact involution on holonomic modules, so the dual of a simple one is simple and has
the same support. At a level the dual of `IC_m` is therefore a simple equivariant module living on
the closure of the cell of `m` and not vanishing at `t^m`, which is `IC_m` again.

## Main results

* `LanglandsSatake.isSimpleDModule_of_iso_duality`: duality keeps simple holonomic modules.
* `LanglandsSatake.nonempty_duality_iso_intersectionCohomology`: `D IC_m ≅ IC_m`.
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement SatakePackage.LanglandsStatement Opposite TopologicalSpace

namespace SatakePackage.LanglandsSatake

open SatakePackage

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- If the dual of a holonomic `M` is `M'`, the dual of `M'` is `M`. -/
theorem nonempty_duality_iso_of_iso_duality (hM : IsHolonomicDModule M)
    (e : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M') :
    Nonempty ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M')) ≅
      (DerivedCategory.singleFunctor _ 0).obj M) := by
  have := isIso_biduality_app_single X (isHolonomicDModule_iff.1 hM).1 0
  exact ⟨(duality X).mapIso e.op ≪≫
    (asIso ((biduality X).app ((DerivedCategory.singleFunctor _ 0).obj M))).symm⟩

/-- Duality turns monomorphisms of holonomic modules into epimorphisms. -/
theorem epi_of_mono_of_map_eq_duality {Y Y' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : Y ⟶ M) [Mono g] (hY : isQuasicoherentDModule X Y) (hM : IsHolonomicDModule M)
    (b : (DerivedCategory.singleFunctor _ 0).obj M' ≅
      (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))
    (c : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj Y)) ≅
      (DerivedCategory.singleFunctor _ 0).obj Y')
    {φ : M' ⟶ Y'} (hφ : (DerivedCategory.singleFunctor _ 0).map φ =
      b.hom ≫ (duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op ≫ c.hom) : Epi φ := by
  have hsh : (ShortComplex.mk g (cokernel.π g) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel g }
  have hQ := hM.of_epi (cokernel.π g) (isQuasicoherentDModule_cokernel g hY hM.isQuasicoherent)
  obtain ⟨h, hT⟩ := exists_distinguished_duality_map X hsh.singleTriangle_distinguished
  have : Epi ((DerivedCategory.homologyFunctor _ 0).map
      ((duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1 rfl).2
      ((isZero_homology_duality_single hQ (n := 1) one_ne_zero).eq_of_tgt _ _)
  have : Epi ((DerivedCategory.singleFunctor _ 0 ⋙ DerivedCategory.homologyFunctor _ 0).map φ) := by
    rw [Functor.comp_map, hφ, Functor.map_comp, Functor.map_comp]
    infer_instance
  refine ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M')
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Y') ?_)).1 this
  exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.naturality φ).symm

/-- A map of holonomic modules is invertible when its dual is. -/
theorem isIso_of_isIso_map_duality {Y : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : Y ⟶ M) (hY : IsHolonomicDModule Y) (hM : IsHolonomicDModule M)
    [IsIso ((duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op)] : IsIso g := by
  let s := DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  have := isIso_biduality_app_single X (isHolonomicDModule_iff.1 hY).1 0
  have := isIso_biduality_app_single X (isHolonomicDModule_iff.1 hM).1 0
  have hn := (biduality X).naturality (s.map g)
  have : IsIso (((duality X).rightOp ⋙ duality X).map (s.map g)) :=
    inferInstanceAs (IsIso ((duality X).map ((duality X).map (s.map g).op).op))
  have : IsIso (s.map g ≫ (biduality X).app (s.obj M)) :=
    hn.symm ▸ (inferInstance : IsIso ((biduality X).app (s.obj Y) ≫
      ((duality X).rightOp ⋙ duality X).map (s.map g)))
  have : IsIso (s.map g) := IsIso.of_isIso_comp_right (s.map g) ((biduality X).app (s.obj M))
  exact isIso_of_fully_faithful s g

/-- **Duality keeps simple holonomic modules.** -/
theorem isSimpleDModule_of_iso_duality (hM : IsHolonomicDModule M) (hS : IsSimpleDModule M)
    (hM' : IsHolonomicDModule M')
    (e : (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj M') : IsSimpleDModule M' := by
  obtain ⟨hq, hs⟩ := hS
  obtain ⟨b⟩ := nonempty_duality_iso_of_iso_duality hM e
  let s := DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0
  refine ⟨hM'.isQuasicoherent, ⟨fun {Y} g _ => ⟨fun _ h => ?_, fun hne => ?_⟩⟩⟩
  · have h0 : 𝟙 M' = 0 := by
      have h' := congrArg (fun q => q.hom) ((IsIso.inv_hom_id g).symm.trans
        ((congrArg (inv g ≫ ·) h).trans comp_zero))
      exact h'
    have hz : IsZero (s.obj M) :=
      ((duality X).map_isZero (s.map_isZero ((IsZero.iff_id_eq_zero _).2 h0)).op).of_iso b.symm
    exact Simple.not_isZero (⟨M, hq⟩ : DModule X) ((IsZero.iff_id_eq_zero _).2
      (ObjectProperty.hom_ext _ (((IsZero.iff_id_eq_zero _).1
        ((H.map_isZero hz).of_iso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm)))))
  · have : Mono g.hom := inferInstanceAs (Mono ((isQuasicoherentDModule X).ι.map g))
    have hY : IsHolonomicDModule Y.obj := hM'.of_mono g.hom Y.property
    obtain ⟨Y', hY', ⟨c⟩⟩ := exists_isHolonomicDModule_iso_duality hY
    let φ : M ⟶ Y' := s.preimage (b.inv ≫ (duality X).map (s.map g.hom).op ≫ c.hom)
    have hφ : s.map φ = b.inv ≫ (duality X).map (s.map g.hom).op ≫ c.hom := s.map_preimage _
    have : Epi φ := epi_of_mono_of_map_eq_duality g.hom Y.property hM' b.symm c hφ
    have : Mono φ := by
      let φ' : (⟨M, hq⟩ : DModule X) ⟶ ⟨Y', hY'.isQuasicoherent⟩ := ObjectProperty.homMk φ
      have hne' : φ' ≠ 0 := fun h => hne (ObjectProperty.hom_ext _ (by
        have := isIso_biduality_app_single X (isHolonomicDModule_iff.1 hM').1 0
        refine DerivedCategory.singleFunctor_map_eq_zero_of_natTrans (biduality X) g.hom ?_
        rw [← cancel_mono c.hom, ← cancel_epi b.inv, ← hφ, show φ = 0 from congrArg (·.hom) h,
          Functor.map_zero, zero_comp, comp_zero]))
      have : Mono φ' := mono_of_nonzero_from_simple hne'
      exact inferInstanceAs (Mono ((isQuasicoherentDModule X).ι.map φ'))
    have : IsIso φ := isIso_of_mono_of_epi φ
    have : IsIso ((duality X).map (s.map g.hom).op) := by
      have : IsIso (b.inv ≫ (duality X).map (s.map g.hom).op ≫ c.hom) := hφ ▸ inferInstance
      have := IsIso.of_isIso_comp_left b.inv ((duality X).map (s.map g.hom).op ≫ c.hom)
      exact IsIso.of_isIso_comp_right _ c.hom
    have : IsIso g.hom := isIso_of_isIso_map_duality g.hom hY hM'
    have : IsIso ((isQuasicoherentDModule X).ι.map g) := this
    exact isIso_of_fully_faithful (isQuasicoherentDModule X).ι g

end

attribute [local instance] MatrixRealisation.smooth_latticeAmbient zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]

include hG

/-- **`IC_m` is self-dual.** -/
theorem nonempty_duality_iso_intersectionCohomology {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) :
    Nonempty ((duality (ρ.latticeAmbient N k)).obj
        (op ((DerivedCategory.singleFunctor _ 0).obj A)) ≅
      (DerivedCategory.singleFunctor _ 0).obj A) := by
  have : Algebra.Smooth k H := hG.1
  have hAs := MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ hm hA
  obtain ⟨A', hA', ⟨e⟩⟩ := exists_isSatakeModule_iso_duality ρ P N hAs
  obtain ⟨e'⟩ := nonempty_duality_iso_of_iso_duality hAs.1 e
  have hS := isSimpleDModule_of_iso_duality hAs.1
    (MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hm hA) hA'.1 e
  have hpt : ρ.loopClosedPoint N (P.loopPoint m) ∈ ρ.schubertCell P N m :=
    ((ρ.schubertCell_inter_closedPoints hG P hm).superset ⟨_, ⟨hA.1, 1, by simp⟩, rfl⟩).1
  obtain ⟨i⟩ := ρ.nonempty_iso_intersectionCohomology_of_support hG P hm hA hS
    (isZeroOn_of_iso_duality hAs.1 e hA.2.isZeroOn)
    (fun W hW h => hA.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P m)
      (ρ.isIrreducible_schubertCell hG P hm hA.1) W.isOpen.isClosed_compl
      (by
        convert isZeroOn_of_iso_duality hA'.1 e' h using 1
        ext x
        simp) hpt hW)
    (fun _ _ _ hE => hE A' hA'.1.isQuasicoherent hA'.2.2)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso i⟩

end SatakePackage.LanglandsSatake

end
