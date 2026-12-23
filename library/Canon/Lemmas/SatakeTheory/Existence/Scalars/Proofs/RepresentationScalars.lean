import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RepresentationEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.RepresentationPoints
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ModuleScalars
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Multiples of representations as multiples of sections

Representations in degree zero form a full subcategory of the sections of modules over the trivial
torsors, and homotopic maps between complexes in degree zero are equal.  So multiplication of a
representation by a scalar is multiplication of its section, as the values at the origin show.

## Main results

* `SatakeTheory.toSectionsHo_map_smul`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.TrivialTorsors DerivedGeometry.PerfectStacks DerivedGeometry.Comod
open SSet.Truncated (HomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace SatakeTheory

section General

/-- Endomorphisms with one image below have one image above. -/
theorem map_eq_of_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y : C}
    {b b' : X ⟶ X} {e : X ⟶ Y} {m m' : Y ⟶ Y} [IsIso (F.map e)] (h : F.map b = F.map b')
    (hm : b ≫ e = e ≫ m) (hm' : b' ≫ e = e ≫ m') : F.map m = F.map m' := by
  rw [← cancel_epi (F.map e), ← F.map_comp, ← hm, F.map_comp, h, ← F.map_comp, hm', F.map_comp]

/-- Homotopic maps of modules in degree zero are equal. -/
theorem eq_of_homClass_eq {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}
    (hM : ∀ x, x ∈ M.deg 0) (hN : ∀ x ∈ N.deg 1, x = 0) {c c' : DGModule.homCycles M N 0}
    (h : DGModule.homClass c = DGModule.homClass c') : c = c' := by
  obtain ⟨g, hg, hd⟩ := (DGModule.homClass_eq_zero_iff (c - c')).1 (sub_eq_zero.2 h)
  have h₀ : ∀ x, g x = 0 := fun x => hN _ (zero_add (1 : ℤ) ▸ hg.1 (hM x))
  refine Subtype.ext (AddMonoidHom.ext fun x => sub_eq_zero.1 ?_)
  refine (DFunLike.congr_fun hd x).symm.trans ?_
  rw [DGModule.homD_apply, h₀, h₀, map_zero, smul_zero, sub_zero]

/-- Maps of semifree modules in degree zero with one class are equal. -/
theorem eq_of_moduleHo_map_eq {k : Type u} [Field k] [CharZero k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModuleCat R.1.obj}
    (hP : ∀ x, x ∈ (SemifreeModule.toDGModule P).deg 0)
    (hQ : ∀ x ∈ (SemifreeModule.toDGModule Q).deg 1, x = 0) {m m' : P ⟶ Q}
    (h : (moduleHo R).map m = (moduleHo R).map m') (x) :
    m.hom.toLinearMap x = m'.hom.toLinearMap x := by
  have key : HomotopyCategory.homMk (chainMapEdge (R := R)
      (DGModule.homCycleOfHom m.hom)).toTruncated = HomotopyCategory.homMk (chainMapEdge (R := R)
        (DGModule.homCycleOfHom m'.hom)).toTruncated :=
    (Arrow.mk_inj _ _).1 ((arrowMk_homMk_eq_moduleHo_map m _ rfl).trans
      ((congrArg Arrow.mk h).trans (arrowMk_homMk_eq_moduleHo_map m' _ rfl).symm))
  exact DFunLike.congr_fun (congrArg Subtype.val
    (eq_of_homClass_eq hP hQ (homMk_chainMapEdge_eq_iff.1 key))) x

end General

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The value at the origin of the section of a complex. -/
theorem sectionsValue_toSections (M : ComoduleComplex k H) :
    (sectionsValueUnderlying k H).app (op ⦋0⦌) ((toSectionsUnderlying k H).app (op ⦋0⦌)
      (nerveEquiv.symm (ComoduleTuple.point M))) =
      moduleObject (resolvedGround k) (originModule M) := by
  obtain ⟨g, hg, -⟩ := exists_originModule_map (𝟙 (ComoduleTuple.point M))
  exact (Edge.src_eq _).symm.trans ((congrArg ((moduleCategory _).δ 1) hg).trans (Edge.src_eq _))

/-- The value of a multiple of the section of a complex. -/
theorem arrowMk_valueHo_sectionScalar (M : ComoduleComplex k H) (c : k) :
    Arrow.mk ((valueHo k H).map (sectionScalar (a := resolutionsMap k H)
        ((toSectionsHo k H).obj (ComoduleTuple.point M)) c)) =
      Arrow.mk ((moduleHo (groundSemifree k)).map (InducedCategory.homMk
        (SemifreeModule.baseChangeHom (resolvedToGround k).hom
          (scalarHom (originModule M).toDGModule c)) : originObj M ⟶ originObj M)) := by
  let x := (toSectionsUnderlying k H).app (op ⦋0⦌) (nerveEquiv.symm (ComoduleTuple.point M))
  have key : ∀ {p : ℕ}, p = 1 → ∀ e : Edge x x, e =
      ((sectionScaling (resolutionsMap k H)).onFibre (NFin.pt 1)).scaleEdge (Edge.id x)
        (extendScalars fun _ : Fin p => c) →
      Arrow.mk ((valueHo k H).map (HomotopyCategory.homMk e.toTruncated)) =
        Arrow.mk ((moduleHo (groundSemifree k)).map (InducedCategory.homMk
          (SemifreeModule.baseChangeHom (resolvedToGround k).hom
            (scalarHom (originModule M).toDGModule c)) : originObj M ⟶ originObj M)) := by
    rintro p hp e rfl
    refine (congrArg Arrow.mk (congrArg (baseChangeHo k).map
      (mapHomotopyCategory_homMk _ _))).trans (arrowMk_baseChangeHo_map
        (scalarHom (originModule M).toDGModule c) (Edge.map _ (sectionsValueUnderlying k H)) ?_)
    exact app_scaleEdge (originModule M) c (originVertex k H) sectionsValueUnderlying_ι
      (sectionsValue_toSections M) hp
  exact key (congrArg (fun f : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
    FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) x))) (fibre_ι_comp (sectionsProj k H) _)) _ rfl

instance full_toComod : (toComod k H).Full where
  map_surjective f := ⟨⟨f.1, f.2⟩, rfl⟩

variable [Algebra.FiniteType k H]

variable (k H) in
/-- **Maps between the sections of representations** are maps of representations. -/
theorem full_toSectionsHo : (degreeZeroPoint k H ⋙ toSectionsHo k H).Full := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  exact Functor.Full.of_iso (F := toComod k H ⋙ DerivedCategory.singleFunctor _ 0 ⋙ Φ)
    (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ _ 0)
      Φ ≪≫ Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight degreeZeroCochainIso.symm (DerivedCategory.Q ⋙ Φ) ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (degreeZeroPoint k H) i)

/-- **Multiplication of a representation by a scalar** is that of its section. -/
theorem toSectionsHo_map_smul (V : FDComod.{u, u} k H) (c : k) :
    (toSectionsHo k H).map ((degreeZeroPoint k H).map (c • 𝟙 V)) =
      sectionScalar (a := resolutionsMap k H) ((toSectionsHo k H).obj
        ((degreeZeroPoint k H).obj V)) c := by
  obtain ⟨f, hf⟩ := (full_toSectionsHo k H).map_surjective (X := V) (Y := V)
    (sectionScalar (a := resolutionsMap k H) ((toSectionsHo k H).obj
      ((degreeZeroPoint k H).obj V)) c)
  refine (congrArg (degreeZeroPoint k H ⋙ toSectionsHo k H).map ?_).trans hf
  let φ : ComoduleTuple.point (degreeZero V) ⟶ ComoduleTuple.point (degreeZero V) :=
    (degreeZeroPoint k H).map f
  obtain ⟨b, hb, hsq⟩ := exists_valueHo_map φ
  let b' : originObj (degreeZero V) ⟶ originObj (degreeZero V) := InducedCategory.homMk
    (SemifreeModule.baseChangeHom (resolvedToGround k).hom
      (scalarHom (originModule (degreeZero V)).toDGModule c))
  let m' : @Quiver.Hom (SemifreeModuleCat (groundAlgebra k).obj) _ (degreeZero V).model
    (degreeZero V).model := InducedCategory.homMk (scalarHom (degreeZero V).model.toDGModule c)
  have h₁ : (moduleHo (groundSemifree k)).map b = (moduleHo (groundSemifree k)).map b' :=
    (Arrow.mk_inj _ _).1 (hb.symm.trans ((congrArg (fun x => Arrow.mk ((valueHo k H).map x))
      hf).trans (arrowMk_valueHo_sectionScalar (degreeZero V) c)))
  have h₂ : b' ≫ originArrow (degreeZero V) = originArrow (degreeZero V) ≫ m' :=
    InducedCategory.hom_ext ((congrArg (· ≫ originModelMap (degreeZero V))
      (baseChangeHom_scalarHom _ _ c)).trans (scalarHom_comp _ c))
  have := isIso_moduleHo_originArrow (degreeZero V)
  have h₃ := eq_of_moduleHo_map_eq (R := groundSemifree k) (P := (degreeZero V).model)
    (Q := (degreeZero V).model) (fun x => ?_) (fun x hx => ?_) (map_eq_of_comp _ h₁ hsq h₂)
  · refine Subtype.ext (LinearMap.ext fun v => (degreeZero V).toModel.injective ?_)
    exact ((degreeZero V).toModel.map_smul c v).trans ((h₃ _).symm.trans
      (modelModule_map_apply φ 0 (toZero V v)))
  · obtain ⟨v, rfl⟩ := (degreeZero V).toModel.surjective x
    exact (degreeZero V).toModel_mem (toZero V v).2
  · refine ((degreeZero V).toModel.apply_symm_apply x).symm.trans (Eq.trans (congrArg _ ?_)
      (map_zero (degreeZero V).toModel))
    exact eq_zero_of_mem_zeroGrading one_ne_zero ((degreeZero V).toModel_symm_mem hx)

end SatakeTheory

end
