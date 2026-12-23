/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PartsRestriction
import Canon.Lemmas.SatakeTheory.LoopCoproduct.SliceFunctor
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateHolonomic

/-!
# The functions of a family and of its fibre

Let `i : X ⟶ T` be a section of a smooth map of relative dimension one. The inverse image along `i`
of the functions of `T` is the functions of `X` shifted by one, and on the parts of `T` of one
dimension the functions are constant.

## Main results

* `SatakeTheory.LoopCoproduct.nonempty_star_holStructureModule_iso`
* `SatakeTheory.LoopCoproduct.bijective_star_map_holStructureModule`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X T : SmoothVariety k}

/-- **The functions on a slice** are those of the family, up to a shift. -/
theorem nonempty_star_holStructureModule_iso (i : X ⟶ T) (p : T ⟶ X)
    [SmoothOfRelativeDimension 1 p.hom.left] (hip : i ≫ p = 𝟙 X) :
    Nonempty ((I.operations.star i).obj (holStructureModule.{w} T) ≅
      (holStructureModule X)⟦(1 : ℤ)⟧) := by
  let O := I.operations
  obtain ⟨e⟩ : Nonempty ((O.star p).obj (holStructureModule.{w} X) ≅
      (holStructureModule T)⟦(-1 : ℤ)⟧) := nonempty_holStar_structureModule_iso I p 1
  let a : holStructureModule.{w} T ≅ ((O.star p).obj (holStructureModule X))⟦(1 : ℤ)⟧ :=
    (shiftFunctorCompIsoId (Hol.{w} T) (-1 : ℤ) 1 (by simp)).symm.app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso e.symm
  exact ⟨(O.star i).mapIso a ≪≫ ((O.star i).commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso ((O.starComp i p).some.app _ ≪≫
      (eqToIso (congrArg O.star hip)).app _ ≪≫ (O.star_id X).some.app _)⟩

/-- The functions of a variety of one dimension are constant. -/
theorem exists_holStructureModule_iso_star (n : ℕ) [SmoothOfRelativeDimension n X.obj.hom] :
    ∃ B : Hol.{w} (point (k := k)),
      Nonempty (holStructureModule X ≅ (I.operations.star (toPoint X)).obj B) := by
  have : SmoothOfRelativeDimension n (toPoint X).hom.left :=
    inferInstanceAs (SmoothOfRelativeDimension n X.obj.hom)
  obtain ⟨e⟩ := nonempty_holStar_structureModule_iso I (toPoint X) n
  exact ⟨(holStructureModule point)⟦(n : ℤ)⟧,
    ⟨(shiftFunctorCompIsoId (Hol.{w} X) (-(n : ℤ)) n (by simp)).symm.app _ ≪≫
      (shiftFunctor _ (n : ℤ)).mapIso e.symm ≪≫
        ((I.operations.star (toPoint X)).commShiftIso (n : ℤ)).symm.app _⟩⟩

/-- On the parts of one dimension the functions are constant. -/
theorem exists_pull_holStructureModule_iso (n : ℕ) : ∃ B : Hol.{w} (point (k := k)),
    Nonempty ((I.operations.pull (openInclusion T (dimensionLocus T.obj n))).obj
        (holStructureModule T) ≅ (I.operations.pull (openInclusion T (dimensionLocus T.obj n))).obj
          ((I.operations.star (toPoint T)).obj B)) := by
  let O := I.operations
  let j := openInclusion T (dimensionLocus T.obj n)
  have : SmoothOfRelativeDimension 0 j.hom.left :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (dimensionLocus T.obj n).ι)
  obtain ⟨e⟩ := nonempty_holPull_structureModule_iso (P := P) j 0
  obtain ⟨B, ⟨b⟩⟩ := exists_holStructureModule_iso_star I (X := dimensionPart T n) n
  exact ⟨B, ⟨e ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫ b ≪≫
    (eqToIso (congrArg O.star (hom_ext_point _ (j ≫ toPoint T)))).app B ≪≫
    (O.starComp j (toPoint T)).some.symm.app B ≪≫ (O.nonempty_star_iso_pull j).some.app _⟩⟩

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- **Restriction to a fibre** is bijective on the classes of the functions when it is on those of
the constant complexes. -/
theorem bijective_star_map_holStructureModule (i : X ⟶ T) {D : T.obj.left.Opens}
    (h : ∀ (B : Hol.{w} (point (k := k))) (K : Hol.{w} T)
      (t : (I.operations.star (toPoint T)).obj B ⟶ K), IsClosedPart I.operations D t →
        ∀ B' : Hol.{w} (point (k := k)), Function.Bijective fun f :
          (I.operations.star (toPoint T)).obj B' ⟶ K => (I.operations.star i).map f)
    {K : Hol.{w} T} {t : holStructureModule T ⟶ K} (ht : IsClosedPart I.operations D t) (a : ℤ) :
    Function.Bijective fun f : holStructureModule T ⟶ K⟦a⟧ => (I.operations.star i).map f := by
  let O := I.operations
  let j := fun n : PartIndex T => openInclusion T (dimensionLocus T.obj n)
  have hr : ∀ n, (toSchemeHom (j n)).opensRange = dimensionLocus T.obj n := fun n =>
    Scheme.Opens.opensRange_ι _
  refine bijective_star_map_of_parts j (P.holSplitFamily j (fun n n' hn => ?_) ?_) i h
    (fun n => exists_pull_holStructureModule_iso I n) (fun n => ?_) (ht.shift a)
  · show _ ⊓ _ = ⊥
    rw [hr, hr]
    exact pairwise_disjoint_dimensionLocus T.obj (Subtype.coe_ne_coe.2 hn)
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus T.obj).ge (Opens.mem_top x))
    exact Opens.mem_iSup.2 ⟨⟨n, fun h => (h ▸ hn : x ∈ (⊥ : T.obj.left.Opens))⟩, (hr _).ge hn⟩
  · obtain ⟨B, ⟨b⟩⟩ := exists_pull_holStructureModule_iso I (T := T) n
    exact ⟨B⟦a⟧, ⟨((O.pull (j n)).commShiftIso a).app _ ≪≫ (shiftFunctor _ a).mapIso b ≪≫
      (((O.pull (j n)).commShiftIso a).app _).symm ≪≫ (O.pull (j n)).mapIso
        (((O.star (toPoint T)).commShiftIso a).app B).symm⟩⟩

end SatakeTheory.LoopCoproduct

end
