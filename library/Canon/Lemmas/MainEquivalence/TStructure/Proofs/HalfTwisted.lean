import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.MainEquivalence.TStructure.FullyFaithful
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# t-structures on half-twisted crystals

The half-twisted crystals are the crystals on a gerbe of square roots on which the involution of the
gerbe is minus one.  Truncations are functorial, so a truncation of a half-twisted crystal is
half-twisted, and a t-structure on all crystals on the gerbe restricts to the half-twisted ones.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ofHalfTwisted`: the inclusion of homotopy categories, which is fully
  faithful and exact and preserves coproducts.
* `SatakeTheory.MainEquivalence.exists_tStructure_halfTwisted`: the t-structure.
-/

noncomputable section

universe u

open CategoryTheory Category Limits Triangulated Simplicial Opposite SSet DerivedGeometry
  LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The crystals on the gerbe of square roots of a half-twisted crystal. -/
abbrev ofHalfTwisted : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham) :=
  StableHomotopy.map _ _ (halfTwisted L).ι

instance full_ofHalfTwisted : (ofHalfTwisted L).Full :=
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  (OneLabel.full_faithful_fullSubcomplex_ι _).1

instance faithful_ofHalfTwisted : (ofHalfTwisted L).Faithful :=
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  (OneLabel.full_faithful_fullSubcomplex_ι _).2

instance commShift_ofHalfTwisted : (ofHalfTwisted L).CommShift ℤ :=
  (StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham)
    (preservesSmallColimits_halfTwisted_ι L)).choose

instance isTriangulated_ofHalfTwisted : (ofHalfTwisted L).IsTriangulated :=
  (StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_halfTwisted L)
    (hD := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham)
    (preservesSmallColimits_halfTwisted_ι L)).choose_spec

instance preservesCoproducts_ofHalfTwisted (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (ofHalfTwisted L) :=
  FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_halfTwisted L)
    (preservesSmallColimits_halfTwisted_ι L) J

/-- Half-twisted crystals are those on which the involution is minus one. -/
theorem mem_halfTwisted_iff_eq_neg
    (F : StableHomotopy (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham)) :
    F.as.as ∈ (halfTwisted L).obj (op ⦋0⦌) ↔ involutionClass L F.as.as = -𝟙 F :=
  let : Preadditive (hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) :=
    inferInstanceAs (Preadditive (StableHomotopy
      (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham)))
  mem_halfTwisted_iff_involution L F.as.as

/-- **A t-structure on the crystals on a gerbe of square roots** restricts to the half-twisted
ones. -/
theorem exists_tStructure_halfTwisted
    (t : TStructure (StableHomotopy
      (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham))) :
    ∃ s : TStructure (StableHomotopy (isStableCategory_halfTwisted L)), ∀ n F,
      (s.le n F ↔ t.le n ((ofHalfTwisted L).obj F)) ∧
        (s.ge n F ↔ t.ge n ((ofHalfTwisted L).obj F)) := by
  refine ⟨t.ofFullyFaithful (ofHalfTwisted L) fun F => ?_, fun n F => ⟨Iff.rfl, Iff.rfl⟩⟩
  let A := (ofHalfTwisted L).obj F
  let i : (t.truncLE 0).obj A ⟶ A := (t.truncLEι 0).app A
  have hF : involutionClass L A.as.as = -𝟙 A := (mem_halfTwisted_iff_eq_neg L A).1 F.as.as.2
  have h : i ≫ (-𝟙 A) = (-𝟙 _) ≫ i := by simp
  have := t.isLE_truncLE_obj A 0 0 le_rfl
  refine ⟨hoObj ⟨((t.truncLE 0).obj A).as.as, (mem_halfTwisted_iff_eq_neg L _).2 ?_⟩, ⟨Iso.refl _⟩⟩
  refine t.to_truncLE_obj_ext (Y := (t.truncLE 0).obj A)
    ((involutionClass_naturality L i).symm.trans ((congrArg (i ≫ ·) hF).trans h))

end SatakeTheory.MainEquivalence
