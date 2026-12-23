import Canon.Other.Proofs.HigherCategory.Morita.BimoduleFamily
import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.HigherCategory.Morita.Monoidal
import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.HigherCategory.SegalSpace.UnderlyingNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.BinaryComposite
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.MonoidalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.OuterDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.FamilyStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Inner
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Gamma
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Replacement

/-!
# Proof: the higher Morita category of `E_n`-algebras
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

-- `ReflQuiver.toQuiver`, met first with these imports, is not the instance of the statement.
attribute [local instance 2000] CategoryStruct.toQuiver in
/-- The higher Morita category of an `E_n`-monoidal quasicategory with good relative tensor
products exists, symmetric monoidal or `E_m`-monoidal when that structure is.

Route: follows Haugseng, Sections 4 and 5. Lemma 4.17, the sifted bar index:
`MultiSimplex.isWeakEquivalence_nerve_diag_barIndex`. Lemma 4.19 and Lemma 5.20: good tensor
products, which the definition asks in every direction, give stable colimits along lines by
`EnMonoidalQuasicategory.hasStableLineColimits_of_hasBarColimits`. Corollary 4.20 and Proposition
5.19, composite algebras as left extensions: `NerveSection.exists_leftExtension_of_colimits` and
`rlp_levelToCellular`. Proposition 4.22 to Corollary 5.25, Segal conditions:
`EnMonoidalQuasicategory.hasCellularGluing` and
`EnMonoidalQuasicategory.isNUpleSegalSpace_moritaUple`. Corollaries 4.38 and 5.30, restriction:
`BimoduleFamily.IsRelativeTensorComposite.restrict`. Definition 5.33:
`MultiSimplicialSpace.exists_underlying` and `MultiSimplicialSpace.exists_isCompletion`; that
every cell of the completion is equivalent to one before it:
`MultiSimplicialSpace.IsCompletion.surjective_π₀`; completions of monoidal structures:
`MultiSimplicialSpace.exists_isInnerCompletion` and
`GammaSpace.IsCompletion.isSymmetricMonoidalCompleteNFoldSegalSpace`. Departures: composite
algebras are handled as sections of relative nerves on slices, the Segal condition is proved by
extending sections from the two pieces of a cut rather than by operadic trivial cofibrations, and
underlying fold Segal spaces are taken after injective replacement. -/
theorem moritaCategory_exists_proved (n : ℕ) (hn : 1 ≤ n) :
    (∀ C : EnMonoidalQuasicategory.{u} n, HasGoodEnRelativeTensorProducts C →
      C.moritaUple.IsNUpleSegalSpace ∧
      Function.Bijective (fun x : C.moritaUple.Object ↦
        EnAlgebra.ofObject (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram) x) ∧
      (∀ v : MultiSimplex (n + 1),
        Function.Injective (fun x : (C.moritaUple.obj (op v)) _⦋0⦌ ↦ BimoduleFamily.ofCell
          (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram) x) ∧
        (∀ B : BimoduleFamily C.diagram v, B.IsRelativeTensorComposite ↔
          ∃ x : (C.moritaUple.obj (op v)) _⦋0⦌, BimoduleFamily.ofCell
            (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram) x = B) ∧
        ((∀ i : Fin n, (v i.castSucc).len ≤ 1) →
          ∀ B : BimoduleFamily C.diagram v, B.IsRelativeTensorComposite) ∧
        ∀ (v' : MultiSimplex (n + 1)) (g : v' ⟶ v) (x : (C.moritaUple.obj (op v)) _⦋0⦌),
          BimoduleFamily.ofCell (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram)
              ((C.moritaUple.map g.op).app (op ⦋0⦌) x) =
            (BimoduleFamily.ofCell (F := (Functor.const (Discrete PUnit.{1})).obj C.diagram)
              x).restrict g) ∧
      ∃ (X U A : MultiSimplicialSpace.{u} (n + 1)) (j : C.moritaUple ⟶ X) (ι : U ⟶ X)
        (η : U ⟶ A),
        IsLevelwiseWeakEquivalence j ∧ MultiSimplicialSpace.IsUnderlyingNFold ι ∧
        MultiSimplicialSpace.IsCompletion η ∧ A.IsCompleteNFoldSegalSpace ∧
        ∀ (v : MultiSimplex (n + 1)) (a : (A.obj (op v)) _⦋0⦌),
          ∃ (x : (C.moritaUple.obj (op v)) _⦋0⦌) (y : (U.obj (op v)) _⦋0⦌),
            SSet.π₀.mk ((ι.app (op v)).app (op ⦋0⦌) y) =
                SSet.π₀.mk ((j.app (op v)).app (op ⦋0⦌) x) ∧
              SSet.π₀.mk ((η.app (op v)).app (op ⦋0⦌) y) = SSet.π₀.mk (X := A.obj (op v)) a) ∧
    (∀ (m : ℕ) (C : EnMonoidalQuasicategory.{u} (m + n)),
      ∃ D : EnMonoidalQuasicategory.{u} n, D.diagram = C.outerDiagram.obj (op fun _ ↦ ⦋1⦌) ∧
        (HasGoodEnRelativeTensorProducts D →
        Nonempty ((Functor.curry.obj (moritaSpace C.outerDiagram)).obj (op fun _ ↦ ⦋1⦌) ≅
          D.moritaUple) ∧
        ∃ (X U A : MultiSimplicialSpace.{u} (m + (n + 1)))
          (j : MultiSimplicialSpace.outerInnerEquiv.functor.obj
            (Functor.curry.obj (moritaSpace C.outerDiagram)) ⟶ X)
          (ι : U ⟶ X) (η : U ⟶ A), IsLevelwiseWeakEquivalence j ∧
          MultiSimplicialSpace.IsInnerUnderlyingNFold ι ∧
          MultiSimplicialSpace.IsInnerCompletion η ∧ MultiSimplicialSpace.IsKTuplyMonoidal A)) ∧
    ∀ S : SymmetricMonoidalQuasicategory.{u},
      ∃ C : EnMonoidalQuasicategory.{u} n, C.diagram = (S.gridDiagram n).obj (SegalGamma.mk 1) ∧
        (HasGoodEnRelativeTensorProducts C →
        Nonempty ((Functor.curry.obj (S.moritaGamma n)).obj (SegalGamma.mk 1) ≅ C.moritaUple) ∧
        ∃ (X U A : GammaSpace.{u} (n + 1)) (j : S.moritaGamma n ⟶ X) (ι : U ⟶ X) (η : U ⟶ A),
          IsLevelwiseWeakEquivalence j ∧ GammaSpace.IsUnderlyingNFold ι ∧
          GammaSpace.IsCompletion η ∧ A.IsSymmetricMonoidalCompleteNFoldSegalSpace) := by
  refine ⟨fun C hC ↦ ?_, fun m C ↦ ?_, fun S ↦ ?_⟩
  · have hline : C.HasStableLineColimits :=
      EnMonoidalQuasicategory.hasStableLineColimits_of_hasBarColimits hn C hC
    have hc := C.moritaUple_cells (fun hv B ↦ B.isRelativeTensorComposite_of_le_one hv)
      fun B hB g ↦ hB.restrict hline (fun _ hs ξ h ↦ hs.isTensorStable_activeCylinder ξ h) g
    have hsegal := C.isNUpleSegalSpace_moritaUple hC
    refine ⟨hsegal, hc.1, hc.2, ?_⟩
    obtain ⟨X, j, -, hX, hj⟩ := InjectiveReplacement.exists_replacement hsegal.isKan
    obtain ⟨U, ι, hι⟩ :=
      MultiSimplicialSpace.exists_underlying X hX (hsegal.of_levelwise hj hX.kanComplex_obj)
    obtain ⟨A, η, hη⟩ := MultiSimplicialSpace.exists_isCompletion hι.isNFold
    exact ⟨X, U, A, j, ι, η, hj, hι, hη, hη.isComplete, fun v a ↦
      exists_cell_of_completion v (hj _).bijective_mapπ₀.2 (hη.surjective_π₀ v) a⟩
  · obtain ⟨D, hD⟩ := EnMonoidalQuasicategory.exists_underlying C
    refine ⟨D, hD, fun hgood ↦ ?_⟩
    have hst := hasStableFamilies_outerDiagram_of_good hn C D hD hgood
    refine ⟨nonempty_moritaSpace_iso_moritaUple D hD fun s hs ↦ hst _ s hs, ?_⟩
    rw [MultiSimplicialSpace.outerInnerEquiv_curry]
    obtain ⟨h, hs, hc⟩ :=
      C.segalMonoid_outerDiagram D hD hst (D.isNUpleSegalSpace_moritaUple hgood)
    obtain ⟨X, U, j, ι, hj, hι, hsU, hcU⟩ :=
      MultiSimplicialSpace.exists_replacement_inner_underlying
        ((MultiSimplex.splitOuterOp m (n + 1)).functor ⋙ moritaSpace C.outerDiagram) h hs hc
    obtain ⟨A, η, hη, hA⟩ :=
      MultiSimplicialSpace.exists_isInnerCompletion U (fun a ↦ (hι a).isNFold) hsU hcU
    exact ⟨X, U, A, j, ι, η, hj, hι, hη, hA⟩
  · refine ⟨S.underlyingEn n, rfl, fun hgood ↦ ?_⟩
    have hst := S.hasStableFamilies_gridDiagram_of_good hn hgood
    refine ⟨nonempty_moritaSpace_iso_moritaUple (S.underlyingEn n) rfl fun s hs ↦ hst _ s hs, ?_⟩
    obtain ⟨h, hs⟩ := S.segalSpace_moritaGamma hst
      ((S.underlyingEn n).isNUpleSegalSpace_moritaUple hgood)
    obtain ⟨X, U, j, ι, hj, hι, hU⟩ := GammaSpace.exists_underlying (S.moritaGamma n) h hs
    obtain ⟨A, η, hη⟩ := GammaSpace.exists_isCompletion hU.isNFold
    exact ⟨X, U, A, j, ι, η, hj, hι, hη, hη.isSymmetricMonoidalCompleteNFoldSegalSpace hU⟩

end Canon
