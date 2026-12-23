/-
Factorization homology with values in the truth values.
-/
import Canon.Lemmas.StratifiedFactorization.DiskSymmetricMonoidal
import Canon.Lemmas.StratifiedFactorization.TruthValueRestriction

/-!
# Factorization homology with values in the truth values

An algebra on disks with values in truth values under disjunction extends to all manifolds, and one
on the disks over a manifold `X` to all manifolds over `X`: the extension is true at a member when a
disk on which the algebra is true maps to that member.  It is the least algebra whose restriction
is above the given one, and it restricts to the given one.  So it is factorization homology.

## Main results

* `BManifold.exists_factorizationHomology_propFam`
* `BManifold.exists_relFactorizationHomology_propFam`
* `BManifold.exists_basics_of_reach_over`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat
open InfinityCat.PropFam (Reach valAt)

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- Factorization homology with values in truth values exists: it is true where a disk on which
the algebra is true maps in, and it restricts to the algebra. -/
theorem exists_factorizationHomology_propFam :
    ∃ G, factorizationHomology B PropFam.proj G ∧
      (∀ (A : (FunTensor (Disk.proj B ⊤) PropFam.proj : SSet.{1}) _⦋0⦌) y j,
        valAt (G.hom.app _ A).1 y j ↔ Reach (mfldTensor.proj B ⊤) (valAt A.1) y j) ∧
      G.hom ≫ (FunTensor (mfldTensor.proj B ⊤) PropFam.proj).ι ≫
          (MonoidalClosed.pre (Disk B ⊤).ι).app (nerve PropFam.{1}) =
        (FunTensor (Disk.proj B ⊤) PropFam.proj).ι := by
  have : InnerFibration (mfldTensor.proj B ⊤) := innerFibration_mfldTensor_proj B ⊤
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory (mfldTensor B ⊤) := quasicategory_of_innerFibration (mfldTensor.proj B ⊤)
  obtain ⟨G, R, hR, hadj, hGR, hG⟩ := PropFam.exists_extension (D := Disk B ⊤)
    (p := mfldTensor.proj B ⊤) rfl
    (T := FunTensor (Disk.proj B ⊤) (PropFam.proj : _ ⟶ NFin.{1}))
    (T' := FunTensor (mfldTensor.proj B ⊤) (PropFam.proj : _ ⟶ NFin.{1})) rfl rfl
    (fun F hF h => by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h ⊢
      exact ⟨(Category.assoc _ _ _).trans (congrArg ((Disk B ⊤).ι ≫ ·) hF),
        fun e he => h.2 _ (isCoCartesianEdge_of_disk B ⊤ he)⟩)
    (fun A hA h => by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h ⊢
      refine ⟨rfl, fun e he => ?_⟩
      exact isCoCartesianEdge_valuationMap_reach (c := 𝟙 _)
        ((Category.id_comp (toFamilies B ⊤)).symm ▸ liftsSurvivors_toFamilies) rfl hA
        (fun e' he' => h.2 _ (isCoCartesianEdge_fullSubcomplex_ι_comp _ (diskFamilies B ⊤) e'
          (isCoCartesianEdge_of_isExhaustive _ he'))) he)
  exact ⟨G, ⟨R, hR, hadj⟩, hG, by rw [← hR, reassoc_of% hGR]⟩

variable {B} (X : BManifold B)

/-- The operad over `X` is an `∞`-category. -/
theorem quasicategory_mfldOver : Quasicategory (MfldOver X) := by
  have := (isRightFibration_slice X).innerFibration
  have := innerFibration_toBase (sliceToOn X ≫ forgetOn B ⊤)
  have : Quasicategory snglrTensorNerve :=
    inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  have := quasicategory_of_innerFibration (alongMembers.toBase snglrMarkedNerve.forget
    snglrMarkedNerve.member (sliceToOn X ≫ forgetOn B ⊤))
  exact quasicategory_of_iso (mfldOverIso X).symm

/-- Relative factorization homology with values in truth values exists: it is true where a disk
over `X` on which the algebra is true maps in, and it restricts to the algebra. -/
theorem exists_relFactorizationHomology_propFam :
    ∃ G, relFactorizationHomology X PropFam.proj G ∧
      (∀ (A : (algebras PropFam.proj (DiskOver.proj X) {e | DiskOver.IsPreCoCartesian X e} :
          SSet.{1}) _⦋0⦌) y j,
        valAt (G.hom.app _ A).1 y j ↔ Reach (MfldOver.proj X) (valAt A.1) y j) ∧
      G.hom ≫ (algebras PropFam.proj (MfldOver.proj X) {e | MfldOver.IsPreCoCartesian X e}).ι ≫
          (MonoidalClosed.pre (DiskOver X).ι).app (nerve PropFam.{1}) =
        (algebras PropFam.proj (DiskOver.proj X) {e | DiskOver.IsPreCoCartesian X e}).ι := by
  have := quasicategory_mfldOver X
  obtain ⟨G, R, hR, hadj, hGR, hG⟩ := PropFam.exists_extension (D := DiskOver X)
    (p := MfldOver.proj X) rfl
    (T := algebras (PropFam.proj : _ ⟶ NFin.{1}) (DiskOver.proj X)
      {e | DiskOver.IsPreCoCartesian X e})
    (T' := algebras (PropFam.proj : _ ⟶ NFin.{1}) (MfldOver.proj X)
      {e | MfldOver.IsPreCoCartesian X e}) rfl rfl
    (fun F hF h => by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h ⊢
      exact fun e he => h _ (isCoCartesianEdge_of_disk B ⊤ he))
    (fun A hA h => by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h ⊢
      exact fun e he => isCoCartesianEdge_valuationMap_reach (c := MfldOver.toMfld X)
        (liftsSurvivors_over X) rfl hA (fun e' he' => h _
          (isCoCartesianEdge_fullSubcomplex_ι_comp _ (diskFamilies B ⊤) _
            (isCoCartesianEdge_of_isExhaustive _ he'))) he)
  exact ⟨G, ⟨R, hR, hadj⟩, hG, by rw [← hR, reassoc_of% hGR]⟩

/-- What an algebra on the disks over `X` reaches it reaches from a family of basics. -/
theorem exists_basics_of_reach_over (A : (algebras PropFam.proj (DiskOver.proj X)
      {e | DiskOver.IsPreCoCartesian X e} : SSet.{1}) _⦋0⦌) {y : (MfldOver X) _⦋0⦌} {j : ℕ}
    (h : Reach (MfldOver.proj X) (valAt A.1) y j) :
    ∃ (z : (DiskOver X : SSet.{1}) _⦋0⦌) (k : (MfldOver X) _⦋1⦌) (a : ℕ),
      (MfldOver X).δ 1 k = z.1 ∧ (MfldOver X).δ 0 k = y ∧
        PropFam.Sends ((MfldOver.proj X).app _ k) 0 1 a j ∧ valAt A.1 z a ∧
          ∀ i, ((famOf ((MfldOver.toMfld X).app _ z.1)).mem i).space.IsBasic := by
  have := quasicategory_mfldOver X
  exact exists_basics_of_reach (c := MfldOver.toMfld X) (liftsSurvivors_over X) rfl
    (PropFam.symm_comp_proj A.2.1) (fun e he => (vertex_mem_fullSubcomplex_iff _).1 A.2.2 _
      (isCoCartesianEdge_fullSubcomplex_ι_comp _ (diskFamilies B ⊤) _
        (isCoCartesianEdge_of_isExhaustive _ he))) h

end BManifold

end
