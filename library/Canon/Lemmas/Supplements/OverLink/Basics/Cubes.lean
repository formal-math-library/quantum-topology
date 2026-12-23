/-
Framed manifolds over the link on the basics.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.UnitLocus
import Canon.Lemmas.FurtherTheory.LinkManifold.OverCategory
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.Supplements.OverLink.Basics.Contractible
import Canon.Lemmas.Supplements.OverLink.Basics.RelativeFinal

/-!
# The right fibration of the framed manifolds over the link

Let `U = ℝ^d × C(S^(n-d-1))`.  Ayala and Francis define `D_{>U}` as the right fibration over the
basics that belongs to the presheaf of the embeddings of basics in `U ∖ ℝ^d`.  The framed manifolds
over the link give this right fibration back: their part on the framed basics, the open cubes, is
the category of the open cubes with a framed embedding in `S^(n-d-1) × ℝ^(d+1)`, an open part of
`ℝ^n ∖ ℝ^d` that is diffeomorphic to the whole.

See more: Ayala and Francis, *A factorization homology primer*, Example 8.16, Observation 8.17.

## Main results

* `Supplements.OverLink.isRightFibration_forgetLink`: to forget the maps to the link is a right
  fibration.
* `Supplements.OverLink.exists_isEquivalence_overLink_basics`: the part on the basics.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat FactorizationHomology
open ChainFactorization FurtherTheory FurtherTheory.OverLink

noncomputable section

namespace Supplements.OverLink

variable {d n : ℕ}

/-- A framed manifold as an object of the ∞-category of framed manifolds. -/
def framed (P : Piece n) : (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋0⦌ :=
  (toFramed n).app _ (CoherentNerve.vertexOf (framedObj P))

/-- Framed manifolds are determined by their objects of the ∞-category. -/
theorem framed_injective : Function.Injective (framed (n := n)) := fun P Q h => by
  have h' : CoherentNerve.vertexOf (framedObj P) = CoherentNerve.vertexOf (framedObj Q) :=
    ((isIso_iff_bijective _).1 (inferInstance : IsIso ((toFramed n).app (op ⦋0⦌)))).1 h
  exact congrArg (fun x : SimplicialNerve (EmbClass.Obj.{1} (EmbClass.all n)) _⦋0⦌ =>
    (EnrichedFunctor.obj x ⟨ULift.up 0⟩).down.1) h'

/-- The framed basics: the open cube with its framed embeddings in itself. -/
def basics (n : ℕ) : (underlying (FrOp.proj.{1} n) : SSet.{1}).Subcomplex :=
  fullSubcomplex _ {framed (Sum.inl 1)}

/-- The framed manifolds over the link without their maps to the link. -/
def forget (d n : ℕ) :
    (underlying (overLink.proj d n) : SSet.{1}) ⟶ (underlying (FrOp.proj.{1} n) : SSet.{1}) :=
  SSet.Subcomplex.lift ((underlying (overLink.proj d n)).ι ≫ (overLink d n).hom) (by
    rintro m _ ⟨x, rfl⟩
    exact x.2)

/-- The framed manifolds over the link, as the coherent nerve of their topological category. -/
theorem exists_isIso_comp_forget (d n : ℕ) :
    ∃ e : SimplicialNerve (LinkObj d n) ⟶ (underlying (overLink.proj d n) : SSet.{1}), IsIso e ∧
      e ≫ forget d n = CoherentNerve.mapOfEnriched (forgetLink d n) ≫ toFramed n := by
  obtain ⟨e, he, h⟩ : ∃ e : SimplicialNerve (LinkObj d n) ⟶
      (underlying (overLink.proj d n) : SSet.{1}), IsIso e ∧
        e ≫ (underlying (overLink.proj d n)).ι ≫ (overLink d n).hom =
          (CoherentNerve.mapOfEnriched (forgetLink d n) ≫ toFramed n) ≫
            (underlying (FrOp.proj.{1} n)).ι := by
    rw [LinkManifold.proj_eq]
    exact ⟨toLink d n, isIso_toLink, (toLink_forget d n).trans (Category.assoc _ _ _).symm⟩
  exact ⟨e, he, (cancel_mono (underlying (FrOp.proj.{1} n)).ι).1 h⟩

/-- To forget the maps to the link takes a framed manifold over the link to the framed manifold. -/
theorem forgetLink_app_vertexOf (M : LinkObj d n) :
    (CoherentNerve.mapOfEnriched (forgetLink d n) ≫ toFramed n).app (op ⦋0⦌)
      (CoherentNerve.vertexOf M) = framed M.over.piece :=
  congrArg ((toFramed n).app _) (CoherentNerve.mapOfEnriched_vertexOf (forgetLink d n) M)

/-- To forget the maps to the link is a right fibration, on coherent nerves. -/
theorem isRightFibration_forgetLink (d n : ℕ) :
    IsRightFibration (CoherentNerve.mapOfEnriched (forgetLink d n) ≫ toFramed n) :=
  (FoundationalLemmas.Cofinal.isRightFibration_of_isPullback (isPullback_toLCOver d n).flip
    (LCOver.isRightFibration_forget (Link d n))).comp_iso (asIso (toFramed n))

/-- **The right fibration of the basics.**  The part of the framed manifolds over the link on the
open cube is, over the framed basics, the category of the open cubes with a framed embedding in
`S^(n-d-1) × ℝ^(d+1)`, an open part of `ℝ^n ∖ ℝ^d` that is diffeomorphic to the whole.  So it is
`D_{>U}` for `U = ℝ^d × C(S^(n-d-1))`. -/
theorem exists_isEquivalence_overLink_basics (h : d ≤ n) :
    ∃ T : (fullSubcomplex (underlying (overLink.proj d n) : SSet.{1})
        {x | (forget d n).app _ x = framed (Sum.inl 1)} : SSet.{1}) ⟶
          overObjects (basics n).ι (framed (Sum.inr (collar h 1))),
      IsEquivalence T ∧
        T ≫ overObjects.base _ _ ≫ (basics n).ι = (fullSubcomplex _ _).ι ≫ forget d n := by
  obtain ⟨e, he, h'⟩ := exists_isIso_comp_forget d n
  obtain ⟨f, hf, sq⟩ := exists_isPullback_fullSubcomplex_preimage (forget d n)
    {framed (Sum.inl 1)}
  have sq' := sq.flip.of_iso (Iso.refl _) (Iso.refl _) (asIso e).symm (Iso.refl _)
    (fst' := f) (snd' := (fullSubcomplex _ _).ι ≫ inv e) (f' := (basics n).ι)
    (g' := CoherentNerve.mapOfEnriched (forgetLink d n) ≫ toFramed n)
    (by simp) (by simp) (by simp [basics]) (by simp [← h'])
  have : SSet.Quasicategory (underlying (overLink.proj d n) : SSet.{1}) :=
    SSet.quasicategory_target_of_trivialFibrations (SSet.trivialFibrations_of_isIso e)
  have : SSet.Quasicategory (fullSubcomplex (underlying (overLink.proj d n) : SSet.{1})
      {x | (forget d n).app _ x ∈ ({framed (Sum.inl 1)} : Set _)} : SSet.{1}) :=
    quasicategory_fullSubcomplex _
  have key := CoherentNerve.exists_isEquivalence_overObjects_of_contractibleSpace sq'
    (isRightFibration_forgetLink d n) (show LinkObj d n from collarOverLink h 1) fun v y hy => by
      have hv : framed (LinkObj.over y).piece = framed (Sum.inl 1) := by
        rw [← forgetLink_app_vertexOf, ← hy]
        exact (congrArg (fun g => g.app (op ⦋0⦌) v) sq'.w).symm.trans
          ((vertex_mem_fullSubcomplex_iff (P := {framed (Sum.inl 1)}) _).1 (f.app _ v).2)
      obtain ⟨⟨P, g⟩⟩ := y
      obtain rfl : P = Sum.inl 1 := framed_injective hv
      exact contractibleSpace_hom_collar h g
  rw [forgetLink_app_vertexOf] at key
  obtain ⟨T, hT, hTb⟩ := key
  exact ⟨T, hT, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (basics n).ι) hTb).trans hf)⟩

end Supplements.OverLink
