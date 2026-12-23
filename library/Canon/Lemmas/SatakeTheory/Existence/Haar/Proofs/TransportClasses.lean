import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.SatakeTheory.Existence.Haar.TensorClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Classes of transported sheaves

Transport of sheaves along an operator is pullback at the inputs, tensor product and push-forward at
the output.  Here are the two last steps on isomorphism classes: the class of a tensor product of
sheaves is the product of the classes, and push-forward along an equivalence is the inverse of
pullback.

## Main results

* `SatakeTheory.sheafClass_eq_prod`: classes of tensor products of sheaves.
* `SatakeTheory.exists_inverse_push`: push-forward along equivalences, on classes.
* `SatakeTheory.bijective_pullbackClass`: pullback of classes along equivalences.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsTheory
  SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

/-- The values of a tensor product of functors are tensor products. -/
theorem isTensorOf_app {E K : SSet.{u}} {q : E ⟶ NFin.{u}} {n : ℕ}
    {a : Fin n → (K ⟶ (underlying q : SSet.{u}))} {x : K ⟶ E} {r : Fin n → (K ⊗ Δ[1] ⟶ E)}
    {b : K ⟶ (underlying q : SSet.{u})} {t : K ⊗ Δ[1] ⟶ E} (h : IsPointwiseTensorOf q a x r b t)
    (v : K _⦋0⦌) : IsTensorOf q (fun i => ((a i).app _ v).1) (b.app _ v).1 := by
  have key : ∀ {s : K ⊗ Δ[1] ⟶ E} {e : NFin.{u} _⦋1⦌},
      s ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm e →
        q.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s)) = e := fun {s e} hs => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hs, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨x.app _ v, fun i => ⟨MapEdge.component (r i) (h₁.ι₀_proj i) (h₁.ι₁_proj i) v,
    (h₁.isCoCartesian i).2 v, key (h₁.isCoCartesian i).1⟩,
    MapEdge.component t h₂.ι₀_eq h₂.ι₁_eq v, h₃.2 v, key h₃.1⟩

variable {k : Type u} [Field k] [CharZero k] {U V : Prestack k}

/-- **The class of a tensor product of sheaves** is the product of the classes. -/
theorem sheafClass_eq_prod {K : SSet.{u + 1}} {n : ℕ}
    {a : Fin n → (K ⟶ (QCoh V : SSet.{u + 1}))} {x : K ⟶ (QCohTensor V : SSet.{u + 1})}
    {r : Fin n → (K ⊗ Δ[1] ⟶ (QCohTensor V : SSet.{u + 1}))} {b : K ⟶ (QCoh V : SSet.{u + 1})}
    {t : K ⊗ Δ[1] ⟶ (QCohTensor V : SSet.{u + 1})} (h : IsPointwiseTensorOf (qcohProj V) a x r b t)
    (v : K _⦋0⦌) : sheafClass (b.app _ v) = ∏ i, sheafClass ((a i).app _ v) :=
  toSkeleton_eq_prod_of_isTensorOf (C := ⟨_, qcohProj V, isSymmetricMonoidal_qcoh V⟩)
    (isTensorOf_app h v)

/-- Functors that are equivalent have values of one class. -/
theorem sheafClass_app_eq {K : SSet.{u + 1}} [Quasicategory K]
    {F G : K ⟶ (QCoh V : SSet.{u + 1})} (h : AreNaturallyEquivalent F G) (x : K _⦋0⦌) :
    sheafClass (F.app _ x) = sheafClass (G.app _ x) :=
  have := (isStableCategory_qcoh V).quasicategory
  sheafClass_eq_iff.2 ⟨h.nonempty_iso_hoFunctor.some.app (hoObj x)⟩

/-- **Push-forward along an equivalence** undoes pullback. -/
theorem exists_inverse_push {φ : U ⟶ V} (hφ : IsPointwiseEquivalence φ) :
    ∃ l : (QCoh U : SSet.{u + 1}) ⟶ (QCoh V : SSet.{u + 1}), IsSheafPush φ l ∧
      ∀ x, pullbackClass φ (sheafClass (l.app _ x)) = sheafClass x := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := (isStableCategory_qcoh U).quasicategory
  have := (isStableCategory_qcoh V).quasicategory
  let hf := isSymmetricMonoidalFunctor_pullback φ
  have hΦ : InfinityCat.IsEquivalence (underlyingFunctor hf).hom :=
    isEquivalence_underlying_pullback_of_fibrewise φ hφ
  obtain ⟨l, -, ⟨adj⟩, -, ⟨i⟩⟩ := exists_adjoints_of_isEquivalence hΦ
  refine ⟨l.hom, isSheafPush_of_adjunction hf ((Adjunction.nonempty_iff_bicategory _ _).2
    ⟨adj⟩).some, fun x => ?_⟩
  have h : AreNaturallyEquivalent (l.hom ≫ underlyingPullback φ) (𝟙 _) :=
    areNaturallyEquivalent_of_isIso i.hom (hm := i.isIso_hom)
  rw [pullbackClass_sheafClass]
  exact sheafClass_app_eq h x

/-- **Pullback of classes along an equivalence** is bijective. -/
theorem bijective_pullbackClass {f : U ⟶ V} (hf : IsPointwiseEquivalence f) :
    Function.Bijective (pullbackClass f) := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily k
  have := (isStableCategory_qcoh U).quasicategory
  have := (isStableCategory_qcoh V).quasicategory
  let F := (hoFunctor.map (underlyingPullback f)).toFunctor
  have : F.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlying_pullback_of_fibrewise f hf)
  refine ⟨fun c d h => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq d
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at h
    exact sheafClass_eq_iff.2 ⟨F.preimageIso (sheafClass_eq_iff.1 h).some⟩
  · obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨l, -, hl⟩ := exists_inverse_push hf
    exact ⟨sheafClass (l.app _ x), hl x⟩

end SatakeTheory

end
