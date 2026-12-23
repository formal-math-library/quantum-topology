import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PulledUniversal
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeSheaf

/-!
# Maps out of sheaves without values off a monomorphism

Let `j` be a universally left adjointable map of prestacks that is a monomorphism up to homotopy.
Maps out of a sheaf `F` are the maps of the pullbacks along `j` if a sheaf is zero as soon as its
pullbacks along `j` and along all maps that kill `F` are.

## Main results

* `SatakeTheory.isUniversalArrowTo_id_of_detects`
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {A B : Prestack k} {j : A ⟶ B}

/-- The end of a universal arrow out of a pullback is zero along the maps that kill the sheaf. -/
theorem isZero_sheafPullback_of_isUniversalArrowTo (hj : IsUniversallyLeftAdjointable j)
    {F L : qcohHo.obj (op B)} {η : (sheafPullback j).obj F ⟶ (sheafPullback j).obj L}
    (hη : (sheafPullback j).IsUniversalArrowTo η) {U : Prestack k} (o : U ⟶ B)
    (hF : IsZero ((sheafPullback o).obj F)) : IsZero ((sheafPullback o).obj L) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := isEquivalence_qcohHo_map_incl o
  have e : sheafPullback (pathReplacement.proj o) ⋙ sheafPullback (pathReplacement.incl o) =
      sheafPullback o := by
    rw [← sheafPullback_comp, pathReplacement.incl_proj]
  have hF' : IsZero ((sheafPullback (pathReplacement.proj o)).obj F) :=
    IsZero.of_full_of_faithful_of_isZero (sheafPullback (pathReplacement.incl o)) _
      (Functor.congr_obj e F ▸ hF)
  have h := Tori.isZero_obj_sheafPullback (fibreProduct.toPathReplacement j o) hF'
  have hL := isZero_of_isUniversalArrowTo (hj.isKeptUniversal_proj η hη o)
    (Functor.congr_obj (sheafPullback_square (fibreProduct.toPathReplacement_proj j o)) F ▸ h) hF'
  exact Functor.congr_obj e L ▸ Tori.isZero_obj_sheafPullback (pathReplacement.incl o) hL

/-- **Maps out of a sheaf are maps of its pullback** along a monomorphism, if the pullbacks along it
and along the maps that kill the sheaf detect zero. -/
theorem isUniversalArrowTo_id_of_detects (hj : IsUniversallyLeftAdjointable j)
    (hl : IsPointwiseEquivalence (fibreProduct.lift (f := j) (g := j) (𝟙 A) (𝟙 A) rfl))
    {F : qcohHo.obj (op B)} (hF : ∀ C : qcohHo.obj (op B), IsZero ((sheafPullback j).obj C) →
      (∀ ⦃U : Prestack k⦄ (o : U ⟶ B), IsZero ((sheafPullback o).obj F) →
        IsZero ((sheafPullback o).obj C)) → IsZero C) :
    (sheafPullback j).IsUniversalArrowTo (𝟙 ((sheafPullback j).obj F)) := by
  obtain ⟨L, η, hη, -⟩ := hj.exists_isKeptUniversal (isEquivalence_toAnimated k)
    ((sheafPullback j).obj F)
  obtain ⟨ε, hε⟩ := (hη F).2 (𝟙 _)
  suffices IsIso ε from isUniversalArrowTo_id_of_isIso hη ε hε
  -- along the monomorphism the comparison is invertible
  have : IsIso η := by
    have := isIso_of_isUniversalArrowTo_id (G := sheafPullback (𝟙 A)) (sheafPullback_id A)
      (isKeptUniversal_of_lift hj rfl hl hη)
    have : IsIso ((sheafPullback (𝟙 A)).map η) := IsIso.of_isIso_comp_right _ (eqToHom
      (Functor.congr_obj (sheafPullback_square (rfl : 𝟙 A ≫ j = 𝟙 A ≫ j)) L))
    exact (NatIso.isIso_map_iff (eqToIso (sheafPullback_id A)) η).1 this
  have hj' : IsIso ((sheafPullback j).map ε) := IsIso.eq_inv_of_hom_inv_id hε ▸ inferInstance
  obtain ⟨_, _, _, _, _, _, -, hexact, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle ε
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hF C ?_ fun U o ho => ?_)
  · have := hexact j
    exact (Triangle.isZero₃_iff_isIso₁ _ ((sheafPullback j).map_distinguished _ hT)).2 hj'
  · have := hexact o
    have hL := isZero_sheafPullback_of_isUniversalArrowTo hj hη o ho
    exact (Triangle.isZero₃_iff_isIso₁ _ ((sheafPullback o).map_distinguished _ hT)).2
      ⟨ho.to_ _, hL.eq_of_src _ _, ho.eq_of_src _ _⟩

end SatakeTheory

end
