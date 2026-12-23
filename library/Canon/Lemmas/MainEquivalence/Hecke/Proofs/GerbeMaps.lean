import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Maps of D-modules on a gerbe of square roots

Pullback of D-modules to a gerbe of square roots of a line is bijective on maps: an arrow out of a
pullback that is universal to pullback is an isomorphism.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Section 6.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_squareRootGerbeProj`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack LanglandsStatement SatakeTheory.Tori
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A conservative functor is bijective on the maps out of an object if an arrow out of its image
that is universal to the functor is an isomorphism. -/
theorem bijective_map_of_isIso_universal {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D}
    [G.ReflectsIsomorphisms] {A A' : C} {σ : G.obj A ⟶ G.obj A'} [IsIso σ]
    (hσ : G.IsUniversalArrowTo σ) (B : C) :
    Function.Bijective (G.map : (A ⟶ B) → (G.obj A ⟶ G.obj B)) := by
  obtain ⟨ε, hε : σ ≫ G.map ε = 𝟙 _⟩ := (hσ A).2 (𝟙 _)
  have : IsIso (G.map ε) := by
    rw [(IsIso.eq_inv_of_hom_inv_id hε : G.map ε = inv σ)]
    infer_instance
  have := isIso_of_reflects_iso ε G
  have h := (Functor.IsUniversalArrowTo.postcomp_iff ε σ).2 hσ B
  simpa [hε] using h

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {L : StackLine W}
  (hW : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ w : W.obj, Nonempty (w ⟶ x) ∧
    Algebra.FiniteType k (W.p.obj w) ∧ IsReduced (W.p.obj w))

include hW in
/-- **Pullback to a gerbe of square roots is bijective on maps.** -/
theorem bijective_map_squareRootGerbeProj (A B : qcohHo.obj (op W.deRham)) :
    Function.Bijective
      ((sheafPullback (deRhamMap (squareRootGerbeProj L))).map : (A ⟶ B) → _) := by
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  have := Prestack.quasicategory_qcoh W.deRham
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨A', σ, hσ, -⟩ :=
    (LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj L
      hW).exists_isKeptUniversal (isEquivalence_toAnimated k)
        ((sheafPullback (deRhamMap (squareRootGerbeProj L))).obj A)
  have := isIso_of_isUniversalArrowTo_squareRootGerbeProj hW
    (hoCentre_app_sheafPullback_squareRootGerbeProj A) hσ
  have : (sheafPullback (deRhamMap (squareRootGerbeProj L))).ReflectsIsomorphisms :=
    (isConservative_dmodPullback_of_reached (squareRootGerbeProj L) fun x _ p => by
      obtain ⟨y, m, ⟨Q, hQ⟩, hm⟩ := holdsSmoothLocally_squareRoot L x p
      exact ⟨Q, y, m, ⟨eqToHom hQ⟩, hm⟩).reflectsIsomorphisms_hoFunctor
  exact bijective_map_of_isIso_universal hσ B

end SatakeTheory.MainEquivalence

end
