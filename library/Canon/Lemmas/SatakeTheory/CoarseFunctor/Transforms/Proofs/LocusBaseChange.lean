import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LocusAdjoints

/-!
# Base change of crystals from covers of loci

A cover of a locus of a prestack gives each crystal on it a crystal on the prestack, which vanishes
off the locus.  This is compatible with inverse images.

## Main results

* `CategoryTheory.Adjunction.isIso_counit_app_of_bijective`
* `SatakeTheory.IsLocusCover.nonempty_comp_pull_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.Transforms SatakeTheory.Transforms.Crystals
open SatakeTheory.OneLabel (ZeroOver)

/-- The counit at an object is an isomorphism if the right adjoint is bijective on its maps. -/
theorem CategoryTheory.Adjunction.isIso_counit_app_of_bijective {C D : Type*} [Category* C]
    [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {M : D}
    (h : ∀ N, Function.Bijective fun f : M ⟶ N => G.map f) : IsIso (adj.counit.app M) := by
  refine isIso_of_coyoneda_map_bijective _ fun N => ?_
  have e : (fun f : M ⟶ N => adj.counit.app M ≫ f) = fun f => (adj.homEquiv _ _).symm (G.map f) :=
    funext fun f => by simp [Adjunction.homEquiv_counit]
  exact (congrArg Function.Bijective e).mpr ((adj.homEquiv _ _).symm.bijective.comp (h N))

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {S S' Q Q' : ClassicalPrestack k}

/-- Inverse images of crystals that vanish over a set of points. -/
theorem zeroOver_toStable_pull (p : Q'.toBasedCategory ⥤ᵇ Q.toBasedCategory) {U : Set Q.obj}
    {N : Transforms.Crystals Q} (h : ZeroOver U ((toStable Q).obj N)) :
    ZeroOver (p.obj ⁻¹' U) ((toStable Q').obj ((pull p).obj N)) := by
  refine (OneLabel.zeroOver_crystalPullback (F := p) (O' := p.obj ⁻¹' U) (fun _ h => h) h).of_iso ?_
  exact (ofStable Q').asEquivalence.unitIso.app _ ≪≫ (toStable Q').mapIso ((pullIso p).symm.app _ ≪≫
    (pull p).mapIso ((ofStable Q).asEquivalence.counitIso.app N))

variable {q : S.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {q' : S'.toBasedCategory ⥤ᵇ Q'.toBasedCategory}
  {p : Q'.toBasedCategory ⥤ᵇ Q.toBasedCategory} {φ : S'.toBasedCategory ⥤ᵇ S.toBasedCategory}

/-- **Base change** of direct images from covers of loci. -/
theorem IsLocusCover.nonempty_comp_pull_iso {U : Set Q.obj} (hq : IsLocusCover q U)
    (hq' : IsLocusCover q' (p.obj ⁻¹' U)) (h : φ.comp q = q'.comp p)
    {F : Transforms.Crystals S ⥤ Transforms.Crystals Q} (adj : F ⊣ pull q)
    {F' : Transforms.Crystals S' ⥤ Transforms.Crystals Q'} (adj' : F' ⊣ pull q') :
    Nonempty (F ⋙ pull p ≅ pull φ ⋙ F') := by
  have := hq.isIso_unit adj
  let G := F ⋙ pull p
  have h1 (K) : ZeroOver (p.obj ⁻¹' U) ((toStable Q').obj (G.obj K)) := by
    refine zeroOver_toStable_pull p ?_
    obtain ⟨N, i, hN, hi⟩ := exists_iso_of_isLocusCover hq K
    obtain ⟨e, -⟩ := hi.exists_iso (adj.isUniversalArrowTo_unit K)
    exact hN.of_iso ((toStable Q).mapIso e)
  have h2 : IsIso (Functor.whiskerLeft G adj'.counit) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun K => ?_
    exact adj'.isIso_counit_app_of_bijective
      (bijective_pull_map (hq'.bijective_crystalPullback_map (h1 K)))
  have e : pull q ⋙ pull φ = pull p ⋙ pull q' := by rw [← pull_comp, ← pull_comp, h]
  let i : pull φ ≅ G ⋙ pull q' := Functor.isoWhiskerRight (asIso adj.unit) (pull φ) ≪≫
    Functor.isoWhiskerLeft F (eqToIso e)
  exact ⟨(asIso (Functor.whiskerLeft G adj'.counit)).symm ≪≫ Functor.isoWhiskerRight i.symm F'⟩

end SatakeTheory
