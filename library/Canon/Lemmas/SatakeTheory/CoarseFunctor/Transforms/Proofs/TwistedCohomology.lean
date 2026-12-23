import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointCohomology

/-!
# Twisted cohomology along an affine space of direct images with action

The cohomology of a direct image along a proper scheme, twisted by a crystal on the base, is the
twisted cohomology of the restriction of the crystal to the graph of a map of affine spaces, if the
crystal has no twisted cohomology off this graph.  Actions on the crystal are kept.

## Main results

* `SatakeTheory.Transforms.IsPushed.exists_twisted_cohomology_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec IsProper Smooth IsImmersion IsSeparated QuasiCompact
  LocallyOfFiniteType)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A]
  {U U' Γ : Over (Spec (.of k))} {n m : ℕ} (i : affineSpace k n ≅ U) (i' : affineSpace k m ≅ U')
  [IsProper Γ.hom] [Smooth Γ.hom] (a : U' ⟶ Γ) [IsImmersion a.left] (q : U' ⟶ U)
  {M : Crystals (schemePoints (U ⨯ Γ))} {π : A →ₐ[k] End M} {W : Crystals (schemePoints U)}
  {β : A →ₐ[k] End W}

include i i'

/-- **Twisted cohomology of direct images with action**, of crystals that are supported on a
graph. -/
theorem IsPushed.exists_twisted_cohomology_iso (hW : IsPushed (schemeMap prod.fst) π β)
    {O : (U ⨯ Γ).left.Opens} (hO : IsZero ((openPull O).obj M)) {ι : Type*} [Finite ι]
    {B : ι → Over (Spec (.of k))} [∀ i, LocallyOfFiniteType (B i).hom]
    [∀ i, QuasiCompact (B i).hom] (b : ∀ i, B i ⟶ Γ) {T : Crystals (schemePoints U)}
    (hB : ∀ i, IsAcyclic (schemeMap (prod.snd : U ⨯ B i ⟶ _))
      ((Crystals.pull (schemeMap (prod.map (𝟙 U) (b i)))).obj M ⊗
        (Crystals.pull (schemeMap prod.fst)).obj T))
    (hk : ∀ z : fieldPoint k ⟶ U ⨯ Γ, ¬ Set.range z.left ⊆ O → (∃ y, y ≫ prod.lift q a = z) ∨
      (∃ i, ∃ y, y ≫ b i = z ≫ prod.snd) ∧ ¬ ∃ y, y ≫ a = z ≫ prod.snd)
    {R : Crystals (schemePoints U) ⥤ Crystals (base k)}
    (adj : Crystals.pull (schemePoints U).toFinal ⊣ R)
    {R' : Crystals (schemePoints U') ⥤ Crystals (base k)}
    (adj' : Crystals.pull (schemePoints U').toFinal ⊣ R') {T' F : Crystals (schemePoints U')}
    (t : (Crystals.pull (schemeMap q)).obj T ≅ T') {φ : A →ₐ[k] End F} {d c : ℤ}
    {j : (Crystals.pull (schemeMap (prod.lift q a))).obj M ≅ F⟦d⟧}
    (hj : ∀ x, mapAction (Crystals.pull _) π x ≫ j.hom = j.hom ≫ (φ x)⟦d⟧' )
    (hc : d + (2 * m - 2 * n) = c) :
    ∃ j : R.obj (T ⊗ W) ≅ (R'.obj (T' ⊗ F))⟦c⟧,
      ∀ x, R.map (tensorAction T β x) ≫ j.hom = j.hom ≫ (R'.map (tensorAction T' φ x))⟦c⟧' := by
  let p : U ⨯ Γ ⟶ U := prod.fst
  let l : U' ⟶ U ⨯ Γ := prod.lift q a
  let K := (Crystals.pull (schemeMap p)).obj T
  have hf : HasDirectImages (schemeMap p) := hasDirectImages_prod_fst i
  have hB' (i) : IsAcyclic (schemeMap (prod.snd : U ⨯ B i ⟶ _))
      ((Crystals.pull (schemeMap (prod.map (𝟙 U) (b i)))).obj (K ⊗ M)) := fun N => by
    have h : Crystals.pull (schemeMap (prod.fst : U ⨯ B i ⟶ U)) =
        Crystals.pull (schemeMap p) ⋙ Crystals.pull (schemeMap (prod.map (𝟙 U) (b i))) := by
      rw [pull_schemeMap_comp, prod.map_fst, Category.comp_id]
    let e := β_ _ _ ≪≫ whiskerRightIso (eqToIso (Functor.congr_obj h T)) _ ≪≫
      Functor.Monoidal.μIso (Crystals.pull (schemeMap (prod.map (𝟙 U) (b i)))) K M
    exact ⟨fun f g => (cancel_mono e.inv).1 ((hB i N).elim _ _)⟩
  obtain ⟨j₁, h₁⟩ := (hW.tensor hf T).exists_cohomology_iso i i' a q
    (((tensorLeft _).map_isZero hO).of_iso (Functor.Monoidal.μIso (openPull O) K M).symm)
    b hB' hk adj adj'
  let : R'.CommShift ℤ := adj'.rightAdjointCommShift ℤ
  have h : Crystals.pull (schemeMap p) ⋙ Crystals.pull (schemeMap l) =
      Crystals.pull (schemeMap q) := by
    rw [pull_schemeMap_comp, prod.lift_fst]
  let Fβ : SingleObj A ⥤ Crystals (schemePoints U) := SingleObj.functor (β : A →* End W)
  let Fπ : SingleObj A ⥤ Crystals (schemePoints (U ⨯ Γ)) := SingleObj.functor (π : A →* End M)
  let Fφ : SingleObj A ⥤ Crystals (schemePoints U') := SingleObj.functor (φ : A →* End F)
  let s := shiftFunctor (Crystals (base k)) (2 * m - 2 * n : ℤ)
  let E₁ : Fβ ⋙ tensorLeft T ⋙ R ≅ Fπ ⋙ tensorLeft K ⋙ Crystals.pull (schemeMap l) ⋙ R' ⋙ s :=
    NatIso.ofComponents (fun _ => j₁) fun x => h₁ x
  let E₂ : tensorLeft K ⋙ Crystals.pull (schemeMap l) ≅
      Crystals.pull (schemeMap l) ⋙ tensorLeft T' :=
    (Functor.Monoidal.commTensorLeft _ K).symm ≪≫ Functor.isoWhiskerLeft _
      ((tensoringLeft _).mapIso (eqToIso (Functor.congr_obj h T) ≪≫ t))
  let E₃ : Fπ ⋙ Crystals.pull (schemeMap l) ≅ Fφ ⋙ shiftFunctor _ d :=
    NatIso.ofComponents (fun _ => j) fun x => hj x
  let E : Fβ ⋙ tensorLeft T ⋙ R ≅ Fφ ⋙ tensorLeft T' ⋙ R' ⋙ shiftFunctor _ c :=
    E₁ ≪≫ Functor.isoWhiskerLeft Fπ (Functor.isoWhiskerRight E₂ (R' ⋙ s)) ≪≫
      Functor.isoWhiskerRight E₃ (tensorLeft T' ⋙ R' ⋙ s) ≪≫
        Functor.isoWhiskerLeft Fφ (Functor.isoWhiskerRight ((tensorLeft T').commShiftIso d)
          (R' ⋙ s) ≪≫ Functor.isoWhiskerLeft (tensorLeft T')
            (Functor.isoWhiskerRight (R'.commShiftIso d) s ≪≫
              Functor.isoWhiskerLeft R' (shiftFunctorAdd' _ d _ c hc).symm))
  exact ⟨E.app (SingleObj.star A), fun x => E.hom.naturality x⟩

end SatakeTheory.Transforms

end
