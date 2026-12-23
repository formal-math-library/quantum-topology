import Canon.Lemmas.MainEquivalence.Families.Proofs.OutputReadings
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackEquivalence

/-!
# Universal readings that are cocartesian

An arrow over an operation may have a universal reading: the universal arrow to inverse images of
sheaves at the output.  If these inverse images are an equivalence, then the reading is strongly
cocartesian, so it is a tensor product of the readings at the inputs.

## Main results

* `SatakeTheory.isStronglyCocartesian_of_isUniversalOver`: universal arrows to values of equivalences.
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversally.isStronglyCocartesian`
-/

universe u w

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsSpectral DerivedGeometry
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory

/-- **Universal arrows to the values of an equivalence are strongly cocartesian.** -/
theorem isStronglyCocartesian_of_isUniversalOver {C C' : Type*} [Category* C] [Category* C']
    {P : C ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
    (hP' : IsOperatorCategory P') {E : C' ⥤ C} [E.IsEquivalence] (hE : E ⋙ P = P')
    {a b : FinPtd.{w}} {φ : a ⟶ b} {x z : C} {y : C'} {θ : x ⟶ z} (hθ : P.IsHomLift φ θ)
    (hz : z = E.obj y) (h : IsUniversalOver P P' E φ (𝟙 b) (θ ≫ eqToHom hz)) :
    P.IsStronglyCocartesian φ θ := by
  subst hz
  rw [eqToHom_refl, Category.comp_id] at h
  obtain ⟨w, l, hl⟩ : ∃ (w : C) (l : x ⟶ w), P.IsStronglyCocartesian φ l := by
    subst_hom_lift P φ θ
    exact hP.exists_lift x (P.map θ)
  obtain ⟨χ, ⟨hχ, eχ⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P φ l (𝟙 b) φ
    (Category.comp_id φ).symm θ
  obtain ⟨Z, i, e, hi⟩ := exists_iso_obj hP' E hE w
  obtain rfl : P.obj w = b := IsHomLift.codomain_eq P φ l
  have hi₁ : P.IsHomLift (𝟙 (P.obj w)) i.hom := IsHomLift.of_fac' _ _ _ e rfl (by simpa using hi)
  have hi₂ : P.IsHomLift (𝟙 (P.obj w)) i.inv := IsHomLift.lift_id_inv P (P.obj w) i
  obtain ⟨f, ⟨hf, ef⟩, -⟩ := h (W := Z) (l ≫ i.inv) inferInstance
  subst hE
  have hf₁ := isHomLift_map_of_comp E P (𝟙 (P.obj w)) f
  have e₁ : θ ≫ E.map f ≫ i.hom = l := by
    rw [← Category.assoc, ef, Category.assoc, i.inv_hom_id, Category.comp_id]
  have h₁ : χ ≫ E.map f ≫ i.hom = 𝟙 w := Functor.IsStronglyCocartesian.ext P φ l (𝟙 (P.obj w))
    (by rw [reassoc_of% eχ, e₁, Category.comp_id])
  have h₂ : (E.map f ≫ i.hom) ≫ χ = 𝟙 (E.obj y) := by
    obtain ⟨g, hg⟩ := E.map_surjective ((E.map f ≫ i.hom) ≫ χ)
    have hg' : (E ⋙ P).IsHomLift (𝟙 (P.obj w)) g :=
      LanglandsTheory.isHomLift_of_map rfl (hg ▸ inferInstance)
    have hy : (E ⋙ P).IsHomLift (𝟙 (P.obj w)) (𝟙 y) := IsHomLift.id (IsHomLift.codomain_eq P φ θ)
    rw [← hg, ← E.map_id]
    refine congrArg E.map ((h (W := y) θ (by rwa [Category.comp_id])).unique ⟨hg', ?_⟩ ⟨hy, ?_⟩)
    · rw [hg, ← Category.assoc, e₁, eχ]
    · rw [E.map_id, Category.comp_id]
  have : IsIso χ := ⟨_, h₁, h₂⟩
  rw [← eχ, ← Category.comp_id φ]
  infer_instance

namespace MainEquivalence.ImagedReadings

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O} {R : ImagedReadings hlift hfac P}

omit [CharZero k] in
/-- Inverse images keep the number of sheaves. -/
theorem pullImaged_comp_imagedIndex {ρ σ : Operation π} (u : ρ ⟶ σ) :
    pullImaged (hlift := hlift) (hfac := hfac) u ⋙ imagedIndex hlift hfac ρ =
      imagedIndex hlift hfac σ :=
  SegalFibration.mapHo_comp_indexFunctor _ _

/-- **Universal readings are strongly cocartesian** when inverse images from the output are an
equivalence. -/
theorem ReadsUniversally.isStronglyCocartesian {ρ : Operation π} {x z : 𝒴} {φ : x ⟶ z}
    (hu : R.ReadsUniversally ρ φ) (hE : (pullImaged (hlift := hlift) (hfac := hfac)
      (toOutput ρ.hom ρ.root)).IsEquivalence) (hx hz) (h : P.IsHomLift ρ.hom φ) :
    (imagedIndex hlift hfac ρ).IsStronglyCocartesian
      ((RootTuple.part ρ).map (RootTuple.operation ρ)) ((R.read ρ).map
        (⟨RootTuple.operation ρ, φ, h⟩ : (⟨_, x, hx⟩ : BaseChange _ P) ⟶ ⟨_, z, hz⟩)) := by
  have := quasicategory_dgAlgebra k
  have hP (τ : Operation π) : IsOperatorCategory (imagedIndex hlift hfac τ) :=
    isOperatorCategory_homotopyIndex ⟨_, _, isSymmetricMonoidal_constantFamily
      (Prestack.leftFibrations_dgPointsAlgebra (imagedPrestack q hlift hfac τ).deRham)
      (isCoCartesianFamily_moduleFamilyProj k).1 (hasPartitionExtensions_moduleFamilyProj k)⟩
  let g : (⟨_, x, hx⟩ : BaseChange (RootTuple.operator ρ) P) ⟶ ⟨_, z, hz⟩ :=
    ⟨RootTuple.operation ρ, φ, h⟩
  have hg : (imagedIndex hlift hfac ρ).IsHomLift
      ((RootTuple.part ρ).map (RootTuple.operation ρ)) ((R.read ρ).map g) :=
    isHomLift_of_comp_eq (R.read_index ρ) g
  exact isStronglyCocartesian_of_isUniversalOver (hP ρ) (hP _) (pullImaged_comp_imagedIndex _) hg
    (R.read_output ρ hz) (hu hx hz h)

end MainEquivalence.ImagedReadings

end SatakeTheory

end
