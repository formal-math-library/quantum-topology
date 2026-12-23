import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineSpaces

/-!
# Values of crystals at points over affine spaces

Let a point of a prestack lie over an affine space over a smaller algebra, and let a map to a
prestack in groupoids have isomorphic images at points that agree over the base, over affine lines
with algebraically closed fields as coefficients.  Then the values at the point of inverse images of
crystals come from the base.

## Main result

* `SatakeTheory.MainEquivalence.exists_value_of_polynomials`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap pointFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Maps

variable {k : Type u} [Field k] {W : ClassicalPrestack k} {Y : Over (Spec (CommRingCat.of k))}
  {a : W.obj} (e : testScheme (W.p.obj a) ⟶ Y) [IsIso e]

/-- A point maps to its image at a point of its scheme. -/
theorem exists_hom_pointFunctor {B : CommAlgCat.{u} k} (z : testScheme B ⟶ Y) :
    ∃ (m : a ⟶ (pointFunctor W e).obj ⟨B, z⟩) (h : W.p.obj ((pointFunctor W e).obj ⟨B, z⟩) = B),
      testHom (W.p.map m ≫ eqToHom h) ≫ e = z := by
  have key : ∀ (s : (W.mapsFrom a).Elements) (w : ((Scheme.schemePoints (.of k)).obj Y).Elements)
      (_ : (ClassicalPrestack.sliceToScheme W e).obj s = w), ∃ h : W.p.obj s.1 = w.1,
        testHom (W.p.map s.2.down ≫ eqToHom h) ≫ e = w.2 := by
    rintro s _ rfl
    exact ⟨rfl, congrArg (fun f => testHom f ≫ e) (Category.comp_id (W.p.map s.2.down))⟩
  exact ⟨((ClassicalPrestack.sliceSection W e).obj ⟨B, z⟩).2.down,
    key _ _ (Functor.congr_obj (ClassicalPrestack.sliceSection_comp W e) _)⟩

/-- Maps of algebras whose maps of spectra agree over a further one. -/
theorem hom_comp_eq {A B C C₁ C₂ : CommAlgCat.{u} k} {S : Over (Spec (CommRingCat.of k))}
    {e₀ : testScheme B ⟶ S} {p : S ⟶ testScheme A} {f : A ⟶ B} (he : e₀ ≫ p = testHom f)
    {m₁ : B ⟶ C₁} {m₂ : B ⟶ C₂} {h₁ : C₁ = C} {h₂ : C₂ = C} {z z' : testScheme C ⟶ S}
    (h₁' : testHom (m₁ ≫ eqToHom h₁) ≫ e₀ = z) (h₂' : testHom (m₂ ≫ eqToHom h₂) ≫ e₀ = z')
    (hz : z ≫ p = z' ≫ p) : (f ≫ m₁) ≫ eqToHom (h₁.trans h₂.symm) = f ≫ m₂ := by
  subst h₁ h₁' h₂'
  cases h₂
  simp only [Category.assoc, he, ← PuncturedDiscData.testHom_comp, eqToHom_refl,
    Category.comp_id] at hz ⊢
  exact Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective hz)

end Maps

variable {k : Type u} [Field k] [CharZero k] {W W' : ClassicalPrestack k} {a : W.obj}

/-- **The value of a crystal at a point**, by points of a scheme isomorphic to its spectrum. -/
theorem nonempty_pointFunctor_comp_schemeInverse_iso {Y : Over (Spec (CommRingCat.of k))}
    (e : testScheme (W.p.obj a) ⟶ Y) [IsIso e] :
    Nonempty (hoPull (deRhamMap (pointFunctor W e)) ⋙ schemeInverse e ≅ chartRestriction a) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh _) (Frame.areNaturallyEquivalent_pointFunctor (𝟙 a)
      e (𝟙 _) e (by simp))
  exact ⟨eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _).symm ≪≫ i⟩

/-- **Values of an inverse image at a point over an affine space come from its base** if points that
agree over the base have isomorphic images, over affine lines. -/
theorem exists_value_of_polynomials (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory)
    {R : CommAlgCat.{u} k} [Algebra.FiniteType k R] {τ : Type u} [Finite τ]
    (i : CommAlgCat.of k (MvPolynomial τ R) ≅ W.p.obj a) {f : R ⟶ W.p.obj a}
    (hf : CommAlgCat.ofHom (coefficientHom k τ R) ≫ i.hom = f)
    (hF : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {B : CommAlgCat.{u} k}
      (_ : B ≅ .of k (MvPolynomial (Fin 1) K)) {a₁ a₂ : W.obj} (m₁ : a ⟶ a₁) (m₂ : a ⟶ a₂)
        (h₁ : W.p.obj a₁ = B) (h₂ : W.p.obj a₂ = B),
          (f ≫ W.p.map m₁) ≫ eqToHom (h₁.trans h₂.symm) = f ≫ W.p.map m₂ →
            ∃ φ : F.obj a₁ ⟶ F.obj a₂, W'.p.IsHomLift (𝟙 B) φ)
    (J : StableHomotopy (isStableCategory_qcoh W'.deRham)) :
    ∃ N : SchemeCrystals (testScheme R), Nonempty
      ((chartRestriction a).obj ((hoPull (deRhamMap F)).obj J) ≅
        (schemeInverse (testHom f)).obj N) := by
  let e : testScheme (W.p.obj a) ⟶ polynomialSpec k τ R := testHom i.hom
  have : IsIso e := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map i.hom.op))
  have he : e ≫ polynomialProj k τ R = testHom f := by
    rw [← hf, PuncturedDiscData.testHom_comp]
  obtain ⟨α⟩ := nonempty_hoPull_iso_of_polynomials ((pointFunctor W e).comp F)
    fun {K} _ _ _ {B} r z z' hz => by
      obtain ⟨m₁, h₁, h₁'⟩ := exists_hom_pointFunctor e z
      obtain ⟨m₂, h₂, h₂'⟩ := exists_hom_pointFunctor e z'
      exact hF r m₁ m₂ h₁ h₂ (hom_comp_eq he h₁' h₂' hz)
  obtain ⟨β⟩ := nonempty_pointFunctor_comp_schemeInverse_iso e
  let G := hoPull (deRhamMap ((pointFunctor W e).comp F))
  have h : hoPull (deRhamMap F) ⋙ hoPull (deRhamMap (pointFunctor W e)) = G :=
    pullbackCrystals_comp rfl
  have h' : schemeInverse (polynomialProj k τ R) ⋙ schemeInverse e = schemeInverse (testHom f) :=
    (schemeInverse_comp _ _).symm.trans (congrArg schemeInverse he)
  exact ⟨(schemeInverse (polynomialZero k τ R)).obj (G.obj J), ⟨(β.app _).symm ≪≫
    (schemeInverse e).mapIso ((eqToIso h).app J ≪≫ α.app J) ≪≫ (eqToIso h').app _⟩⟩

end SatakeTheory.MainEquivalence

end
