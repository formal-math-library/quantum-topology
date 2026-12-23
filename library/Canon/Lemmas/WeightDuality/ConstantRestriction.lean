import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantPresheaf
import Canon.Lemmas.WeightDuality.SmallRestriction

/-!
# The constant Weil sheaf on small étale sites

The restriction of the sheaf of locally constant functions on a quotient stack to the small étale
site of a scheme is the constant sheaf.

## Main results

* `WeightDuality.nonempty_toSmall_constant_iso`
-/

open CategoryTheory Opposite AlgebraicGeometry WebsterWilliamson QuotientStack

noncomputable section

namespace WeightDuality

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]

/-- A sheaf with a locally bijective map from a presheaf is the sheaf of the presheaf. -/
theorem nonempty_iso_presheafToSheaf [HasWeakSheafify J A] {P : Cᵒᵖ ⥤ A} {L : Sheaf J A}
    {f : P ⟶ L.obj} (hf : J.W f) : Nonempty (L ≅ (presheafToSheaf J A).obj P) :=
  have := (J.W_iff f).1 hf
  ⟨(asIso ((sheafificationAdjunction J A).counit.app L)).symm ≪≫
    (asIso ((presheafToSheaf J A).map f)).symm⟩

/-- The restriction to a smaller site keeps the locally bijective maps of presheaves. -/
theorem W_whiskerLeft {D : Type*} [Category* D] {K : GrothendieckTopology D} {FA : A → A → Type*}
    {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    [J.WEqualsLocallyBijective A] [K.WEqualsLocallyBijective A] (v : C ⥤ D) [v.IsCocontinuous J K]
    {P Q : Dᵒᵖ ⥤ A} {f : P ⟶ Q} (hf : K.W f) : J.W (Functor.whiskerLeft v.op f) := by
  obtain ⟨_, _⟩ := (K.W_iff_isLocallyBijective f).1 hf
  exact (J.W_iff_isLocallyBijective _).2
    ⟨Presheaf.isLocallyInjective_whisker J K v f, Presheaf.isLocallySurjective_whisker J K v f⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (p : LisseEtale S F) (m : ℕ) {R : Type} [CommRing R]
  (M : ℕᵒᵖ ⥤ ModuleCat.{0} R)

/-- The constant functions on the schemes that are étale over `p`. -/
def smallConstantIso :
    (Functor.const _).obj (M.obj (op m)) ≅ (smallCharts p m).op ⋙ constantPresheaf S F M 1 :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    have h : ((1 : Aut M) ^ ((smallCharts p m).map f.unop).power).hom = 𝟙 M :=
      congrArg Iso.hom (one_zpow (α := Aut M) _)
    exact (congrArg (𝟙 _ ≫ ·) ((congrArg₂ (· ≫ ·) (M.map_id (op m)) congr(($h).app (op m))).trans
      (Category.comp_id _))).symm

/-- The locally constant functions on a small étale site. -/
theorem nonempty_toSmall_constant_iso :
    Nonempty ((toSmall p m R).obj (locallyConstantSheaf F M 1 ∅) ≅
      (constantSheaf p.spectrum.smallEtaleTopology (ModuleCat.{0} R)).obj (M.obj (op m))) := by
  let J := Scheme.AffineEtale.topology p.spectrum
  let e := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  let T := (constantSheaf p.spectrum.smallEtaleTopology (ModuleCat.{0} R)).obj (M.obj (op m))
  let L := (siteRestriction J (etaleTopology S F) (smallCharts p m) R).obj
    (locallyConstantSheaf F M 1 ∅)
  obtain ⟨i⟩ := nonempty_iso_presheafToSheaf (L := L) <|
    (MorphismProperty.cancel_left_of_respectsIso J.W (smallConstantIso p m M).hom _).2 <|
      W_whiskerLeft (smallCharts p m)
        ((etaleTopology S F).W_of_isLocallyBijective (constantHom M 1))
  obtain ⟨j⟩ := nonempty_iso_presheafToSheaf (J := J) (L := e.inverse.obj T) <|
    W_whiskerLeft (Scheme.AffineEtale.Spec p.spectrum)
      (p.spectrum.smallEtaleTopology.W_toSheafify _)
  exact ⟨e.functor.mapIso (i ≪≫ j.symm) ≪≫ e.counitIso.app T⟩

end WeightDuality
