import Canon.Lemmas.TensorCat.BimoduleFunctorIso
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.KongZheng.Identity.RegularEval
import Canon.TensorCat.Picard.CentreIdentification
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The automorphisms of the unit of the Brauer–Picard categorical group

In a presentation of the Brauer–Picard categorical group of `C` the automorphisms of the unit
object name the classes of bimodule autoequivalences of `C`. These are the units among the
classes of bimodule endofunctors of `C`, and evaluation at the unit object identifies them with
the invertible objects of the Drinfeld centre.  The functor `m ↦ z ⊗ m` is sent to `z`.

* `TensorCat.FinBimodCat.isUnit_toSkeleton_endCat_iff`: a bimodule endofunctor is invertible up
  to isomorphism exactly when it is an equivalence of categories.
* `TensorCat.BrauerPicardPresentation.exists_isCentreIdentification`: `π₁ = Inv Z(C)`, an
  invertible object `z` naming the autoequivalence `m ↦ z ⊗ m`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

namespace FinBimodCat

/-- A bimodule endofunctor, as an object of the category of bimodule endofunctors with
`F ⊗ G = F ∘ G`. -/
abbrev toEndCat {M : FinBimodCat k C C} (F : M ⟶ M) : M.endCat :=
  (mop F : (EndMonoidal M)ᴹᵒᵖ)

/-- An isomorphism of bimodule endofunctors in the category of endofunctors. -/
def toEndCatIso {M : FinBimodCat k C C} {F G : M ⟶ M} (e : F ≅ G) : toEndCat F ≅ toEndCat G :=
  (Iso.mop (show (F : EndMonoidal M) ≅ G from e) : _)

/-- The class of a bimodule endofunctor. -/
abbrev endClass {M : FinBimodCat k C C} (F : M ⟶ M) : Skeleton M.endCat :=
  toSkeleton (toEndCat F)

/-- Classes agree exactly when the functors are isomorphic. -/
theorem endClass_eq_iff {M : FinBimodCat k C C} {F G : M ⟶ M} :
    endClass F = endClass G ↔ Nonempty (F ≅ G) :=
  ⟨fun h => (_root_.Quotient.exact h).map fun e => Iso.unmop e,
    fun ⟨e⟩ => _root_.Quotient.sound ⟨toEndCatIso e⟩⟩

/-- The class of a composite is the product of the classes in the reverse order. -/
theorem endClass_comp {M : FinBimodCat k C C} (F G : M ⟶ M) :
    endClass (F ≫ G) = endClass G * endClass F :=
  Skeleton.toSkeleton_tensorObj (toEndCat G) (toEndCat F)

/-- A bimodule endofunctor is invertible up to isomorphism exactly when it is an equivalence of
categories. -/
theorem isUnit_toSkeleton_endCat_iff {M : FinBimodCat k C C} (F : M ⟶ M) :
    IsUnit (endClass F) ↔ F.toFunctor.IsEquivalence := by
  constructor
  · rw [isUnit_iff_exists]
    rintro ⟨b, h₁, h₂⟩
    obtain ⟨G, rfl⟩ : ∃ G : M ⟶ M, endClass G = b := by
      obtain ⟨G, rfl⟩ := _root_.Quotient.exists_rep b
      exact ⟨unmop (show (EndMonoidal M)ᴹᵒᵖ from G), rfl⟩
    rw [← endClass_comp] at h₁ h₂
    obtain ⟨e₁⟩ := endClass_eq_iff.1 (h₁.trans rfl : endClass (G ≫ F) = endClass (𝟙 M))
    obtain ⟨e₂⟩ := endClass_eq_iff.1 (h₂.trans rfl : endClass (F ≫ G) = endClass (𝟙 M))
    exact Functor.IsEquivalence.mk' G.toFunctor
      (FinBimodCat.toFunctorIso e₂).symm (FinBimodCat.toFunctorIso e₁)
  · intro hF
    obtain ⟨G, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_of_isEquivalence F hF
    refine isUnit_iff_exists.2 ⟨endClass G, ?_, ?_⟩
    · rw [← endClass_comp]
      exact endClass_eq_iff.2 ⟨e₂⟩
    · rw [← endClass_comp]
      exact endClass_eq_iff.2 ⟨e₁⟩

/-- Evaluation at the unit object sends the endofunctor `m ↦ z ⊗ m` of `C` to `z`. -/
def regularEvalLeftCentreIso (z : DrinfeldCenter C.carrier) :
    (regularEval C).obj (toEndCat ((regular C).leftCentreFunctor.obj z).1) ≅ z :=
  let L : BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier :=
    regularFun C (toEndCat ((regular C).leftCentreFunctor.obj z).1)
  RegularEnd.isoOfComm (ρ_ ((DrinfeldCenter.forget C.carrier).obj z)) fun U => by
    change (ρ_ ((DrinfeldCenter.forget C.carrier).obj z)).hom ▷ U ≫
        (DrinfeldCenter.halfBraiding z U).hom =
      ((RegularEnd.rightIso L U).inv ≫ (RegularEnd.leftIso L U).hom) ≫
        U ◁ (ρ_ ((DrinfeldCenter.forget C.carrier).obj z)).hom
    rw [Category.assoc]
    refine (cancel_epi (RegularEnd.rightIso L U).hom).1
      (Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm)
    rw [RegularEnd.rightIso_hom, RegularEnd.leftIso_hom]
    change ((DrinfeldCenter.forget C.carrier).obj z ◁ (λ_ U).inv ≫ (α_ _ _ _).inv) ≫ _ =
      ((DrinfeldCenter.forget C.carrier).obj z ◁ (ρ_ U).inv ≫ (α_ _ _ _).inv ≫
        (DrinfeldCenter.halfBraiding z U).hom ▷ 𝟙_ C.carrier ≫ (α_ _ _ _).hom) ≫ _
    simp only [Category.assoc]
    monoidal

end FinBimodCat

open FinBimodCat

namespace BrauerPicardPresentation

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
variable {P : Type*} [Category P] [MonoidalCategory P]

/-- **`π₁` of the Brauer–Picard categorical group is `Inv Z(C)`**: in every presentation the
group of automorphisms of the unit object is identified with that of the invertible objects of
the Drinfeld centre of `C`, `z` naming the autoequivalence `m ↦ z ⊗ m` of `C`. -/
theorem exists_isCentreIdentification (h : BrauerPicardPresentation k C P) :
    ∃ θ, h.IsCentreIdentification θ := by
  let R : FinBimodCat k C C := regular C
  obtain ⟨F₀, -, hF₀⟩ := h.exists_unit
  let F₀' : (brauerPicardClass k C).toBimod (h.obj (𝟙_ P)) ⟶ R := F₀
  obtain ⟨G₀, ⟨η₀⟩, ⟨ε₀⟩⟩ := exists_inverse_of_isEquivalence F₀' hF₀
  let X := (brauerPicardClass k C).toBimod (h.obj (𝟙_ P))
  let cj : (X ⟶ X) → (R ⟶ R) := fun F => G₀ ≫ F ≫ F₀'
  have hcj : ∀ {F F' : X ⟶ X}, Nonempty (F ≅ F') → Nonempty (cj F ≅ cj F') := fun {F F'} ⟨e⟩ =>
    ⟨Bicategory.whiskerLeftIso G₀ (Bicategory.whiskerRightIso e F₀')⟩
  have hcj_comp : ∀ F F' : X ⟶ X, Nonempty (cj (F ≫ F') ≅ cj F ≫ cj F') := fun F F' =>
    ⟨Bicategory.whiskerLeftIso G₀
        (Bicategory.associator F F' F₀' ≪≫ Bicategory.whiskerLeftIso F
          ((Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso η₀.symm _ ≪≫
            Bicategory.associator F₀' G₀ _) ≪≫
          (Bicategory.associator F F₀' _).symm) ≪≫
      (Bicategory.associator G₀ (F ≫ F₀') _).symm⟩
  have hcj_id : Nonempty (cj (𝟙 X) ≅ 𝟙 R) :=
    ⟨Bicategory.whiskerLeftIso G₀ (Bicategory.leftUnitor F₀') ≪≫ ε₀⟩
  have hcj_surj : ∀ H : R ⟶ R, Nonempty (cj (F₀' ≫ H ≫ G₀) ≅ H) := fun H =>
    ⟨Bicategory.whiskerLeftIso G₀
        (Bicategory.associator F₀' _ F₀' ≪≫ Bicategory.whiskerLeftIso F₀'
          (Bicategory.associator H G₀ F₀' ≪≫ Bicategory.whiskerLeftIso H ε₀ ≪≫
            Bicategory.rightUnitor H)) ≪≫
      (Bicategory.associator G₀ F₀' H).symm ≪≫ Bicategory.whiskerRightIso ε₀ H ≪≫
        Bicategory.leftUnitor H⟩
  have hcj_inv : ∀ F : X ⟶ X, Nonempty (F₀' ≫ cj F ≫ G₀ ≅ F) := fun F =>
    ⟨(Bicategory.associator F₀' _ G₀).symm ≪≫ Bicategory.whiskerRightIso
        ((Bicategory.associator F₀' G₀ _).symm ≪≫ Bicategory.whiskerRightIso η₀ _ ≪≫
          Bicategory.leftUnitor _) G₀ ≪≫
      Bicategory.associator F F₀' G₀ ≪≫ Bicategory.whiskerLeftIso F η₀ ≪≫
        Bicategory.rightUnitor F⟩
  let φ : End (𝟙_ P) →* Skeleton R.endCat :=
    { toFun := fun f => endClass (cj (h.map f))
      map_one' := by
        obtain ⟨e⟩ := h.map_id (𝟙_ P)
        obtain ⟨e'⟩ := hcj ⟨e⟩
        exact endClass_eq_iff.2 ⟨e' ≪≫ hcj_id.some⟩
      map_mul' := fun f g => by
        obtain ⟨e⟩ := h.map_comp g f
        obtain ⟨e'⟩ := hcj ⟨e⟩
        rw [← endClass_comp]
        exact endClass_eq_iff.2 ⟨e' ≪≫ (hcj_comp _ _).some⟩ }
  have hφ_inj : Function.Injective φ := fun f g hfg => by
    obtain ⟨e⟩ := endClass_eq_iff.1 hfg
    exact h.map_injective ⟨(hcj_inv _).some.symm ≪≫
      Bicategory.whiskerLeftIso F₀' (Bicategory.whiskerRightIso e G₀) ≪≫ (hcj_inv _).some⟩
  have hφ_surj : ∀ H : R ⟶ R, H.toFunctor.IsEquivalence → ∃ f, φ f = endClass H := fun H hH => by
    obtain ⟨H', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_of_isEquivalence H hH
    have hG₀ : G₀.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' F₀'.toFunctor
      (FinBimodCat.toFunctorIso ε₀).symm (FinBimodCat.toFunctorIso η₀)
    have hE : (F₀' ≫ H ≫ G₀).toFunctor.IsEquivalence :=
      have : F₀'.toFunctor.IsEquivalence := hF₀
      have : (H.toFunctor ⋙ G₀.toFunctor).IsEquivalence :=
        Functor.isEquivalence_trans H.toFunctor G₀.toFunctor
      Functor.isEquivalence_trans F₀'.toFunctor (H.toFunctor ⋙ G₀.toFunctor)
    obtain ⟨f, ⟨e⟩⟩ := h.map_surjective (F₀' ≫ H ≫ G₀) ⟨hE, hE⟩
    exact ⟨f, endClass_eq_iff.2 ⟨(hcj ⟨e⟩).some ≪≫ (hcj_surj H).some⟩⟩
  let ψ : Aut (𝟙_ P) →* (Skeleton R.endCat)ˣ :=
    (Units.map φ).comp (Aut.unitsEndEquivAut (𝟙_ P)).symm.toMonoidHom
  have hψ : Function.Bijective ψ := by
    refine ⟨(Units.map_injective hφ_inj).comp (Aut.unitsEndEquivAut (𝟙_ P)).symm.injective,
      fun x => ?_⟩
    have lift : ∀ y : (Skeleton R.endCat)ˣ, ∃ f, φ f = y := fun y => by
      obtain ⟨H, hH⟩ : ∃ H : R ⟶ R, endClass H = y := by
        obtain ⟨G, hG⟩ := _root_.Quotient.exists_rep (y : Skeleton R.endCat)
        exact ⟨unmop (show (EndMonoidal R)ᴹᵒᵖ from G), hG⟩
      obtain ⟨f, hf⟩ := hφ_surj H ((isUnit_toSkeleton_endCat_iff H).1 (hH ▸ y.isUnit))
      exact ⟨f, hf.trans hH⟩
    obtain ⟨f, hf⟩ := lift x
    obtain ⟨g, hg⟩ := lift x⁻¹
    let y : (End (𝟙_ P))ˣ := ⟨f, g, hφ_inj (by rw [map_mul, hf, hg, Units.mul_inv, map_one]),
      hφ_inj (by rw [map_mul, hf, hg, Units.inv_mul, map_one])⟩
    refine ⟨Aut.unitsEndEquivAut (𝟙_ P) y, Units.ext ?_⟩
    change φ ((Aut.unitsEndEquivAut (𝟙_ P)).symm (Aut.unitsEndEquivAut (𝟙_ P) y) : End (𝟙_ P)) = _
    rw [MulEquiv.symm_apply_apply]
    exact hf
  let ev : Skeleton R.endCat ≃* Skeleton (DrinfeldCenter C.carrier) :=
    @Skeleton.mulEquiv _ _ _ _ _ _ (regularEval C).asEquivalence (regularEvalMonoidal C)
  let e := (MulEquiv.ofBijective ψ hψ).trans (Units.mapEquiv ev)
  refine ⟨e.symm, F₀', hF₀, fun z z' hz => ?_⟩
  let L : R ⟶ R := ((regular C).leftCentreFunctor.obj z).1
  have h₁ : ev (φ (e.symm z').hom) = z' := congrArg Units.val (e.apply_symm_apply z')
  have h₂ : ev (endClass L) = toSkeleton z := by
    change (regularEval C).mapSkeleton.obj (toSkeleton (toEndCat L)) = _
    rw [Functor.mapSkeleton_obj_toSkeleton]
    exact _root_.Quotient.sound ⟨regularEvalLeftCentreIso z⟩
  obtain ⟨i⟩ := endClass_eq_iff.1 (ev.injective (h₁.trans (hz.trans h₂.symm)))
  exact ⟨(Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso η₀.symm _ ≪≫
    Bicategory.associator F₀' G₀ _ ≪≫ Bicategory.whiskerLeftIso F₀' i⟩

end BrauerPicardPresentation

end TensorCat
