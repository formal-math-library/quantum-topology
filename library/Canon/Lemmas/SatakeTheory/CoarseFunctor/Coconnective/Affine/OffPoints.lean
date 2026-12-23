import Canon.ClassicalLanglands.GraphsComplement
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.GraphsLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.TorsorPairs
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# Charts off constant points

Let the complement of some rational points of `X` be affine with functions `O`.  Over an algebra `A`
the complement of the graphs of the constant points is the spectrum of `A ⊗ O`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_productCharts`: charts of an affine scheme times spectra.
* `SatakeTheory.CoarseFunctor.exists_offPointCharts`: charts of the complements of constant points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- **Charts of an affine scheme of finite type times the spectra of algebras.** -/
theorem exists_productCharts (Y : Over (Spec (CommRingCat.of k))) [IsAffine Y.left]
    [LocallyOfFiniteType Y.hom] :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O)
      (c : ∀ A : CommAlgCat.{u} k,
        (Spec (.of (A ⊗[k] O))).asOver (Spec (.of k)) ⟶ Y ⊗ testScheme A),
      Algebra.FiniteType k O ∧ (∀ A, IsIso (c A)) ∧
      (∀ A, c A ≫ snd _ _ =
        algHomEquivSpec (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] O)) ∧
      ∀ {A A' : CommAlgCat.{u} k} (f : A ⟶ A'),
        algHomEquivSpec (mapTimes O f.hom) ≫ c A = c A' ≫ Y ◁ testHom f := by
  let φ : k →+* Γ(Y.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appTop).hom
  let _ := φ.toAlgebra
  have hY : Spec.map (CommRingCat.ofHom (algebraMap k Γ(Y.left, ⊤))) =
      Y.left.isoSpec.inv ≫ Y.hom := by
    rw [RingHom.algebraMap_toAlgebra, Iso.eq_inv_comp]
    change Y.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ Y.hom.appTop) = _
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let σ : (Spec (.of Γ(Y.left, ⊤))).asOver (Spec (.of k)) ⟶ Y :=
    Over.homMk Y.left.isoSpec.inv hY.symm
  have hσ : IsIso σ := by
    have : IsIso ((Over.forget _).map σ) := inferInstanceAs (IsIso Y.left.isoSpec.inv)
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hfin : Algebra.FiniteType k Γ(Y.left, ⊤) := RingHom.finiteType_algebraMap.1
    ((HasRingHomProperty.appTop @LocallyOfFiniteType Y.hom inferInstance).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2))
  have hiso (A : CommAlgCat.{u} k) :
      IsIso (lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ σ)
        (algHomEquivSpec (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] Γ(Y.left, ⊤)))) := by
    have : lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ σ)
        (algHomEquivSpec (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] Γ(Y.left, ⊤))) =
          (specTensorIso A Γ(Y.left, ⊤)).hom ≫ (β_ _ _).hom ≫ σ ▷ _ := by
      ext <;> simp
    rw [this]
    infer_instance
  refine ⟨Γ(Y.left, ⊤), inferInstance, inferInstance, fun A =>
    lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ σ)
      (algHomEquivSpec Algebra.TensorProduct.includeLeft), hfin, hiso, fun A => lift_snd _ _,
      fun {A A'} f => ?_⟩
  have h₁ : (mapTimes Γ(Y.left, ⊤) f.hom).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := AlgHom.ext fun x => by simp
  have h₂ : (mapTimes Γ(Y.left, ⊤) f.hom).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft.comp f.hom := AlgHom.ext fun x => by simp
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
    refine Eq.trans ?_ (((congrArg (_ ≫ ·) (whiskerLeft_fst Y (testHom f))).trans
      (lift_fst _ _)).symm.trans (Category.assoc _ _ _).symm)
    rw [← algHomEquivSpec_comp_assoc, h₁]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (whiskerLeft_snd Y (testHom f))).trans (lift_snd_assoc _ _ _))).symm
    exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec h₂).trans
      (algHomEquivSpec_comp _ _))

/-- Maps to the spectrum of the ground field agree. -/
theorem hom_ground_ext {T : Over (Spec (CommRingCat.of k))}
    (f g : T ⟶ testScheme (CommAlgCat.of k k)) : f = g := by
  have e (f : T ⟶ testScheme (CommAlgCat.of k k)) : f.left = T.hom := by
    rw [← Over.w f, PointFibre.testScheme_hom_self]
    exact (Category.comp_id _).symm
  exact Over.OverMorphism.ext ((e f).trans (e g).symm)

variable {X : Over (Spec (CommRingCat.of k))} {ι : Type u}

/-- Rational points as constant points over an algebra. -/
def groundTuple (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) (A : CommAlgCat.{u} k) (i : ι) :
    testScheme A ⟶ X :=
  testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ x i

/-- Maps of algebras keep constant points. -/
theorem testHom_groundTuple (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) {A A' : CommAlgCat.{u} k}
    (f : A ⟶ A') (i : ι) : testHom f ≫ groundTuple x A i = groundTuple x A' i := by
  rw [groundTuple, groundTuple, ← Category.assoc]
  exact congrArg (· ≫ x i) (hom_ground_ext _ _)

variable [IsSeparated X.hom] [Fintype ι]

/-- **Charts of the complements of constant points.** -/
theorem exists_offPointCharts [LocallyOfFiniteType X.hom]
    (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) [IsAffine (graphsComplement x).left] :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O)
      (j : ∀ A : CommAlgCat.{u} k,
        (Spec (.of (A ⊗[k] O))).asOver (Spec (.of k)) ⟶ X ⊗ testScheme A),
      Algebra.FiniteType k O ∧
      (∀ {A A' : CommAlgCat.{u} k} (f : A ⟶ A'),
        algHomEquivSpec (mapTimes O f.hom) ≫ j A = j A' ≫ X ◁ testHom f) ∧
      ∀ (A : CommAlgCat.{u} k) (y : ι → (testScheme A ⟶ X)),
        (∀ i, y i = groundTuple x A i) →
          ∃ i : (Spec (.of (A ⊗[k] O))).asOver (Spec (.of k)) ⟶ graphsComplement y,
            IsIso i ∧ i ≫ graphsComplementι y = j A := by
  have : LocallyOfFiniteType (graphsComplement x).hom := by
    have : IsIso (testScheme (CommAlgCat.of k k)).hom := by
      rw [PointFibre.testScheme_hom_self]
      exact IsIso.id _
    change LocallyOfFiniteType ((graphsComplementOpens x).ι ≫ pullback.fst _ _ ≫ X.hom)
    infer_instance
  obtain ⟨O, _, _, c, hO, hc, hc₁, hc₂⟩ := exists_productCharts (graphsComplement x)
  let κ (A : CommAlgCat.{u} k) : graphsComplement x ⊗ testScheme A ⟶ X ⊗ testScheme A :=
    (graphsComplementι x ≫ fst _ _) ▷ testScheme A
  refine ⟨O, inferInstance, inferInstance, fun A => c A ≫ κ A, hO, fun {A A'} f => ?_,
    fun A y hy => ?_⟩
  · rw [← Category.assoc, hc₂, Category.assoc, Category.assoc, whisker_exchange]
  · let a : testScheme A ⟶ testScheme (CommAlgCat.of k k) :=
      testHom (CommAlgCat.ofHom (Algebra.ofId k A))
    replace hy : ∀ i, y i = a ≫ x i := hy
    have hκ : κ A ≫ X ◁ a = fst _ _ ≫ graphsComplementι x := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hom_ground_ext _ _)
      simp [κ]
    obtain ⟨i, hi⟩ := exists_lift_graphsComplement (x := y) (κ A) fun p => by
      rw [funext hy, ← preimage_graphsComplementOpens a x]
      have e : (X ◁ a).left ((κ A).left p) =
          (graphsComplementι x).left ((fst (graphsComplement x) (testScheme A)).left p) :=
        congrArg (fun f => f.left p) hκ
      show (X ◁ a).left ((κ A).left p) ∈ graphsComplementOpens x
      rw [e]
      exact ((fst (graphsComplement x) (testScheme A)).left p).2
    let i' : graphsComplement y ⟶ graphsComplement x ⊗ testScheme A :=
      lift (graphsComplementMap a x y hy) (graphsComplementι y ≫ snd _ _)
    have hi' : i' ≫ κ A = graphsComplementι y := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [κ, i', graphsComplementMap_ι_assoc]
      · simp [κ, i']
    have : IsIso i := ⟨i', by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [← cancel_mono (graphsComplementι x)]
        simp [i', graphsComplementMap_ι, reassoc_of% hi, hκ]
      · simp [i', reassoc_of% hi, κ], graphsComplement.hom_ext (by
        rw [Category.assoc, hi, hi', Category.id_comp])⟩
    have := hc A
    exact ⟨c A ≫ i, inferInstance, by rw [Category.assoc, hi]⟩

end SatakeTheory.CoarseFunctor
