/-
Crossed extensions as based simplicial maps to the nerve of the Picard 2-group.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyBasedExists
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyCylinder
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyCylinderModel
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyModelMap
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyNerve
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelExists

/-!
# The classification of braided crossed extensions

A based simplicial map from the nerve of a finite group to the classifying simplicial set of the
Picard 2-group gives gluing data, whose model gives a class of crossed extensions. Homotopic maps
give the same class, since a cylinder carries models from one end to the other; every crossed
extension has a model of based data, and two such data are joined by a cylinder.

* `TensorCat.BraidedGCrossedExtension.IsModelled`: the extension has a model of the data of a map.
* `TensorCat.exists_classes_equiv_quot_based`: the bijection with based simplicial maps up to based
  homotopy.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

open BimodClass NerveData Published5

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (w + 2)} [Group G]

open GradedExtension ModuleGluingData

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- The central structure of the crossed extension of a central structure is that structure. -/
theorem GradedExtension.CentralStructure.centralStructure_crossedExtension
    {E : GradedExtension C G} (κ : E.CentralStructure) (a : ∀ g, Grading.Anchor k E.grading g)
    [IsIdempotentComplete E.total.carrier] :
    ((κ.crossedExtension a).centralStructure : E.CentralStructure) = κ :=
  CentralStructure.ext_of_move fun _ _ => κ.crossed_trivialBraiding a _ _ _

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- Equal module categories are equivalent. -/
theorem SemisimpleModuleCat.IsEquivalent.of_eq {M N : SemisimpleModuleCat k C} (h : M = N) :
    M.IsEquivalent N :=
  h ▸ ⟨𝟙 _, isModuleFunctor_id _, inferInstanceAs (𝟭 M.carrier).IsEquivalence⟩

/-- The extension has a model of the gluing data of a simplicial map to the nerve of the Picard
2-group. -/
abbrev BraidedGCrossedExtension.IsModelled (X : BraidedGCrossedExtension k G C.carrier)
    (φ : nerve (SingleObj G) ⟶ picardNerve C) : Prop :=
  Nonempty ((ofNerveData (ofMap (S := picardTwoGroup k C) φ)).ModelIn X.centralStructure)

/-- The classes of crossed extensions are based maps from the nerve of `G` up to based homotopy: an
extension stands for the based maps of whose data it has a model. -/
theorem exists_classes_equiv_quot_based [Finite G] :
    ∃ e : Quot (BraidedGCrossedExtension.IsEquivalent (k := k) (G := G) (C := C.carrier)) ≃
      Quot (fun φ ψ : {φ : nerve (SingleObj G) ⟶ picardNerve C //
        φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star G)) = picardPoint C} =>
        ∃ K : nerve (SingleObj G) ⊗ Δ[1] ⟶ picardNerve C, SSet.ι₀ ≫ K = φ.1 ∧ SSet.ι₁ ≫ K = ψ.1 ∧
          (SSet.Subcomplex.ofSimplex (X := nerve (SingleObj G)) (n := 0)
              (ComposableArrows.mk₀ (SingleObj.star G))).ι ▷ Δ[1] ≫ K =
            fst _ _ ≫ (SSet.Subcomplex.ofSimplex (X := nerve (SingleObj G)) (n := 0)
              (ComposableArrows.mk₀ (SingleObj.star G))).ι ≫ φ.1),
      ∀ X φ, X.IsModelled φ.1 → e (Quot.mk _ X) = Quot.mk _ φ := by
  classical
  let B := {φ : nerve (SingleObj G) ⟶ picardNerve C //
    φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star G)) = picardPoint C}
  let T := fun φ : B => ofNerveData (ofMap (S := picardTwoGroup k C) φ.1)
  have hT : ∀ φ : B, Nonempty (T φ).Model := fun φ => nonempty_model inferInstance (T φ)
  let f : B → Quot (BraidedGCrossedExtension.IsEquivalent (k := k) (G := G) (C := C.carrier)) :=
    fun φ => (hT φ).some.central.crossedClass
  have hpick (X : BraidedGCrossedExtension k G C.carrier) : ∃ φ : B, X.IsModelled φ.1 := by
    obtain ⟨D, hD, ⟨m⟩⟩ := X.centralStructure.exists_based_modelIn
    refine ⟨⟨D.toMap, hD⟩, ?_⟩
    change Nonempty ((ofNerveData (ofMap D.toMap)).ModelIn _)
    rw [ofMap_toMap]
    exact ⟨m⟩
  choose g hg using hpick
  -- two based data with models on one central structure are homotopic
  have hjoin : ∀ {E : GradedExtension C G} {κ : E.CentralStructure} (φ ψ : B),
      (T φ).ModelIn κ → (T ψ).ModelIn κ → ∃ K, _ :=
    fun {E κ} φ ψ m₀ m₁ => (exists_based_homotopy_iff φ.2 (φ₁ := ψ.1)).2
      (ModuleGluingData.exists_cylinder (isPicardBased_ofMap φ.2) (isPicardBased_ofMap ψ.2)
        m₀ m₁)
  refine ⟨{ toFun := Quot.lift (fun X => Quot.mk _ (g X)) ?_, invFun := Quot.lift f ?_,
            left_inv := ?_, right_inv := ?_ }, fun X φ ⟨m⟩ => ?_⟩
  · intro X Y h
    obtain ⟨e, he⟩ := (BraidedGCrossedExtension.isEquivalent_iff_exists_twistedEquiv
      (Grading.nonempty_anchor_of_isFaithful k Y.gradedExtension.grading
        Y.gradedExtension.isFaithful).some).1 h
    obtain ⟨m⟩ := hg X
    obtain ⟨m₀⟩ := ModelIn.nonempty_map e he m
    obtain ⟨m₁⟩ := hg Y
    exact Quot.sound (hjoin _ _ m₀ m₁)
  · rintro φ ψ h
    obtain ⟨D, hD, h₀, h₁⟩ := (exists_based_homotopy_iff φ.2).1 h
    have m : (T φ).ModelIn (hT φ).some.central := (hT φ).some.toModelIn
    simp only [T, ← h₀] at m
    obtain ⟨m'⟩ := ModuleGluingData.nonempty_modelIn_of_cylinder (.of_eq
      (congrArg Subtype.val (hD.obj_eq (homOfLE (Fin.zero_le (1 : Fin 2)))))) m
    rw [h₁] at m'
    exact crossedClass_eq_of_modelIn m' (hT ψ).some.toModelIn
  · rintro ⟨X⟩
    change (hT (g X)).some.central.crossedClass = Quot.mk _ X
    obtain ⟨m⟩ := hg X
    rw [← X.crossedClass_centralStructure]
    exact crossedClass_eq_of_modelIn (hT (g X)).some.toModelIn m
  · rintro ⟨φ⟩
    let P := (hT φ).some
    have := P.extension.isFusion
    have := IsFusion.isIdempotentComplete (C := P.extension.total.carrier) k
    let a := (Grading.nonempty_anchor_of_isFaithful k P.extension.grading
      P.extension.isFaithful).some
    obtain ⟨m⟩ := hg (P.central.crossedExtension a)
    rw [CentralStructure.centralStructure_crossedExtension] at m
    exact Quot.sound (hjoin _ _ m P.toModelIn)
  · obtain ⟨m'⟩ := hg X
    exact Quot.sound (hjoin _ _ m' m)

end TensorCat

end
