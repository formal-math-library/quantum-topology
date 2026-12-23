import Canon.Lemmas.SatakeTheory.Existence.CoendAlgebra
import Canon.Lemmas.SatakeTheory.Existence.SeparateFunctor

/-!
# Split products

Let a category lie over the operators of the factorisation operad.  An arrow is split over an
operation when the arrow from its universal image has a section over the identity.  If the product
of an algebra over one label is split, its products along all maps of steps are.  The product of a
coend is split by a unit object.

## Main definitions and results

* `SatakeTheory.IsSplitOver P f ψ`: the arrow `ψ` is split over the operation `f`.
* `SatakeTheory.StepAlgebra.isSplitOver_map`: all products of an algebra are split if one is.
* `SatakeTheory.OneLabelFunctor.IsCoendAlgebra.isSplitOver_mul`: the product of a coend is split.
-/

universe w v₁ u₁ v u

open CategoryTheory Functor Opposite MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open scoped CategoryTheory.Prod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {X Y Z : FactorisationOperad.{w}} {f : X ⟶ Y} {g : Y ⟶ Z} {x y z : 𝒳}

variable (P f) in
/-- An arrow is split over an operation when the arrow from its universal image has a section over
the identity. -/
def IsSplitOver (ψ : x ⟶ z) : Prop :=
  ∃ (y : 𝒳) (φ : x ⟶ y) (μ : y ⟶ z) (σ : z ⟶ y), P.IsStronglyCocartesian f φ ∧
    P.IsHomLift (𝟙 Y) μ ∧ P.IsHomLift (𝟙 Y) σ ∧ φ ≫ μ = ψ ∧ σ ≫ μ = 𝟙 z

/-- Universal arrows are split. -/
theorem IsSplitOver.of_isStronglyCocartesian {ψ : x ⟶ z} (h : P.IsStronglyCocartesian f ψ) :
    IsSplitOver P f ψ :=
  have := IsHomLift.id (p := P) (IsHomLift.codomain_eq P f ψ)
  ⟨z, ψ, 𝟙 z, 𝟙 z, h, this, this, Category.comp_id _, Category.comp_id _⟩

/-- Arrows followed by arrows over the identity. -/
theorem isHomLift_comp_id {φ : x ⟶ y} (hφ : P.IsHomLift f φ) {μ : y ⟶ z}
    (hμ : P.IsHomLift (𝟙 Y) μ) : P.IsHomLift f (φ ≫ μ) :=
  isHomLift_comp hφ hμ (Category.comp_id f).symm

/-- Split arrows have sections over every universal image. -/
theorem IsSplitOver.exists_section {ψ : x ⟶ z} (h : IsSplitOver P f ψ) {φ : x ⟶ y}
    (hφ : P.IsStronglyCocartesian f φ) {μ : y ⟶ z} (hμ : P.IsHomLift (𝟙 Y) μ) (e : φ ≫ μ = ψ) :
    ∃ σ : z ⟶ y, P.IsHomLift (𝟙 Y) σ ∧ σ ≫ μ = 𝟙 z := by
  obtain ⟨y', φ', μ', σ', hφ', hμ', hσ', rfl, e'⟩ := h
  obtain ⟨j, hj, ej⟩ := exists_fac (g := 𝟙 Y) hφ' hφ.toIsHomLift (Category.comp_id f).symm
  refine ⟨σ' ≫ j, isHomLift_comp_id hσ' hj, ?_⟩
  have : j ≫ μ = μ' := eq_of_fac hφ' (isHomLift_comp_id hj hμ) hμ' (by rw [reassoc_of% ej, e])
  rw [Category.assoc, this, e']

/-- Composites of split arrows are split. -/
theorem IsSplitOver.comp (himg : HasImages P) {ψ : x ⟶ y} (h : IsSplitOver P f ψ) {χ : y ⟶ z}
    (h' : IsSplitOver P g χ) : IsSplitOver P (f ≫ g) (ψ ≫ χ) := by
  obtain ⟨w, φ, μ, σ, hφ, hμ, hσ, rfl, e⟩ := h
  obtain ⟨w', φ', μ', σ', hφ', hμ', hσ', rfl, e'⟩ := h'
  obtain ⟨t, ω, hω⟩ := himg g w (IsHomLift.codomain_eq P f φ)
  obtain ⟨m, hm, em⟩ := exists_fac (g := 𝟙 Z) hω
    (isHomLift_comp hμ hφ'.toIsHomLift (Category.id_comp g).symm) (Category.comp_id g).symm
  obtain ⟨s, hs, es⟩ := exists_fac (g := 𝟙 Z) hφ'
    (isHomLift_comp hσ hω.toIsHomLift (Category.id_comp g).symm) (Category.comp_id g).symm
  have esm : s ≫ m = 𝟙 w' := eq_of_fac hφ' (isHomLift_comp_id hs hm)
    (IsHomLift.id (IsHomLift.codomain_eq P g φ')) (by
      rw [reassoc_of% es, em, reassoc_of% e, Category.comp_id])
  exact ⟨t, φ ≫ ω, m ≫ μ', σ' ≫ s, isStronglyCocartesian_comp hφ hω rfl, isHomLift_comp_id hm hμ',
    isHomLift_comp_id hσ' hs, by rw [Category.assoc, reassoc_of% em, Category.assoc],
    by rw [Category.assoc, reassoc_of% esm, e']⟩

/-- An arrow is split when its composite with a universal one is. -/
theorem IsSplitOver.of_comp {φ : x ⟶ y} (hφ : P.IsStronglyCocartesian f φ) {ψ : y ⟶ z}
    (hψ : P.IsHomLift g ψ) (h : IsSplitOver P (f ≫ g) (φ ≫ ψ)) : IsSplitOver P g ψ := by
  obtain ⟨w, φ', μ, σ, hφ', hμ, hσ, e, e'⟩ := h
  obtain ⟨ω, hω, rfl⟩ := exists_fac hφ hφ'.toIsHomLift rfl
  refine ⟨w, ω, μ, σ, isStronglyCocartesian_of_fac hφ hω hφ' rfl, hμ, hσ, ?_, e'⟩
  exact eq_of_fac hφ (isHomLift_comp_id hω hμ) hψ ((Category.assoc _ _ _).symm.trans e)

/-- An arrow to a tuple is split when its members are. -/
theorem HasStepTuples.isSplitOver (hP : HasStepTuples P) {p : ℕ} {A : Fin p → 𝒳} (a : ∀ i, z ⟶ A i)
    (ha : ∀ i, P.IsStronglyCocartesian (singleStep i) (a i)) (f : X ⟶ steps p) {ψ : x ⟶ z}
    (hψ : P.IsHomLift f ψ) (h : ∀ i, IsSplitOver P (f ≫ singleStep i) (ψ ≫ a i)) :
    IsSplitOver P f ψ := by
  obtain ⟨y, φ, hφ⟩ := hP.exists_lift f (IsHomLift.domain_eq P f ψ)
  obtain ⟨μ, hμ, rfl⟩ := exists_fac (g := 𝟙 (steps p)) hφ hψ (Category.comp_id f).symm
  have hy := IsHomLift.codomain_eq P f φ
  have hz := IsHomLift.codomain_eq P (𝟙 (steps p)) μ
  choose B b hb using fun i : Fin p => hP.exists_lift (singleStep i) hy
  choose m hm em using fun i => exists_fac (g := 𝟙 _) (hb i)
    (isHomLift_comp hμ (ha i).toIsHomLift (Category.id_comp _).symm) (Category.comp_id _).symm
  choose σ hσ eσ using fun i => (h i).exists_section (isStronglyCocartesian_comp hφ (hb i) rfl)
    (hm i) (by rw [Category.assoc, em, Category.assoc])
  obtain ⟨s, ⟨hs, es⟩, -⟩ := hP.existsUnique_lift b hy hb (𝟙 _) hz (fun i => a i ≫ σ i)
    fun i => isHomLift_comp (ha i).toIsHomLift (hσ i) (by simp)
  refine ⟨y, φ, μ, s, hφ, hμ, hs, rfl, (hP.existsUnique_lift a hz ha (𝟙 _) hz a fun i =>
    isHomLift_congr (ha i).toIsHomLift (Category.id_comp _).symm).unique
      ⟨isHomLift_comp_id hs hμ, fun i => ?_⟩ ⟨IsHomLift.id hz, fun i => Category.id_comp _⟩⟩
  rw [Category.assoc, ← em, reassoc_of% es, eσ, Category.comp_id]

namespace StepAlgebra

variable {A : StepAlgebra P} {p q : ℕ} (hP : HasTuples P)
  (hA : ∀ {p : ℕ} (i : Fin p), P.IsStronglyCocartesian (singleStep i) (A.member i))
  (hm : IsSplitOver P convolvePair A.mul)
include hP hA hm

/-- Products along maps to one step are split if the product is. -/
theorem IsProduct.isSplitOver {φ : A.tuple p ⟶ A.obj} (h : A.IsProduct φ)
    (g : steps.{w} p ⟶ steps 1) (hg : P.IsHomLift g φ) : IsSplitOver P g φ := by
  induction h generalizing g with
  | member i =>
    obtain rfl := eq_of_isHomLift (P := P) g (singleStep i) (A.member i)
    exact .of_isStronglyCocartesian (hA i)
  | mul θ h₀ h₁ ih₀ ih₁ =>
    obtain ⟨τ, hτ⟩ := A.exists_isHomLift θ
    obtain rfl := eq_of_isHomLift (P := P) g (τ ≫ convolvePair) (θ ≫ A.mul)
    exact (hP.hasStepTuples.isSplitOver A.member (fun i => hA i) τ hτ (Fin.forall_fin_two.2
      ⟨ih₀ _ inferInstance, ih₁ _ inferInstance⟩)).comp hP.hasImages hm

/-- **All products of an algebra are split** if its product is. -/
theorem isSplitOver_map (g : steps.{w} p ⟶ steps q) : IsSplitOver P g (A.map g) :=
  hP.hasStepTuples.isSplitOver A.member (fun i => hA i) g inferInstance fun i =>
    (A.isProduct_map g i).isSplitOver hP hA hm _ inferInstance

/-- The functor of an algebra with split product on separate labels has split values. -/
theorem isSplitOver_separateFunctor_map {S : ObjectProperty.FullSubcategory IsSeparate.{w} → 𝒳}
    (s : ∀ X, A.tuple (labelCount X.obj) ⟶ S X)
    [hs : ∀ X, P.IsStronglyCocartesian (joinLabels X.obj) (s X)]
    {X Y : ObjectProperty.FullSubcategory IsSeparate.{w}} (f : X ⟶ Y) :
    IsSplitOver P f.hom ((A.separateFunctor s).map f) := by
  obtain ⟨g, hg, -⟩ := existsUnique_comp_joinLabels (joinLabels X.obj ≫ f.hom) Y.2
  refine .of_comp (hs X) (A.isHomLift_separateFunctor_map s f) ?_
  rw [A.comp_separateFunctor_map s f g hg, ← hg]
  exact (isSplitOver_map hP hA hm g).comp hP.hasImages (.of_isStronglyCocartesian (hs Y))

end StepAlgebra

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {E : OneLabelFunctor (Cᵒᵖ × C) P}
  {Λ : Type*} {V : Λ → C} {A : StepAlgebra P} {ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ A.obj}

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

/-- **The product of a coend is split** by the unit object. -/
theorem IsCoendAlgebra.isSplitOver_mul (hP : HasTuples P) (h : E.IsCoendAlgebra V A ι) :
    IsSplitOver P convolvePair A.mul := by
  have hP' := hP.hasStepTuples
  have hιl := h.isHomLift
  have hm := fun {p : ℕ} (i : Fin p) => h.isStronglyCocartesian_member i
  have hm₀ : P.IsStronglyCocartesian (firstSteps 1) (A.member (0 : Fin 2)) := firstSteps_one ▸ hm 0
  have hm₁ : P.IsStronglyCocartesian (lastSteps 1) (A.member (1 : Fin 2)) := lastSteps_one ▸ hm 1
  obtain ⟨y, φ, hφ⟩ := hP'.exists_lift convolvePair (A.obj_tuple 2)
  obtain ⟨μ, hμ, hφμ⟩ := exists_fac (g := 𝟙 (steps 1)) hφ A.isHomLift_mul (Category.comp_id _).symm
  have hy := IsHomLift.codomain_eq P convolvePair φ
  have hK := IsHomLift.codomain_eq P convolvePair A.mul
  choose t ht ht₀ ht₁ using fun W => (hP'.existsUnique_pair (A.member (0 : Fin 2))
    (A.member 1) (𝟙 (steps 2)) (E.fst (op W, W) (op (𝟙_ C), 𝟙_ C) ≫ ι W) (E.snd _ _ ≫ ι _)).exists
  choose χ hχ eχ using fun W => exists_fac (g := 𝟙 (steps 1))
    (E.isStronglyCocartesian_mul (op W, W) (op (𝟙_ C), 𝟙_ C))
    (isHomLift_comp (ht W) hφ.toIsHomLift (Category.id_comp _).symm) (Category.comp_id _).symm
  have hχμ : ∀ W, χ W ≫ μ = ι (W ⊗ 𝟙_ C) := fun W =>
    eq_of_fac (E.isStronglyCocartesian_mul (op W, W) (op (𝟙_ C), 𝟙_ C))
      (isHomLift_comp_id (hχ W) hμ) (hιl _) (by
        rw [reassoc_of% eχ, hφμ]
        exact h.isMulAt W (𝟙_ C) _ (ht W) (ht₀ W) (ht₁ W))
  have hsum := h.keepsSums.isSumOver hK fun l => hιl (V l)
  have h₁ : ∀ a, Hom.index (𝟙 (steps.{w} 1)) a ≠ none := fun _ => Option.some_ne_none _
  obtain ⟨σ, ⟨hσ, eσ⟩, -⟩ := hsum (𝟙 _) h₁ hy (fun l => E.toFunctor.map
    ((ρ_ (V l)).hom.op ×ₘ (ρ_ (V l)).inv) ≫ χ (V l)) fun l =>
      isHomLift_comp_id (E.isHomLift_map _) (hχ _)
  refine ⟨y, φ, μ, σ, hφ, hμ, hσ, hφμ, (hsum (𝟙 _) h₁ hK (fun l => ι (V l))
    fun l => hιl _).unique ⟨isHomLift_comp_id hσ hμ, fun l => ?_⟩
      ⟨IsHomLift.id hK, fun l => Category.comp_id _⟩⟩
  rw [reassoc_of% eσ, hχμ]
  exact h.isDinatural.map_iso (ρ_ (V l)).symm

end OneLabelFunctor

end SatakeTheory
