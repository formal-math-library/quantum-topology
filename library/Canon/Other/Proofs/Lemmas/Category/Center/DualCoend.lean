import Canon.Other.Proofs.Lemmas.Category.Center.SectionCharZero
import Canon.Other.Proofs.Lemmas.Category.LaxLinearRigid
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The coend of pairings in a semisimple rigid category

Let every object of a linear rigid category be a direct summand of a sum of copies of an object
`G`. The universal target `DualCoend.obj` of maps `X ⊗ P ⟶ Z`, one for each exact pairing of `P`
and `X` and dinatural in the pairing, is the quotient of `G ⊗ ᘁG` by the endomorphisms of `G`. It
carries a half-braiding for which the map induced by the evaluations is a morphism of the centre.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.6.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

namespace Canon

universe w v v' u u'

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms `f : X ⟶ Y` and `h : Q ⟶ P` are mates for pairings of `P` with `X` and `Q` with `Y`
if they agree under the evaluations. -/
def AreMates {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] (f : X ⟶ Y) (h : Q ⟶ P) : Prop :=
  X ◁ h ≫ ε_ P X = f ▷ Q ≫ ε_ Q Y

/-- The mate of a morphism between the right members of two pairings. -/
def mate {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] (f : X ⟶ Y) : Q ⟶ P :=
  𝟙 _ ⊗≫ η_ P X ▷ Q ⊗≫ P ◁ (f ▷ Q ≫ ε_ Q Y) ⊗≫ 𝟙 _

variable {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y]

lemma areMates_mate (f : X ⟶ Y) : AreMates f (mate f : Q ⟶ P) := by
  calc X ◁ (mate f : Q ⟶ P) ≫ ε_ P X
      = 𝟙 _ ⊗≫ X ◁ η_ P X ▷ Q ⊗≫
          ((X ⊗ P) ◁ (f ▷ Q ≫ ε_ Q Y) ≫ ε_ P X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        dsimp only [mate]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ P X ⊗≫ ε_ P X ▷ X) ▷ Q ⊗≫ (f ▷ Q ≫ ε_ Q Y) := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

lemma AreMates.eq_mate {f : X ⟶ Y} {h : Q ⟶ P} (hfh : AreMates f h) : h = mate f := by
  unfold AreMates at hfh
  calc h = h ≫ (𝟙 P ⊗≫ (η_ P X ▷ P ⊗≫ P ◁ ε_ P X) ⊗≫ 𝟙 P) := by
        rw [evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ h ≫ η_ P X ▷ P) ⊗≫ P ◁ ε_ P X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ P X ▷ Q ⊗≫ P ◁ (X ◁ h ≫ ε_ P X) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [hfh]; rfl

lemma AreMates.comp {R Z : C} [ExactPairing R Z] {f : X ⟶ Y} {h : Q ⟶ P} {f' : Y ⟶ Z}
    {h' : R ⟶ Q} (hfh : AreMates f h) (hfh' : AreMates f' h') :
    AreMates (f ≫ f') (h' ≫ h) := by
  unfold AreMates at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hfh, whisker_exchange_assoc, hfh',
    comp_whiskerRight_assoc]

end Mates

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The mate as a linear map. -/
noncomputable def mateLinear {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] :
    (X ⟶ Y) →ₗ[k] (Q ⟶ P) where
  toFun := mate
  map_add' f g := by simp [mate, monoidalComp]
  map_smul' c f := by simp [mate, monoidalComp]

lemma mate_sum {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] {ι : Type*} (t : Finset ι)
    (f : ι → (X ⟶ Y)) : (mate (∑ i ∈ t, f i) : Q ⟶ P) = ∑ i ∈ t, mate (f i) := by
  simp [mate, monoidalComp, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
    whiskerLeft_sum]

/-- Families of morphisms `F (X ⊗ P) ⟶ Z`, one for each pairing, dinatural in the pairing. -/
structure Dinatural {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (Z : D) where
  /-- The component at a pairing. -/
  app (P X : C) [ExactPairing P X] : F.obj (X ⊗ P) ⟶ Z
  dinatural {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] {f : X ⟶ Y} {h : Q ⟶ P}
    (hfh : AreMates f h) : F.map (X ◁ h) ≫ app P X = F.map (f ▷ Q) ≫ app Q Y

namespace DualCoend

variable (k) (G : C) [HasLeftDual G] [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- The relations: an endomorphism on the left is its mate on the right. -/
noncomputable def rel (a : Fin (Module.finrank k (G ⟶ G))) : G ⊗ (ᘁG) ⟶ G ⊗ (ᘁG) :=
  Module.finBasis k (G ⟶ G) a ▷ (ᘁG : C) - G ◁ mate (Module.finBasis k (G ⟶ G) a)

variable [HasFiniteBiproducts C]

/-- The coend, as a quotient of `G ⊗ ᘁG`. -/
noncomputable def obj : C :=
  cokernel (biproduct.desc (rel k G))

/-- The quotient map. -/
noncomputable def π : G ⊗ (ᘁG) ⟶ obj k G :=
  cokernel.π (biproduct.desc (rel k G))

lemma mate_π (e : G ⟶ G) : e ▷ (ᘁG : C) ≫ π k G = G ◁ (mate e : (ᘁG) ⟶ (ᘁG)) ≫ π k G := by
  let L : (G ⟶ G) →ₗ[k] (G ⊗ (ᘁG) ⟶ obj k G) :=
    { toFun := fun e ↦ e ▷ (ᘁG : C) ≫ π k G - G ◁ mateLinear (k := k) e ≫ π k G
      map_add' := fun a b ↦ by simp only [map_add, MonoidalPreadditive.whiskerLeft_add,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]; abel
      map_smul' := fun c a ↦ by simp [smul_sub] }
  have hL : L = 0 := (Module.finBasis k (G ⟶ G)).ext fun a ↦ by
    have h := congrArg (biproduct.ι _ a ≫ ·) (cokernel.condition (biproduct.desc (rel k G)))
    simp only [biproduct.ι_desc_assoc, comp_zero] at h
    rw [rel, Preadditive.sub_comp] at h
    exact h
  exact sub_eq_zero.1 (LinearMap.congr_fun hL e)

variable (hG : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ G)) (s : Fin n → (G ⟶ X)),
  ∑ a, p a ≫ s a = 𝟙 X)

/-- The universal dinatural family. -/
noncomputable def ι (P X : C) [ExactPairing P X] : X ⊗ P ⟶ obj k G :=
  ∑ a, (hG X).choose_spec.choose a ▷ P ≫
    G ◁ mate ((hG X).choose_spec.choose_spec.choose a) ≫ π k G

omit [MonoidalCategory C] [MonoidalPreadditive C] [HasLeftDual G] [HasFiniteBiproducts C] in
include hG in
lemma exists_total (X : C) : ∑ a, (hG X).choose_spec.choose a ≫
    (hG X).choose_spec.choose_spec.choose a = 𝟙 X :=
  (hG X).choose_spec.choose_spec.choose_spec

lemma ι_dinatural {P X Q Y : C} [ExactPairing P X] [ExactPairing Q Y] {f : X ⟶ Y} {h : Q ⟶ P}
    (hfh : AreMates f h) : X ◁ h ≫ ι k G hG P X = f ▷ Q ≫ ι k G hG Q Y := by
  simp only [ι, Preadditive.comp_sum]
  let p := (hG X).choose_spec.choose
  let s := (hG X).choose_spec.choose_spec.choose
  let q := (hG Y).choose_spec.choose
  let t := (hG Y).choose_spec.choose_spec.choose
  calc ∑ a, X ◁ h ≫ p a ▷ P ≫ G ◁ mate (s a) ≫ π k G
      = ∑ a, p a ▷ Q ≫ G ◁ (∑ b, mate (t b) ≫ (mate (s a ≫ f ≫ q b) : (ᘁG) ⟶ (ᘁG))) ≫
          π k G := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h1 : h ≫ (mate (s a) : P ⟶ (ᘁG)) = mate (s a ≫ f) :=
          ((areMates_mate (s a)).comp hfh).eq_mate
        have h2 : ∀ b, mate (t b) ≫ (mate (s a ≫ f ≫ q b) : (ᘁG) ⟶ (ᘁG)) =
            (mate ((s a ≫ f ≫ q b) ≫ t b) : Q ⟶ (ᘁG)) := fun b ↦
          ((areMates_mate (s a ≫ f ≫ q b)).comp (areMates_mate (t b))).eq_mate
        simp only [h2, ← mate_sum, Category.assoc]
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, exists_total G hG Y, Category.comp_id,
          ← h1, MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
    _ = ∑ b, (∑ a, p a ≫ s a ≫ f ≫ q b) ▷ Q ≫ G ◁ mate (t b) ≫ π k G := by
        simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← mate_π,
          whisker_exchange_assoc]
        simp
    _ = ∑ b, f ▷ Q ≫ q b ▷ Q ≫ G ◁ mate (t b) ≫ π k G := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show ∑ a, p a ≫ s a ≫ f ≫ q b = f ≫ q b by
          simp only [← Category.assoc (p _), ← Preadditive.sum_comp]
          rw [exists_total G hG X, Category.id_comp], comp_whiskerRight, Category.assoc]

lemma ι_generator : ι k G hG (ᘁG) G = π k G := by
  have h := fun e ↦ mate_π k G e
  simp only [ι, ← h, ← Category.assoc, ← comp_whiskerRight, ← Preadditive.sum_comp,
    ← sum_whiskerRight, exists_total G hG G, id_whiskerRight, Category.id_comp]

section Universal

variable {D : Type u'} [Category.{v'} D] [Preadditive D] {F : C ⥤ D} [F.Additive]
  [PreservesFiniteColimits F] {Z : D}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PreservesFiniteColimits F] in
lemma map_rel_comp (Φ : Dinatural F Z) : F.map (biproduct.desc (rel k G)) ≫ Φ.app (ᘁG) G = 0 := by
  rw [biproduct.desc_eq, F.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [F.map_comp, Category.assoc, rel, F.map_sub, Preadditive.sub_comp,
    ← Φ.dinatural (areMates_mate (P := (ᘁG : C)) (Q := (ᘁG : C)) _), sub_self, comp_zero]

/-- The morphism out of the coend induced by a dinatural family. -/
noncomputable def desc (Φ : Dinatural F Z) : F.obj (obj k G) ⟶ Z :=
  (isColimitOfHasCokernelOfPreservesColimit F (biproduct.desc (rel k G))).desc
    (CokernelCofork.ofπ (Φ.app (ᘁG) G) (map_rel_comp k G Φ))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[reassoc]
lemma π_desc (Φ : Dinatural F Z) : F.map (π k G) ≫ desc k G Φ = Φ.app (ᘁG) G :=
  (isColimitOfHasCokernelOfPreservesColimit F (biproduct.desc (rel k G))).fac _
    WalkingParallelPair.one

omit [MonoidalLinear k C] in
@[reassoc]
lemma ι_desc (Φ : Dinatural F Z) (P X : C) [ExactPairing P X] :
    F.map (ι k G hG P X) ≫ desc k G Φ = Φ.app P X := by
  let p := (hG X).choose_spec.choose
  let s := (hG X).choose_spec.choose_spec.choose
  trans ∑ a, F.map ((p a ≫ s a) ▷ P) ≫ Φ.app P X
  · rw [ι, F.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, π_desc,
      Φ.dinatural (areMates_mate (s a)), comp_whiskerRight, F.map_comp, Category.assoc]
  · rw [← Preadditive.sum_comp, ← F.map_sum, ← sum_whiskerRight, exists_total G hG X,
      id_whiskerRight, F.map_id, Category.id_comp]

include hG in
lemma hom_ext {a b : F.obj (obj k G) ⟶ Z}
    (h : ∀ (P X : C) [ExactPairing P X], F.map (ι k G hG P X) ≫ a = F.map (ι k G hG P X) ≫ b) :
    a = b := by
  refine Cofork.IsColimit.hom_ext
    (isColimitOfHasCokernelOfPreservesColimit F (biproduct.desc (rel k G))) ?_
  have := h (ᘁG) G
  rwa [ι_generator] at this

end Universal

section Slide

/-- Sliding an object `c` with a dual `c'` to the left of the coend. -/
noncomputable def slide (c c' : C) [ExactPairing c c'] :
    Dinatural (tensorRight c) (c ⊗ obj k G) where
  app P X _ := (𝟙 _ ⊗≫ η_ c c' ▷ ((X ⊗ P) ⊗ c) ⊗≫ c ◁ ι k G hG (P ⊗ c) (c' ⊗ X) :
    (X ⊗ P) ⊗ c ⟶ c ⊗ obj k G)
  dinatural {P X Q Y} _ _ {f h} hfh := by
    have hm : AreMates (c' ◁ f) (h ▷ c) := by
      unfold AreMates at *
      calc (c' ⊗ X) ◁ (h ▷ c) ≫ ε_ (P ⊗ c) (c' ⊗ X)
          = 𝟙 _ ⊗≫ c' ◁ ((X ◁ h ≫ ε_ P X) ▷ c) ⊗≫ ε_ c c' := by
            rw [ExactPairing.tensor_evaluation]; monoidal
        _ = _ := by rw [hfh, ExactPairing.tensor_evaluation]; monoidal
    calc (X ◁ h) ▷ c ≫ (𝟙 _ ⊗≫ η_ c c' ▷ ((X ⊗ P) ⊗ c) ⊗≫ c ◁ ι k G hG (P ⊗ c) (c' ⊗ X))
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((X ◁ h) ▷ c) ≫ η_ c c' ▷ ((X ⊗ P) ⊗ c)) ⊗≫
            c ◁ ι k G hG (P ⊗ c) (c' ⊗ X) := by monoidal
      _ = 𝟙 _ ⊗≫ η_ c c' ▷ ((X ⊗ Q) ⊗ c) ⊗≫
            c ◁ ((c' ⊗ X) ◁ (h ▷ c) ≫ ι k G hG (P ⊗ c) (c' ⊗ X)) := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ c c' ▷ ((X ⊗ Q) ⊗ c) ≫ (c ⊗ c') ◁ ((f ▷ Q) ▷ c)) ⊗≫
            c ◁ ι k G hG (Q ⊗ c) (c' ⊗ Y) := by
          rw [ι_dinatural k G hG hm]; monoidal
      _ = (f ▷ Q) ▷ c ≫ (𝟙 _ ⊗≫ η_ c c' ▷ ((Y ⊗ Q) ⊗ c) ⊗≫
            c ◁ ι k G hG (Q ⊗ c) (c' ⊗ Y)) := by
          rw [← whisker_exchange]; monoidal

/-- Sliding is natural in the object that slides. -/
lemma slide_naturality {c c' d d' : C} [ExactPairing c c'] [ExactPairing d d'] {f' : d' ⟶ c'}
    {f : c ⟶ d} (hf : AreMates f' f) (P X : C) [ExactPairing P X] :
    (X ⊗ P) ◁ f ≫ (slide k G hG d d').app P X = (slide k G hG c c').app P X ≫ f ▷ obj k G := by
  have hη : η_ c c' ≫ f ▷ c' = η_ d d' ≫ d ◁ f' := by
    rw [hf.eq_mate]
    calc η_ c c' ≫ (mate f' : c ⟶ d) ▷ c'
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ c c' ≫ η_ d d' ▷ (c ⊗ c')) ⊗≫
            d ◁ ((f' ▷ c ≫ ε_ c c') ▷ c') ⊗≫ 𝟙 _ := by
          dsimp only [mate]; monoidal
      _ = 𝟙 _ ⊗≫ η_ d d' ⊗≫ d ◁ (d' ◁ η_ c c' ≫ f' ▷ (c ⊗ c')) ⊗≫ d ◁ (ε_ c c' ▷ c') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ η_ d d' ⊗≫ d ◁ f' ⊗≫ d ◁ (c' ◁ η_ c c' ⊗≫ ε_ c c' ▷ c') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  have hm : AreMates (f' ▷ X) (P ◁ f) := by
    unfold AreMates at hf ⊢
    calc (d' ⊗ X) ◁ (P ◁ f) ≫ ε_ (P ⊗ d) (d' ⊗ X)
        = 𝟙 _ ⊗≫ d' ◁ ((X ⊗ P) ◁ f ≫ ε_ P X ▷ d) ⊗≫ ε_ d d' := by
          rw [ExactPairing.tensor_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ d' ◁ (ε_ P X ▷ c) ⊗≫ (d' ◁ f ≫ ε_ d d') := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (d' ◁ (ε_ P X ▷ c) ≫ f' ▷ (𝟙_ C ⊗ c)) ⊗≫ ε_ c c' := by
          rw [hf]; monoidal
      _ = _ := by rw [whisker_exchange, ExactPairing.tensor_evaluation]; monoidal
  calc (X ⊗ P) ◁ f ≫ (𝟙 _ ⊗≫ η_ d d' ▷ ((X ⊗ P) ⊗ d) ⊗≫ d ◁ ι k G hG (P ⊗ d) (d' ⊗ X))
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((X ⊗ P) ◁ f) ≫ η_ d d' ▷ ((X ⊗ P) ⊗ d)) ⊗≫
          d ◁ ι k G hG (P ⊗ d) (d' ⊗ X) := by monoidal
    _ = 𝟙 _ ⊗≫ η_ d d' ▷ ((X ⊗ P) ⊗ c) ⊗≫
          d ◁ ((d' ⊗ X) ◁ (P ◁ f) ≫ ι k G hG (P ⊗ d) (d' ⊗ X)) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ d d' ≫ d ◁ f') ▷ ((X ⊗ P) ⊗ c) ⊗≫ d ◁ ι k G hG (P ⊗ c) (c' ⊗ X) := by
        rw [ι_dinatural k G hG hm]; monoidal
    _ = 𝟙 _ ⊗≫ η_ c c' ▷ ((X ⊗ P) ⊗ c) ⊗≫
          (f ▷ ((c' ⊗ X) ⊗ (P ⊗ c)) ≫ d ◁ ι k G hG (P ⊗ c) (c' ⊗ X)) := by
        rw [← hη]; monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [slide]; monoidal

variable [RightRigidCategory C]

/-- The half-braiding of the coend. -/
noncomputable def braiding (c : C) [PreservesFiniteColimits (tensorRight c)] :
    obj k G ⊗ c ⟶ c ⊗ obj k G :=
  desc k G (slide k G hG c cᘁ)

variable [∀ c : C, PreservesFiniteColimits (tensorRight c)]

@[reassoc]
lemma ι_braiding (c c' : C) [ExactPairing c c'] (P X : C) [ExactPairing P X] :
    ι k G hG P X ▷ c ≫ braiding k G hG c = (slide k G hG c c').app P X := by
  refine (ι_desc k G hG (slide k G hG c cᘁ) P X).trans ?_
  let f : c' ⟶ cᘁ := 𝟙 _ ⊗≫ c' ◁ η_ c cᘁ ⊗≫ ε_ c c' ▷ cᘁ ⊗≫ 𝟙 _
  have hm : AreMates f (𝟙 c) := by
    refine Eq.symm ?_
    calc f ▷ c ≫ ε_ c cᘁ
        = 𝟙 _ ⊗≫ c' ◁ η_ c cᘁ ▷ c ⊗≫ (ε_ c c' ▷ (cᘁ ⊗ c) ≫ 𝟙_ C ◁ ε_ c cᘁ) ⊗≫ 𝟙 _ := by
          dsimp only [f]; monoidal
      _ = 𝟙 _ ⊗≫ c' ◁ (η_ c cᘁ ▷ c ⊗≫ c ◁ ε_ c cᘁ) ⊗≫ ε_ c c' := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  simpa using (slide_naturality k G hG hm P X).symm

end Slide

section Center

variable [RightRigidCategory C] [∀ c : C, PreservesFiniteColimits (tensorRight c)]

lemma braiding_naturality {c d : C} (f : c ⟶ d) :
    obj k G ◁ f ≫ braiding k G hG d = braiding k G hG c ≫ f ▷ obj k G := by
  refine hom_ext k G hG (F := tensorRight c) fun P X _ ↦ ?_
  change ι k G hG P X ▷ c ≫ obj k G ◁ f ≫ braiding k G hG d =
    ι k G hG P X ▷ c ≫ braiding k G hG c ≫ f ▷ obj k G
  rw [← whisker_exchange_assoc, ι_braiding k G hG d dᘁ P X, ι_braiding_assoc k G hG c cᘁ P X]
  exact slide_naturality k G hG (rightAdjointMate_comp_evaluation f).symm P X

lemma braiding_tensor (c d : C) :
    braiding k G hG (c ⊗ d) = (α_ _ _ _).inv ≫ braiding k G hG c ▷ d ≫ (α_ _ _ _).hom ≫
      c ◁ braiding k G hG d ≫ (α_ _ _ _).inv := by
  refine hom_ext k G hG (F := tensorRight (c ⊗ d)) fun P X _ ↦ ?_
  change ι k G hG P X ▷ (c ⊗ d) ≫ braiding k G hG (c ⊗ d) = ι k G hG P X ▷ (c ⊗ d) ≫
    (α_ _ _ _).inv ≫ braiding k G hG c ▷ d ≫ (α_ _ _ _).hom ≫
      c ◁ braiding k G hG d ≫ (α_ _ _ _).inv
  let c' : C := cᘁ
  let d' : C := dᘁ
  have hι : ι k G hG (P ⊗ (c ⊗ d)) ((d' ⊗ c') ⊗ X) = (α_ d' c' X).hom ▷ _ ≫
      _ ◁ (α_ P c d).inv ≫ ι k G hG ((P ⊗ c) ⊗ d) (d' ⊗ (c' ⊗ X)) := by
    have h := ι_dinatural k G hG (f := (α_ d' c' X).hom) (h := (α_ P c d).hom) (by
      unfold AreMates
      rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation,
        ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
      monoidal)
    rw [← whisker_exchange_assoc, ← h]
    simp
  symm
  calc ι k G hG P X ▷ (c ⊗ d) ≫ (α_ _ _ _).inv ≫ braiding k G hG c ▷ d ≫ (α_ _ _ _).hom ≫
        c ◁ braiding k G hG d ≫ (α_ _ _ _).inv
      = 𝟙 _ ⊗≫ (ι k G hG P X ▷ c ≫ braiding k G hG c) ▷ d ⊗≫ c ◁ braiding k G hG d ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ c c' ▷ ((X ⊗ P) ⊗ c ⊗ d) ⊗≫
          c ◁ (ι k G hG (P ⊗ c) (c' ⊗ X) ▷ d ≫ braiding k G hG d) ⊗≫ 𝟙 _ := by
        rw [ι_braiding k G hG c c' P X]; dsimp only [slide]; monoidal
    _ = 𝟙 _ ⊗≫ η_ c c' ▷ ((X ⊗ P) ⊗ c ⊗ d) ⊗≫ c ◁ (η_ d d' ▷ (c' ⊗ (X ⊗ P) ⊗ c ⊗ d)) ⊗≫
          c ◁ d ◁ ι k G hG ((P ⊗ c) ⊗ d) (d' ⊗ (c' ⊗ X)) ⊗≫ 𝟙 _ := by
        rw [ι_braiding k G hG d d' (P ⊗ c) (c' ⊗ X)]; dsimp only [slide]; monoidal
    _ = (slide k G hG (c ⊗ d) (d' ⊗ c')).app P X := by
        dsimp only [slide]
        rw [hι, ExactPairing.tensor_coevaluation]
        monoidal
    _ = _ := (ι_braiding k G hG (c ⊗ d) (d' ⊗ c') P X).symm

lemma braiding_unit : braiding k G hG (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := by
  refine hom_ext k G hG (F := tensorRight (𝟙_ C)) fun P X _ ↦ ?_
  change ι k G hG P X ▷ 𝟙_ C ≫ braiding k G hG (𝟙_ C) =
    ι k G hG P X ▷ 𝟙_ C ≫ (ρ_ _).hom ≫ (λ_ _).inv
  rw [ι_braiding k G hG (𝟙_ C) (𝟙_ C) P X, rightUnitor_naturality_assoc]
  have h := ι_dinatural k G hG (P := P ⊗ 𝟙_ C) (X := 𝟙_ C ⊗ X) (Q := P) (Y := X)
    (f := (λ_ X).hom) (h := (ρ_ P).inv) (by
      unfold AreMates
      rw [ExactPairing.tensor_evaluation]
      rw [show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ _).hom from rfl]
      monoidal)
  have h' : ι k G hG (P ⊗ 𝟙_ C) (𝟙_ C ⊗ X) =
      _ ◁ (ρ_ P).hom ≫ (λ_ X).hom ▷ P ≫ ι k G hG P X := by
    rw [← h, whiskerLeft_hom_inv_assoc]
  dsimp only [slide]
  rw [h', show η_ (𝟙_ C) (𝟙_ C) = (ρ_ _).inv from rfl]
  monoidal

/-- The braiding makes tensoring with the coend oplax linear, so it is invertible. -/
theorem isIso_braiding [LeftRigidCategory C] (c : C) : IsIso (braiding k G hG c) := by
  let _ : (tensorLeft (obj k G)).OplaxLeftLinear C :=
    { δₗ := fun c m ↦ (α_ _ c m).inv ≫ braiding k G hG c ▷ m ≫ (α_ c _ m).hom
      δₗ_naturality_left := fun {c c'} f m ↦ by
        change obj k G ◁ (f ▷ m) ≫ (α_ _ c' m).inv ≫ braiding k G hG c' ▷ m ≫ (α_ c' _ m).hom =
          ((α_ _ c m).inv ≫ braiding k G hG c ▷ m ≫ (α_ c _ m).hom) ≫ f ▷ (obj k G ⊗ m)
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
          braiding_naturality]
        simp
      δₗ_naturality_right := fun c {m m'} f ↦ by
        change obj k G ◁ (c ◁ f) ≫ (α_ _ c m').inv ≫ braiding k G hG c ▷ m' ≫ (α_ c _ m').hom =
          ((α_ _ c m).inv ≫ braiding k G hG c ▷ m ≫ (α_ c _ m).hom) ≫ c ◁ (obj k G ◁ f)
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        simp
      δₗ_associativity := fun c c' m ↦ by
        change ((α_ _ (c ⊗ c') m).inv ≫ braiding k G hG (c ⊗ c') ▷ m ≫ (α_ (c ⊗ c') _ m).hom) ≫
            (α_ c c' _).hom = obj k G ◁ (α_ c c' m).hom ≫
          ((α_ _ c (c' ⊗ m)).inv ≫ braiding k G hG c ▷ (c' ⊗ m) ≫ (α_ c _ (c' ⊗ m)).hom) ≫
            c ◁ ((α_ _ c' m).inv ≫ braiding k G hG c' ▷ m ≫ (α_ c' _ m).hom)
        rw [braiding_tensor]
        monoidal
      δₗ_unitality_inv := fun m ↦ by
        change (λ_ (obj k G ⊗ m)).inv = obj k G ◁ (λ_ m).inv ≫
          (α_ _ (𝟙_ C) m).inv ≫ braiding k G hG (𝟙_ C) ▷ m ≫ (α_ (𝟙_ C) _ m).hom
        rw [braiding_unit]
        monoidal }
  have h : IsIso ((α_ _ c (𝟙_ C)).inv ≫ braiding k G hG c ▷ 𝟙_ C ≫ (α_ c _ (𝟙_ C)).hom) :=
    isIso_δₗ (tensorLeft (obj k G)) c (𝟙_ C)
  have h₁ : IsIso (braiding k G hG c ▷ 𝟙_ C ≫ (α_ c _ (𝟙_ C)).hom) :=
    IsIso.of_isIso_comp_left (α_ _ c (𝟙_ C)).inv _
  have h' : IsIso (braiding k G hG c ▷ 𝟙_ C) :=
    IsIso.of_isIso_comp_right _ (α_ c _ (𝟙_ C)).hom
  exact (NatIso.isIso_map_iff (rightUnitorNatIso C) _).1 h'

/-- The coend as an object of the centre. -/
noncomputable def centerObj [LeftRigidCategory C] : DrinfeldCenter C :=
  ⟨obj k G,
    { β := fun c ↦ @asIso _ _ _ _ (braiding k G hG c) (isIso_braiding k G hG c)
      monoidal := fun c d ↦ braiding_tensor k G hG c d
      naturality := fun f ↦ braiding_naturality k G hG f }⟩

/-- The evaluations, as a morphism out of the coend. -/
noncomputable def counit : obj k G ⟶ 𝟙_ C :=
  desc k G (F := 𝟭 C) { app := fun P X _ ↦ ε_ P X, dinatural := fun h ↦ h }

omit [RightRigidCategory C] [∀ c : C, PreservesFiniteColimits (tensorRight c)] in
@[reassoc]
lemma ι_counit (P X : C) [ExactPairing P X] : ι k G hG P X ≫ counit k G = ε_ P X :=
  ι_desc k G hG (F := 𝟭 C) _ P X

lemma braiding_counit (c : C) : braiding k G hG c ≫ c ◁ counit k G =
    counit k G ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv := by
  refine hom_ext k G hG (F := tensorRight c) fun P X _ ↦ ?_
  change ι k G hG P X ▷ c ≫ braiding k G hG c ≫ c ◁ counit k G =
    ι k G hG P X ▷ c ≫ counit k G ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv
  rw [ι_braiding_assoc k G hG c cᘁ P X, ← comp_whiskerRight_assoc, ι_counit k G hG P X]
  dsimp only [slide]
  calc (𝟙 _ ⊗≫ η_ c cᘁ ▷ ((X ⊗ P) ⊗ c) ⊗≫ c ◁ ι k G hG (P ⊗ c) (cᘁ ⊗ X)) ≫ c ◁ counit k G
      = 𝟙 _ ⊗≫ η_ c cᘁ ▷ ((X ⊗ P) ⊗ c) ⊗≫
          c ◁ (ι k G hG (P ⊗ c) (cᘁ ⊗ X) ≫ counit k G) := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ c cᘁ ▷ ((X ⊗ P) ⊗ c) ≫ (c ⊗ cᘁ) ◁ (ε_ P X ▷ c)) ⊗≫
          c ◁ ε_ c cᘁ := by
        rw [ι_counit k G hG, ExactPairing.tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ ε_ P X ▷ c ⊗≫ (η_ c cᘁ ▷ c ⊗≫ c ◁ ε_ c cᘁ) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

end Center

end DualCoend

section Invariant

open DualCoend

variable {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{w} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsMultifusionCategory k C] [HasFiniteBiproducts C]

/-- In characteristic zero the coend has an invariant element that evaluates to one. -/
theorem DualCoend.exists_invariant (G : C)
    (hG : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ G)) (s : Fin n → (G ⟶ X)),
      ∑ a, p a ≫ s a = 𝟙 X) [∀ c : C, PreservesFiniteColimits (tensorRight c)] :
    ∃ i : 𝟙_ C ⟶ obj k G, i ≫ counit k G = 𝟙 _ ∧
      ∀ c : C, i ▷ c ≫ braiding k G hG c = (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ i := by
  let p : centerObj k G hG ⟶ 𝟙_ (DrinfeldCenter C) :=
    { f := counit k G
      comm := fun c ↦ by
        change counit k G ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv = braiding k G hG c ≫ c ◁ counit k G
        exact (braiding_counit k G hG c).symm }
  obtain ⟨t, ht⟩ := DrinfeldCenter.exists_section (k := k) p
    ((ρ_ (𝟙_ C)).inv ≫ ι k G hG (𝟙_ C) (𝟙_ C)) (by
      change ((ρ_ (𝟙_ C)).inv ≫ ι k G hG (𝟙_ C) (𝟙_ C)) ≫ counit k G = 𝟙 _
      rw [Category.assoc, ι_counit k G hG]
      exact (ρ_ (𝟙_ C)).inv_hom_id)
  refine ⟨t.f, congrArg (·.f) ht, fun c ↦ ?_⟩
  exact (t.comm c).trans (Category.assoc _ _ _)

end Invariant

end Canon
