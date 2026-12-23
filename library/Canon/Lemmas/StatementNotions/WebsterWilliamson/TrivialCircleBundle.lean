import Canon.Lemmas.StatementNotions.WebsterWilliamson.CircleBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ContractibleCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GysinSequence

/-!
# Trivial circle bundles

Let `p : P ⟶ X` be a map such that the cone of the unit at the constant sheaf is the constant sheaf
in degree one, as for circle bundles.  If `p` has a section, then its Euler class vanishes, and the
cohomology of `P` is that of `X` with one more generator, of degree one.

## Main results

* `StatementNotions.WebsterWilliamson.exists_class_generator`: the cohomology of `P`.
-/

universe w u

open CategoryTheory Limits Pretriangulated Opposite TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear

section Triangulated

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {F G : T} {η : F ⟶ G}

/-- If the Euler class vanishes, then a morphism to `G` is the sum of one that comes from `F` and
a multiple of a morphism of degree one, in a unique way. -/
theorem IsEulerClass.exists_generator (h : IsEulerClass η 0) :
    ∃ y : ShiftedHom F G (1 : ℤ), ∀ {A : T} {m n : ℤ} (hmn : 1 + m = n),
      (∀ x : ShiftedHom A G n, ∃ (a : ShiftedHom A F n) (b : ShiftedHom A F m),
        x = a ≫ η⟦n⟧' + b.comp y hmn) ∧
      ∀ (a : ShiftedHom A F n) (b : ShiftedHom A F m), a ≫ η⟦n⟧' + b.comp y hmn = 0 → b = 0 := by
  obtain ⟨a, h⟩ := h
  have h₀ : twist (0 : ShiftedHom F F (2 : ℤ)) = 0 := by simp [twist]
  rw [h₀] at h
  obtain ⟨σ, hσ⟩ : ∃ σ : F⟦(-1 : ℤ)⟧ ⟶ G, 𝟙 _ = σ ≫ a :=
    Triangle.coyoneda_exact₃ _ h (𝟙 (F⟦(-1 : ℤ)⟧)) comp_zero
  have hη : η ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ h
  obtain ⟨y, hy⟩ := (shiftFunctor T (-1 : ℤ)).map_surjective
    (σ ≫ (shiftFunctorZero' T (0 : ℤ) rfl).inv.app G ≫
      (shiftFunctorAdd' T 1 (-1 : ℤ) 0 (by lia)).hom.app G)
  have hy' : (desuspension F).comp y (by lia) = ShiftedHom.mk₀ 0 rfl σ := by
    simp [ShiftedHom.comp, hy, ShiftedHom.mk₀]
  refine ⟨y, fun {A m n} hmn ↦ ?_⟩
  have key (z : ShiftedHom A (F⟦(-1 : ℤ)⟧) n) :
      (z.comp (desuspension F) (by lia)).comp y hmn = z ≫ σ⟦n⟧' := by
    rw [ShiftedHom.comp_assoc z (desuspension F) y (by lia) (show 1 + -1 = (0 : ℤ) by lia) (by lia),
      hy', ShiftedHom.comp_mk₀]
  have hσ' : σ⟦n⟧' ≫ a⟦n⟧' = 𝟙 _ := by rw [← Functor.map_comp, ← hσ, CategoryTheory.Functor.map_id]
  have hη' : η⟦n⟧' ≫ a⟦n⟧' = 0 := by rw [← Functor.map_comp, hη, Functor.map_zero]
  refine ⟨fun x ↦ ?_, fun a' b hab ↦ ?_⟩
  · have h₂ := (preadditiveCoyoneda.obj (op A)).homologySequence_exact₂ _ h n
    rw [ShortComplex.ab_exact_iff] at h₂
    have hx : (x - x ≫ a⟦n⟧' ≫ (shiftFunctor T n).map σ) ≫ a⟦n⟧' = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hσ', Category.comp_id, sub_self]
    obtain ⟨w, hw⟩ := h₂ _ hx
    refine ⟨w, ShiftedHom.comp (x ≫ (shiftFunctor T n).map a) (desuspension F) (by lia), ?_⟩
    rw [key, Category.assoc]
    exact sub_eq_iff_eq_add.1 hw.symm
  · obtain ⟨z, rfl⟩ := (bijective_comp_desuspension (A := A) (F := F) (show -1 + n = m by lia)).2 b
    dsimp at hab
    rw [key] at hab
    have := congrArg (· ≫ (shiftFunctor T n).map a) hab
    simp only [Preadditive.add_comp, Category.assoc, hσ', hη', comp_zero, zero_add,
      Category.comp_id, zero_comp] at this
    simp [this]

end Triangulated

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {L : C ⥤ D}
  {R : D ⥤ C} (adj : L ⊣ R)

/-- The bijection between morphisms is compatible with composition. -/
theorem shiftedHomEquiv_comp [L.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ] {A X : C} {Y : D}
    {l m n : ℤ} (a : ShiftedHom A X m) (f : ShiftedHom (L.obj X) Y l) (h : l + m = n) :
    shiftedHomEquiv adj A Y n ((a.map L).comp f h) = a.comp (shiftedHomEquiv adj X Y l f) h := by
  have e {A : C} {Y : D} {n : ℤ} (f : ShiftedHom (L.obj A) Y n) :
      shiftedHomEquiv adj A Y n f = adj.unit.app A ≫ f.map R := by
    simp [shiftedHomEquiv, ShiftedHom.map, Adjunction.homEquiv_unit]
  have h₁ := shiftedHomEquiv_map adj a
  rw [e] at h₁
  rw [e, e, ShiftedHom.map_comp]
  simp [ShiftedHom.comp, reassoc_of% h₁]

/-- The bijection between morphisms is additive. -/
theorem shiftedHomEquiv_add [R.CommShift ℤ] [Preadditive C] [Preadditive D] [R.Additive]
    {X : C} {Y : D} {n : ℤ} (f g : ShiftedHom (L.obj X) Y n) :
    shiftedHomEquiv adj X Y n (f + g) =
      shiftedHomEquiv adj X Y n f + shiftedHomEquiv adj X Y n g := by
  simp [shiftedHomEquiv, Adjunction.homEquiv_unit]

end Adjunction

variable {k : Type u} [CommRing k] {P X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

attribute [local instance] directImagePlusCommShift

/-- The bijection between cohomology classes of `P` and morphisms on `X` is additive. -/
theorem classEquiv_add (p : P ⟶ X) {n : ℤ} (a b : CohomologyClass k P n) :
    classEquiv p n (a + b) = classEquiv p n a + classEquiv p n b := by
  refine Eq.trans ?_ (shiftedHomEquiv_add (directImageAdjunction k p) _ _)
  refine congrArg (shiftedHomEquiv (directImageAdjunction k p) _ _ n) ?_
  simp [Iso.homCongr]

/-- Multiplication by inverse images of classes. -/
theorem classEquiv_comp (p : P ⟶ X) {l m n : ℤ} (b : CohomologyClass k X m)
    (y : CohomologyClass k P l) (h : l + m = n) :
    classEquiv p n ((pullClass p b).comp y h) = ShiftedHom.comp b (classEquiv p l y) h := by
  have := (directImageAdjunction k p).commShift_of_leftAdjoint ℤ
  refine Eq.trans ?_ (shiftedHomEquiv_comp (directImageAdjunction k p) b _ h)
  refine congrArg (shiftedHomEquiv (directImageAdjunction k p) _ _ n) ?_
  have h₁ := (shiftFunctorAdd' (DPlus k P) l m n h).inv.naturality (pullConstantIso (k := k) p).inv
  dsimp at h₁
  simp [pullClass, transport, Iso.homCongr, ShiftedHom.comp, h₁]

/-- Inverse images of cohomology classes are additive. -/
theorem pullClass_add (f : P ⟶ X) {n : ℤ} (a b : CohomologyClass k X n) :
    pullClass f (a + b) = pullClass f a + pullClass f b :=
  (transportLinear k (inverseImagePlus k f) (pullConstantIso f) n).map_add a b

/-- The inverse image of zero is zero. -/
theorem pullClass_zero (f : P ⟶ X) {n : ℤ} : pullClass f (0 : CohomologyClass k X n) = 0 :=
  (transportLinear k (inverseImagePlus k f) (pullConstantIso f) n).map_zero

/-- Inverse images of cohomology classes are linear. -/
theorem pullClass_smul (f : P ⟶ X) {n : ℤ} (r : k) (a : CohomologyClass k X n) :
    pullClass f (r • a) = r • pullClass f a :=
  (transportLinear k (inverseImagePlus k f) (pullConstantIso f) n).map_smul r a

/-- Inverse images are compatible with products. -/
theorem pullClass_mul (f : P ⟶ X) {l m n : ℤ} (a : CohomologyClass k X l)
    (b : CohomologyClass k X m) (h : m + l = n) :
    pullClass f (a.comp b h) = (pullClass f a).comp (pullClass f b) h :=
  transport_comp (inverseImagePlus k f) (pullConstantIso f) a b h

/-- The inverse image of the unit is the unit. -/
theorem pullClass_one (f : P ⟶ X) :
    pullClass f (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (constantPlus k X))) = ShiftedHom.mk₀ 0 rfl (𝟙 _) :=
  transport_one (inverseImagePlus k f) (pullConstantIso f)

/-- The cohomology of a trivial circle bundle `P` over `X`: every class is the sum of one that comes
from `X` and a multiple of a class of degree one. -/
theorem exists_class_generator {p : P ⟶ X} {s : X ⟶ P} (hs : s ≫ p = 𝟙 X)
    (h : IsUnitCone p (constantPlus k X) ((constantPlus k X)⟦(-1 : ℤ)⟧)) :
    ∃ y : CohomologyClass k P 1, ∀ {m n : ℤ} (hmn : 1 + m = n),
      (∀ x : CohomologyClass k P n, ∃ (a : CohomologyClass k X n) (b : CohomologyClass k X m),
        x = pullClass p a + (pullClass p b).comp y hmn) ∧
      ∀ (a : CohomologyClass k X n) (b : CohomologyClass k X m),
        pullClass p a + (pullClass p b).comp y hmn = 0 → b = 0 := by
  obtain ⟨c, hc⟩ := exists_isEulerClass h
  have hc' : pullClass p c = 0 := HasEulerClass.pullClass_eq_zero hc
  obtain rfl : c = 0 := by
    rw [← pullClass_id c, ← hs, pullClass_comp, hc', pullClass_zero]
  obtain ⟨y, hy⟩ := hc.exists_generator
  obtain ⟨y, rfl⟩ := (classEquiv p 1).surjective y
  refine ⟨y, fun {m n} hmn ↦ ⟨fun x ↦ ?_, fun a b hab ↦ (hy hmn).2 a b ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := (hy hmn).1 (classEquiv p n x)
    refine ⟨a, b, (classEquiv p n).injective ?_⟩
    rw [classEquiv_add, classEquiv_pullClass, classEquiv_comp, hab]
  · rw [← classEquiv_pullClass, ← classEquiv_comp, ← classEquiv_add, hab, classEquiv_zero]

end StatementNotions.WebsterWilliamson
