import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.TriangleRetract
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionShift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Localization

/-!
# The triangles of an extension of scalars

After the extension of scalars to a flat algebra, the commutative squares between distinguished
triangles still extend to morphisms of triangles.

## Main results

* `WebsterWilliamson.ScalarExtension.extends_mapTriangle`
-/

open CategoryTheory Limits Pretriangulated TensorProduct

/-- The extension of scalars to a flat algebra preserves fibre products of modules. -/
theorem WebsterWilliamson.exists_lTensor_eq {R A M₁ M₂ N T : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Flat R A] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] {p : T →ₗ[R] M₁} {q : T →ₗ[R] M₂}
    {u : M₁ →ₗ[R] N} {v : M₂ →ₗ[R] N} (h : u ∘ₗ p = v ∘ₗ q)
    (h' : ∀ a b, u a = v b → ∃ t, p t = a ∧ q t = b) {x : A ⊗[R] M₁} {y : A ⊗[R] M₂}
    (hxy : u.lTensor A x = v.lTensor A y) : ∃ t, p.lTensor A t = x ∧ q.lTensor A t = y := by
  have hex : Function.Exact (p.prod q) ((-u).coprod v) := fun ⟨a, b⟩ ↦ by
    rw [LinearMap.coprod_apply, LinearMap.neg_apply, neg_add_eq_zero]
    exact ⟨fun hab ↦ (h' a b hab).imp fun f hf ↦ Prod.ext hf.1 hf.2,
      fun ⟨t, ht⟩ ↦ ((congrArg u (Prod.ext_iff.1 ht).1).symm.trans congr($h t)).trans
        (congrArg v (Prod.ext_iff.1 ht).2)⟩
  obtain ⟨t, ht⟩ := (Module.Flat.lTensor_exact A hex
    ((LinearMap.inl R _ _).lTensor A x + (LinearMap.inr R _ _).lTensor A y)).1 (by
      rw [map_add, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
        LinearMap.coprod_inl, LinearMap.coprod_inr, LinearMap.lTensor_neg, LinearMap.neg_apply,
        neg_add_eq_zero, hxy])
  refine ⟨t, ?_, ?_⟩
  · have := congrArg ((LinearMap.fst R _ _).lTensor A) ht
    rwa [map_add, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.lTensor_comp_apply, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
      LinearMap.lTensor_zero, LinearMap.lTensor_id, LinearMap.zero_apply, add_zero,
      LinearMap.fst_prod] at this
  · have := congrArg ((LinearMap.snd R _ _).lTensor A) ht
    rwa [map_add, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.lTensor_comp_apply, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
      LinearMap.lTensor_zero, LinearMap.lTensor_id, LinearMap.zero_apply, zero_add,
      LinearMap.snd_prod] at this

theorem WebsterWilliamson.Module.Flat.of_faithfulSMul (R A : Type*) [CommRing R] [Field A]
    [Algebra R A] [FaithfulSMul R A] : Module.Flat R A := by
  have := IsDomain.of_faithfulSMul R A
  let : Algebra (FractionRing R) A := FractionRing.liftAlgebra R A
  exact .trans R (FractionRing R) A

namespace WebsterWilliamson.ScalarExtension

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C]

theorem comp_of_map {X Y : ScalarExtension R A C} {Z : C} (f : X ⟶ Y) (g : Y.obj ⟶ Z) :
    f ≫ (of R A C).map g = (Linear.rightComp R X.obj g).lTensor A f := by
  induction f using hom_induction with
  | add f f' hf hf' => rw [Preadditive.add_comp, hf, hf']; exact (map_add _ _ _).symm
  | homMk a f => exact (homMk_comp_homMk _ _ _ _).trans (congrArg (homMk · (f ≫ g)) (mul_one a))

theorem of_map_comp {X : C} {Y Z : ScalarExtension R A C} (f : X ⟶ Y.obj) (g : Y ⟶ Z) :
    (of R A C).map f ≫ g = (Linear.leftComp R Z.obj f).lTensor A g := by
  induction g using hom_induction with
  | add g g' hg hg' => rw [Preadditive.comp_add, hg, hg']; exact (map_add _ _ _).symm
  | homMk a g => exact (homMk_comp_homMk _ _ _ _).trans (congrArg (homMk · (f ≫ g)) (one_mul a))

instance [HasZeroObject C] : HasZeroObject (ScalarExtension R A C) :=
  ⟨_, (of R A C).map_isZero (isZero_zero C)⟩

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear R]

theorem exists_mapTriangle_hom {U V : Triangle C} (t : A ⊗[R] (U ⟶ V)) :
    ∃ f : (of R A C).mapTriangle.obj U ⟶ (of R A C).mapTriangle.obj V,
      f.hom₁ = LinearMap.lTensor A ⟨⟨fun f ↦ f.hom₁, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ t ∧
      f.hom₂ = LinearMap.lTensor A ⟨⟨fun f ↦ f.hom₂, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero _).symm, (map_zero _).symm⟩
  | add s t hs ht =>
    obtain ⟨f, h₁, h₂⟩ := hs
    obtain ⟨g, h₃, h₄⟩ := ht
    exact ⟨f + g, (congr($h₁ + $h₃)).trans (map_add _ _ _).symm,
      (congr($h₂ + $h₄)).trans (map_add _ _ _).symm⟩
  | tmul a f =>
    exact ⟨a • (of R A C).mapTriangle.map f,
      (smul_homMk _ _ _).trans (congr(homMk $(mul_one a) f.hom₁)),
      (smul_homMk _ _ _).trans (congr(homMk $(mul_one a) f.hom₂))⟩

/-- Commutative squares extend to morphisms of triangles after the extension of scalars to a flat
algebra. -/
theorem extends_mapTriangle [Module.Flat R A] {U V : Triangle C} (h : U.Extends V) :
    ((of R A C).mapTriangle.obj U).Extends ((of R A C).mapTriangle.obj V) := by
  intro a b hab
  have e₁ : a ≫ ((of R A C).mapTriangle.obj V).mor₁ =
    (Linear.rightComp R U.obj₁ V.mor₁).lTensor A a := comp_of_map a V.mor₁
  have e₂ : ((of R A C).mapTriangle.obj U).mor₁ ≫ b =
    (Linear.leftComp R V.obj₂ U.mor₁).lTensor A b :=
      of_map_comp (Y := U.obj₂) (Z := V.obj₂) U.mor₁ b
  have e := e₁.symm.trans (hab.symm.trans e₂)
  let p : (U ⟶ V) →ₗ[R] (U.obj₁ ⟶ V.obj₁) := ⟨⟨fun f ↦ f.hom₁, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let q : (U ⟶ V) →ₗ[R] (U.obj₂ ⟶ V.obj₂) := ⟨⟨fun f ↦ f.hom₂, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hpq : Linear.rightComp R U.obj₁ V.mor₁ ∘ₗ p = Linear.leftComp R V.obj₂ U.mor₁ ∘ₗ q :=
    LinearMap.ext fun f ↦ f.comm₁.symm
  obtain ⟨t, h₁, h₂⟩ := exists_lTensor_eq (A := A) hpq
    (fun a b hab ↦ h a b hab.symm) e
  obtain ⟨f, h₃, h₄⟩ := exists_mapTriangle_hom t
  exact ⟨f, h₃.trans h₁, h₄.trans h₂⟩

end WebsterWilliamson.ScalarExtension
