/-
Derivations and chain maps of a prefactorization algebra made of elements.
-/
import Canon.FieldTheory.TranslationAction
import Canon.FieldTheory.WeissDescent

/-!
# Maps of a prefactorization algebra made of elements

The values of a prefactorization algebra made of elements of one module are cut out of that
module.  So linear maps of the module that respect the elements act on the values: those that
commute with the differential give chain maps, and those with a Leibniz rule give derivations.

## Main definitions

* `PrefactorizationAlgebra.IsAlgebraOfElements.elementMap`: the map of values.
* `PrefactorizationAlgebra.IsAlgebraOfElements.chainMap`: the chain map.
* `PrefactorizationAlgebra.IsAlgebraOfElements.derivation`: the derivation.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace PrefactorizationAlgebra.IsAlgebraOfElements

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
  (hF : F.IsAlgebraOfElements e S one mul d)
include hF

/-- The elements are elements. -/
theorem apply_mem {U : Opens X} {p : ℤ} (a : (F.obj U).X p) : e U p a ∈ S U p :=
  (hF.range_eq U p).subset ⟨a, rfl⟩

/-- The elements over a smaller open set are elements over a larger one. -/
theorem elements_mono {U W : Opens X} (h : U ≤ W) (p : ℤ) : S U p ⊆ S W p := fun x hx => by
  obtain ⟨a, rfl⟩ := (hF.range_eq U p).superset hx
  rw [← hF.map_extend h]
  exact hF.apply_mem _

/-- A linear map of the module that takes elements to elements, as a map of values. -/
def elementMap (f : V →ₗ[R] V) {U W : Opens X} {p q : ℤ} (hf : ∀ x ∈ S U p, f x ∈ S W q) :
    (F.obj U).X p →ₗ[R] (F.obj W).X q :=
  (LinearEquiv.ofInjective (e W q) (hF.injective W q)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (e W q)) (f ∘ₗ e U p) fun a =>
      (hF.range_eq W q).superset (hf _ (hF.apply_mem a))

/-- The map of values is the given map on elements. -/
@[simp]
theorem apply_elementMap (f : V →ₗ[R] V) {U W : Opens X} {p q : ℤ}
    (hf : ∀ x ∈ S U p, f x ∈ S W q) (a : (F.obj U).X p) :
    e W q (hF.elementMap f hf a) = f (e U p a) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (e W q) (hF.injective W q)).apply_symm_apply _)

/-- A linear map of the module that takes elements to elements and commutes with the differential,
as a chain map of values. -/
def chainMap (f : V →ₗ[R] V) {U W : Opens X} (hf : ∀ p, ∀ x ∈ S U p, f x ∈ S W p)
    (hd : ∀ p, ∀ x ∈ S U p, f (d x) = d (f x)) : F.obj U ⟶ F.obj W where
  f p := ModuleCat.ofHom (hF.elementMap f (hf p))
  comm' p q h := by
    obtain rfl : p + 1 = q := h
    ext a
    refine hF.injective W (p + 1) ?_
    simp only [ModuleCat.comp_apply, ModuleCat.hom_ofHom]
    erw [hF.map_d, apply_elementMap, apply_elementMap]
    rw [hF.map_d, hd p _ (hF.apply_mem a)]

/-- The chain map is the given map on elements. -/
@[simp]
theorem apply_chainMap (f : V →ₗ[R] V) {U W : Opens X} (hf : ∀ p, ∀ x ∈ S U p, f x ∈ S W p)
    (hd : ∀ p, ∀ x ∈ S U p, f (d x) = d (f x)) (p : ℤ) (a : (F.obj U).X p) :
    e W p ((hF.chainMap f hf hd).f p a) = f (e U p a) :=
  hF.apply_elementMap f (hf p) a

/-- A linear map of the module that shifts the degree of elements by `k` and satisfies the graded
Leibniz rule on them, as a derivation. -/
def derivation (k : ℤ) (D : V →ₗ[R] V) (hD : ∀ U p, ∀ x ∈ S U p, D x ∈ S U (p + k))
    (hmul : ∀ U p q, ∀ x ∈ S U p, ∀ y ∈ S U q,
      D (mul x y) = mul (D x) y + (k * p).negOnePow • mul x (D y)) : F.Derivation k where
  app U {p q} h := hF.elementMap D fun x hx => h ▸ hD U p x hx
  app_extend {U W} hUW p q h a := hF.injective W q <| by
    rw [apply_elementMap, hF.map_extend, hF.map_extend, apply_elementMap]
  app_mul {U U' W} hU hU' hd p q r s hr hs a b := hF.injective W s <| by
    rw [apply_elementMap, hF.map_mul, map_add, hF.map_mul, Units.smul_def, map_zsmul, hF.map_mul,
      apply_elementMap, apply_elementMap, ← Units.smul_def]
    exact hmul W p q _ (hF.elements_mono hU p (hF.apply_mem a)) _
      (hF.elements_mono hU' q (hF.apply_mem b))

/-- The derivation is the given map on elements. -/
@[simp]
theorem apply_derivation (k : ℤ) (D : V →ₗ[R] V) (hD : ∀ U p, ∀ x ∈ S U p, D x ∈ S U (p + k))
    (hmul : ∀ U p q, ∀ x ∈ S U p, ∀ y ∈ S U q,
      D (mul x y) = mul (D x) y + (k * p).negOnePow • mul x (D y))
    (U : Opens X) {p q : ℤ} (h : p + k = q) (a : (F.obj U).X p) :
    e U q ((hF.derivation k D hD hmul).app U h a) = D (e U p a) :=
  hF.apply_elementMap D (fun x hx => h ▸ hD U p x hx) a

end PrefactorizationAlgebra.IsAlgebraOfElements
