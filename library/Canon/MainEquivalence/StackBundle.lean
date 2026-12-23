import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Vector bundles on prestacks in groupoids

A vector bundle of rank `r` on a prestack in groupoids gives a finite projective module of rank `r`
for each point and, for each morphism of points over a map of algebras `R ⟶ S`, a semilinear map
whose image spans: the comparison `S ⊗_R V a → V b` is then an isomorphism.

A dual pair of a vector bundle is a vector with a linear form that is one on it.  The dual pairs
are points of a prestack whose fibres are affine quadrics, and on it the kernels of the linear forms
are a vector bundle of rank one less.

## Main definitions

* `LanglandsStatement.StackBundle X r`: vector bundles of rank `r`.
* `LanglandsStatement.StackBundle.onElements`: inverse images to prestacks of elements.
* `LanglandsStatement.StackBundle.frames`: the functor of frames.
* `LanglandsStatement.StackBundle.dualPairs`: the functor of dual pairs.
* `LanglandsStatement.StackBundle.kernel`: the bundle of the kernels of the linear forms.

## Main results

* `LanglandsStatement.StackBundle.exists_linear_extension`: the maps of modules are base changes.
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- A vector bundle of rank `r` on a prestack in groupoids: a finite projective module of rank `r`
at each point, with semilinear maps along the morphisms of points, compatible with composition,
whose images span. -/
structure StackBundle (X : ClassicalPrestack k) (r : ℕ) where
  /-- The module at a point. -/
  module (a : X.obj) : ModuleCat.{u} (X.p.obj a)
  finite (a : X.obj) : Module.Finite (X.p.obj a) (module a)
  projective (a : X.obj) : Module.Projective (X.p.obj a) (module a)
  rankAtStalk_eq (a : X.obj) (q : PrimeSpectrum (X.p.obj a)) : Module.rankAtStalk (module a) q = r
  /-- The map along a morphism of points. -/
  map {a b : X.obj} (φ : a ⟶ b) : module a →ₛₗ[(X.p.map φ).hom.toRingHom] module b
  span_range_map {a b : X.obj} (φ : a ⟶ b) :
    Submodule.span (X.p.obj b) (Set.range (map φ)) = ⊤
  map_id (a : X.obj) (x : module a) : map (𝟙 a) x = x
  map_comp {a b c : X.obj} (φ : a ⟶ b) (ψ : b ⟶ c) (x : module a) :
    map (φ ≫ ψ) x = map ψ (map φ x)

namespace StackBundle

variable {X : ClassicalPrestack k} {r : ℕ}

instance (V : StackBundle X r) (a : X.obj) : Module.Finite (X.p.obj a) (V.module a) :=
  V.finite a

instance (V : StackBundle X r) (a : X.obj) : Module.Projective (X.p.obj a) (V.module a) :=
  V.projective a

/-- The maps of the modules are base changes: semilinear maps extend along them. -/
theorem exists_linear_extension (V : StackBundle X r) {a b : X.obj} (φ : a ⟶ b) {P : Type*}
    [AddCommGroup P] [Module (X.p.obj b) P]
    (l : V.module a →ₛₗ[(X.p.map φ).hom.toRingHom] P) :
    ∃ h : V.module b →ₗ[X.p.obj b] P, ∀ x, h (V.map φ x) = l x := by
  let σ : X.p.obj a →+* X.p.obj b := (X.p.map φ).hom.toRingHom
  let _ := σ.toAlgebra
  let _ := Module.compHom (V.module b) σ
  let _ := Module.compHom P σ
  have : IsScalarTower (X.p.obj a) (X.p.obj b) (V.module b) := ⟨fun s t x => mul_smul (σ s) t x⟩
  have : IsScalarTower (X.p.obj a) (X.p.obj b) P := ⟨fun s t x => mul_smul (σ s) t x⟩
  let i : V.module a →ₗ[X.p.obj a] V.module b := { V.map φ with map_smul' := (V.map φ).map_smulₛₗ }
  let m : V.module a →ₗ[X.p.obj a] P := { l with map_smul' := l.map_smulₛₗ }
  have hi : Function.Surjective (i.liftBaseChange (X.p.obj b)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← V.span_range_map φ, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp [i]⟩
  let e := LinearEquiv.ofBijective _ (Module.bijective_of_surjective_of_rankAtStalk_eq hi
    fun _ _ => by rw [Module.rankAtStalk_baseChange, V.rankAtStalk_eq, V.rankAtStalk_eq])
  have he (x : V.module a) : e.symm (V.map φ x) = 1 ⊗ₜ x := e.symm_apply_eq.2 (by simp [e, i])
  exact ⟨(m.liftBaseChange (X.p.obj b)).comp e.symm.toLinearMap, fun x =>
    (congrArg (m.liftBaseChange (X.p.obj b)) (he x)).trans (by simp [m])⟩

/-- The maps of modules take spanning families to spanning families. -/
theorem span_range_map_comp (V : StackBundle X r) {a b : X.obj} (φ : a ⟶ b) {ι : Type*}
    {v : ι → V.module a} (hv : Submodule.span (X.p.obj a) (Set.range v) = ⊤) :
    Submodule.span (X.p.obj b) (Set.range (V.map φ ∘ v)) = ⊤ := by
  refine top_unique ((V.span_range_map φ).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  induction hv.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- The frames of a vector bundle: as many vectors as the rank says, which span. -/
def frames (V : StackBundle X r) : X.obj ⥤ Type u where
  obj a := { v : Fin r → V.module a // Submodule.span (X.p.obj a) (Set.range v) = ⊤ }
  map φ := TypeCat.ofHom fun v => ⟨V.map φ ∘ v.1, V.span_range_map_comp φ v.2⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (funext fun i => V.map_id a (v.1 i))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun v =>
    Subtype.ext (funext fun i => V.map_comp φ ψ (v.1 i))

/-- The inverse image of a vector bundle to the prestack of elements of a functor. -/
def onElements (V : StackBundle X r) (F : X.obj ⥤ Type u) :
    StackBundle (X.elementsPrestack F) r where
  module a := V.module a.1
  finite a := V.finite a.1
  projective a := V.projective a.1
  rankAtStalk_eq a := V.rankAtStalk_eq a.1
  map φ := V.map φ.val
  span_range_map φ := V.span_range_map φ.val
  map_id a := V.map_id a.1
  map_comp φ ψ := V.map_comp φ.val ψ.val

/-- The extension of a linear form along a morphism of points. -/
def dualMap (V : StackBundle X r) {a b : X.obj} (φ : a ⟶ b)
    (ξ : Module.Dual (X.p.obj a) (V.module a)) : Module.Dual (X.p.obj b) (V.module b) :=
  (V.exists_linear_extension φ
    { toFun x := (X.p.map φ).hom (ξ x)
      map_add' x y := by simp
      map_smul' s x := by simp }).choose

@[simp]
theorem dualMap_map (V : StackBundle X r) {a b : X.obj} (φ : a ⟶ b)
    (ξ : Module.Dual (X.p.obj a) (V.module a)) (x : V.module a) :
    V.dualMap φ ξ (V.map φ x) = (X.p.map φ).hom (ξ x) :=
  (V.exists_linear_extension φ _).choose_spec x

/-- Linear maps that agree on the image of a morphism of points are equal. -/
theorem linearMap_ext (V : StackBundle X r) {a b : X.obj} (φ : a ⟶ b) {P : Type*} [AddCommGroup P]
    [Module (X.p.obj b) P] {f g : V.module b →ₗ[X.p.obj b] P}
    (h : ∀ x, f (V.map φ x) = g (V.map φ x)) : f = g :=
  LinearMap.ext_on (V.span_range_map φ) (by rintro _ ⟨x, rfl⟩; exact h x)

theorem dualMap_id (V : StackBundle X r) (a : X.obj) (ξ : Module.Dual (X.p.obj a) (V.module a)) :
    V.dualMap (𝟙 a) ξ = ξ :=
  V.linearMap_ext (𝟙 a) fun x => by rw [dualMap_map, V.map_id, X.p.map_id]; rfl

theorem dualMap_comp (V : StackBundle X r) {a b c : X.obj} (φ : a ⟶ b) (ψ : b ⟶ c)
    (ξ : Module.Dual (X.p.obj a) (V.module a)) :
    V.dualMap (φ ≫ ψ) ξ = V.dualMap ψ (V.dualMap φ ξ) :=
  V.linearMap_ext (φ ≫ ψ) fun x => by
    rw [dualMap_map, V.map_comp, dualMap_map, dualMap_map, X.p.map_comp]; rfl

/-- The dual pairs of a vector bundle: a vector and a linear form that is one on it. -/
def dualPairs (V : StackBundle X r) : X.obj ⥤ Type u where
  obj a := { p : V.module a × Module.Dual (X.p.obj a) (V.module a) // p.2 p.1 = 1 }
  map φ := TypeCat.ofHom fun p => ⟨(V.map φ p.1.1, V.dualMap φ p.1.2),
    (V.dualMap_map φ p.1.2 p.1.1).trans ((congrArg _ p.2).trans (map_one _))⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (Prod.ext (V.map_id a p.1.1) (V.dualMap_id a p.1.2))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (Prod.ext (V.map_comp φ ψ p.1.1) (V.dualMap_comp φ ψ p.1.2))

section Kernel

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : M} {ξ : Module.Dual R M}

/-- A module is the sum of the kernel of a linear form and the multiples of a vector on which it is
one. -/
def kernelEquiv (h : ξ v = 1) : M ≃ₗ[R] LinearMap.ker ξ × R where
  toLinearMap := ((LinearMap.id - ξ.smulRight v).codRestrict _ fun x => by simp [h]).prod ξ
  invFun y := y.1 + y.2 • v
  left_inv x := by simp
  right_inv y := Prod.ext (Subtype.ext (by simp [h])) (by simp [h])

theorem finite_ker [Module.Finite R M] (h : ξ v = 1) : Module.Finite R (LinearMap.ker ξ) :=
  Module.Finite.of_surjective ((LinearMap.fst R _ R).comp (kernelEquiv h).toLinearMap)
    (Prod.fst_surjective.comp (kernelEquiv h).surjective)

theorem projective_ker [Module.Projective R M] (h : ξ v = 1) :
    Module.Projective R (LinearMap.ker ξ) :=
  Module.Projective.of_split (LinearMap.ker ξ).subtype
    ((LinearMap.fst R _ R).comp (kernelEquiv h).toLinearMap)
    (LinearMap.ext fun x => Subtype.ext (by
      change (x : M) - ξ x • v = x
      rw [LinearMap.mem_ker.1 x.2, zero_smul, sub_zero]))

theorem rankAtStalk_ker [Module.Finite R M] [Module.Projective R M] (h : ξ v = 1) {r : ℕ}
    {q : PrimeSpectrum R} (hr : Module.rankAtStalk M q = r + 1) :
    Module.rankAtStalk (LinearMap.ker ξ) q = r := by
  have := finite_ker h
  have := projective_ker h
  have := q.nontrivial
  rw [Module.rankAtStalk_eq_of_equiv (kernelEquiv h), Module.rankAtStalk_prod] at hr
  simpa using hr

end Kernel

/-- A morphism of dual pairs takes the linear form of its source to that of its target. -/
theorem dualPairs_apply (V : StackBundle X r) {P Q : V.dualPairs.Elements} (φ : P ⟶ Q)
    (x : V.module P.1) : Q.2.1.2 (V.map φ.val x) = (X.p.map φ.val).hom (P.2.1.2 x) :=
  (congrArg (fun p => p.1.2 (V.map φ.val x)) φ.2).symm.trans (V.dualMap_map φ.val P.2.1.2 x)

theorem dualPairs_vector (V : StackBundle X r) {P Q : V.dualPairs.Elements} (φ : P ⟶ Q) :
    V.map φ.val P.2.1.1 = Q.2.1.1 :=
  congrArg (fun p => p.1.1) φ.2

/-- The map of the kernels of the linear forms along a morphism of dual pairs. -/
def kernelMap (V : StackBundle X r) {P Q : V.dualPairs.Elements} (φ : P ⟶ Q) :
    LinearMap.ker P.2.1.2 →ₛₗ[(X.p.map φ.val).hom.toRingHom] LinearMap.ker Q.2.1.2 where
  toFun x := ⟨V.map φ.val x.1, by
    rw [LinearMap.mem_ker, V.dualPairs_apply φ, LinearMap.mem_ker.1 x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (V.map φ.val) x.1 y.1)
  map_smul' s x := Subtype.ext ((V.map φ.val).map_smulₛₗ s x.1)

theorem span_range_kernelMap (V : StackBundle X r) {P Q : V.dualPairs.Elements} (φ : P ⟶ Q) :
    Submodule.span (X.p.obj Q.1) (Set.range (V.kernelMap φ)) = ⊤ := by
  let p := (LinearMap.fst (X.p.obj Q.1) _ _).comp (kernelEquiv Q.2.2).toLinearMap
  have hp : ∀ y : LinearMap.ker Q.2.1.2, p y = y := fun y => Subtype.ext (by
    change (y : V.module Q.1) - Q.2.1.2 y • Q.2.1.1 = y
    rw [LinearMap.mem_ker.1 y.2, zero_smul, sub_zero])
  refine Submodule.eq_top_iff'.2 fun y => ?_
  rw [← hp y]
  refine (Submodule.span_le (p := (Submodule.span _ _).comap p)).2 ?_
    ((V.span_range_map φ.val).ge (Submodule.mem_top (x := (y : V.module Q.1))))
  rintro _ ⟨x, rfl⟩
  refine Submodule.subset_span ⟨((kernelEquiv P.2.2) x).1, Subtype.ext ?_⟩
  change V.map φ.val (x - P.2.1.2 x • P.2.1.1) = V.map φ.val x - Q.2.1.2 (V.map φ.val x) • Q.2.1.1
  rw [map_sub, map_smulₛₗ, V.dualPairs_vector φ, V.dualPairs_apply φ]
  rfl

/-- The kernels of the linear forms of the dual pairs are a vector bundle of rank one less. -/
def kernel (V : StackBundle X (r + 1)) : StackBundle (X.elementsPrestack V.dualPairs) r where
  module P := ModuleCat.of (X.p.obj P.1) (LinearMap.ker P.2.1.2)
  finite P := finite_ker (R := X.p.obj P.1) (M := V.module P.1) P.2.2
  projective P := projective_ker (R := X.p.obj P.1) (M := V.module P.1) P.2.2
  rankAtStalk_eq P q := rankAtStalk_ker (R := X.p.obj P.1) (M := V.module P.1) P.2.2
    (V.rankAtStalk_eq P.1 q)
  map φ := V.kernelMap φ
  span_range_map φ := V.span_range_kernelMap φ
  map_id P x := Subtype.ext (V.map_id P.1 x.1)
  map_comp φ ψ x := Subtype.ext (V.map_comp φ.val ψ.val x.1)

end StackBundle

end LanglandsStatement

end
