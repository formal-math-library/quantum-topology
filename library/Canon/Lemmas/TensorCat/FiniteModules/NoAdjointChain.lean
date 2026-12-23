/-
A functor with right exact adjoints on both sides that has no infinite chain of adjoints.
-/
import Canon.Lemmas.CategoryTheory.Adjunction.Linear
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.FiniteModules.Restriction
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adjoints on both sides without an infinite chain of adjoints

Let `A = k[x, y] / (x, y)²`, written as the trivial square-zero extension of `k` by `k × k`. The
functor from finitely generated `A`-modules to vector spaces that forgets the action has right
exact linear adjoints on both sides (`TensorCat.FiniteModules.exists_adjunction_restrictFunctor`).
Its right adjoint carries `k` to the dual of `A`. This module is not projective, since `A` is not
self-injective, so the right adjoint has no right exact right adjoint
(`TensorCat.FiniteModules.isEmpty_adjunction_of_adjunction_restrictFunctor`).
-/

open CategoryTheory CategoryTheory.Limits TrivSqZeroExt

universe w

namespace TensorCat.FiniteModules

variable {k : Type w} [Field k]

theorem snd_inr_mul (m : k × k) (b : TrivSqZeroExt k (k × k)) :
    (inr m * b).snd = b.fst • m := by
  simp

/-- In `k[x, y] / (x, y)²` the multiples of `x` and of `y` have only zero in common. -/
theorem inr_mul_eq_zero {a b : TrivSqZeroExt k (k × k)}
    (h : inr (1, 0) * a = inr (0, 1) * b) : (inr (1, 0) : TrivSqZeroExt k (k × k)) * a = 0 := by
  have h1 : a.fst = 0 := by simpa using congrArg (fun t => t.snd.1) h
  ext <;> simp [h1]

/-- If `x u = y v` in a projective module over `k[x, y] / (x, y)²`, both sides are zero. -/
theorem inr_smul_eq_zero (E : FGModuleCat.{w} (TrivSqZeroExt k (k × k))) (hE : Projective E)
    {u v : E} (h : (inr (1, 0) : TrivSqZeroExt k (k × k)) • u =
      (inr (0, 1) : TrivSqZeroExt k (k × k)) • v) :
    (inr (1, 0) : TrivSqZeroExt k (k × k)) • u = 0 := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (TrivSqZeroExt k (k × k)) E
  let p : FGModuleCat.of _ (Fin n → TrivSqZeroExt k (k × k)) ⟶ E := FGModuleCat.ofHom f
  have : Epi p := ConcreteCategory.epi_of_surjective p hf
  obtain ⟨s, hs⟩ := hE.factors (𝟙 E) p
  have h' := congrArg s.hom.hom h
  rw [map_smul, map_smul] at h'
  have h0 : s.hom.hom ((inr (1, 0) : TrivSqZeroExt k (k × k)) • u) = 0 := by
    rw [map_smul]
    exact funext fun i => inr_mul_eq_zero (congrFun h' i)
  have hs' (e : E) : f (s.hom.hom e) = e := congrArg (fun g => g.hom.hom e) hs
  rw [← hs' ((inr (1, 0) : TrivSqZeroExt k (k × k)) • u), h0, map_zero]

variable (k)

/-- The algebra `k[x, y] / (x, y)²` is finite-dimensional. -/
theorem finite_trivSqZeroExt : Module.Finite k (TrivSqZeroExt k (k × k)) :=
  inferInstanceAs (Module.Finite k (k × k × k))

/-- A `k`-linear form on a finitely generated module, as a map out of the underlying vector
space. -/
noncomputable def formHom {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
    (X : FGModuleCat.{w} A) (f : X → k) (hf : ∀ x y, f (x + y) = f x + f y)
    (hc : ∀ (c : k) x, f (algebraMap k A c • x) = c * f x) :
    (restrictFunctor k (Algebra.ofId k A)).obj X ⟶ FGModuleCat.of k k :=
  (ModuleCat.isFG k).homMk (ConcreteCategory.ofHom (C := ModuleCat k)
    { toFun := f
      map_add' := hf
      map_smul' := hc })

variable [Module.Finite k (TrivSqZeroExt k (k × k))]

/-- The functor that forgets the action of `k[x, y] / (x, y)²` on a finitely generated module has
right exact linear adjoints on both sides. -/
theorem exists_adjunction_restrictFunctor :
    ∃ L R : FGModuleCat.{w} k ⥤ FGModuleCat.{w} (TrivSqZeroExt k (k × k)),
      IsRightExactLinear k L ∧ IsRightExactLinear k R ∧
        Nonempty (L ⊣ restrictFunctor k (Algebra.ofId k _)) ∧
          Nonempty (restrictFunctor k (Algebra.ofId k _) ⊣ R) := by
  let A := TrivSqZeroExt k (k × k)
  let U := restrictFunctor k (Algebra.ofId k A)
  have hU : IsRightExactLinear k U := isRightExactLinear_restrictFunctor k _
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  let _ : IsFiniteAbelian k (FGModuleCat.{w} A) := isFiniteAbelian k A
  have := hU.isLeftAdjoint (finite_hom k k)
  obtain ⟨hadd, hlin, -⟩ := hU
  have hproj (X : FGModuleCat.{w} k) : Projective X := projective_of_module_projective X
  let L : FGModuleCat.{w} k ⥤ FGModuleCat.{w} A :=
    (ModuleCat.isFG A).lift ((ModuleCat.isFG k).ι ⋙ ModuleCat.extendScalars (algebraMap k A))
      fun M => finite_extendScalars _ M.obj
  let adj : L ⊣ U := (ModuleCat.extendRestrictScalarsAdj (algebraMap k A)).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)
  let adj' := Adjunction.ofIsLeftAdjoint U
  have hL : L.Additive := adj.left_adjoint_additive
  have hR : U.rightAdjoint.Additive := adj'.right_adjoint_additive
  have hR' : U.rightAdjoint.Linear k := ⟨fun f r => (adj'.homEquiv _ _).symm.injective (by
    simp [adj'.homEquiv_counit, U.map_smul])⟩
  exact ⟨L, U.rightAdjoint, ⟨hL, adj.left_adjoint_linear,
    preservesFiniteColimits_of_forall_projective L hproj⟩,
    ⟨hR, hR', preservesFiniteColimits_of_forall_projective _ hproj⟩, ⟨adj⟩, ⟨adj'⟩⟩

variable {k}

/-- The right adjoint of the functor that forgets the action of `k[x, y] / (x, y)²` on a finitely
generated module has no right exact right adjoint. -/
theorem isEmpty_adjunction_of_adjunction_restrictFunctor
    {R : FGModuleCat.{w} k ⥤ FGModuleCat.{w} (TrivSqZeroExt k (k × k))}
    (adj : restrictFunctor k (Algebra.ofId k (TrivSqZeroExt k (k × k))) ⊣ R)
    {S : FGModuleCat.{w} (TrivSqZeroExt k (k × k)) ⥤ FGModuleCat.{w} k}
    (hS : PreservesFiniteColimits S) : IsEmpty (R ⊣ S) := by
  refine ⟨fun adj' => ?_⟩
  let A := TrivSqZeroExt k (k × k)
  let P := FGModuleCat.of A A
  have hE : Projective (R.obj (FGModuleCat.of k k)) :=
    adj'.map_projective _ (projective_of_module_projective _)
  -- A linear form on `A` is a map to the image of `k`, hence an element of it.
  let r (a : A) : P ⟶ P := FGModuleCat.ofHom (LinearMap.mulLeft A a)
  let φ (f : A →ₗ[k] k) := formHom k P f (map_add f) fun c z => by
    rw [algebraMap_smul, map_smul, smul_eq_mul]
  let e := adj.homEquiv P (FGModuleCat.of k k)
  have key (a : A) (f g : A →ₗ[k] k) (h : ∀ b, f (a * b) = g b) : r a ≫ e (φ f) = e (φ g) := by
    refine (adj.homEquiv_naturality_left (r a) (φ f)).symm.trans (congrArg e ?_)
    apply FGModuleCat.hom_ext
    exact LinearMap.ext h
  have hr (a : A) (g : P ⟶ R.obj (FGModuleCat.of k k)) :
      (r a ≫ g).hom.hom (1 : A) = a • g.hom.hom (1 : A) := by
    refine Eq.trans ?_ (map_smul g.hom.hom a (1 : A))
    rfl
  -- The form `b ↦ b.fst` is `x` times one form and `y` times another one.
  let f₁ : A →ₗ[k] k := (fstHom k k (k × k)).toLinearMap
  have hx := key (inr (1, 0)) (LinearMap.fst k k k ∘ₗ sndHom k (k × k)) f₁ fun b =>
    (congrArg Prod.fst (snd_inr_mul (1, 0) b)).trans (mul_one _)
  have hy := key (inr (0, 1)) (LinearMap.snd k k k ∘ₗ sndHom k (k × k)) f₁ fun b =>
    (congrArg Prod.snd (snd_inr_mul (0, 1) b)).trans (mul_one _)
  have h0 := inr_smul_eq_zero _ hE ((hr _ _).symm.trans
    ((congrArg (fun g => g.hom.hom (1 : A)) (hx.trans hy.symm)).trans (hr _ _)))
  have h1 : e (φ f₁) = r 0 ≫ e (φ f₁) := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    refine Eq.trans ?_ (Eq.trans (zero_smul A _).symm (hr 0 (e (φ f₁))).symm)
    rw [← hx]
    exact (hr _ _).trans h0
  have h2 := congrArg (fun g => g.hom.hom (1 : A)) (e.injective (h1.trans (key 0 f₁ 0 fun b => by
    rw [zero_mul, map_zero, LinearMap.zero_apply])))
  exact one_ne_zero (α := k) h2

end TensorCat.FiniteModules
