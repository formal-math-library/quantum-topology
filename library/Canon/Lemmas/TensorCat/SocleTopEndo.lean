/-
The natural endomorphism carried by an object whose top and socle are the same simple object.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The endomorphism of the identity through top and socle

Let `P` be projective and injective, `p : P ⟶ U` a morphism to a simple object that spans
`Hom(P, U)`, and `j : U ⟶ P` a morphism such that every morphism out of `P` that does not kill
`j` is a monomorphism.  Then the composite `p ≫ j` extends to a natural endomorphism of the
identity functor, each component of which is a sum of morphisms through `U`.

For a morphism `g : P ⟶ X` the value `g ≫ a` at a morphism `a : X ⟶ U` is a multiple of `p`.
This gives a linear map from `Hom(P, X)` onto the dual of `Hom(X, U)` whose kernel is killed by
`j`, so `g ↦ j ≫ g` descends to the dual, and composing with a basis gives the component at `X`.

* `TensorCat.exists_natEndo_of_socle_top`: the endomorphism.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {P U : C} [Simple U] [Projective P] [Injective P] {p : P ⟶ U} {j : U ⟶ P}

/-- If the top and the socle of the projective and injective object `P` are both the simple
object `U`, through `p` and `j`, then `p ≫ j` extends to an endomorphism of the identity functor
whose components are sums of morphisms through `U`. -/
theorem exists_natEndo_of_socle_top [∀ X : C, Module.Finite k (X ⟶ U)] (hp : p ≠ 0)
    (hspan : ∀ a : P ⟶ U, ∃ c : k, a = c • p)
    (hj : ∀ {X : C} (g : P ⟶ X), j ≫ g ≠ 0 → Mono g) :
    ∃ η : 𝟭 C ⟶ 𝟭 C, η.app P = p ≫ j ∧
      ∀ X : C, ∃ (n : ℕ) (a : Fin n → (X ⟶ U)) (b : Fin n → (U ⟶ X)),
        η.app X = ∑ s, a s ≫ b s := by
  classical
  have uniq : ∀ {c c' : k}, c • p = c' • p → c = c' := fun {c c'} h =>
    smul_left_injective k hp h
  choose coeff hcoeff using hspan
  -- the pairing of `Hom(P, X)` with `Hom(X, U)`
  let Φ : ∀ X : C, (P ⟶ X) →ₗ[k] Module.Dual k (X ⟶ U) := fun X =>
    LinearMap.mk₂ k (fun g a => coeff (g ≫ a))
      (fun g g' a => uniq (by rw [add_smul, ← hcoeff, ← hcoeff, ← hcoeff, Preadditive.add_comp]))
      (fun c g a => uniq (by rw [smul_eq_mul, mul_smul, ← hcoeff, ← hcoeff, Linear.smul_comp]))
      (fun g a a' => uniq (by rw [add_smul, ← hcoeff, ← hcoeff, ← hcoeff, Preadditive.comp_add]))
      (fun c g a => uniq (by rw [smul_eq_mul, mul_smul, ← hcoeff, ← hcoeff, Linear.comp_smul]))
  have hΦ : ∀ {X : C} (g : P ⟶ X) (a : X ⟶ U), g ≫ a = Φ X g a • p := fun g a => hcoeff _
  -- every morphism to `U` is detected, so the pairing is onto the dual
  have hsurj : ∀ X : C, Function.Surjective (Φ X) := by
    intro X
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top hne)
    obtain ⟨a, rfl⟩ := (Module.evalEquiv k (X ⟶ U)).surjective φ
    refine hφ0 ?_
    have ha : a = 0 := by
      by_contra ha
      have : Epi a := epi_of_nonzero_to_simple ha
      obtain ⟨g, hg⟩ := Projective.factors p a
      have h0 : Φ X g a = 0 := LinearMap.mem_ker.1 (hφ (LinearMap.mem_range_self _ g))
      exact hp (by rw [← hg, hΦ, h0, zero_smul])
    rw [ha, map_zero]
  -- `j` kills its kernel
  have hker : ∀ {X : C} (g : P ⟶ X), Φ X g = 0 → j ≫ g = 0 := by
    intro X g hg
    by_contra hne
    have := hj g hne
    obtain ⟨r, hr⟩ := Injective.factors (𝟙 P) g
    refine hp ?_
    have h := hΦ g (r ≫ p)
    rwa [reassoc_of% hr, hg, LinearMap.zero_apply, zero_smul] at h
  have hdesc : ∀ X : C, ∃ ψ : Module.Dual k (X ⟶ U) →ₗ[k] (U ⟶ X),
      ∀ g : P ⟶ X, ψ (Φ X g) = j ≫ g := by
    intro X
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective (Φ X)
      (LinearMap.range_eq_top.2 (hsurj X))
    refine ⟨Linear.leftComp k X j ∘ₗ σ, fun g => ?_⟩
    have h : Φ X (σ (Φ X g) - g) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hσ (Φ X g)
    have h' := hker _ h
    rwa [Preadditive.comp_sub, sub_eq_zero] at h'
  choose ψ hψ using hdesc
  let β := fun X : C => Module.finBasis k (X ⟶ U)
  let η : ∀ X : C, X ⟶ X := fun X => ∑ s, β X s ≫ ψ X ((β X).coord s)
  -- the descended maps commute with morphisms
  have hψnat : ∀ {X Y : C} (h : X ⟶ Y) (φ : Module.Dual k (X ⟶ U)),
      ψ X φ ≫ h = ψ Y (φ ∘ₗ Linear.leftComp k U h) := by
    intro X Y h φ
    obtain ⟨g, rfl⟩ := hsurj X φ
    rw [hψ, Category.assoc, ← hψ]
    refine congrArg (ψ Y) (LinearMap.ext fun a => uniq ?_)
    rw [← hΦ, Category.assoc]
    exact hΦ g (h ≫ a)
  refine ⟨{ app := η, naturality := fun X Y h => ?_ }, ?_, fun X => ⟨_, _, _, rfl⟩⟩
  · change h ≫ η Y = η X ≫ h
    have e : ∀ s, ψ Y ((β X).coord s ∘ₗ Linear.leftComp k U h) =
        ∑ t, (β X).coord s (h ≫ β Y t) • ψ Y ((β Y).coord t) := by
      intro s
      conv_lhs => rw [← (β Y).sum_dual_apply_smul_coord ((β X).coord s ∘ₗ Linear.leftComp k U h)]
      simp [map_sum]
    simp only [η, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, hψnat, e,
      Linear.comp_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_lhs => rw [← Category.assoc, ← (β X).sum_repr (h ≫ β Y t)]
    rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun s _ => by rw [Linear.smul_comp, Module.Basis.coord_apply]
  · change η P = p ≫ j
    -- the functional of the identity of `P` is the coefficient at `p`
    have h1 : ∀ a : P ⟶ U, a = Φ P (𝟙 P) a • p := fun a => by
      rw [← hΦ, Category.id_comp]
    have h2 : j = ψ P (Φ P (𝟙 P)) := by rw [hψ, Category.comp_id]
    calc η P = ∑ s, (Φ P (𝟙 P) (β P s) • p) ≫ ψ P ((β P).coord s) :=
          Finset.sum_congr rfl fun s _ => by rw [← h1]
      _ = p ≫ ψ P (∑ s, Φ P (𝟙 P) (β P s) • (β P).coord s) := by
          rw [map_sum, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun s _ => by
            rw [map_smul, Linear.comp_smul, Linear.smul_comp]
      _ = p ≫ j := by rw [(β P).sum_dual_apply_smul_coord, ← h2]

end TensorCat
