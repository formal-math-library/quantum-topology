import Canon.LanglandsStatement.RootedCrossChain
import Mathlib.LinearAlgebra.Contraction

/-!
# Products of ratios of roots

## Main results

* `MainEquivalence.exists_isRatioProduct`: two ratios of roots have a product, and
  `LanglandsStatement.CrossChain.IsRatioProduct.unique` only one.
* `MainEquivalence.rootSquaresTo_of_closure`: squares of images of ratios of roots can be checked on
  generators.
* `MainEquivalence.closure_homTensor_eq_top`, `MainEquivalence.exists_homTensorLift`: maps of tensor
  products of finite projective modules.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open TensorProduct

namespace MainEquivalence

section Algebra

variable {R S M N P Q Z Z' J K : Type*} [CommRing R] [CommRing S] {σ : R →+* S} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q]
  [Module R Q] [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z'] [AddCommGroup J]
  [Module S J] [AddCommGroup K] [Module S K] [Module.Projective R M] [Module.Finite R M]
  [Module.Projective R N] [Module.Finite R N] {μ : M →ₗ[R] N →ₗ[R] Z} (hμ : IsTensorProduct μ)
  {μ' : P →ₗ[R] Q →ₗ[R] Z'} (hμ' : IsTensorProduct μ')

include hμ hμ'

/-- Maps of products are sums of products of maps. -/
theorem closure_homTensor_eq_top : AddSubmonoid.closure {θ : Z →ₗ[R] Z' |
    ∃ (u : M →ₗ[R] P) (v : N →ₗ[R] Q), ∀ x y, θ (μ x y) = μ' (u x) (v y)} = ⊤ := by
  refine top_unique fun θ _ ↦ ?_
  obtain ⟨t, rfl⟩ := ((homTensorHomEquiv R M N P Q) ≪≫ₗ
    LinearEquiv.arrowCongr hμ.equiv hμ'.equiv).surjective θ
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add t t' h h' =>
    rw [map_add]
    exact add_mem (h (AddSubmonoid.mem_top _)) (h' (AddSubmonoid.mem_top _))
  | tmul u v => exact AddSubmonoid.subset_closure ⟨u, v, fun x y ↦ by simp⟩

variable (r : (M →ₗ[R] P) →ₛₗ[σ] J) (m : (N →ₗ[R] Q) →ₛₗ[σ] J →ₗ[S] K) (a : Sˣ)

/-- A product on pairs of maps gives a map on maps of products. -/
theorem exists_homTensorLift : ∃ T : (Z →ₗ[R] Z') →ₛₗ[σ] K, ∀ u v θ,
    (∀ x y, θ (μ x y) = μ' (u x) (v y)) → T θ = (a : S) • m v (r u) := by
  let e := (homTensorHomEquiv R M N P Q) ≪≫ₗ LinearEquiv.arrowCongr hμ.equiv hμ'.equiv
  let β := LinearMap.mk₂'ₛₗ σ σ (fun u v ↦ (a : S) • m v (r u)) (by simp)
    (fun c u v ↦ by rw [map_smulₛₗ, map_smul, smul_comm]) (by simp)
    (fun c u v ↦ by rw [map_smulₛₗ, LinearMap.smul_apply, smul_comm])
  refine ⟨TensorProduct.lift β ∘ₛₗ e.symm.toLinearMap, fun u v θ h ↦ ?_⟩
  have h1 : e.symm θ = u ⊗ₜ v := by
    refine (LinearEquiv.symm_apply_eq e).2 (LinearMap.ext fun z ↦ ?_)
    induction z using hμ.inductionOn with
    | tmul x y => simp [e, h]
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact congrArg (TensorProduct.lift β) h1

omit [Module.Projective R M] [Module.Finite R M] [Module.Projective R N] [Module.Finite R N] in
/-- Its image spans. -/
theorem span_range_of_homTensorLift {T : (Z →ₗ[R] Z') →ₛₗ[σ] K}
    (hT : ∀ u v θ, (∀ x y, θ (μ x y) = μ' (u x) (v y)) → T θ = (a : S) • m v (r u))
    (hr : Submodule.span S (Set.range r) = ⊤)
    (hm : Submodule.span S {z | ∃ v x, m v x = z} = ⊤) :
    Submodule.span S (Set.range T) = ⊤ := by
  rw [eq_top_iff, ← hm, Submodule.span_le]
  rintro _ ⟨v, x, rfl⟩
  have hx := hr.ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    have h := hT u v (hμ.map hμ' u v) fun x y ↦ hμ.map_eq hμ' u v x y
    have h' : m v (r u) = (↑a⁻¹ : S) • T (hμ.map hμ' u v) := by
      rw [h, smul_smul, Units.inv_mul, one_smul]
    exact h' ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Algebra

section Carried

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {M N Z P Q Y : Type*}
  {M' N' Z' P' Q' Y' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Z] [Module R Z] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup Y] [Module R Y] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  [AddCommGroup Z'] [Module S Z'] [AddCommGroup P'] [Module S P'] [AddCommGroup Q'] [Module S Q']
  [AddCommGroup Y'] [Module S Y'] {μ : M →ₗ[R] N →ₗ[R] Z} {ν : P →ₗ[R] Q →ₗ[R] Y}
  {μ' : M' →ₗ[S] N' →ₗ[S] Z'} {ν' : P' →ₗ[S] Q' →ₗ[S] Y'} {fM : M →ₛₗ[σ] M'} {fN : N →ₛₗ[σ] N'}
  {fZ : Z →ₛₗ[σ] Z'} {fP : P →ₛₗ[σ] P'} {fQ : Q →ₛₗ[σ] Q'} {fY : Y →ₛₗ[σ] Y'}

/-- What corresponds to a product of maps is the product of what corresponds to the factors. -/
theorem map_mul_of_carried (hM : Submodule.span S (Set.range fM) = ⊤)
    (hN : Submodule.span S (Set.range fN) = ⊤) (hμ : ∀ x y, fZ (μ x y) = μ' (fM x) (fN y))
    (hν : ∀ x y, fY (ν x y) = ν' (fP x) (fQ y)) {u : M →ₗ[R] P} {v : N →ₗ[R] Q} {θ : Z →ₗ[R] Y}
    {u' : M' →ₗ[S] P'} {v' : N' →ₗ[S] Q'} {θ' : Z' →ₗ[S] Y'} (hu : ∀ x, u' (fM x) = fP (u x))
    (hv : ∀ y, v' (fN y) = fQ (v y)) (hθ : ∀ z, θ' (fZ z) = fY (θ z))
    (h : ∀ x y, θ (μ x y) = ν (u x) (v y)) (x : M') (y : N') : θ' (μ' x y) = ν' (u' x) (v' y) := by
  suffices μ'.compr₂ θ' = ν'.compl₁₂ u' v' from LinearMap.congr_fun₂ this x y
  refine LinearMap.ext_on hM ?_
  rintro _ ⟨x, rfl⟩
  refine LinearMap.ext_on hN ?_
  rintro _ ⟨y, rfl⟩
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ← hμ, hθ, h, hν, hu, hv]

end Carried

section Ratios

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A : RootedGlobalChain.{u, w} L}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A.chain B)
  {D : RootSet B.chain.operation}

/-- Two ratios of roots have a product. -/
theorem exists_isRatioProduct (u v : f.RootRatio D) : ∃ c, f.IsRatioProduct D u v c := by
  let s (c : GlobalCut A.chain.operation) : A.rootModule c →ₗ[A.chain.algebra]
    A.rootModule c →ₗ[A.chain.algebra] A.lineModule c := A.square c
  let e : A.rootModule (f.cutBefore D) ⊗[A.chain.algebra] A.rootModule (f.cutBefore D)
      ≃ₗ[A.chain.algebra] A.lineModule (f.cutBefore D) := .ofBijective (TensorProduct.lift (s _))
    (Module.Invertible.bijective_of_surjective (A.square_surjective (f.cutBefore D)))
  let c : A.lineModule (f.cutBefore D) →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) :=
    TensorProduct.lift (s _) ∘ₗ TensorProduct.map u v ∘ₗ e.symm.toLinearMap
  exact ⟨c, fun x y ↦ congrArg (fun z ↦ TensorProduct.lift (s _) (TensorProduct.map u v z))
    (e.symm_apply_apply (x ⊗ₜ y))⟩

variable {f} in
/-- Their product is unique. -/
theorem _root_.LanglandsStatement.CrossChain.IsRatioProduct.unique {u v : f.RootRatio D}
    {c c' : f.LineRatio L D.before D.after rfl rfl} (h : f.IsRatioProduct D u v c)
    (h' : f.IsRatioProduct D u v c') : c = c' := by
  let s : A.rootModule (f.cutBefore D) →ₗ[A.chain.algebra] A.rootModule (f.cutBefore D)
    →ₗ[A.chain.algebra] A.lineModule (f.cutBefore D) := A.square (f.cutBefore D)
  let c₁ : A.lineModule (f.cutBefore D) →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) := c
  let c₂ : A.lineModule (f.cutBefore D) →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) := c'
  have e : c₁ ∘ₗ TensorProduct.lift s = c₂ ∘ₗ TensorProduct.lift s :=
    TensorProduct.ext' fun x y ↦ (h x y).trans (h' x y).symm
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨t, rfl⟩ := A.square_surjective (f.cutBefore D) z
  exact LinearMap.congr_fun e t

variable {f} {u u' v v' : f.RootRatio D} {c c' : f.LineRatio L D.before D.after rfl rfl}

/-- The product with zero. -/
theorem isRatioProduct_zero_left : f.IsRatioProduct D 0 v 0 := fun _ y ↦
  (LinearMap.congr_fun (map_zero (A.square (f.cutAfter D))) (v y)).symm

/-- The product with zero. -/
theorem isRatioProduct_zero_right : f.IsRatioProduct D u 0 0 := fun x _ ↦
  (map_zero (A.square (f.cutAfter D) (u x))).symm

/-- Products of sums. -/
theorem isRatioProduct_add_left (h : f.IsRatioProduct D u v c) (h' : f.IsRatioProduct D u' v c') :
    f.IsRatioProduct D (u + u') v (c + c') := fun x y ↦
  (congrArg₂ (· + ·) (h x y) (h' x y)).trans
    (LinearMap.congr_fun (map_add (A.square (f.cutAfter D)) (u x) (u' x)) (v y)).symm

/-- Products of sums. -/
theorem isRatioProduct_add_right (h : f.IsRatioProduct D u v c) (h' : f.IsRatioProduct D u v' c') :
    f.IsRatioProduct D u (v + v') (c + c') := fun x y ↦
  (congrArg₂ (· + ·) (h x y) (h' x y)).trans
    (map_add (A.square (f.cutAfter D) (u x)) (v y) (v' y)).symm

variable [Algebra.FiniteType k H]

/-- Squares can be checked on generators. -/
theorem rootSquaresTo_of_closure {M : ModuleCat.{u} B.chain.algebra}
    {r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] M} {sq : B.chain.SquareMap D M}
    {χ : f.RatioMap L D} {p : Set (f.RootRatio D)} (hp : AddSubmonoid.closure p = ⊤)
    (h : ∀ u ∈ p, ∀ v ∈ p, ∃ c, f.IsRatioProduct D u v c ∧ sq (r u ⊗ₜ r v) = χ c) :
    f.RootSquaresTo r sq χ := by
  have h' (u v : f.RootRatio D) : ∃ c, f.IsRatioProduct D u v c ∧ sq (r u ⊗ₜ r v) = χ c := by
    induction hp.ge (AddSubmonoid.mem_top u) using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, isRatioProduct_zero_left, by
        rw [map_zero, TensorProduct.zero_tmul, map_zero, map_zero]⟩
    | add u u' _ _ hu hu' =>
      obtain ⟨c, h₁, e₁⟩ := hu
      obtain ⟨c', h₂, e₂⟩ := hu'
      exact ⟨c + c', isRatioProduct_add_left h₁ h₂, by
        rw [map_add, TensorProduct.add_tmul, map_add, map_add, e₁, e₂]⟩
    | mem u hu =>
      induction hp.ge (AddSubmonoid.mem_top v) using AddSubmonoid.closure_induction with
      | zero => exact ⟨0, isRatioProduct_zero_right, by
          rw [map_zero, TensorProduct.tmul_zero, map_zero, map_zero]⟩
      | add v v' _ _ hv hv' =>
        obtain ⟨c, h₁, e₁⟩ := hv
        obtain ⟨c', h₂, e₂⟩ := hv'
        exact ⟨c + c', isRatioProduct_add_right h₁ h₂, by
          rw [map_add, TensorProduct.tmul_add, map_add, map_add, e₁, e₂]⟩
      | mem v hv => exact h u hu v hv
  intro u v c hc
  obtain ⟨c', hc', e⟩ := h' u v
  rw [e, hc'.unique hc]

end Ratios

end MainEquivalence
