/-
Total spaces of sums and pullbacks of bundles, as spaces.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Total spaces of sums and pullbacks of bundles

* `EuclideanSpace.subsingleton_fin_sub`: `ℝ^(n - k)` is zero for `n ≤ k`.
* `ContinuousLinearEquiv.prodOfSubsingleton V R hR`: `V × R ≃ V` when `R` is zero.
* `ContinuousLinearEquiv.familyHomeomorph φ hφ hφ'`: a continuous family of linear equivalences
  as a homeomorphism of products.
* `Bundle.finrank_fiber`: the fibres of a vector bundle have the dimension of the model fibre.
* `Bundle.tangentProdTrivialHomeomorph V R`: the total space of the sum of the tangent bundle of
  a real normed space `V` with the trivial bundle of fibre `R` is `V × (V × R)`.
* `Bundle.prodTrivialHomeomorph F₁ E₁ R hR`: adding a trivial bundle whose fibre `R` is a point does
  not change the total space.
* `Bundle.pullbackTrivialHomeomorph F f hf`: the total space of the pullback along `f : B → X`
  of the trivial bundle with fibre `F` is `B × F`.
* `Bundle.pullbackIdHomeomorph F E`: the pullback along the identity has the same total space.
* `Bundle.pullbackConstHomeomorph F E b`: the total space of the pullback along the constant map
  to `b` is the product with the fibre over `b`.
* `Bundle.pullbackCompHomeomorph F E f g hf`: pulling back along `g` and then along `f` gives the
  total space of the pullback along `g ∘ f`.
* `not_continuous_ite_smul`: the map `t ↦ w` for `0 ≤ t`, `t ↦ -w` for `t < 0` is not continuous
  when `w ≠ 0`.
-/

open Bundle
open scoped Manifold

/-- `ℝ^(n - k)` is reduced to zero when `n ≤ k`. -/
theorem EuclideanSpace.subsingleton_fin_sub {n k : ℕ} (h : n ≤ k) :
    Subsingleton (EuclideanSpace ℝ (Fin (n - k))) := by
  rw [Nat.sub_eq_zero_of_le h]
  infer_instance

namespace ContinuousLinearEquiv

/-- The first projection of the product with a space reduced to zero is an equivalence. -/
def prodOfSubsingleton (V R : Type*) [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommMonoid R] [Module ℝ R] [TopologicalSpace R] (hR : Subsingleton R) :
    (V × R) ≃L[ℝ] V where
  toFun p := p.1
  invFun v := (v, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun := continuous_id.prodMk continuous_const

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A family of continuous linear equivalences `V ≃ F` over a space `B` that is continuous, with
its inverses, for the operator norm gives a homeomorphism of `B × V` onto `B × F`. -/
def familyHomeomorph {B : Type*} [TopologicalSpace B] (φ : B → V ≃L[ℝ] F)
    (hφ : Continuous fun x => (φ x : V →L[ℝ] F))
    (hφ' : Continuous fun x => ((φ x).symm : F →L[ℝ] V)) : B × V ≃ₜ B × F where
  toFun p := (p.1, φ p.1 p.2)
  invFun p := (p.1, (φ p.1).symm p.2)
  left_inv p := Prod.ext rfl ((φ p.1).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((φ p.1).apply_symm_apply p.2)
  continuous_toFun := continuous_fst.prodMk ((hφ.comp continuous_fst).clm_apply continuous_snd)
  continuous_invFun :=
    continuous_fst.prodMk ((hφ'.comp continuous_fst).clm_apply continuous_snd)

end ContinuousLinearEquiv

namespace Bundle

section Fiber

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Every fibre of a real vector bundle has the dimension of the model fibre. -/
theorem finrank_fiber (b : B) : Module.finrank ℝ (E b) = Module.finrank ℝ F :=
  ((trivializationAt F E b).continuousLinearEquivAt ℝ b
    (FiberBundle.mem_baseSet_trivializationAt' b)).toLinearEquiv.finrank_eq

end Fiber

section Tangent

variable (V R : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R]
  [NormedSpace ℝ R]

/-- The sum of the tangent bundle of a normed space `V` with the trivial bundle of fibre `R`:
its total space is `V × (V × R)`. -/
def tangentProdTrivialHomeomorph :
    TotalSpace (V × R) ((TangentSpace 𝓘(ℝ, V) : V → Type _) ×ᵇ Bundle.Trivial V R) ≃ₜ
      V × (V × R) where
  toFun v := (v.proj, v.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h := (FiberBundle.Prod.isInducing_diag V (TangentSpace 𝓘(ℝ, V) : V → Type _) R
      (Bundle.Trivial V R)).continuous
    have h1 : Continuous fun v : TotalSpace (V × R)
        ((TangentSpace 𝓘(ℝ, V) : V → Type _) ×ᵇ Bundle.Trivial V R) => ((v.proj, v.2.1) : V × V) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp (continuous_fst.comp h)
    have h2 : Continuous fun v : TotalSpace (V × R)
        ((TangentSpace 𝓘(ℝ, V) : V → Type _) ×ᵇ Bundle.Trivial V R) => ((v.proj, v.2.2) : V × R) :=
      (Bundle.Trivial.homeomorphProd V R).continuous.comp (continuous_snd.comp h)
    exact h1.fst.prodMk (h1.snd.prodMk h2.snd)
  continuous_invFun := by
    refine (FiberBundle.Prod.isInducing_diag V (TangentSpace 𝓘(ℝ, V) : V → Type _) R
      (Bundle.Trivial V R)).continuous_iff.2 ?_
    refine Continuous.prodMk ?_ ?_
    · exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact (Bundle.Trivial.homeomorphProd V R).symm.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

end Tangent

section Prod

variable {B : Type*} [TopologicalSpace B] (F₁ : Type*) [TopologicalSpace F₁] (E₁ : B → Type*)
  [∀ b, TopologicalSpace (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  (R : Type*) [TopologicalSpace R] [Zero R]

/-- Adding a trivial bundle whose fibre is a single point does not change the total space. -/
def prodTrivialHomeomorph (hR : Subsingleton R) :
    TotalSpace (F₁ × R) (E₁ ×ᵇ Bundle.Trivial B R) ≃ₜ TotalSpace F₁ E₁ where
  toFun v := ⟨v.proj, v.2.1⟩
  invFun u := ⟨u.proj, (u.2, (0 : R))⟩
  left_inv v := by
    obtain ⟨b, e, r⟩ := v
    exact congrArg (fun r => (⟨b, (e, r)⟩ : TotalSpace (F₁ × R) (E₁ ×ᵇ Bundle.Trivial B R)))
      (Subsingleton.elim (0 : R) r)
  right_inv _ := rfl
  continuous_toFun :=
    (FiberBundle.Prod.isInducing_diag F₁ E₁ R (Bundle.Trivial B R)).continuous.fst
  continuous_invFun := by
    refine (FiberBundle.Prod.isInducing_diag F₁ E₁ R (Bundle.Trivial B R)).continuous_iff.2 ?_
    exact continuous_id.prodMk ((Bundle.Trivial.homeomorphProd B R).symm.continuous.comp
      ((FiberBundle.continuous_proj F₁ E₁).prodMk continuous_const))

end Prod

section Pullback

variable {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  (F : Type*) [TopologicalSpace F]

/-- The pullback of a trivial bundle: its total space is the product with the fibre. -/
def pullbackTrivialHomeomorph (f : B → X) (hf : Continuous f) :
    TotalSpace F (f *ᵖ (Bundle.Trivial X F)) ≃ₜ B × F where
  toFun w := (w.proj, w.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Pullback.continuous_proj F (Bundle.Trivial X F) f).prodMk
    (continuous_snd.comp ((Bundle.Trivial.homeomorphProd X F).continuous.comp
      (Pullback.continuous_lift F (Bundle.Trivial X F) f)))
  continuous_invFun := by
    refine (inducing_pullbackTotalSpaceEmbedding F (Bundle.Trivial X F) f).continuous_iff.2 ?_
    exact continuous_fst.prodMk ((Bundle.Trivial.homeomorphProd X F).symm.continuous.comp
      ((hf.comp continuous_fst).prodMk continuous_snd))

variable (E : X → Type*) [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- The pullback of a bundle along the identity of its base has the same total space. -/
def pullbackIdHomeomorph : TotalSpace F E ≃ₜ TotalSpace F ((id : X → X) *ᵖ E) where
  toFun u := ⟨u.proj, u.2⟩
  invFun w := ⟨w.proj, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (inducing_pullbackTotalSpaceEmbedding F E id).continuous_iff.2
    ((FiberBundle.continuous_proj F E).prodMk continuous_id)
  continuous_invFun := Pullback.continuous_lift F E id

/-- The pullback of a bundle along a constant map: its total space is the product with the
fibre over the value of the map. -/
def pullbackConstHomeomorph (b : X) : TotalSpace F ((fun _ : B => b) *ᵖ E) ≃ₜ B × E b where
  toFun w := (w.proj, w.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Pullback.continuous_proj F E fun _ : B => b).prodMk
    ((FiberBundle.totalSpaceMk_isInducing F E b).continuous_iff.2
      (Pullback.continuous_lift F E fun _ : B => b))
  continuous_invFun :=
    (inducing_pullbackTotalSpaceEmbedding F E fun _ : B => b).continuous_iff.2
      (continuous_fst.prodMk ((FiberBundle.continuous_totalSpaceMk F E b).comp continuous_snd))

variable (E' : Y → Type*) [TopologicalSpace (TotalSpace F E')]

/-- Pulling back along `g` and then along `f` gives the total space of the pullback along
`g ∘ f`. -/
def pullbackCompHomeomorph (f : B → X) (g : X → Y) (hf : Continuous f) :
    TotalSpace F (f *ᵖ (g *ᵖ E')) ≃ₜ TotalSpace F ((g ∘ f) *ᵖ E') where
  toFun w := ⟨w.proj, w.2⟩
  invFun w := ⟨w.proj, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (inducing_pullbackTotalSpaceEmbedding F E' (g ∘ f)).continuous_iff.2
    ((Pullback.continuous_proj F (g *ᵖ E') f).prodMk ((Pullback.continuous_lift F E' g).comp
      (Pullback.continuous_lift F (g *ᵖ E') f)))
  continuous_invFun := by
    refine (inducing_pullbackTotalSpaceEmbedding F (g *ᵖ E') f).continuous_iff.2 ?_
    refine (Pullback.continuous_proj F E' (g ∘ f)).prodMk ?_
    refine (inducing_pullbackTotalSpaceEmbedding F E' g).continuous_iff.2 ?_
    exact (hf.comp (Pullback.continuous_proj F E' (g ∘ f))).prodMk
      (Pullback.continuous_lift F E' (g ∘ f))

end Pullback

end Bundle

/-- For a nonzero vector `w` the map sending `t` to `w` when `0 ≤ t` and to `-w` when `t < 0`
is not continuous. -/
theorem not_continuous_ite_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {w : W}
    (hw : w ≠ 0) : ¬ Continuous fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else -1) • w := by
  intro h
  have h0 : Filter.Tendsto (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else -1) • w)
      (nhdsWithin 0 (Set.Iio 0)) (nhds w) := by
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    simpa using this
  have h1 : Filter.Tendsto (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else -1) • w)
      (nhdsWithin 0 (Set.Iio 0)) (nhds (-w)) := by
    refine (tendsto_const_nhds (x := -w)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [if_neg (not_le.2 ht), neg_one_smul]
  have h2 : w = -w := tendsto_nhds_unique h0 h1
  have h3 : (2 : ℝ) • w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    exact neg_add_cancel w
  exact hw ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
