import Canon.Tangle.Higher.Framing
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Stable framings are global trivialisations of the stabilised tangent bundle

A stable framing `HigherTangle.StableFraming I X W V` is given by linear isomorphisms
`T_x X × W ≃ V` with two continuity conditions, stated on the space `TX × W`.  This file links
the notion with Mathlib's vector bundles: the stable framings are the same as the
homeomorphisms, over `X` and linear on the fibres, of the total space of the direct sum of the
tangent bundle of `X` and the trivial bundle with fibre `W` with the product `X × V`; each is a
trivialisation (`Bundle.Trivialization`) of this bundle defined over the whole of `X`.

## Main definitions

* `HigherTangle.stableTangentHomeomorph`: the total space of `TX ⊕ W` is `TX × W`.
* `HigherTangle.StableFraming.toHomeomorph`, `HigherTangle.StableFraming.toTrivialization`: the
  homeomorphism and the trivialisation of a stable framing.
* `HigherTangle.StableFraming.ofHomeomorph`: the stable framing of a homeomorphism over `X` that
  is linear on the fibres.
* `HigherTangle.StableFraming.equivHomeomorph`: the resulting bijection.
-/

open scoped Manifold ContDiff Bundle

open Bundle Set

namespace HigherTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (I X W) in
/-- The total space of the direct sum of the tangent bundle of `X` and the trivial bundle with
fibre `W` is the product of the tangent bundle and `W`. -/
noncomputable def stableTangentHomeomorph :
    TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) ≃ₜ
      TangentBundle I X × W where
  toFun p := (⟨p.1, p.2.1⟩, p.2.2)
  invFun q := ⟨q.1.1, (q.1.2, q.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h := (FiberBundle.Prod.isInducing_diag E (TangentSpace I : X → Type _) W
      (Bundle.Trivial X W)).continuous
    have h2 := continuous_snd.comp ((Bundle.Trivial.homeomorphProd X W).continuous.comp
      (continuous_snd.comp h))
    exact (continuous_fst.comp h).prodMk h2
  continuous_invFun := by
    rw [(FiberBundle.Prod.isInducing_diag E (TangentSpace I : X → Type _) W
      (Bundle.Trivial X W)).continuous_iff]
    exact continuous_fst.prodMk ((Bundle.Trivial.homeomorphProd X W).symm.continuous.comp
      (((FiberBundle.continuous_proj E (TangentSpace I : X → Type _)).comp
        continuous_fst).prodMk continuous_snd))

/-- A stable framing as a homeomorphism of the total space of `TX ⊕ W` with `X × V`. -/
noncomputable def StableFraming.toHomeomorph (τ : StableFraming I X W V) :
    TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) ≃ₜ X × V where
  toFun p := (p.1, τ.1 p.1 p.2)
  invFun q := ⟨q.1, (τ.1 q.1).symm q.2⟩
  left_inv p := by
    cases p
    simp
  right_inv q := by
    cases q
    simp
  continuous_toFun :=
    ((FiberBundle.continuous_proj E (TangentSpace I : X → Type _)).comp
      (continuous_fst.comp (stableTangentHomeomorph I X W).continuous)).prodMk
      (τ.2.1.comp (stableTangentHomeomorph I X W).continuous)
  continuous_invFun := (stableTangentHomeomorph I X W).symm.continuous.comp τ.2.2

/-- The homeomorphism of a stable framing applies the isomorphisms of the framing. -/
theorem StableFraming.toHomeomorph_apply (τ : StableFraming I X W V)
    (p : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W)) :
    τ.toHomeomorph p = (p.1, τ.1 p.1 p.2) :=
  rfl

/-- **A stable framing is a trivialisation of the stabilised tangent bundle**: the trivialisation
of the vector bundle `TX ⊕ W`, defined over the whole of `X`, that a stable framing is. -/
noncomputable def StableFraming.toTrivialization (τ : StableFraming I X W V) :
    Trivialization V (TotalSpace.proj :
      TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) → X) where
  toOpenPartialHomeomorph := τ.toHomeomorph.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The trivialisation of a stable framing is defined over the whole manifold. -/
@[simp]
theorem StableFraming.toTrivialization_baseSet (τ : StableFraming I X W V) :
    τ.toTrivialization.baseSet = univ :=
  rfl

section OfHomeomorph

variable (φ : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) ≃ₜ X × V)
  (hφ : ∀ p, (φ p).1 = p.1)
  (hlin : ∀ x : X, IsLinearMap ℝ fun y : TangentSpace I x × W => (φ ⟨x, y⟩).2)

omit [NormedSpace ℝ W] [NormedSpace ℝ V] in
include hφ in
/-- A homeomorphism over `X` of the total space of `TX ⊕ W` with `X × V` is a bijection on each
fibre. -/
theorem bijective_snd_homeomorph_mk (x : X) :
    Function.Bijective fun y : TangentSpace I x × W => (φ ⟨x, y⟩).2 := by
  constructor
  · intro y y' h
    have h1 : φ ⟨x, y⟩ = φ ⟨x, y'⟩ := Prod.ext ((hφ ⟨x, y⟩).trans (hφ ⟨x, y'⟩).symm) h
    exact TotalSpace.mk_injective x (φ.injective h1)
  · intro u
    obtain ⟨⟨x', y⟩, hp⟩ := φ.surjective (x, u)
    have hx : x' = x := by
      have h1 := hφ ⟨x', y⟩
      rw [hp] at h1
      exact h1.symm
    subst hx
    exact ⟨y, congrArg Prod.snd hp⟩

/-- The linear isomorphism of the fibres over `x` that a fibrewise linear homeomorphism over `X`
of the total space of `TX ⊕ W` with `X × V` gives. -/
noncomputable def fibreEquivOfHomeomorph (x : X) : (TangentSpace I x × W) ≃L[ℝ] V :=
  { LinearEquiv.ofBijective ((hlin x).mk' _) (bijective_snd_homeomorph_mk φ hφ x) with
    continuous_toFun := continuous_snd.comp (φ.continuous.comp
      (FiberBundle.continuous_totalSpaceMk (E × W)
        ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) x))
    continuous_invFun := by
      rw [(FiberBundle.totalSpaceMk_isInducing (E × W)
        ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) x).continuous_iff]
      refine (φ.symm.continuous.comp (Continuous.prodMk_right x)).congr fun u => ?_
      rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_eq]
      refine Prod.ext (hφ ⟨x, _⟩).symm ?_
      exact ((LinearEquiv.ofBijective ((hlin x).mk' _)
        (bijective_snd_homeomorph_mk φ hφ x)).apply_symm_apply u).symm }

/-- The homeomorphism is, on each fibre, the isomorphism of the fibres. -/
theorem homeomorph_symm_apply_eq (x : X) (u : V) :
    φ.symm (x, u) = ⟨x, (fibreEquivOfHomeomorph φ hφ hlin x).symm u⟩ := by
  rw [Homeomorph.symm_apply_eq]
  refine Prod.ext (hφ ⟨x, _⟩).symm ?_
  exact ((fibreEquivOfHomeomorph φ hφ hlin x).apply_symm_apply u).symm

/-- The stable framing that a homeomorphism over `X`, linear on the fibres, of the total space of
the vector bundle `TX ⊕ W` with `X × V` is. -/
noncomputable def StableFraming.ofHomeomorph : StableFraming I X W V :=
  ⟨fibreEquivOfHomeomorph φ hφ hlin,
    continuous_snd.comp (φ.continuous.comp (stableTangentHomeomorph I X W).symm.continuous), by
    refine ((stableTangentHomeomorph I X W).continuous.comp φ.symm.continuous).congr fun p => ?_
    rw [Function.comp_apply, ← Prod.mk.eta (p := p), homeomorph_symm_apply_eq φ hφ hlin]
    rfl⟩

end OfHomeomorph

/-- **Stable framings are the trivialisations of the stabilised tangent bundle.**  The stable
framings of `X`, stabilised by `W`, with values in `V` correspond to the homeomorphisms of the
total space of the vector bundle `TX ⊕ W`, the direct sum of the tangent bundle and the trivial
bundle with fibre `W`, with the product `X × V` that commute with the projections to `X` and are
linear on every fibre. -/
noncomputable def StableFraming.equivHomeomorph :
    StableFraming I X W V ≃
      {φ : TotalSpace (E × W) ((TangentSpace I : X → Type _) ×ᵇ Bundle.Trivial X W) ≃ₜ X × V //
        (∀ p, (φ p).1 = p.1) ∧
          ∀ x : X, IsLinearMap ℝ fun y : TangentSpace I x × W => (φ ⟨x, y⟩).2} where
  toFun τ := ⟨τ.toHomeomorph, fun _ => rfl, fun x => (τ.1 x).toLinearEquiv.toLinearMap.isLinear⟩
  invFun φ := StableFraming.ofHomeomorph φ.1 φ.2.1 φ.2.2
  left_inv τ := by
    refine Subtype.ext (funext fun x => ?_)
    ext y
    rfl
  right_inv φ := by
    refine Subtype.ext (Homeomorph.ext fun p => ?_)
    exact Prod.ext (φ.2.1 p).symm rfl

end HigherTangle
