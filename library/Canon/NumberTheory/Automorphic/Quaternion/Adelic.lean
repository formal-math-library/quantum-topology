import Canon.LinearAlgebra.TensorProduct.Restricted
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

open Filter TensorProduct RestrictedTensorProduct Matrix MeasureTheory Topology
open scoped RestrictedProduct

noncomputable section

/-- The global Hecke algebra `H = ⊗_{ε_v} H_v`: the restricted tensor product of the
algebras `H_v` with respect to `ε_v` (the normalised Haar measure of `K_v`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-global-adelic-hecke-algebra. -/
abbrev GlobalHeckeAlgebra {V : Type*} (H : V → Type*) [∀ v, AddCommMonoid (H v)]
    [∀ v, Module ℂ (H v)] (ε : ∀ v, H v) : Type _ :=
  RestrictedTensorProduct ℂ H ε

namespace GlobalHeckeAlgebra

variable {V : Type*} {H : V → Type*} [∀ v, AddCommMonoid (H v)] [∀ v, Module ℂ (H v)]
  {ε : ∀ v, H v}

/-- `ξ` is an elementary idempotent: `ξ = ⊗ ξ_v` with every `ξ_v` a local elementary idempotent
(`P v ξ_v`) and `ξ_v = ε_v` for almost all `v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-def-elementary-idempotent. -/
def IsElementaryIdempotent (P : ∀ v, H v → Prop) (ξ : RestrictedTensorProduct ℂ H ε) : Prop :=
  ∃ x : Tuple ε, (∀ v, P v (x.1 v)) ∧ tprod ℂ ε x = ξ

/-- `H_1`: the span of the `⊗ f_v` with every `f_v` in `B v`, the measures arising from functions.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-def-the-subalgebra-h1-of-h-of-measures-arising-from-functions. -/
def functionPart (B : ∀ v, Submodule ℂ (H v)) : Submodule ℂ (RestrictedTensorProduct ℂ H ε) :=
  Submodule.span ℂ {ξ | ∃ x : Tuple ε, (∀ v, x.1 v ∈ B v) ∧ tprod ℂ ε x = ξ}

end GlobalHeckeAlgebra

namespace GlobalHeckeAlgebra

variable {V : Type*} {H : V → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module ℂ (H v)]

open Classical in
/-- `H = H_S ⊗ Ĥ_S` for finite `S`: `⊗_{ε_v} H_v ≃ (⨂_{v ∈ S} H_v) ⊗ (⊗_{ε_v, v ∉ S} H_v)`,
`⊗ x_v ↦ (⊗_{v ∈ S} x_v) ⊗ (⊗_{v ∉ S} x_v)`; it serves `H` and `H'` alike.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def equivTensorAway (ε : ∀ v, H v) (S : Set V) (hS : S.Finite) :
    RestrictedTensorProduct ℂ H ε ≃ₗ[ℂ]
      (⨂[ℂ] v : S, H v) ⊗[ℂ] RestrictedTensorProduct ℂ (fun v : ↥Sᶜ => H v) (fun v => ε v) :=
  let away (x : Tuple ε) : Tuple fun v : ↥Sᶜ => ε v :=
    ⟨fun v => x.1 v, Subtype.val_injective.tendsto_cofinite.eventually x.2⟩
  let glue (x : ∀ v : S, H v) (y : Tuple fun v : ↥Sᶜ => ε v) : Tuple ε :=
    ⟨fun v => if h : v ∈ S then x ⟨v, h⟩ else y.1 ⟨v, h⟩, by
      refine Filter.eventually_cofinite.mpr ((hS.union
        ((Filter.eventually_cofinite.mp y.2).image Subtype.val)).subset fun v hv => ?_)
      by_cases h : v ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨⟨v, h⟩, show y.1 ⟨v, h⟩ ≠ ε v by
          simpa only [Set.mem_ofPred_eq, h, dite_false] using hv, rfl⟩⟩
  have hglue [DecidableEq S] (x : ∀ v : S, H v) (y : Tuple fun v : ↥Sᶜ => ε v) (i : S)
      (c : H i) : (glue (Function.update x i c) y).1 i = c ∧ ∀ w ≠ (i : V),
        (glue (Function.update x i c) y).1 w = (glue x y).1 w := by
    refine ⟨(dif_pos i.2).trans (Function.update_self i c x), fun w hw => ?_⟩
    show (if h : w ∈ S then _ else _) = if h : w ∈ S then _ else _
    by_cases h : w ∈ S
    · rw [dif_pos h, dif_pos h]
      exact Function.update_of_ne (fun e : (⟨w, h⟩ : S) = i => hw (congrArg Subtype.val e)) c x
    · rw [dif_neg h, dif_neg h]
  let A : RestrictedTensorProduct ℂ H ε →ₗ[ℂ]
      (⨂[ℂ] v : S, H v) ⊗[ℂ] RestrictedTensorProduct ℂ (fun v : ↥Sᶜ => H v) (fun v => ε v) :=
    lift
      { toFun := fun x => PiTensorProduct.tprod ℂ (fun v : S => x.1 v) ⊗ₜ tprod ℂ _ (away x)
        map_relation' := fun x y z μ a b h hμ => by
          by_cases hμS : μ ∈ S
          · have hw (t : Tuple ε) (ht : ∀ i ≠ μ, x.1 i = t.1 i) : away x = away t :=
              Subtype.ext <| funext fun v => ht v fun e => v.2 (e ▸ hμS)
            have hu (t : Tuple ε) (ht : ∀ i ≠ μ, x.1 i = t.1 i) :
                (fun v : S => t.1 v) = Function.update (fun v : S => x.1 v) ⟨μ, hμS⟩ (t.1 μ) :=
              funext fun v => by
                by_cases hv : v = ⟨μ, hμS⟩
                · subst hv
                  rw [Function.update_self]
                · rw [Function.update_of_ne hv]
                  exact (ht v fun e => hv (Subtype.ext e)).symm
            have hx : (fun v : S => x.1 v) =
                Function.update (fun v : S => x.1 v) ⟨μ, hμS⟩ (a • y.1 μ + b • z.1 μ) :=
              hμ ▸ (Function.update_eq_self _ _).symm
            rw [← hw y fun i hi => (h i hi).1, ← hw z fun i hi => (h i hi).2,
              hu y fun i hi => (h i hi).1, hu z fun i hi => (h i hi).2]
            conv_lhs => rw [hx]
            rw [MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
              MultilinearMap.map_update_smul, TensorProduct.add_tmul, TensorProduct.smul_tmul',
              TensorProduct.smul_tmul']
          · have hS' (t : Tuple ε) (ht : ∀ i ≠ μ, x.1 i = t.1 i) :
                (fun v : S => x.1 v) = fun v : S => t.1 v :=
              funext fun v => ht v fun e => hμS (e ▸ v.2)
            rw [← hS' y fun i hi => (h i hi).1, ← hS' z fun i hi => (h i hi).2,
              (RestrictedTensorProduct.tprod ℂ _).map_relation (away x) (away y) (away z)
                ⟨μ, hμS⟩ a b (fun i hi => h i fun e => hi (Subtype.ext e)) hμ,
              TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul] }
  have hext {f g : RestrictedTensorProduct ℂ (fun v : ↥Sᶜ => H v) (fun v => ε v) →ₗ[ℂ]
      RestrictedTensorProduct ℂ H ε}
      (h : ∀ y, f (RestrictedTensorProduct.tprod ℂ _ y) = g (RestrictedTensorProduct.tprod ℂ _ y)) :
      f = g :=
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring (h y)
  let B : (⨂[ℂ] v : S, H v) ⊗[ℂ] RestrictedTensorProduct ℂ (fun v : ↥Sᶜ => H v) (fun v => ε v)
      →ₗ[ℂ] RestrictedTensorProduct ℂ H ε :=
    TensorProduct.lift <| PiTensorProduct.lift
      { toFun := fun x => lift
          { toFun := fun y => tprod ℂ ε (glue x y)
            map_relation' := fun y y' y'' μ a b h hμ => (tprod ℂ ε).map_relation _ _ _ μ a b
              (fun i hi => by
                show (if h : i ∈ S then _ else _) = (if h : i ∈ S then _ else _) ∧
                  (if h : i ∈ S then _ else _) = if h : i ∈ S then _ else _
                by_cases hi' : i ∈ S
                · simp only [dif_pos hi', and_self]
                · simp only [dif_neg hi']
                  exact h ⟨i, hi'⟩ fun e => hi (congrArg Subtype.val e))
              (by
                show (if h : (μ : V) ∈ S then _ else _) =
                  a • (if h : (μ : V) ∈ S then _ else _) + b • if h : (μ : V) ∈ S then _ else _
                simp only [dif_neg μ.2]
                exact hμ) }
        map_update_add' := fun x i u w => hext fun y => by
            have := (tprod ℂ ε).map_relation (glue (Function.update x i (u + w)) y)
              (glue (Function.update x i u) y) (glue (Function.update x i w) y) i 1 1
              (fun j hj => ⟨((hglue x y i _).2 j hj).trans ((hglue x y i _).2 j hj).symm,
                ((hglue x y i _).2 j hj).trans ((hglue x y i _).2 j hj).symm⟩)
              (by simp only [(hglue x y i _).1, one_smul])
            simp only [LinearMap.add_apply, lift_tprod, RestrictedMultilinearMap.coe_mk]
            simpa only [one_smul] using this
        map_update_smul' := fun x i c u => hext fun y => by
            have := (tprod ℂ ε).map_relation (glue (Function.update x i (c • u)) y)
              (glue (Function.update x i u) y) (glue (Function.update x i u) y) i c 0
              (fun j hj => ⟨((hglue x y i _).2 j hj).trans ((hglue x y i _).2 j hj).symm,
                ((hglue x y i _).2 j hj).trans ((hglue x y i _).2 j hj).symm⟩)
              (by simp only [(hglue x y i _).1, zero_smul, add_zero])
            simp only [LinearMap.smul_apply, lift_tprod, RestrictedMultilinearMap.coe_mk]
            simpa only [zero_smul, add_zero] using this }
  LinearEquiv.ofLinearMap A B
    (TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x =>
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
        change A (B (PiTensorProduct.tprod ℂ x ⊗ₜ tprod ℂ _ y)) =
          PiTensorProduct.tprod ℂ x ⊗ₜ tprod ℂ _ y
        simp only [B, TensorProduct.lift.tmul, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, A, lift_tprod, RestrictedMultilinearMap.coe_mk]
        exact congrArg₂ (· ⊗ₜ ·) (congrArg _ (funext fun v => dif_pos v.2))
          (congrArg _ (Subtype.ext (funext fun v => dif_neg v.2))))
    (Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      change B (A (tprod ℂ ε x)) = tprod ℂ ε x
      simp only [A, lift_tprod, RestrictedMultilinearMap.coe_mk, B, TensorProduct.lift.tmul,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      refine congrArg _ (Subtype.ext (funext fun v => ?_))
      by_cases h : v ∈ S
      exacts [dif_pos h, dif_neg h])

end GlobalHeckeAlgebra

namespace RestrictedProduct

open Classical in
/-- For finite `S`, a restricted product of groups splits: `Πʳ v, [G_v, A_v]` is
`(∏_{v ∈ S} G_v) × Πʳ_{v ∉ S} [G_v, A_v]`, `x ↦ ((x_v)_{v ∈ S}, (x_v)_{v ∉ S})`; it serves `G_A`
and `G'_A` alike.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def mulEquivProdAway {V : Type*} {G : V → Type*} [∀ v, Group (G v)] (A : ∀ v, Subgroup (G v))
    (S : Set V) (hS : S.Finite) :
    Πʳ v, [G v, A v] ≃* (∀ v : S, G v) × Πʳ (v : ↥Sᶜ), [G v, A v] where
  toFun x := (fun v => x v, ⟨fun v => x v, Subtype.val_injective.tendsto_cofinite.eventually x.2⟩)
  invFun y := ⟨fun v => if h : v ∈ S then y.1 ⟨v, h⟩ else y.2 ⟨v, h⟩, by
    refine Filter.eventually_cofinite.mpr ((hS.union
      ((Filter.eventually_cofinite.mp y.2.2).image Subtype.val)).subset fun v hv => ?_)
    by_cases h : v ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨⟨v, h⟩, show y.2 ⟨v, h⟩ ∉ (A v : Set _) by
        simpa only [Set.mem_ofPred_eq, h, dite_false] using hv, rfl⟩⟩
  left_inv x := Subtype.ext <| funext fun v => by
    by_cases h : v ∈ S
    exacts [dif_pos h, dif_neg h]
  right_inv y := Prod.ext (funext fun v => dif_pos v.2) (Subtype.ext <| funext fun v => dif_neg v.2)
  map_mul' _ _ := rfl

end RestrictedProduct

namespace QuaternionAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

/-- The lattice `L_v`: the `O`-module generated by `1 ⊗ B` in `L ⊗[F] M`, i.e. the elements whose
coordinates in the `L`-basis `1 ⊗ B` lie in `O`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-con-splitting-of-a-quaternion-algebra-at-an-unramified-place. -/
def localLattice {L : Type*} [Field L] [Algebra F L] (b : Module.Basis (Fin 4) F M)
    (O : Subring L) : Set (L ⊗[F] M) :=
  {x | ∀ i, (Algebra.TensorProduct.basis L b).repr x i ∈ O}

variable (F M) in
/-- `M ⊗_F L` is split: isomorphic to `M(2, L)` as an `L`-algebra.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-con-splitting-of-a-quaternion-algebra-at-an-unramified-place. -/
abbrev IsSplitAt (L : Type*) [Field L] [Algebra F L] : Prop :=
  Nonempty (L ⊗[F] M ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)

variable (F M) in
/-- The topology of `G'_v = (L ⊗[F] M)ˣ`: the units topology of the module topology over `L`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
abbrev localUnitTopology (L : Type*) [Field L] [Algebra F L] [TopologicalSpace L] :
    TopologicalSpace (L ⊗[F] M)ˣ :=
  @Units.instTopologicalSpaceUnits _ (moduleTopology L (L ⊗[F] M)) _

variable (F M) in
/-- The Borel `σ`-algebra of `G'_v = (L ⊗[F] M)ˣ` for `localUnitTopology`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
abbrev localUnitMeasurableSpace (L : Type*) [Field L] [Algebra F L] [TopologicalSpace L] :
    MeasurableSpace (L ⊗[F] M)ˣ :=
  @borel _ (localUnitTopology F M L)

section LocalHecke

attribute [local instance] localUnitTopology localUnitMeasurableSpace

variable (F M) in
set_option linter.unusedVariables false in
/-- `H'_v` at a non-archimedean place: the measures `f dg` on `G'_v` with `f` locally constant and
compactly supported, recorded as the space of such `f`; `dg` is the Haar measure with
`vol(K₀) = 1` (`K₀ = K'_v`), which fixes the product `localConvolution` of `H'_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
def localHeckeAlgebra (L : Type*) [Field L] [Algebra F L] [TopologicalSpace L]
    [NonarchimedeanRing L] (K₀ : Subgroup (L ⊗[F] M)ˣ) : Submodule ℂ ((L ⊗[F] M)ˣ → ℂ) :=
  compactlySupportedSmooth (L ⊗[F] M)ˣ ℂ

variable (F M) in
open Classical in
/-- The Haar measure `dg` on `G'_v` with `vol(K₀) = 1` (a chosen `s`-finite one; `0` if none).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
def localHaar (L : Type*) [Field L] [Algebra F L] [TopologicalSpace L]
    (K₀ : Subgroup (L ⊗[F] M)ˣ) : Measure (L ⊗[F] M)ˣ :=
  if h : ∃ μ : Measure (L ⊗[F] M)ˣ, μ.IsHaarMeasure ∧ SFinite μ ∧ μ K₀ = 1 then h.choose else 0

variable (F M) in
/-- The product of `H'_v`: `(f₁ * f₂)(h) = ∫ f₁(g) f₂(g⁻¹ h) dg`, `vol(K₀) = 1`; Canon's
`heckeConvolution` (`nt-con-non-archimedean-hecke-algebra`) against `localHaar`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
abbrev localConvolution (L : Type*) [Field L] [Algebra F L] [TopologicalSpace L]
    (K₀ : Subgroup (L ⊗[F] M)ˣ) (f₁ f₂ : (L ⊗[F] M)ˣ → ℂ) : (L ⊗[F] M)ˣ → ℂ :=
  heckeConvolution (localHaar F M L K₀) f₁ f₂

variable {L : Type*} [Field L] [Algebra F L] [TopologicalSpace L]

/-- `G'_v` is a topological group when `M` is finite over `F` and `F_v` is a topological ring
(the module topology of `F_v ⊗ M` is then a ring topology).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
instance localUnitTopology.isTopologicalGroup [IsTopologicalRing L] [Module.Finite F M] :
    IsTopologicalGroup (L ⊗[F] M)ˣ :=
  letI : TopologicalSpace (L ⊗[F] M) := moduleTopology L (L ⊗[F] M)
  haveI : IsModuleTopology L (L ⊗[F] M) := ⟨rfl⟩
  haveI : IsTopologicalRing (L ⊗[F] M) := IsModuleTopology.isTopologicalRing L (L ⊗[F] M)
  inferInstance

/-- `G'_v` is second countable when `M` is finite over `F` and `F_v` is second countable.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
instance localUnitTopology.secondCountableTopology [IsTopologicalRing L] [Module.Finite F M]
    [SecondCountableTopology L] : SecondCountableTopology (L ⊗[F] M)ˣ :=
  letI : TopologicalSpace (L ⊗[F] M) := moduleTopology L (L ⊗[F] M)
  haveI : IsModuleTopology L (L ⊗[F] M) := ⟨rfl⟩
  haveI : ContinuousAdd (L ⊗[F] M) := IsModuleTopology.toContinuousAdd L (L ⊗[F] M)
  let e := (Module.Free.chooseBasis L (L ⊗[F] M)).equivFun
  haveI : SecondCountableTopology (L ⊗[F] M) :=
    (Homeomorph.mk e.toEquiv (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)).isEmbedding.isInducing
      |>.secondCountableTopology
  haveI : SecondCountableTopology (L ⊗[F] M)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.isInducing.secondCountableTopology
  Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

variable [NonarchimedeanRing L] [Module.Finite F M] {K₀ : Subgroup (L ⊗[F] M)ˣ}

/-- `H'_v` is closed under `localConvolution`: `f₁ * f₂` is right-invariant under the open
subgroup fixing `f₂` and supported in `supp f₁ · supp f₂`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
instance localHeckeAlgebra.instMul : Mul (localHeckeAlgebra F M L K₀) where
  mul f g := ⟨localConvolution F M L K₀ f g, by
    obtain ⟨hfc, -⟩ := f.2
    obtain ⟨hgc, V, hV, hgV⟩ := g.2
    refine ⟨HasCompactSupport.of_support_subset_isCompact (hfc.isCompact.mul hgc.isCompact)
      fun h hh => ?_, V, hV, fun h k hk => ?_⟩
    · by_contra hK
      apply hh
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_contra hx
      have hx' : f.1 x * g.1 (x⁻¹ * h) ≠ 0 := hx
      exact hK ⟨x, subset_tsupport _ (left_ne_zero_of_mul hx'), x⁻¹ * h,
        subset_tsupport _ (right_ne_zero_of_mul hx'), by simp only [mul_inv_cancel_left]⟩
    · simp only [localConvolution, heckeConvolution, mconvolution, ← mul_assoc,
        hgV _ k hk]⟩

/-- The product of `H'_v` is `localConvolution`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
lemma localHeckeAlgebra.coe_mul (f g : localHeckeAlgebra F M L K₀) :
    ((f * g : localHeckeAlgebra F M L K₀) : (L ⊗[F] M)ˣ → ℂ) = localConvolution F M L K₀ f g :=
  rfl

/-- `H'_v` is a non-unital ring under convolution, for `F_v` second countable: distributivity
from integrability (continuous, compactly supported integrands), associativity by Fubini and the
left invariance of `dg`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
instance localHeckeAlgebra.instNonUnitalSemiring [SecondCountableTopology L] :
    NonUnitalSemiring (localHeckeAlgebra F M L K₀) :=
  have hcont (f : localHeckeAlgebra F M L K₀) : Continuous (f : (L ⊗[F] M)ˣ → ℂ) := by
    obtain ⟨-, V, hV, hfV⟩ := f.2
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_)
    have hx : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (continuous_const_mul x⁻¹).tendsto x
    filter_upwards [hx (hV.mem_nhds V.one_mem)] with y hy
    simpa only [mul_inv_cancel_left] using hfV x _ hy
  have hμ : (localHaar F M L K₀).IsMulLeftInvariant ∧
      IsFiniteMeasureOnCompacts (localHaar F M L K₀) ∧ SFinite (localHaar F M L K₀) := by
    unfold localHaar
    split_ifs with h
    · obtain ⟨h1, h2, -⟩ := h.choose_spec
      exact ⟨inferInstance, inferInstance, h2⟩
    · exact ⟨⟨fun _ => Measure.map_zero _⟩, inferInstance, inferInstance⟩
  haveI : BorelSpace (L ⊗[F] M)ˣ := ⟨rfl⟩
  haveI := hμ.1
  haveI := hμ.2.1
  haveI := hμ.2.2
  have hi (k : (L ⊗[F] M)ˣ) (f g : localHeckeAlgebra F M L K₀) :
      Integrable (fun x => f.1 x * g.1 (x⁻¹ * k)) (localHaar F M L K₀) :=
    ((hcont f).mul ((hcont g).comp (continuous_inv.mul continuous_const))
      ).integrable_of_hasCompactSupport f.2.1.mul_right
  { left_distrib f g h := Subtype.ext <| funext fun k => by
      show ∫ x, f.1 x * (g.1 (x⁻¹ * k) + h.1 (x⁻¹ * k)) ∂localHaar F M L K₀ =
        (∫ x, f.1 x * g.1 (x⁻¹ * k) ∂localHaar F M L K₀) +
          ∫ x, f.1 x * h.1 (x⁻¹ * k) ∂localHaar F M L K₀
      simp only [mul_add]
      exact integral_add (hi k f g) (hi k f h)
    right_distrib f g h := Subtype.ext <| funext fun k => by
      show ∫ x, (f.1 x + g.1 x) * h.1 (x⁻¹ * k) ∂localHaar F M L K₀ =
        (∫ x, f.1 x * h.1 (x⁻¹ * k) ∂localHaar F M L K₀) +
          ∫ x, g.1 x * h.1 (x⁻¹ * k) ∂localHaar F M L K₀
      simp only [add_mul]
      exact integral_add (hi k f h) (hi k g h)
    zero_mul f := Subtype.ext <| funext fun k => by
      show ∫ x, (0 : ℂ) * f.1 (x⁻¹ * k) ∂localHaar F M L K₀ = 0
      simp only [zero_mul, integral_zero]
    mul_zero f := Subtype.ext <| funext fun k => by
      show ∫ x, f.1 x * (0 : ℂ) ∂localHaar F M L K₀ = 0
      simp only [mul_zero, integral_zero]
    mul_assoc f g h := Subtype.ext <| funext fun z => by
      have hint : Integrable (Function.uncurry fun x y => f.1 y * g.1 (y⁻¹ * x) * h.1 (x⁻¹ * z))
          ((localHaar F M L K₀).prod (localHaar F M L K₀)) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact ((hcont f).comp continuous_snd).mul ((hcont g).comp
            (continuous_snd.inv.mul continuous_fst)) |>.mul ((hcont h).comp
              (continuous_fst.inv.mul continuous_const))
        · refine HasCompactSupport.of_support_subset_isCompact
            ((f.2.1.isCompact.mul g.2.1.isCompact).prod f.2.1.isCompact) ?_
          rintro ⟨x, y⟩ hxy
          have h1 := left_ne_zero_of_mul (show f.1 y * g.1 (y⁻¹ * x) * h.1 (x⁻¹ * z) ≠ 0 from hxy)
          exact ⟨⟨y, subset_tsupport _ (left_ne_zero_of_mul h1), y⁻¹ * x,
            subset_tsupport _ (right_ne_zero_of_mul h1), by simp only [mul_inv_cancel_left]⟩,
            subset_tsupport _ (left_ne_zero_of_mul h1)⟩
      show ∫ x, (∫ y, f.1 y * g.1 (y⁻¹ * x) ∂localHaar F M L K₀) * h.1 (x⁻¹ * z)
          ∂localHaar F M L K₀ =
        ∫ y, f.1 y * ∫ w, g.1 w * h.1 (w⁻¹ * (y⁻¹ * z)) ∂localHaar F M L K₀ ∂localHaar F M L K₀
      simp only [← integral_mul_const]
      rw [integral_integral_swap hint]
      congr 1; funext y
      rw [← integral_const_mul]
      conv_rhs => rw [← integral_mul_left_eq_self _ y⁻¹]
      congr 1; funext x
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] }

/-- `c (f₁ * f₂) = (c f₁) * f₂` in `H'_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
instance localHeckeAlgebra.instIsScalarTower :
    IsScalarTower ℂ (localHeckeAlgebra F M L K₀) (localHeckeAlgebra F M L K₀) where
  smul_assoc c f g := Subtype.ext <| funext fun k => by
    show ∫ x, c * f.1 x * g.1 (x⁻¹ * k) ∂localHaar F M L K₀ =
      c * ∫ x, f.1 x * g.1 (x⁻¹ * k) ∂localHaar F M L K₀
    rw [← integral_const_mul]
    simp only [mul_assoc]

/-- `f₁ * (c f₂) = c (f₁ * f₂)` in `H'_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-local-hecke-algebra-of-the-unit-group-of-a-quaternion-algebr. -/
instance localHeckeAlgebra.instSMulCommClass :
    SMulCommClass ℂ (localHeckeAlgebra F M L K₀) (localHeckeAlgebra F M L K₀) where
  smul_comm c f g := Subtype.ext <| funext fun k => by
    show c * ∫ x, f.1 x * g.1 (x⁻¹ * k) ∂localHaar F M L K₀ =
      ∫ x, f.1 x * (c * g.1 (x⁻¹ * k)) ∂localHaar F M L K₀
    rw [← integral_const_mul]
    simp only [mul_left_comm]

end LocalHecke

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] [∀ v, Algebra F (K v)]
  (O : ∀ v, Subring (K v))

variable (F M) in
/-- A splitting family `{θ_v}`: a basis `B` of `M`, an isomorphism `θ_v : M_v ≃ M(2, F_v)` at every
split place, with `θ_v(L_v) = M(2, O_v)` for almost all `v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-con-splitting-of-a-quaternion-algebra-at-an-unramified-place. -/
structure SplittingFamily where
  /-- The basis `B` of `M` over `F`. -/
  basis : Module.Basis (Fin 4) F M
  /-- The splitting isomorphism `θ_v` at a split place `v`. -/
  iso : ∀ v, IsSplitAt F M (K v) → (K v ⊗[F] M ≃ₐ[K v] Matrix (Fin 2) (Fin 2) (K v))
  /-- For almost all `v`, `v` splits and `θ_v(L_v) = M(2, O_v)`. -/
  integral : ∀ᶠ v in cofinite, ∃ h : IsSplitAt F M (K v),
    ∀ x, x ∈ localLattice basis (O v) ↔ ∀ i j, iso v h x i j ∈ O v

namespace SplittingFamily

variable {K O} (s : SplittingFamily F M K O) (Kst : ∀ v, Subgroup (GL (Fin 2) (K v)))
  (abv : ∀ v, AbsoluteValue (K v) ℝ)

open Classical in
/-- `K'_v`: `θ_v⁻¹(K_v)` when `M_v` splits, `{x : |ν(x)|_v = 1}` (here `|N(x)|_v = 1`) otherwise.
The absolute value `abv v` is a free input with no link to the topology on `F_v`, so at a
non-split place this kernel need not be compact (with the trivial `abv v` it is all of `G'_v`).
Since almost all places split, `G'_A` is unaffected; for an unsuitable `abv v` the hypothesis
`1_{K'_v} ∈ H'_v` needed to form `H'` may fail to hold.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-maximal-compact-subgroup-of-the-local-unit-group-of-a-quater. -/
def maximalCompact (v : V) : Subgroup (K v ⊗[F] M)ˣ :=
  if h : IsSplitAt F M (K v) then
    (Kst v).comap (Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v)))
  else ((Units.map (abv v).toMonoidHom).comp
    (Units.map (Algebra.norm (K v) : K v ⊗[F] M →* K v))).ker

/-- At a split place `K'_v = θ_v⁻¹(K_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-maximal-compact-subgroup-of-the-local-unit-group-of-a-quater. -/
@[simp] lemma maximalCompact_of_isSplit {v : V} (h : IsSplitAt F M (K v)) :
    s.maximalCompact Kst abv v =
      (Kst v).comap (Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))) :=
  dif_pos h

/-- At a non-split place `K'_v = {x : |N(x)|_v = 1}`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-maximal-compact-subgroup-of-the-local-unit-group-of-a-quater. -/
@[simp] lemma maximalCompact_of_not_isSplit {v : V} (h : ¬ IsSplitAt F M (K v)) :
    s.maximalCompact Kst abv v = ((Units.map (abv v).toMonoidHom).comp
      (Units.map (Algebra.norm (K v) : K v ⊗[F] M →* K v))).ker :=
  dif_neg h

/-- `G'_A`: the restricted product of the `G'_v` with respect to the `K'_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-adele-group-of-the-multiplicative-group-of-a-quaternion-alge. -/
abbrev adeleGroup : Type _ := Πʳ v, [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v]

section Topology

attribute [local instance] localUnitTopology

/-- The topology of `G'_A`: the restricted-product topology of the `G'_v` (`localUnitTopology`)
with respect to the `K'_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 155.
Catalogue: nt-def-adele-group-of-the-multiplicative-group-of-a-quaternion-alge. -/
instance adeleGroup.instTopologicalSpace [∀ v, TopologicalSpace (K v)] :
    TopologicalSpace (s.adeleGroup Kst abv) :=
  inferInstance

end Topology

/-- `θ : Ĝ'_S → Ĝ_S`, `∏_{v ∉ S} g'_v ↦ ∏_{v ∉ S} θ_v(g'_v)`, for `S` containing every non-split
place; `Ĝ_S` is the restricted product of the `GL(2, F_v)` with respect to the `K_v`, `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def awayEquiv (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v)) :
    Πʳ (v : ↥Sᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v] ≃*
      Πʳ (v : ↥Sᶜ), [GL (Fin 2) (K v), Kst v] where
  toFun x := x.map (fun v g => Units.map (s.iso v (hS v v.2) : _ →* _) g)
    (Eventually.of_forall fun v g hg => by
      rwa [SetLike.mem_coe, s.maximalCompact_of_isSplit Kst abv (hS v v.2)] at hg)
  invFun y := y.map (fun v g => Units.map ((s.iso v (hS v v.2)).symm :
    Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M) g)
    (Eventually.of_forall fun v g hg => by
      rw [SetLike.mem_coe, s.maximalCompact_of_isSplit Kst abv (hS v v.2), Subgroup.mem_comap]
      have h : Units.map (s.iso v (hS v v.2) : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))
          (Units.map ((s.iso v (hS v v.2)).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M)
            g) = g :=
        Units.ext ((s.iso v (hS v v.2)).apply_symm_apply (g : Matrix (Fin 2) (Fin 2) (K v)))
      exact (congrArg (· ∈ Kst v) h).mpr hg)
  left_inv x := Subtype.ext <| funext fun v =>
    Units.ext ((s.iso v (hS v v.2)).symm_apply_apply (x v : K v ⊗[F] M))
  right_inv y := Subtype.ext <| funext fun v =>
    Units.ext ((s.iso v (hS v v.2)).apply_symm_apply (y v : Matrix (Fin 2) (Fin 2) (K v)))
  map_mul' x y := Subtype.ext <| funext fun v => map_mul (Units.map _) (x v) (y v)

/-- `ε'_v = 1_{K'_v}`: the normalised Haar measure of `K'_v`, as a density for `vol(K'_v) = 1`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-def-global-adelic-hecke-algebra-of-a-quaternion-algebra. -/
def unitIdempotent (v : V) : (K v ⊗[F] M)ˣ → ℂ :=
  Set.indicator (s.maximalCompact Kst abv v) 1

/-- `H' = ⊗_{ε'_v} H'_v` over the non-archimedean places, given `ε'_v ∈ H'_v` (`K'_v` compact
open); a non-unital algebra under factorwise convolution (see `localHeckeAlgebra`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-def-global-adelic-hecke-algebra-of-a-quaternion-algebra. -/
abbrev globalHeckeAlgebra [∀ v, TopologicalSpace (K v)] [∀ v, NonarchimedeanRing (K v)]
    (hε : ∀ v, s.unitIdempotent Kst abv v ∈
      localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)) : Type _ :=
  GlobalHeckeAlgebra (fun v => localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))
    fun v => ⟨_, hε v⟩

/-- `G'_A = G'_S × Ĝ'_S` for finite `S`: `x ↦ ((x_v)_{v ∈ S}, (x_v)_{v ∉ S})`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def adeleGroupEquivProd (S : Set V) (hS : S.Finite) :
    Πʳ v, [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v] ≃* (∀ v : S, (K v ⊗[F] M)ˣ) ×
      Πʳ (v : ↥Sᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v] :=
  RestrictedProduct.mulEquivProdAway (s.maximalCompact Kst abv) S hS

/-- `G_A = G_S × Ĝ_S` for finite `S`, with `G_A = Πʳ v, [GL(2, F_v), K_v]` read as `Ĝ_S` is:
`x ↦ ((x_v)_{v ∈ S}, (x_v)_{v ∉ S})`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def glTwoAdeleEquivProd (S : Set V) (hS : S.Finite) :
    Πʳ v, [GL (Fin 2) (K v), Kst v] ≃* (∀ v : S, GL (Fin 2) (K v)) ×
      Πʳ (v : ↥Sᶜ), [GL (Fin 2) (K v), Kst v] :=
  RestrictedProduct.mulEquivProdAway Kst S hS

/-- `H = H_S ⊗ Ĥ_S` for finite `S`, with `H_v = C_c^∞(GL(2, F_v))`, `ε_v = 1_{K_v}`:
`⊗_{ε_v} H_v ≃ (⨂_{v ∈ S} H_v) ⊗ (⊗_{ε_v, v ∉ S} H_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def glTwoHeckeEquivTensor [∀ v, TopologicalSpace (K v)]
    (hεG : ∀ v, Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 ∈
      compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ) (S : Set V) (hS : S.Finite) :
    RestrictedTensorProduct ℂ (fun v => compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ)
      (fun v => ⟨_, hεG v⟩) ≃ₗ[ℂ]
    (⨂[ℂ] v : S, compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ) ⊗[ℂ]
      RestrictedTensorProduct ℂ (fun v : ↥Sᶜ => compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ)
        (fun v => ⟨_, hεG v⟩) :=
  GlobalHeckeAlgebra.equivTensorAway _ S hS

section Hecke

variable [∀ v, TopologicalSpace (K v)] [∀ v, NonarchimedeanRing (K v)]

attribute [local instance] localUnitTopology

/-- At a split place, the pull-back along `θ_v⁻¹`, `f ↦ f ∘ θ_v⁻¹ : H'_v ≃ H_v`, where `H_v` is
read as `C_c^∞(GL(2, F_v))` (`θ_v` is a homeomorphism for the module topologies).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def localHeckeEquiv (v : V) (h : IsSplitAt F M (K v)) :
    localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v) ≃ₗ[ℂ]
      compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ :=
  letI : TopologicalSpace (K v ⊗[F] M) := moduleTopology (K v) (K v ⊗[F] M)
  haveI : IsModuleTopology (K v) (K v ⊗[F] M) := ⟨rfl⟩
  haveI : ContinuousAdd (K v ⊗[F] M) := IsModuleTopology.toContinuousAdd (K v) (K v ⊗[F] M)
  haveI : IsModuleTopology (K v) (Matrix (Fin 2) (Fin 2) (K v)) :=
    inferInstanceAs (IsModuleTopology (K v) (Fin 2 → Fin 2 → K v))
  let θ : (K v ⊗[F] M)ˣ ≃ₜ GL (Fin 2) (K v) :=
    { toFun := Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))
      invFun := Units.map ((s.iso v h).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M)
      left_inv := fun g => Units.ext ((s.iso v h).symm_apply_apply g)
      right_inv := fun g => Units.ext ((s.iso v h).apply_symm_apply g)
      continuous_toFun := Continuous.units_map _
        (IsModuleTopology.continuous_of_linearMap (s.iso v h).toLinearMap)
      continuous_invFun := Continuous.units_map _
        (IsModuleTopology.continuous_of_linearMap (s.iso v h).symm.toLinearMap) }
  have hθ (a b : (K v ⊗[F] M)ˣ) : θ (a * b) = θ a * θ b := map_mul (Units.map _) a b
  have hθ' (a b : GL (Fin 2) (K v)) : θ.symm (a * b) = θ.symm a * θ.symm b :=
    map_mul (Units.map _) a b
  { toFun := fun f => ⟨f.1 ∘ θ.symm, f.2.1.comp_homeomorph θ.symm, by
      obtain ⟨W, hW, hfW⟩ := f.2.2
      refine ⟨W.comap (Units.map ((s.iso v h).symm : Matrix (Fin 2) (Fin 2) (K v) →* _)),
        ?_, fun g k hk => ?_⟩
      · exact hW.preimage θ.symm.continuous
      · simp only [Function.comp_apply, hθ']
        exact hfW _ _ hk⟩
    invFun := fun f => ⟨f.1 ∘ θ, f.2.1.comp_homeomorph θ, by
      obtain ⟨W, hW, hfW⟩ := f.2.2
      refine ⟨W.comap (Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))),
        ?_, fun g k hk => ?_⟩
      · exact hW.preimage θ.continuous
      · simp only [Function.comp_apply, hθ]
        exact hfW _ _ hk⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun f => Subtype.ext <| funext fun g => congrArg f.1 (θ.symm_apply_apply g)
    right_inv := fun f => Subtype.ext <| funext fun g => congrArg f.1 (θ.apply_symm_apply g) }

/-- `H' = H'_S ⊗ Ĥ'_S` for finite `S`: `⊗_{ε'_v} H'_v ≃ (⨂_{v ∈ S} H'_v) ⊗ Ĥ'_S`, with
`Ĥ'_S = ⊗_{ε'_v, v ∉ S} H'_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def globalHeckeEquivTensor (hε : ∀ v, s.unitIdempotent Kst abv v ∈
      localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)) (S : Set V) (hS : S.Finite) :
    RestrictedTensorProduct ℂ (fun v => localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))
      (fun v => ⟨_, hε v⟩) ≃ₗ[ℂ]
    (⨂[ℂ] v : S, localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)) ⊗[ℂ]
      RestrictedTensorProduct ℂ
        (fun v : ↥Sᶜ => localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))
        (fun v => ⟨_, hε v⟩) :=
  GlobalHeckeAlgebra.equivTensorAway _ S hS

/-- The isomorphism `Ĥ'_S ≃ Ĥ_S` associated to `θ`: `⊗_{v ∉ S} f_v ↦ ⊗_{v ∉ S} f_v ∘ θ_v⁻¹`,
with `Ĥ'_S = ⊗_{ε'_v} H'_v`, `ε'_v = 1_{K'_v}`, and `Ĥ_S = ⊗_{ε_v} C_c^∞(GL(2, F_v))`,
`ε_v = 1_{K_v}`, for `S` containing every non-split place.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 156.
Catalogue: nt-con-decomposition-of-ga-g-a-h-h-relative-to-a-finite-set-of-plac. -/
def awayHeckeEquiv (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v))
    (hε : ∀ v : ↥Sᶜ, Set.indicator (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ) 1 ∈
      localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))
    (hεG : ∀ v : ↥Sᶜ, Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 ∈
      compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ) :
    RestrictedTensorProduct ℂ
      (fun v : ↥Sᶜ => localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))
      (fun v => ⟨_, hε v⟩) ≃ₗ[ℂ]
    RestrictedTensorProduct ℂ (fun v : ↥Sᶜ => compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ)
      (fun v => ⟨_, hεG v⟩) :=
  have h1 (v : ↥Sᶜ) : s.localHeckeEquiv Kst abv v (hS v v.2) ⟨_, hε v⟩ = ⟨_, hεG v⟩ := by
    refine Subtype.ext <| funext fun g => ?_
    have e : Units.map (s.iso v (hS v v.2) : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))
        (Units.map ((s.iso v (hS v v.2)).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M)
          g) = g :=
      Units.ext ((s.iso v (hS v v.2)).apply_symm_apply (g : Matrix (Fin 2) (Fin 2) (K v)))
    have hmem : Units.map ((s.iso v (hS v v.2)).symm :
        Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M) g ∈ s.maximalCompact Kst abv v ↔
          g ∈ Kst v := by
      rw [s.maximalCompact_of_isSplit Kst abv (hS v v.2), Subgroup.mem_comap, e]
    change Set.indicator (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ) 1
      (Units.map ((s.iso v (hS v v.2)).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M) g) =
        Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 g
    by_cases hg : g ∈ Kst v
    · rw [Set.indicator_of_mem (SetLike.mem_coe.2 (hmem.2 hg)),
        Set.indicator_of_mem (SetLike.mem_coe.2 hg)]
      rfl
    · rw [Set.indicator_of_notMem (fun h' => hg (hmem.1 (SetLike.mem_coe.1 h'))),
        Set.indicator_of_notMem (fun h' => hg (SetLike.mem_coe.1 h'))]
  have h2 (v : ↥Sᶜ) := (LinearEquiv.symm_apply_eq _).2 (h1 v).symm
  let A := RestrictedTensorProduct.map
    (fun v : ↥Sᶜ => (s.localHeckeEquiv Kst abv v (hS v v.2)).toLinearMap) (Eventually.of_forall h1)
  let B := RestrictedTensorProduct.map
    (fun v : ↥Sᶜ => (s.localHeckeEquiv Kst abv v (hS v v.2)).symm.toLinearMap)
    (Eventually.of_forall h2)
  LinearEquiv.ofLinearMap A B
    (Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      (congrArg A (lift_tprod _ x)).trans <| (lift_tprod _ _).trans <|
        congrArg (RestrictedTensorProduct.tprod ℂ _) <| Subtype.ext <| funext fun _ =>
          LinearEquiv.apply_symm_apply _ _)
    (Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      (congrArg B (lift_tprod _ x)).trans <| (lift_tprod _ _).trans <|
        congrArg (RestrictedTensorProduct.tprod ℂ _) <| Subtype.ext <| funext fun _ =>
          LinearEquiv.symm_apply_apply _ _)

end Hecke

end SplittingFamily

end QuaternionAlgebra

end
