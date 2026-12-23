/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Comodule.Monoidal

/-!
# Points and functionals with values in an algebra

For a commutative algebra `R` over a field `k` the linear maps from the functions of `Spec B` to
`R` form an algebra under convolution that contains the functionals and the `R`-valued points.
Such a map is known from its compositions with the linear forms of `R`, and it acts on a vector of
a representation by an element `r` of `R` when the coaction followed by it gives `v ⊗ r`.

## Main results

* `SatakeTheory.IsDerivationAt.convMul_right`, `SatakeTheory.IsDerivationAt.convMul_left`: translating
  a derivation at a point.
* `SatakeTheory.exists_eq_sum_smul_baseConv`: a map with values in a finite-dimensional space of
  point derivations.
* `SatakeTheory.ActsBy.mul`, `SatakeTheory.ActsBy.tmul`: products and tensor products.
-/

noncomputable section

open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct

universe u v w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] {B : Type v} [CommRing B] [HopfAlgebra k B] {R : Type w}
  [CommRing R] [Algebra k R]

/-- Composition with a map of algebras, as a map of convolution algebras. -/
def convMapAlgHom {R' : Type*} [CommRing R'] [Algebra k R'] (h : R →ₐ[k] R') :
    WithConv (B →ₗ[k] R) →ₐ[k] WithConv (B →ₗ[k] R') :=
  AlgHom.ofLinearMap
    { toFun := fun F => toConv (h.toLinearMap ∘ₗ F.ofConv)
      map_add' := fun _ _ => ofConv_injective (LinearMap.comp_add _ _ _)
      map_smul' := fun c F => ofConv_injective (LinearMap.ext fun a => map_smul h c (F a)) }
    (ofConv_injective (LinearMap.ext fun a => by simp))
    fun F G => ofConv_injective (LinearMap.algHom_comp_convMul_distrib h F G)

@[simp]
theorem convMapAlgHom_apply {R' : Type*} [CommRing R'] [Algebra k R'] (h : R →ₐ[k] R')
    (F : WithConv (B →ₗ[k] R)) (a : B) : convMapAlgHom h F a = h (F a) :=
  rfl

variable (k B R) in
/-- The functionals among the maps with values in `R`. -/
def baseConv : WithConv (B →ₗ[k] k) →ₐ[k] WithConv (B →ₗ[k] R) :=
  convMapAlgHom (Algebra.ofId k R)

@[simp]
theorem baseConv_apply (ψ : WithConv (B →ₗ[k] k)) (a : B) :
    baseConv k B R ψ a = algebraMap k R (ψ a) :=
  rfl

/-- The composition of a map with values in `R` and a linear form on `R`. -/
def compForm (φ : R →ₗ[k] k) : WithConv (B →ₗ[k] R) →ₗ[k] WithConv (B →ₗ[k] k) where
  toFun F := toConv (φ ∘ₗ F.ofConv)
  map_add' _ _ := ofConv_injective (LinearMap.comp_add _ _ _)
  map_smul' c F := ofConv_injective (LinearMap.ext fun a => map_smul φ c (F a))

@[simp]
theorem compForm_apply (φ : R →ₗ[k] k) (F : WithConv (B →ₗ[k] R)) (a : B) :
    compForm φ F a = φ (F a) :=
  rfl

/-- A map with values in `R` is known from its compositions with linear forms. -/
theorem ext_compForm {F G : WithConv (B →ₗ[k] R)} (h : ∀ φ, compForm φ F = compForm φ G) :
    F = G :=
  ofConv_injective (LinearMap.ext fun a => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun (congrArg ofConv (h φ)) a))

/-- Linear forms pass functionals on the left. -/
theorem compForm_baseConv_mul (φ : R →ₗ[k] k) (ψ : WithConv (B →ₗ[k] k))
    (F : WithConv (B →ₗ[k] R)) : compForm φ (baseConv k B R ψ * F) = ψ * compForm φ F := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  show φ ((baseConv k B R ψ * F) a) = _
  rw [(ℛ k a).convMul_apply, (ℛ k a).convMul_apply, map_sum]
  simp [← Algebra.smul_def]

/-- Linear forms pass functionals on the right. -/
theorem compForm_mul_baseConv (φ : R →ₗ[k] k) (F : WithConv (B →ₗ[k] R))
    (ψ : WithConv (B →ₗ[k] k)) : compForm φ (F * baseConv k B R ψ) = compForm φ F * ψ := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  show φ ((F * baseConv k B R ψ) a) = _
  rw [(ℛ k a).convMul_apply, (ℛ k a).convMul_apply, map_sum]
  simp [mul_comm, ← Algebra.smul_def]

/-- A functional alone composed with a linear form. -/
theorem compForm_baseConv (φ : R →ₗ[k] k) (ψ : WithConv (B →ₗ[k] k)) :
    compForm φ (baseConv k B R ψ) = φ 1 • ψ := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  show φ (algebraMap k R (ψ a)) = _
  simp [Algebra.algebraMap_eq_smul_one, mul_comm]

/-- Commuting with a functional passes to the compositions with linear forms. -/
theorem commute_compForm {ψ : WithConv (B →ₗ[k] k)} {F : WithConv (B →ₗ[k] R)}
    (h : Commute (baseConv k B R ψ) F) (φ : R →ₗ[k] k) : Commute ψ (compForm φ F) := by
  have := congrArg (compForm φ) h.eq
  rwa [compForm_baseConv_mul, compForm_mul_baseConv] at this

/-- Multiples of a map composed with a linear form. -/
theorem compForm_smul (φ : R →ₗ[k] k) (r : R) (F : WithConv (B →ₗ[k] R)) :
    compForm φ (r • F) = compForm (φ ∘ₗ LinearMap.mulLeft k r) F :=
  rfl

/-- The points with values in `R` among the maps with values in `R`. -/
def pointConv : WithConv (B →ₐ[k] R) →* WithConv (B →ₗ[k] R) where
  toFun p := toConv p.ofConv.toLinearMap
  map_one' := AlgHom.toLinearMap_convOne
  map_mul' := AlgHom.toLinearMap_convMul

@[simp]
theorem pointConv_apply (p : WithConv (B →ₐ[k] R)) (a : B) : pointConv p a = p a :=
  rfl

/-- `F` is a derivation at the map `u`. -/
def IsDerivationAt (u F : WithConv (B →ₗ[k] R)) : Prop :=
  ∀ a b : B, F (a * b) = u a * F b + F a * u b

/-- A point derivation is a derivation at the unit. -/
theorem isDerivationAt_baseConv (ξ : PointDerivation k B) :
    IsDerivationAt 1 (baseConv k B R (PointDerivation.toConvLieHom k B ξ)) := fun a b => by
  simp [PointDerivation.toConvLieHom_apply, PointDerivation.toForm_mul]

/-- A derivation at a map times a point. -/
theorem IsDerivationAt.convMul_right {u F : WithConv (B →ₗ[k] R)} (h : IsDerivationAt u F)
    (p : WithConv (B →ₐ[k] R)) :
    IsDerivationAt (u * pointConv p) (F * pointConv p) := by
  intro a b
  let ev : WithConv (B →ₗ[k] R) → B ⊗[k] B → R := fun G z =>
    LinearMap.mul' k R (TensorProduct.map G.ofConv p.ofConv.toLinearMap z)
  have key : ∀ z w, ev F (z * w) = ev u z * ev F w + ev F z * ev u w := fun z w => by
    induction z using TensorProduct.induction_on with
    | zero => simp [ev]
    | add x y hx hy => simp only [ev, add_mul, map_add] at hx hy ⊢; rw [hx, hy]; ring
    | tmul x₁ x₂ =>
      induction w using TensorProduct.induction_on with
      | zero => simp [ev]
      | add x y hx hy => simp only [ev, mul_add, map_add] at hx hy ⊢; rw [hx, hy]; ring
      | tmul y₁ y₂ =>
        simp only [ev, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul]
        rw [h x₁ y₁]
        ring
  exact (congrArg (ev F) (Bialgebra.comul_mul a b)).trans (key _ _)

/-- A point times a derivation at a map. -/
theorem IsDerivationAt.convMul_left {u F : WithConv (B →ₗ[k] R)} (h : IsDerivationAt u F)
    (p : WithConv (B →ₐ[k] R)) :
    IsDerivationAt (pointConv p * u) (pointConv p * F) := by
  intro a b
  let ev : WithConv (B →ₗ[k] R) → B ⊗[k] B → R := fun G z =>
    LinearMap.mul' k R (TensorProduct.map p.ofConv.toLinearMap G.ofConv z)
  have key : ∀ z w, ev F (z * w) = ev u z * ev F w + ev F z * ev u w := fun z w => by
    induction z using TensorProduct.induction_on with
    | zero => simp [ev]
    | add x y hx hy => simp only [ev, add_mul, map_add] at hx hy ⊢; rw [hx, hy]; ring
    | tmul x₁ x₂ =>
      induction w using TensorProduct.induction_on with
      | zero => simp [ev]
      | add x y hx hy => simp only [ev, mul_add, map_add] at hx hy ⊢; rw [hx, hy]; ring
      | tmul y₁ y₂ =>
        simp only [ev, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul]
        rw [h x₂ y₂]
        ring
  exact (congrArg (ev F) (Bialgebra.comul_mul a b)).trans (key _ _)

/-- A derivation at a point times its inverse is a derivation at the unit. -/
theorem IsDerivationAt.convMul_inv {p p' : WithConv (B →ₐ[k] R)} {F : WithConv (B →ₗ[k] R)}
    (h : IsDerivationAt (pointConv p) F) (hp : pointConv p * pointConv p' = 1) :
    IsDerivationAt 1 (F * pointConv p') :=
  hp ▸ h.convMul_right p'

/-- A point has an inverse point. -/
theorem exists_pointConv_inverse (p : WithConv (B →ₐ[k] R)) :
    ∃ p' : WithConv (B →ₐ[k] R), pointConv p * pointConv p' = 1 ∧
      pointConv p' * pointConv p = 1 := by
  refine ⟨toConv (p.ofConv.comp (antipodeAlgHom k B)), ?_, ?_⟩
  · show convMapAlgHom p.ofConv (toConv LinearMap.id) *
      convMapAlgHom p.ofConv (toConv (antipode k (A := B))) = 1
    rw [← map_mul, LinearMap.id_mul_antipode, map_one]
  · show convMapAlgHom p.ofConv (toConv (antipode k (A := B))) *
      convMapAlgHom p.ofConv (toConv LinearMap.id) = 1
    rw [← map_mul, LinearMap.antipode_mul_id, map_one]

/-- The composition of a derivation at the unit with a linear form. -/
def IsDerivationAt.toPointDerivation {F : WithConv (B →ₗ[k] R)} (h : IsDerivationAt 1 F)
    (φ : R →ₗ[k] k) : PointDerivation k B :=
  PointDerivation.mk (compForm φ F).ofConv fun a b => by
    simp [h a b, ← Algebra.smul_def, mul_comm (F a), mul_comm _ (φ (F b))]
    ring

/-- The vector of `IsDerivationAt.toPointDerivation`. -/
theorem IsDerivationAt.toConvLieHom_toPointDerivation {F : WithConv (B →ₗ[k] R)}
    (h : IsDerivationAt 1 F) (φ : R →ₗ[k] k) :
    PointDerivation.toConvLieHom k B (h.toPointDerivation φ) = compForm φ F :=
  rfl

/-- A map whose compositions with linear forms are vectors of a finite-dimensional space is a
combination of these vectors with coefficients in `R`. -/
theorem exists_eq_sum_smul_baseConv (S : Submodule k (PointDerivation k B)) [Module.Finite k S]
    (F : WithConv (B →ₗ[k] R))
    (h : ∀ φ, ∃ ξ ∈ S, PointDerivation.toConvLieHom k B ξ = compForm φ F) :
    ∃ (n : ℕ) (ξ : Fin n → PointDerivation k B) (r : Fin n → R), (∀ i, ξ i ∈ S) ∧
      F = ∑ i, r i • baseConv k B R (PointDerivation.toConvLieHom k B (ξ i)) := by
  classical
  let bs := Module.finBasis k S
  let p : S →ₗ[k] B →ₗ[k] k := PointDerivation.toForm k B ∘ₗ S.subtype
  have hp : Function.Injective p := fun x y e =>
    Subtype.ext (PointDerivation.ext fun a => LinearMap.congr_fun e a)
  choose a ha using fun i => LinearMap.flip_surjective_iff₁.2 hp (bs.coord i)
  refine ⟨_, fun i => bs i, fun i => F (a i), fun i => (bs i).2, ext_compForm fun φ => ?_⟩
  obtain ⟨η, hη, hηF⟩ := h φ
  have hsum : η = ∑ i, bs.coord i ⟨η, hη⟩ • (bs i : PointDerivation k B) := by
    have h' := map_sum S.subtype (fun i => bs.repr ⟨η, hη⟩ i • bs i) Finset.univ
    rw [bs.sum_repr ⟨η, hη⟩] at h'
    simpa using h'
  rw [map_sum, ← hηF]
  conv_lhs => rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, compForm_smul, compForm_baseConv, ← ha i]
  refine congrArg (· • _) ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one]
  exact LinearMap.congr_fun (congrArg ofConv hηF) (a i)

/-- `F` acts on the vector `v` by the element `r`. -/
def ActsBy (F : WithConv (B →ₗ[k] R)) (V : FDComod k B) (v : V) (r : R) : Prop :=
  F.ofConv.lTensor V (V.coact v) = v ⊗ₜ[k] r

variable {F G : WithConv (B →ₗ[k] R)} {V : FDComod k B} {v : V} {r r' : R}

/-- Compositions of linear forms act through the map. -/
theorem act_compForm (φ : R →ₗ[k] k) :
    FDComod.act (compForm φ F).ofConv V v =
      TensorProduct.rid k V (φ.lTensor V (F.ofConv.lTensor V (V.coact v))) := by
  rw [FDComod.act_apply, ← LinearMap.lTensor_comp_apply]
  rfl

/-- The compositions with linear forms act by scalars. -/
theorem ActsBy.act_eq (h : ActsBy F V v r) (φ : R →ₗ[k] k) :
    FDComod.act (compForm φ F).ofConv V v = φ r • v := by
  rw [act_compForm, h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- A map is known on a vector from its compositions with linear forms. -/
theorem actsBy_iff :
    ActsBy F V v r ↔ ∀ φ : R →ₗ[k] k, FDComod.act (compForm φ F).ofConv V v = φ r • v := by
  refine ⟨fun h φ => h.act_eq φ, fun h => sub_eq_zero.1
    (FDComod.eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ =>
      (TensorProduct.rid k V).injective ?_)⟩
  rw [map_sub, map_sub, ← act_compForm, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h,
    sub_self, map_zero]

/-- A map acts on a non-zero vector by one element only. -/
theorem ActsBy.unique (h : ActsBy F V v r) (h' : ActsBy F V v r') (hv : v ≠ 0) : r = r' :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
    rw [map_sub, sub_eq_zero]
    exact smul_left_injective k hv ((h.act_eq φ).symm.trans (h'.act_eq φ)))

/-- A map acts by an element on every eigenvector of its compositions with linear forms. -/
theorem exists_actsBy (hv : v ≠ 0)
    (h : ∀ φ : R →ₗ[k] k, ∃ t : k, FDComod.act (compForm φ F).ofConv V v = t • v) :
    ∃ r, ActsBy F V v r := by
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hv
  refine ⟨(ξ v)⁻¹ • TensorProduct.lid k R (ξ.rTensor R (F.ofConv.lTensor V (V.coact v))),
    actsBy_iff.2 fun φ => ?_⟩
  obtain ⟨t, ht⟩ := h φ
  rw [ht, map_smul, ← FDComod.apply_rid_lTensor, ← act_compForm, ht, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm t, inv_mul_cancel_left₀ hξ]

/-- The unit acts by one. -/
theorem actsBy_one : ActsBy (1 : WithConv (B →ₗ[k] R)) V v 1 := by
  rw [ActsBy, LinearMap.convOne_def, LinearMap.lTensor_comp_apply, V.counit_apply,
    LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]

/-- Products act by products. -/
theorem ActsBy.mul (hF : ActsBy F V v r) (hG : ActsBy G V v r') :
    ActsBy (F * G) V v (r * r') := by
  let Ψ : V ⊗[k] R →ₗ[k] V ⊗[k] R :=
    (LinearMap.mul' k R).lTensor V ∘ₗ (TensorProduct.assoc k V R R).toLinearMap ∘ₗ
      (F.ofConv.lTensor V ∘ₗ V.coact).rTensor R
  have key : ∀ t : V ⊗[k] B, (LinearMap.mul' k R ∘ₗ TensorProduct.map F.ofConv G.ofConv).lTensor V
      (TensorProduct.assoc k V B B (V.coact.rTensor B t)) = Ψ (G.ofConv.lTensor V t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w a =>
      simp only [Ψ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      induction V.coact w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul p q => simp
  show ((F * G).ofConv).lTensor V (V.coact v) = _
  rw [LinearMap.convMul_def, ofConv_toConv, ← LinearMap.comp_assoc, LinearMap.lTensor_comp_apply,
    ← V.coassoc_apply, key, hG]
  simp only [Ψ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  rw [hF, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]

/-- The vectors on which a map acts by a given element. -/
def actsBySubmodule (F : WithConv (B →ₗ[k] R)) (V : FDComod k B) (r : R) : Submodule k V :=
  LinearMap.eqLocus (F.ofConv.lTensor V ∘ₗ V.coact) ((TensorProduct.mk k V R).flip r)

theorem mem_actsBySubmodule : v ∈ actsBySubmodule F V r ↔ ActsBy F V v r :=
  Iff.rfl

/-- Maps of representations keep the element. -/
theorem ActsBy.map (h : ActsBy F V v r) {W : FDComod k B} (f : V →ₗ[k] W)
    (hf : f ∈ FDComod.homSubmodule V W) : ActsBy F W (f v) r := by
  show F.ofConv.lTensor W ((W.coact ∘ₗ f) v) = _
  rw [hf, LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h, LinearMap.rTensor_tmul]

/-- A point acts on a tensor product by the product. -/
theorem ActsBy.tmul {p : WithConv (B →ₐ[k] R)} {W : FDComod k B} {w : W}
    (hv : ActsBy (pointConv p) V v r) (hw : ActsBy (pointConv p) W w r') :
    ActsBy (pointConv p) (V.tensorObj W) (v ⊗ₜ[k] w) (r * r') := by
  show p.ofConv.toLinearMap.lTensor (V.carrier ⊗[k] W.carrier)
    (FDComod.tensorCoact V W (v ⊗ₜ[k] w)) = _
  rw [FDComod.tensorCoact_tmul, ← LinearMap.comp_apply, FDComod.lTensor_comp_mulTensor,
    LinearMap.comp_apply, TensorProduct.map_tmul,
    show p.ofConv.toLinearMap.lTensor V (V.coact v) = _ from hv,
    show p.ofConv.toLinearMap.lTensor W (W.coact w) = _ from hw, FDComod.mulTensor_tmul]

end SatakeTheory
