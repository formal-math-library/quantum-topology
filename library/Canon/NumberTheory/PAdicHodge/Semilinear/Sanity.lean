import Canon.NumberTheory.PAdicHodge.Semilinear
import Canon.NumberTheory.PAdicHodge.Admissible.Sanity
import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule
import Canon.FieldTheory.Galois.Descent
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Cardinality

open CategoryTheory TensorProduct Module

universe u v

namespace SemilinearSanity

section Semilinear

variable {E : Type u} {Γ : Type v} [CommRing E] [Group Γ] [MulSemiringAction Γ E]

/-- If `Γ` acts trivially on `E`, every `(E,Γ)`-module is an `E`-linear representation.
Catalogue: nt-def-semilinear-representation-2. -/
theorem exists_representation_of_trivial (h : ∀ (γ : Γ) (e : E), γ • e = e)
    (M : SemilinearModuleCat E Γ) : ∃ ρ : Representation E Γ M, ∀ γ m, ρ γ m = M.act γ m :=
  ⟨{ toFun := fun γ =>
        { toFun := M.act γ, map_add' := map_add _
          map_smul' := fun e m => by rw [M.act_smul, h]; rfl }
     map_one' := LinearMap.ext fun m => show M.act 1 m = m by
       simp only [map_one, AddMonoid.End.coe_one, id_eq]
     map_mul' := fun γ δ => LinearMap.ext fun m =>
       show M.act (γ * δ) m = M.act γ (M.act δ m) by
         simp only [map_mul, AddMonoid.End.coe_mul, Function.comp_apply] }, fun _ _ => rfl⟩

/-- Test, converse: if `Γ` acts trivially on `E`, every `E`-linear representation of `Γ` is an
`(E,Γ)`-module. Catalogue: nt-def-semilinear-representation-2. -/
theorem exists_of_representation (h : ∀ (γ : Γ) (e : E), γ • e = e) (V : Type u)
    [AddCommGroup V] [Module E V] (ρ : Representation E Γ V) :
    ∃ (M : SemilinearModuleCat E Γ) (f : M ≃ₗ[E] V), ∀ γ m, f (M.act γ m) = ρ γ (f m) :=
  ⟨{ carrier := V
     act :=
      { toFun := fun γ => (ρ γ).toAddMonoidHom
        map_one' := AddMonoidHom.ext fun v => show ρ 1 v = v by
          simp only [map_one, End.one_apply]
        map_mul' := fun γ δ => AddMonoidHom.ext fun v =>
          show ρ (γ * δ) v = ρ γ (ρ δ v) by
            simp only [map_mul, End.mul_apply] }
     act_smul := fun γ e v => show ρ γ (e • v) = (γ • e) • ρ γ v by rw [map_smul, h] },
    LinearEquiv.refl E V, fun _ _ => rfl⟩

/-- The `SemilinearAction` (`Canon.FieldTheory.Galois.Descent`) of an `(E,Γ)`-module. -/
def toSemilinearAction (M : SemilinearModuleCat E Γ) : SemilinearAction Γ E M :=
  ⟨M.act, M.act_smul⟩

/-- The `(E,Γ)`-module of an `E`-module `M` with a `SemilinearAction Γ E M`. -/
def ofSemilinearAction (M : Type u) [AddCommGroup M] [Module E M] (a : SemilinearAction Γ E M) :
    SemilinearModuleCat E Γ :=
  ⟨M, a.act, a.map_smul⟩

/-- Agreement with `SemilinearAction` (nt-def-semilinear-action): rebuilding an `(E,Γ)`-module
from its underlying `E`-module and its `SemilinearAction` gives the module back.
Catalogue: nt-def-semilinear-representation-2. -/
theorem ofSemilinearAction_toSemilinearAction (M : SemilinearModuleCat E Γ) :
    ofSemilinearAction M (toSemilinearAction M) = M :=
  rfl

/-- Agreement with `SemilinearAction` (nt-def-semilinear-action): the `SemilinearAction` of the
`(E,Γ)`-module built from `a : SemilinearAction Γ E M` is `a`.
Catalogue: nt-def-semilinear-representation-2. -/
theorem toSemilinearAction_ofSemilinearAction (M : Type u) [AddCommGroup M] [Module E M]
    (a : SemilinearAction Γ E M) : toSemilinearAction (ofSemilinearAction M a) = a :=
  rfl

/-- `(E,Γ)`-modules are exactly the pairs `(M, SemilinearAction Γ E M)`, `M` an `E`-module
in `E`'s universe (both round trips are the identity). -/
def equivSigmaSemilinearAction : SemilinearModuleCat E Γ ≃
    Σ (M : Type u) (i : AddCommGroup M) (m : @Module E M _ i.toAddCommMonoid),
      @SemilinearAction Γ E M _ _ _ i.toAddCommMonoid m where
  toFun M := ⟨M, inferInstance, inferInstance, toSemilinearAction M⟩
  invFun := fun ⟨M, _, _, a⟩ => ofSemilinearAction M a
  left_inv _ := rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

end Semilinear

/-- Instance: `ℂ` with the Galois action of `Gal(ℂ/ℝ)` is a `(ℂ, Gal(ℂ/ℝ))`-module.
Catalogue: nt-def-semilinear-representation-2. -/
theorem exists_galoisLine : ∃ (M : SemilinearModuleCat ℂ (ℂ ≃ₐ[ℝ] ℂ)) (f : M ≃ₗ[ℂ] ℂ),
    ∀ γ m, f (M.act γ m) = γ (f m) :=
  ⟨⟨ℂ, DistribMulAction.toAddMonoidEnd _ ℂ, fun g e x => smul_mul' g e x⟩,
    LinearEquiv.refl ℂ ℂ, fun _ _ => rfl⟩

/-- Model: the `(ℂ, Gal(ℂ/ℝ))`-module `ℂ`, `Gal(ℂ/ℝ)` acting on the line by its Galois action
(Fontaine §4.1.1 with `E = ℂ`, `Γ = Gal(ℂ/ℝ)`, `M = E`). Catalogue:
nt-def-semilinear-representation-2 -/
noncomputable def galoisLine : SemilinearModuleCat ℂ (ℂ ≃ₐ[ℝ] ℂ) :=
  ⟨ℂ, DistribMulAction.toAddMonoidEnd _ ℂ, fun g e x => smul_mul' g e x⟩

/-- Model: multiplication by `2` on the Galois line `ℂ`, a `Gal(ℂ/ℝ)`-equivariant `ℂ`-linear
endomorphism (a real scalar commutes with conjugation). Catalogue:
nt-def-semilinear-representation-2 -/
noncomputable def galoisLineDouble : SemilinearModuleCat.Hom galoisLine galoisLine :=
  ⟨(2 : ℂ) • LinearMap.id, fun g (m : ℂ) => show (2 : ℂ) * g m = g ((2 : ℂ) * m) by
    rw [map_mul, map_ofNat]⟩

/-- Non-instance: the trivial action of `Gal(ℂ/ℝ)` on the line `ℂ` is not semilinear.
Catalogue: nt-def-semilinear-representation-2. -/
theorem not_exists_trivial_galoisLine : ¬ ∃ (M : SemilinearModuleCat ℂ (ℂ ≃ₐ[ℝ] ℂ))
    (f : M ≃ₗ[ℂ] ℂ), ∀ γ m, f (M.act γ m) = f m := by
  rintro ⟨M, f, hf⟩
  have h := congrArg f (M.act_smul Complex.conjAe Complex.I (f.symm 1))
  rw [hf, map_smul, map_smul, hf, LinearEquiv.apply_symm_apply] at h
  have hc : (Complex.conjAe • Complex.I : ℂ) = -Complex.I := by
    rw [AlgEquiv.smul_def, Complex.conjAe_coe, Complex.conj_I]
  rw [hc] at h
  norm_num [Complex.ext_iff] at h

/-- Degenerate: a zero `(E,Γ)`-module lies in `Rep_E(Γ)` (dimension zero is finite).
Catalogue: nt-def-rep-e-finite-dimensional-e-modules-e-a-field. -/
theorem finiteDimensional_of_subsingleton {E : Type u} {Γ : Type v} [Field E] [Group Γ]
    [MulSemiringAction Γ E] (M : SemilinearModuleCat E Γ) [Subsingleton M] :
    SemilinearModuleCat.finiteDimensional E Γ M :=
  Module.finite_def.2 ⟨∅, Subsingleton.elim _ _⟩

/-- Non-instance: `ℕ →₀ ℂ` with the coefficientwise Galois action is an `(ℂ, Gal(ℂ/ℝ))`-module
not in `Rep_ℂ(Gal(ℂ/ℝ))`. Catalogue: nt-def-rep-e-finite-dimensional-e-modules-e-a-field. -/
theorem exists_not_finiteDimensional : ∃ M : SemilinearModuleCat ℂ (ℂ ≃ₐ[ℝ] ℂ),
    ¬ SemilinearModuleCat.finiteDimensional ℂ _ M := by
  refine ⟨⟨ℕ →₀ ℂ, DistribMulAction.toAddMonoidEnd _ _, fun g e x => ?_⟩, fun h => ?_⟩
  · ext n
    exact smul_mul' g e (x n)
  · have : Module.Finite ℂ (ℕ →₀ ℂ) := h
    have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Basis ℕ ℂ (ℕ →₀ ℂ))
    exact not_finite ℕ

section TensorHom

variable {E : Type u} {Γ : Type v} [Field E] [Group Γ] [MulSemiringAction Γ E]

/-- Characterisation: `dim (M ⊗ N) = dim M · dim N` (the tensor product is over `E`).
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
theorem finrank_tensorObj (M N : SemilinearModuleCat E Γ) :
    finrank E (M.tensorObj N) = finrank E M * finrank E N :=
  Module.finrank_tensorProduct

/-- Characterisation: `dim Hom(M, N) = dim M · dim N` for finite-dimensional `M`, `N` (the maps are
`E`-linear). Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
theorem finrank_ihom (M N : SemilinearModuleCat E Γ) [FiniteDimensional E M]
    [FiniteDimensional E N] : finrank E (M.ihom N) = finrank E M * finrank E N :=
  Module.finrank_linearMap E E M N

/-- Characterisation: `Hom(M, N)^Γ` consists of the `Γ`-equivariant maps (morphisms `M → N`).
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
theorem ihom_act_eq_self_iff (M N : SemilinearModuleCat E Γ) (η : M →ₗ[E] N) :
    (∀ γ, (M.ihom N).act γ η = η) ↔ ∀ γ m, η (M.act γ m) = N.act γ (η m) := by
  have inv : ∀ (P : SemilinearModuleCat E Γ) (γ : Γ) (x : P), P.act γ⁻¹ (P.act γ x) = x :=
    fun P γ x => show (P.act γ⁻¹ * P.act γ) x = x by rw [← map_mul, inv_mul_cancel, map_one]; rfl
  have inv' : ∀ (P : SemilinearModuleCat E Γ) (γ : Γ) (x : P), P.act γ (P.act γ⁻¹ x) = x :=
    fun P γ x => by simpa only [inv_inv] using inv P γ⁻¹ x
  constructor
  · intro h γ m
    have := LinearMap.congr_fun (h γ) (M.act γ m)
    change N.act γ (η (M.act γ⁻¹ (M.act γ m))) = _ at this
    rw [inv] at this
    exact this.symm
  · intro h γ
    refine LinearMap.ext fun d => ?_
    change N.act γ (η (M.act γ⁻¹ d)) = η d
    rw [← h, inv']

end TensorHom

section Eval

variable {E : Type u} {Γ : Type v} [CommRing E] [Group Γ] [MulSemiringAction Γ E]

/-- The carrier of `Hom(M, N)` is the `E`-module of `E`-linear maps. -/
def ihomToLinearMap (M N : SemilinearModuleCat E Γ) : M.ihom N →ₗ[E] (M →ₗ[E] N) :=
  ⟨⟨fun η => η, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Characterisation: evaluation `Hom(M, N) ⊗ M → N`, `η ⊗ m ↦ η(m)`, is `Γ`-equivariant, i.e. a
morphism of `(E,Γ)`-modules out of `tensorObj` (tests the actions on `M ⊗ N` and `Hom(M, N)`).
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
theorem exists_eval_hom (M N : SemilinearModuleCat E Γ) :
    ∃ f : (M.ihom N).tensorObj M ⟶ N, ∀ (η : M →ₗ[E] N) (m : M), f.hom (η ⊗ₜ m) = η m := by
  refine ⟨⟨TensorProduct.lift (ihomToLinearMap M N), fun γ t => ?_⟩,
    fun η m => TensorProduct.lift.tmul _ _⟩
  change TensorProduct.lift (ihomToLinearMap M N) (SemilinearModuleCat.tensorAct _ _ γ t) =
    N.act γ (TensorProduct.lift (ihomToLinearMap M N) t)
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul η m =>
    rw [SemilinearModuleCat.tensorAct_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change N.act γ ((show M →ₗ[E] N from η) (M.act γ⁻¹ (M.act γ m))) =
      N.act γ ((show M →ₗ[E] N from η) m)
    rw [show M.act γ⁻¹ (M.act γ m) = m from
      show (M.act γ⁻¹ * M.act γ) m = m by rw [← map_mul, inv_mul_cancel, map_one]; rfl]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

end Eval

section Filtered

/-- Characterisation: every vector lies in some `Filⁱ`, and a nonzero one leaves some `Filʲ`
(exhaustive, separated). Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem exists_mem_fil_and_not_mem {K : Type u} [Field K] (D : FilteredVectCat K) (x : D)
    (hx : x ≠ 0) : (∃ i, x ∈ D.fil i) ∧ ∃ j, x ∉ D.fil j := by
  refine ⟨?_, ?_⟩
  · have hmem : x ∈ ⨆ i, D.fil i := D.exhaustive ▸ Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed _ D.antitone.directed_le).1 hmem
  · by_contra hc
    simp only [not_exists, not_not] at hc
    exact hx ((Submodule.mem_bot K).1 (D.separated ▸ Submodule.mem_iInf _ |>.2 hc))

/-- Characterisation: the filtration is decreasing, `Filⁱ⁺¹ ⊆ Filⁱ`.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem fil_succ_le {K : Type u} [Field K] (D : FilteredVectCat K) (i : ℤ) :
    D.fil (i + 1) ≤ D.fil i :=
  D.antitone (Int.le_add_one le_rfl)

/-- `ℚ` with `Filⁱ = ℚ` for `i ≤ n` and `Filⁱ = 0` for `i > n`. -/
def jump (n : ℤ) : FilteredVectCat ℚ where
  carrier := ℚ
  fil i := if i ≤ n then ⊤ else ⊥
  antitone i j hij := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  exhaustive := eq_top_iff.2 (le_iSup_of_le n (by simp only [Std.le_refl, ↓reduceIte]))
  separated := eq_bot_iff.2 (iInf_le_of_le (n + 1)
    (by simp only [add_le_iff_nonpos_right, Int.reduceLE, ↓reduceIte, Std.le_refl]))

/-- The identity `ℚ → ℚ` from the jump at `0` to the jump at `1`. -/
def jumpId : jump 0 ⟶ jump 1 :=
  ⟨LinearMap.id, fun i x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    change y ∈ (if i ≤ 1 then ⊤ else ⊥ : Submodule ℚ ℚ)
    change y ∈ (if i ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ) at hy
    by_cases h1 : i ≤ 1
    · rw [if_pos h1]; exact trivial
    · rw [if_neg h1]
      rwa [if_neg (by omega : ¬ i ≤ 0)] at hy⟩

/-- The zero map from the jump at `1` to the jump at `0`. -/
def jumpZero : jump 1 ⟶ jump 0 :=
  ⟨0, fun _ x hx => by obtain ⟨y, -, rfl⟩ := hx; exact zero_mem _⟩

/-- Model: `D = ℚ²` with the two-step Hodge-type filtration `Fil⁰ = D ⊋ Fil¹ = ℚ × 0 ⊋ Fil² = 0`
(`Filⁱ = D` for `i ≤ 0`, `Filⁱ = 0` for `i ≥ 2`), the filtered space `D_dR` of an object with
Hodge–Tate weights `{0, 1}` (Fontaine §3.4). Catalogue:
nt-def-category-of-graded-resp-filtered-vector-spaces -/
def hodgeFlag : FilteredVectCat ℚ where
  carrier := ℚ × ℚ
  fil i := if i ≤ 0 then ⊤ else if i ≤ 1 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else ⊥
  antitone i j hij := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  exhaustive := eq_top_iff.2 (le_iSup_of_le 0 (by simp only [Std.le_refl, ↓reduceIte]))
  separated := eq_bot_iff.2 (iInf_le_of_le 2
    (by simp only [Int.reduceLE, ↓reduceIte, Nat.not_ofNat_le_one, Std.le_refl]))

/-- Model: the second projection `ℚ² → ℚ` from `hodgeFlag` onto the jump at `0`, i.e. the
quotient `D → D / Fil¹ D` (it kills `Fil¹ = ℚ × 0`). Catalogue:
nt-def-category-of-graded-resp-filtered-vector-spaces -/
def hodgeFlagQuot : FilteredVectCat.Hom hodgeFlag (jump 0) :=
  ⟨LinearMap.snd ℚ ℚ ℚ, fun i x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    change y ∈ (if i ≤ 0 then ⊤ else if i ≤ 1 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
      else ⊥ : Submodule ℚ (ℚ × ℚ)) at hy
    change y.2 ∈ (if i ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ)
    by_cases h0 : i ≤ 0
    · rw [if_pos h0]; exact trivial
    · rw [if_neg h0]
      rw [if_neg h0] at hy
      by_cases h1 : i ≤ 1
      · rw [if_pos h1] at hy
        exact (Submodule.mem_bot ℚ).2 hy
      · rw [if_neg h1] at hy
        have hy0 : y = 0 := (Submodule.mem_bot ℚ (M := ℚ × ℚ)).1 hy
        exact (Submodule.mem_bot ℚ).2 (by rw [hy0]; rfl)⟩

/-- Non-instance: the identity from the jump at `0` to the jump at `1` is a bijective morphism of
`Fil_K` that is not strict (`f(Fil¹) = 0 ≠ ℚ = f(D₁) ∩ Fil¹`).
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem not_isStrict_jumpId :
    Function.Bijective jumpId.hom ∧ ¬ FilteredVectCat.IsStrict jumpId := by
  refine ⟨Function.bijective_id, fun h => ?_⟩
  have h2 : (1 : ℚ) ∈ LinearMap.range jumpId.hom ⊓ (jump 1).fil 1 :=
    ⟨⟨(1 : ℚ), rfl⟩, show (1 : ℚ) ∈ (if (1 : ℤ) ≤ 1 then ⊤ else ⊥ : Submodule ℚ ℚ) by
      simp only [Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩
  rw [← h 1] at h2
  obtain ⟨y, hy, hy1⟩ := h2
  have e1 : @Eq ℚ y 1 := hy1
  have hy' : (show ℚ from y) ∈ (if (1 : ℤ) ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ) := hy
  rw [if_neg (by norm_num)] at hy'
  exact one_ne_zero (e1.symm.trans ((Submodule.mem_bot ℚ).1 hy'))

/-- Non-instance: `jump 0 → jump 1 → jump 0` (identity, then zero) is exact on underlying spaces
but not exact in `Fil_K`. Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem not_isStrictExact_jumpId :
    Function.Exact jumpId.hom jumpZero.hom ∧ ¬ FilteredVectCat.IsStrictExact jumpId jumpZero :=
  ⟨fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩, fun h => not_isStrict_jumpId.2 h.2.1⟩

/-- Characterisation: the identity of a filtered space is strict.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem id_isStrict {K : Type u} [Field K] (D : FilteredVectCat K) :
    FilteredVectCat.IsStrict (𝟙 D) := fun i => by
  rw [show (𝟙 D : D ⟶ D).hom = LinearMap.id from rfl, Submodule.map_id, LinearMap.range_id,
    top_inf_eq]

/-- Instance: the quotient `hodgeFlag → D / Fil¹ D` is strict (a nonzero, non-identity strict map).
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem isStrict_hodgeFlagQuot : FilteredVectCat.IsStrict hodgeFlagQuot := fun i => by
  ext y
  change y ∈ Submodule.map (LinearMap.snd ℚ ℚ ℚ) (if i ≤ 0 then ⊤ else
      if i ≤ 1 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else ⊥ : Submodule ℚ (ℚ × ℚ)) ↔
    y ∈ LinearMap.range (LinearMap.snd ℚ ℚ ℚ) ⊓ (if i ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ)
  split_ifs with h0 h1
  · exact ⟨fun _ => ⟨⟨(0, y), rfl⟩, trivial⟩, fun _ => ⟨(0, y), trivial, rfl⟩⟩
  · refine ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hxy⟩, ?_⟩, fun ⟨_, hy⟩ => ⟨0, zero_mem _, ?_⟩⟩
    · rw [← hxy]; exact (Submodule.mem_bot ℚ).2 (LinearMap.mem_ker.1 hx)
    · rw [map_zero, (Submodule.mem_bot ℚ).1 hy]
  · refine ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hxy⟩, ?_⟩, fun ⟨_, hy⟩ => ⟨0, zero_mem _, ?_⟩⟩
    · rw [← hxy, (Submodule.mem_bot ℚ (M := ℚ × ℚ)).1 hx, map_zero]; exact zero_mem _
    · rw [map_zero, (Submodule.mem_bot ℚ).1 hy]

/-- The inclusion `ℚ → ℚ²`, `x ↦ (x, 0)`, from the jump at `1` onto `Fil¹ hodgeFlag`. -/
def jumpOneInl : jump 1 ⟶ hodgeFlag :=
  ⟨LinearMap.inl ℚ ℚ ℚ, fun i y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    change (show ℚ from x) ∈ (if i ≤ 1 then ⊤ else ⊥ : Submodule ℚ ℚ) at hx
    change LinearMap.inl ℚ ℚ ℚ x ∈ (if i ≤ 0 then ⊤ else
      if i ≤ 1 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else ⊥ : Submodule ℚ (ℚ × ℚ))
    by_cases h0 : i ≤ 0
    · rw [if_pos h0]; exact trivial
    rw [if_neg h0]
    by_cases h1 : i ≤ 1
    · rw [if_pos h1]
      exact LinearMap.mem_ker.2 (show LinearMap.snd ℚ ℚ ℚ (LinearMap.inl ℚ ℚ ℚ x) = 0 from rfl)
    rw [if_neg h1] at hx ⊢
    have hx0 : (show ℚ from x) = 0 := (Submodule.mem_bot ℚ).1 hx
    exact (Submodule.mem_bot ℚ).2 (by rw [hx0, map_zero])⟩

/-- Instance: the split sequence `ℚ × 0 → hodgeFlag → D / Fil¹ D` (`Fil¹ ↪ D ↠ D / Fil¹`) is
exact in `Fil_K`. Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem isStrictExact_jumpOneInl : FilteredVectCat.IsStrictExact jumpOneInl hodgeFlagQuot := by
  refine ⟨?_, fun i => ?_, isStrict_hodgeFlagQuot⟩
  · exact Function.Exact.inl_snd (R := ℚ) (M := ℚ) (N := ℚ)
  ext y
  change y ∈ Submodule.map (LinearMap.inl ℚ ℚ ℚ) (if i ≤ 1 then ⊤ else ⊥ : Submodule ℚ ℚ) ↔
    y ∈ LinearMap.range (LinearMap.inl ℚ ℚ ℚ) ⊓ (if i ≤ 0 then ⊤ else
      if i ≤ 1 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else ⊥ : Submodule ℚ (ℚ × ℚ))
  by_cases h1 : i ≤ 1
  · rw [if_pos h1]
    have hr : ∀ y ∈ LinearMap.range (LinearMap.inl ℚ ℚ ℚ), y ∈ (if i ≤ 0 then ⊤ else
        if i ≤ 1 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else ⊥ : Submodule ℚ (ℚ × ℚ)) := by
      rintro _ ⟨x, rfl⟩
      by_cases h0 : i ≤ 0
      · rw [if_pos h0]; exact trivial
      rw [if_neg h0, if_pos h1]
      exact LinearMap.mem_ker.2 (show LinearMap.snd ℚ ℚ ℚ (LinearMap.inl ℚ ℚ ℚ x) = 0 from rfl)
    exact ⟨fun ⟨x, _, hxy⟩ => ⟨⟨x, hxy⟩, hr y ⟨x, hxy⟩⟩, fun ⟨⟨x, hxy⟩, _⟩ => ⟨x, trivial, hxy⟩⟩
  · rw [if_neg h1, if_neg (by omega : ¬ i ≤ 0), if_neg h1]
    refine ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hxy⟩, ?_⟩, fun ⟨_, hy⟩ => ⟨0, zero_mem _, ?_⟩⟩
    · rw [← hxy, (Submodule.mem_bot ℚ).1 hx, map_zero]; exact zero_mem _
    · rw [map_zero, (Submodule.mem_bot ℚ (M := ℚ × ℚ)).1 hy]

/-- Non-instance: the identity `ℚ → ℚ` is not a morphism from the jump at `1` to the jump at `0`
(it sends `Fil¹ = ℚ` outside `Fil¹ = 0`).
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem not_exists_hom_jumpOne_jumpZero_id : ¬ ∃ f : jump 1 ⟶ jump 0, f.hom = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h1 : (1 : ℚ) ∈ (jump 1).fil 1 :=
    show (1 : ℚ) ∈ (if (1 : ℤ) ≤ 1 then ⊤ else ⊥ : Submodule ℚ ℚ) by
      simp only [Std.le_refl, ↓reduceIte, Submodule.mem_top]
  have h := f.map_fil 1 (Submodule.mem_map_of_mem h1)
  rw [hf] at h
  change (1 : ℚ) ∈ (if (1 : ℤ) ≤ 0 then ⊤ else ⊥ : Submodule ℚ ℚ) at h
  rw [if_neg (by norm_num)] at h
  exact one_ne_zero ((Submodule.mem_bot ℚ).1 h)

/-- Agreement: `FilteredVectCat.IsStrict` is `FilteredPhiNModule.IsStrict`
(nt-def-strictly-compatible-with-filtrations, Fontaine §4.3.3) on the underlying filtrations.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem isStrict_iff_filteredPhiNModule_isStrict {K : Type u} [Field K]
    {D₁ D₂ : FilteredVectCat K} (f : D₁ ⟶ D₂) :
    FilteredVectCat.IsStrict f ↔ FilteredPhiNModule.IsStrict D₁.fil D₂.fil f.hom :=
  Iff.rfl

end Filtered

section Graded

variable {K : Type u} [Field K]

/-- `Grad_K` is preadditive, hom-wise (Mathlib has no `Preadditive` instance on
`GradedObject`). -/
@[instance_reducible] def gradedVectCatPreadditive : Preadditive (GradedVectCat K) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

attribute [local instance] gradedVectCatPreadditive

/-- `Grad_K` has finite products, transported from `Discrete ℤ ⥤ ModuleCat K`. -/
theorem gradedVectCat_hasFiniteProducts : Limits.HasFiniteProducts (GradedVectCat K) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence
    (piEquivalenceFunctorDiscrete ℤ (ModuleCat.{u} K)).functor⟩

attribute [local instance] gradedVectCat_hasFiniteProducts

/-- Characterisation: `Grad_K` is abelian, transported along `Grad_K ≌ (Discrete ℤ ⥤ ModuleCat K)`.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem nonempty_abelian_gradedVectCat : Nonempty (Abelian (GradedVectCat K)) :=
  ⟨abelianOfEquivalence (piEquivalenceFunctorDiscrete ℤ (ModuleCat.{u} K)).functor⟩

/-- The line `K` placed in degree `-1`, zero in every other degree. -/
def gradedLine (K : Type u) [Field K] : GradedVectCat K :=
  fun i => if i = -1 then ModuleCat.of K K else ModuleCat.of K PUnit

/-- Instance: a non-degenerate object of `Grad_K`, nonzero exactly in the negative degree `-1`.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
theorem isZero_gradedLine_iff (i : ℤ) : Limits.IsZero (gradedLine K i) ↔ i ≠ -1 := by
  unfold gradedLine
  split_ifs with h
  · simp only [h, ne_eq, not_true_eq_false, iff_false, ModuleCat.isZero_iff_subsingleton]
    exact fun hs => zero_ne_one (hs.elim (0 : K) 1)
  · exact ⟨fun _ => h, fun _ => ModuleCat.isZero_of_subsingleton _⟩

end Graded

section Periods

/-- The generator clause: a period `d(v)` of a
`B`-admissible representation lies in `B_alg`.
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem period_mem_algPeriods {E : Type u} {G B : Type*} [Field E] [Group G] [CommRing B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] (V : Type u) [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (ρ : Representation E G V)
    (hρ : ρ.IsPeriodAdmissible B) (d : V →ₗ[E] B) (hd : ∀ g v, d (ρ g v) = g • d v) (v : V) :
    d v ∈ Representation.algPeriods E G B :=
  Subring.subset_closure ⟨V, _, _, inferInstance, ρ, d, hρ, hd, v, rfl⟩

/-- Helper (the generator clause): a period `d(v)` of a Hodge–Tate
representation lies in `C_HT`.
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem period_mem_hodgeTatePeriods (p : ℕ) [Fact p.Prime] {K Kbar C : Type*} [Field K]
    [Field Kbar] [Algebra K Kbar] [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
    [SMulCommClass Gal(Kbar/K) ℚ_[p] C] (V : Type) [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V)
    (hρ : ∑ᶠ i, ρ.hodgeTateNumber C i = finrank ℚ_[p] V) (d : V →ₗ[ℚ_[p]] C)
    (hd : ∀ g v, d (ρ g v) = g • d v) (v : V) :
    d v ∈ Representation.hodgeTatePeriods p K Kbar C :=
  Subring.subset_closure ⟨V, _, _, inferInstance, ρ, d, hρ, hd, v, rfl⟩

/-- The elements of `Subring.closure s` lie in finite-dimensional `G`-stable subspaces
when those of `s` do (the `G`-finite elements form a subring). -/
theorem gFinite_of_mem_closure {E : Type u} {G B : Type*} [Field E] [Group G] [CommRing B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] (s : Set B)
    (hs : ∀ b ∈ s, ∃ W : Submodule E B, FiniteDimensional E W ∧ b ∈ W ∧
      ∀ g : G, ∀ w ∈ W, g • w ∈ W) (b : B) (hb : b ∈ Subring.closure s) :
    ∃ W : Submodule E B, FiniteDimensional E W ∧ b ∈ W ∧ ∀ g : G, ∀ w ∈ W, g • w ∈ W := by
  induction hb using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => exact ⟨⊥, inferInstance, zero_mem _, fun _ w hw => by
      rw [(Submodule.mem_bot E).1 hw, smul_zero]; exact zero_mem _⟩
  | one => exact ⟨E ∙ 1, inferInstance, Submodule.mem_span_singleton_self 1, fun g w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [smul_comm, smul_one]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)⟩
  | add x y _ _ hx hy =>
    obtain ⟨W₁, h₁, hx, s₁⟩ := hx
    obtain ⟨W₂, h₂, hy, s₂⟩ := hy
    refine ⟨W₁ ⊔ W₂, inferInstance, add_mem (Submodule.mem_sup_left hx)
      (Submodule.mem_sup_right hy), fun g w hw => ?_⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hw
    rw [smul_add]
    exact add_mem (Submodule.mem_sup_left (s₁ g a ha)) (Submodule.mem_sup_right (s₂ g c hc))
  | neg x _ hx =>
    obtain ⟨W, h, hx, s⟩ := hx
    exact ⟨W, h, neg_mem hx, s⟩
  | mul x y _ _ hx hy =>
    obtain ⟨W₁, h₁, hx, s₁⟩ := hx
    obtain ⟨W₂, h₂, hy, s₂⟩ := hy
    refine ⟨W₁ * W₂, (Submodule.fg_iff_finiteDimensional _).1
      (((Submodule.fg_iff_finiteDimensional _).2 h₁).mul
        ((Submodule.fg_iff_finiteDimensional _).2 h₂)),
      Submodule.mul_mem_mul hx hy, fun g w hw => ?_⟩
    refine Submodule.mul_induction_on (C := fun w => g • w ∈ W₁ * W₂) hw
      (fun a ha c hc => ?_) fun a c ha hc => ?_
    · rw [smul_mul']; exact Submodule.mul_mem_mul (s₁ g a ha) (s₂ g c hc)
    · rw [smul_add]; exact add_mem ha hc

/-- Characterisation (upper bound): every element of `B_alg` is `G`-finite, i.e. lies in a
finite-dimensional `G`-stable `E`-subspace of `B` (false for `B_alg := B` in general).
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem algPeriods_le_finite {E : Type u} {G B : Type*} [Field E] [Group G] [CommRing B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] (b : B)
    (hb : b ∈ Representation.algPeriods E G B) :
    ∃ W : Submodule E B, FiniteDimensional E W ∧ b ∈ W ∧ ∀ g : G, ∀ w ∈ W, g • w ∈ W :=
  gFinite_of_mem_closure _ (fun _ hb => by
    obtain ⟨_, _, _, _, ρ, d, _, hd, hb⟩ := hb
    exact ⟨LinearMap.range d, LinearMap.finiteDimensional_range d, hb,
      fun g w ⟨v, hv⟩ => hv ▸ ⟨ρ g v, hd g v⟩⟩) b hb

/-- Characterisation (upper bound): every element of `C_HT` is `Gal(K̄/K)`-finite, i.e. lies in a
finite-dimensional `Gal(K̄/K)`-stable `ℚ_p`-subspace of `C` (false for `C_HT := C` in general).
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem hodgeTatePeriods_le_finite (p : ℕ) [Fact p.Prime] {K Kbar C : Type*} [Field K]
    [Field Kbar] [Algebra K Kbar] [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
    [SMulCommClass Gal(Kbar/K) ℚ_[p] C] (c : C)
    (hc : c ∈ Representation.hodgeTatePeriods p K Kbar C) :
    ∃ W : Submodule ℚ_[p] C, FiniteDimensional ℚ_[p] W ∧ c ∈ W ∧
      ∀ g : Gal(Kbar/K), ∀ w ∈ W, g • w ∈ W :=
  gFinite_of_mem_closure _ (fun _ hb => by
    obtain ⟨_, _, _, _, ρ, d, _, hd, hb⟩ := hb
    exact ⟨LinearMap.range d, LinearMap.finiteDimensional_range d, hb,
      fun g w ⟨v, hv⟩ => hv ▸ ⟨ρ g v, hd g v⟩⟩) c hc

/-- Characterisation: `B^G ⊆ B_alg`; an invariant `b` is the period `1 ↦ b` of the trivial line,
which is `B`-admissible.
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem invariants_le_algPeriods {E : Type u} {G B : Type*} [Field E] [Group G] [CommRing B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] (b : B)
    (hb : ∀ g : G, g • b = b) : b ∈ Representation.algPeriods E G B :=
  Subring.subset_closure ⟨E, _, _, inferInstance, Representation.trivial E G E,
    LinearMap.toSpanSingleton E B b, Representation.isPeriodAdmissible_trivial B,
    fun g v => by
      rw [Representation.trivial_apply, LinearMap.toSpanSingleton_apply, smul_comm, hb],
    1, by rw [LinearMap.toSpanSingleton_apply, one_smul]⟩

/-- `i ⊗ i ∈ ℂ ⊗_ℝ ℂ` is `Gal(ℂ/ℝ)`-invariant (`g(i) = ±i`). -/
theorem apply_I_tmul_apply_I (g : ℂ ≃ₐ[ℝ] ℂ) :
    g Complex.I ⊗ₜ[ℝ] g Complex.I = Complex.I ⊗ₜ[ℝ] Complex.I := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h | h
  · have : g Complex.I = Complex.I := AlgHom.congr_fun h Complex.I
    rw [this]
  · have : g Complex.I = -Complex.I := (AlgHom.congr_fun h Complex.I).trans Complex.conj_I
    rw [this, neg_tmul, tmul_neg, neg_neg]

/-- The `ℝ`-representation `ℂ` of `Gal(ℂ/ℝ)` is `ℂ`-admissible. `α` is injective
(`PeriodSanity.injective_periodComparison_of_field`); it is surjective because the invariants
`1 ⊗ 1` and `i ⊗ i` span `ℂ ⊗_ℝ ℂ` over `ℂ` (so `dim_ℝ (ℂ ⊗_ℝ ℂ)^G = 2`). -/
theorem isPeriodAdmissible_complex :
    (Representation.ofDistribMulAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ).IsPeriodAdmissible ℂ := by
  refine ⟨PeriodSanity.injective_periodComparison_of_field ℂ _, ?_⟩
  let ρ := Representation.ofDistribMulAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ
  have inv : ∀ (x y : ℂ), (∀ g : ℂ ≃ₐ[ℝ] ℂ, g x ⊗ₜ[ℝ] g y = x ⊗ₜ[ℝ] y) →
      x ⊗ₜ[ℝ] y ∈ LinearMap.range (Representation.periodComparison ℂ ρ) := fun x y h =>
    ⟨1 ⊗ₜ ⟨x ⊗ₜ y, fun g => h g⟩, by
      rw [Representation.periodComparison, LinearMap.liftBaseChange_tmul, one_smul]; rfl⟩
  have h1 := inv 1 1 fun g => by rw [map_one]
  have hI := inv _ _ apply_I_tmul_apply_I
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro t -
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a v =>
    have key : a ⊗ₜ[ℝ] v = (a * v.re) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) +
        (-(a * v.im * Complex.I)) • (Complex.I ⊗ₜ[ℝ] Complex.I) := by
      rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, neg_mul, mul_assoc,
        Complex.I_mul_I, mul_neg_one, neg_neg, mul_comm a, mul_comm a, ← Complex.real_smul,
        ← Complex.real_smul, smul_tmul, smul_tmul, ← tmul_add, Complex.real_smul,
        Complex.real_smul, mul_one, Complex.re_add_im]
    rw [key]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hI)
  | add x y hx hy => exact add_mem hx hy

/-- Instance: `i ∈ ℂ_alg` for `E = ℝ`, `G = Gal(ℂ/ℝ)`, `B = ℂ`, while `i ∉ ℂ^G = ℝ`. `i` is the
period `d(i)` of the `ℂ`-admissible `V = ℂ` (Galois action), `d = id`. So `B_alg ≠ B^G`.
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem I_mem_algPeriods : Complex.I ∈ Representation.algPeriods ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ :=
  period_mem_algPeriods ℂ (Representation.ofDistribMulAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
    isPeriodAdmissible_complex LinearMap.id (fun _ _ => rfl) Complex.I

/-- Degenerate: for a trivial group `G`, `B_alg = B` (every element is invariant, so lies in
`B^G ⊆ B_alg`). Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem algPeriods_eq_top_of_subsingleton {E : Type u} {G B : Type*} [Field E] [Group G]
    [CommRing B] [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] [Subsingleton G] :
    Representation.algPeriods E G B = ⊤ :=
  eq_top_iff.2 fun b _ => invariants_le_algPeriods b fun g => by
    rw [Subsingleton.elim g 1, one_smul]

/-- The trivial line `ℚ_p` has `h_0 = 1`: `(C ⊗ ℚ_p)^{G_K} = C^{G_K}` is a line over
`C^{G_K}`. -/
theorem hodgeTateNumber_trivial_zero (p : ℕ) [Fact p.Prime] {K Kbar C : Type*} [Field K]
    [Field Kbar] [Algebra K Kbar] [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
    [SMulCommClass Gal(Kbar/K) ℚ_[p] C] :
    (Representation.trivial ℚ_[p] Gal(Kbar/K) ℚ_[p]).hodgeTateNumber C 0 = 1 := by
  let F := FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)
  let e : C ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) ≃ₗ[ℚ_[p]] C :=
    (TensorProduct.congr (LinearEquiv.refl ℚ_[p] C) (TensorProduct.lid ℚ_[p] ℚ_[p])).trans
      (TensorProduct.rid ℚ_[p] C)
  have he : ∀ (g : Gal(Kbar/K)) (x : C ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p])),
      e ((Representation.ofDistribMulAction ℚ_[p] Gal(Kbar/K) C).tprod
        ((Representation.trivial ℚ_[p] Gal(Kbar/K) ℚ_[p]).tprod
          (Representation.ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ (-0 : ℤ))))
          g x) = g • e x := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul c t =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, smul_zero]
      | tmul a b =>
        simp only [e, Representation.ofPadicCharacter, neg_zero, MonoidHom.zpow_apply, zpow_ofNat,
          pow_zero, Units.val_one, PadicInt.coe_one, one_smul, Representation.tprod_apply,
          Representation.isTrivial_def, MonoidHom.coe_mk, OneHom.coe_mk, map_id, map_tmul,
          Representation.ofDistribMulAction_apply_apply, LinearMap.id_coe, id_eq,
          LinearEquiv.trans_apply, congr_tmul, LinearEquiv.refl_apply, lid_tmul, smul_eq_mul,
          rid_tmul, smul_comm]
      | add s t hs ht => simp only [tmul_add, map_add, hs, ht, smul_add]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  have hsymm : ∀ c : C, e.symm c = c ⊗ₜ ((1 : ℚ_[p]) ⊗ₜ (1 : ℚ_[p])) := fun c => by
    simp only [e, LinearEquiv.trans_symm, LinearEquiv.trans_apply, rid_symm_apply, congr_symm_tmul,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply, lid_symm_apply]
  unfold Representation.hodgeTateNumber Representation.hodgeTateGraded
  set P := Representation.periodModule C ((Representation.trivial ℚ_[p] Gal(Kbar/K) ℚ_[p]).tprod
    (Representation.ofPadicCharacter (cyclotomicCharacter.galHom p K Kbar ^ (-0 : ℤ))))
  have hP : ∀ x, x ∈ P ↔ e x ∈ F := fun x =>
    ⟨fun hx g => by rw [← he, hx g], fun hx g => e.injective (by rw [he]; exact hx g)⟩
  have hv : (1 : C) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])) ∈ P :=
    (hP _).2 (by rw [← hsymm, e.apply_symm_apply]; exact one_mem F)
  let L : F ≃ₗ[F] P :=
    { toFun := fun c => c • ⟨_, hv⟩
      map_add' := fun c d => add_smul c d _
      map_smul' := fun c d => mul_smul c d _
      invFun := fun w => ⟨e w, (hP w).1 w.2⟩
      left_inv := fun c => Subtype.ext (by
        change e ((c : C) • ((1 : C) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p])))) = c
        rw [smul_tmul', smul_eq_mul, mul_one, ← hsymm, e.apply_symm_apply])
      right_inv := fun w => Subtype.ext (by
        change (e w : C) • ((1 : C) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (1 : ℚ_[p]))) = w
        rw [smul_tmul', smul_eq_mul, mul_one, ← hsymm, e.symm_apply_apply]) }
  rw [← L.finrank_eq, Module.finrank_self]

/-- Characterisation (lower bound): `C^{G_K} ⊆ C_HT` when `C(i)^{G_K} = 0` for `i ≠ 0` (Tate,
taken as a hypothesis: the trivial line has `hᵢ = 0` for `i ≠ 0`). The trivial line is then
Hodge–Tate (`Σ hᵢ = h₀ = 1`), and an invariant `c` is its period `1 ↦ c`.
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem invariants_le_hodgeTatePeriods (p : ℕ) [Fact p.Prime] {K Kbar C : Type*} [Field K]
    [Field Kbar] [Algebra K Kbar] [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
    [SMulCommClass Gal(Kbar/K) ℚ_[p] C]
    (hT : ∀ i ≠ 0, (Representation.trivial ℚ_[p] Gal(Kbar/K) ℚ_[p]).hodgeTateNumber C i = 0)
    (c : C) (hc : ∀ g : Gal(Kbar/K), g • c = c) :
    c ∈ Representation.hodgeTatePeriods p K Kbar C :=
  Subring.subset_closure ⟨ℚ_[p], _, _, inferInstance,
    Representation.trivial ℚ_[p] Gal(Kbar/K) ℚ_[p], LinearMap.toSpanSingleton ℚ_[p] C c,
    by rw [finsum_eq_single _ 0 hT, hodgeTateNumber_trivial_zero, Module.finrank_self],
    fun g v => by
      rw [Representation.trivial_apply, LinearMap.toSpanSingleton_apply, smul_comm, hc],
    1, by rw [LinearMap.toSpanSingleton_apply, one_smul]⟩

/-- For the trivial group `Gal(ℚ_p/ℚ_p)` and `C = ℚ_p`, a nonzero `V` has `hᵢ ≠ 0` for
every `i`, since `(C ⊗ V(-i))^G` is all of `C ⊗ V(-i)`. -/
theorem hodgeTateNumber_trivialGal_ne_zero (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] [Nontrivial V]
    (ρ : Representation ℚ_[p] Gal(ℚ_[p]/ℚ_[p]) V) (i : ℤ) :
    ρ.hodgeTateNumber ℚ_[p] i ≠ 0 := by
  let F := FixedPoints.subalgebra ℚ_[p] ℚ_[p] Gal(ℚ_[p]/ℚ_[p])
  let W := ℚ_[p] ⊗[ℚ_[p]] (V ⊗[ℚ_[p]] ℚ_[p])
  let P := ρ.hodgeTateGraded ℚ_[p] (-i)
  have hP : P = ⊤ := eq_top_iff.2 fun x _ g => by
    rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
  have : IsTorsionFree F W := .trans_faithfulSMul F ℚ_[p] W
  have : Module.Finite ℚ_[p] P :=
    Module.Finite.of_injective (P.subtype.restrictScalars ℚ_[p]) Subtype.val_injective
  have : Module.Finite F P := Module.Finite.of_restrictScalars_finite ℚ_[p] F P
  have : Nontrivial W :=
    ((TensorProduct.lid ℚ_[p] _).trans (TensorProduct.rid ℚ_[p] V)).toEquiv.nontrivial
  have : Nontrivial P := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact ⟨⟨w, hP ▸ Submodule.mem_top⟩, 0, fun h => hw (congrArg Subtype.val h)⟩
  exact (Module.finrank_pos (R := F) (M := P)).ne'

/-- Degenerate: for the trivial Galois group `Gal(ℚ_p/ℚ_p)` and `C = ℚ_p`, `C_HT = ⊥`. Every
`hᵢ` of a nonzero `V` is nonzero, so `Σᶠ hᵢ` has infinite support and equals `0 ≠ dim V`: only
`V = 0` is Hodge–Tate (`B_HT` is not regular here), and its only period is `0`.
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
theorem hodgeTatePeriods_trivialGal_eq_bot (p : ℕ) [Fact p.Prime] :
    Representation.hodgeTatePeriods p ℚ_[p] ℚ_[p] ℚ_[p] = ⊥ := by
  refine eq_bot_iff.2 (Subring.closure_le.2 ?_)
  rintro _ ⟨V, _, _, _, ρ, d, hρ, -, v, rfl⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim v 0, map_zero]
    exact zero_mem _
  · rw [finsum_of_infinite_support (Set.infinite_univ.mono fun i _ =>
      hodgeTateNumber_trivialGal_ne_zero p V ρ i)] at hρ
    exact absurd hρ.symm Module.finrank_pos.ne'

end Periods

end SemilinearSanity
