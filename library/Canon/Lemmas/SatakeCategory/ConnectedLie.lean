/-
Comodules of a connected affine group scheme through its Lie algebra, and Chevalley's theorem.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Lie.TensorSemisimple
import Canon.Lemmas.SatakeCategory.FiniteTypeSubgroup

/-!
# Chevalley's theorem for comodules

Let `H` be a commutative Hopf algebra without idempotents other than `0` and `1` over an
algebraically closed field of characteristic zero. A subspace of a comodule is a subcomodule as
soon as it is stable under the Lie algebra of an affine algebraic quotient through which the
comodule factors, because distributions at the unit separate functions. With the Lie algebra form
of Chevalley's theorem this makes the tensor product of two simple comodules semisimple.

## Main results

* `SatakeCategory.act_mem_of_lieStable`: stability under the Lie algebra gives a subcomodule.
* `SatakeCategory.isSemisimpleObject_tensor_of_simple`: Chevalley's theorem.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra CategoryTheory WithConv HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {K : Type v} [CommRing K] [HopfAlgebra k K] {f : K →ₐc[k] H} {p : H →ₗ[k] K}

/-- Functionals on the small Hopf algebra act on a comodule with coefficients in it
multiplicatively. -/
theorem act_comp_retraction_convMul (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) (φ ψ : WithConv (K →ₗ[k] k)) :
    FDComod.act ((φ * ψ).ofConv ∘ₗ p) M =
      FDComod.act (φ.ofConv ∘ₗ p) M ∘ₗ FDComod.act (ψ.ofConv ∘ₗ p) M := by
  rw [FDComod.act_comp_act]
  refine LinearMap.ext fun v => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1
    fun ξ => ?_)
  rw [map_sub, FDComod.apply_act, FDComod.apply_act, sub_eq_zero]
  obtain ⟨y, hy⟩ := hM _ (FDComod.coeffMap_mem_coeffSpan M ξ v)
  rw [← hy]
  simp only [LinearMap.comp_apply, hp]
  have hΔ : comul (R := k) (f y) =
      TensorProduct.map (f : K →ₗ[k] H) (f : K →ₗ[k] H) (comul y) :=
    (CoalgHomClass.map_comp_comul_apply f y).symm
  rw [LinearMap.convMul_apply, hΔ]
  generalize comul (R := k) y = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [hp]

/-- The unit functional of the small Hopf algebra acts as the identity. -/
theorem act_comp_retraction_one (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) :
    FDComod.act ((1 : WithConv (K →ₗ[k] k)).ofConv ∘ₗ p) M = LinearMap.id := by
  refine LinearMap.ext fun v => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1
    fun ξ => ?_)
  rw [map_sub, FDComod.apply_act, LinearMap.id_apply, ← FDComod.counit_coeffMap M, sub_eq_zero]
  obtain ⟨y, hy⟩ := hM _ (FDComod.coeffMap_mem_coeffSpan M ξ v)
  rw [← hy, LinearMap.comp_apply, hp, CoalgHomClass.counit_comp_apply]
  rfl

variable (k) in
/-- The action of functionals on the small Hopf algebra on a comodule with coefficients in it. -/
def retractionAct (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) :
    WithConv (K →ₗ[k] k) →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap
    { toFun := fun φ => FDComod.act (φ.ofConv ∘ₗ p) M
      map_add' := fun φ ψ => by
        rw [WithConv.ofConv_add, LinearMap.add_comp, FDComod.act_add]
      map_smul' := fun c φ => by
        rw [WithConv.ofConv_smul, LinearMap.smul_comp]
        refine LinearMap.ext fun v => ?_
        simp [FDComod.act_apply, LinearMap.lTensor_smul] }
    (act_comp_retraction_one hp M hM) (act_comp_retraction_convMul hp M hM)

/-- The value of `retractionAct`. -/
theorem retractionAct_apply (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) (φ : WithConv (K →ₗ[k] k)) :
    retractionAct k hp M hM φ = FDComod.act (φ.ofConv ∘ₗ p) M :=
  rfl

variable (k) in
/-- The Lie algebra of the small Hopf algebra acting on a comodule. -/
def lieAct (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) :
    PointDerivation k K →ₗ⁅k⁆ Module.End k M :=
  (retractionAct k hp M hM).toLieHom.comp (PointDerivation.toConvLieHom k K)

/-- The value of `lieAct`. -/
theorem lieAct_apply (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) (ξ : PointDerivation k K) :
    lieAct k hp M hM ξ = FDComod.act (PointDerivation.toForm k K ξ ∘ₗ p) M :=
  rfl

variable [CharZero k] [IsAlgClosed k]

/-- A subspace stable under the Lie algebra is stable under every functional, that is, it is a
subcomodule. -/
theorem act_mem_of_lieStable [Algebra.FiniteType k K] [ConnectedSpace (PrimeSpectrum K)]
    (hp : ∀ y, p (f y) = y) (M : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x) {S : Submodule k M}
    (hS : ∀ ξ, ∀ v ∈ S, lieAct k hp M hM ξ v ∈ S) (φ : H →ₗ[k] k) :
    ∀ v ∈ S, FDComod.act φ M v ∈ S := by
  let B : Subalgebra k (Module.End k M) :=
    { carrier := {e | ∀ v ∈ S, e v ∈ S}
      mul_mem' := fun {a b} ha hb v hv => ha _ (hb v hv)
      one_mem' := fun v hv => hv
      add_mem' := fun {a b} ha hb v hv => S.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => S.zero_mem
      algebraMap_mem' := fun c v hv => by
        rw [Module.algebraMap_end_apply]
        exact S.smul_mem c hv }
  have hdist : ∀ u, retractionAct k hp M hM (distribution k K u) ∈ B := by
    intro u
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k K) with
    | hr r => rw [AlgHom.commutes, AlgHom.commutes]; exact B.algebraMap_mem r
    | hι ξ => rw [distribution_ι]; exact hS ξ
    | hmul x y hx hy => rw [map_mul, map_mul]; exact B.mul_mem hx hy
    | hadd x y hx hy => rw [map_add, map_add]; exact B.add_mem hx hy
  intro v hv
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro χ hχ
  obtain ⟨y, hy⟩ := hM _ (FDComod.coeffMap_mem_coeffSpan M χ v)
  have hy0 : y = 0 := eq_zero_of_forall_distribution_eq_zero (k := k) fun u => by
    have h := (Submodule.mem_dualAnnihilator χ).1 hχ _ (hdist u v hv)
    rw [retractionAct_apply, FDComod.apply_act, ← hy, LinearMap.comp_apply, hp] at h
    exact h
  rw [FDComod.apply_act, ← hy, hy0, map_zero, map_zero]

omit [CharZero k] [IsAlgClosed k] in
/-- A point derivation acts on a tensor product by the Leibniz rule. -/
theorem lieAct_tensor (hp : ∀ y, p (f y) = y) (M N : FDComod k H)
    (hM : ∀ x ∈ FDComod.coeffSpan M, ∃ y, f y = x)
    (hN : ∀ x ∈ FDComod.coeffSpan N, ∃ y, f y = x)
    (hMN : ∀ x ∈ FDComod.coeffSpan (FDComod.tensorObj M N), ∃ y, f y = x)
    (ξ : PointDerivation k K) (m : M) (n : N) :
    lieAct k hp (FDComod.tensorObj M N) hMN ξ (m ⊗ₜ[k] n) =
      lieAct k hp M hM ξ m ⊗ₜ[k] n + m ⊗ₜ[k] lieAct k hp N hN ξ n := by
  let a := Module.finBasis k M
  let b := Module.finBasis k N
  let c := fun i => FDComod.coordTensor a H i (M.coact m)
  let d := fun j => FDComod.coordTensor b H j (N.coact n)
  have hm : M.coact m = ∑ i, a i ⊗ₜ[k] c i := (FDComod.sum_basis_tmul_coordTensor a _).symm
  have hn : N.coact n = ∑ j, b j ⊗ₜ[k] d j := (FDComod.sum_basis_tmul_coordTensor b _).symm
  choose y hy using fun i => hM (c i) (FDComod.coeffMap_mem_coeffSpan M (a.coord i) m)
  choose z hz using fun j => hN (d j) (FDComod.coeffMap_mem_coeffSpan N (b.coord j) n)
  have hεy : ∀ i, counit (R := k) (c i) = counit (R := k) (y i) := fun i => by
    rw [← hy i, CoalgHomClass.counit_comp_apply]
  have hεz : ∀ j, counit (R := k) (d j) = counit (R := k) (z j) := fun j => by
    rw [← hz j, CoalgHomClass.counit_comp_apply]
  have hm' : m = ∑ i, counit (R := k) (c i) • a i := by
    conv_lhs => rw [← LinearMap.id_apply (R := k) m, ← FDComod.act_counit M]
    rw [FDComod.act_apply, hm]
    simp
  have hn' : n = ∑ j, counit (R := k) (d j) • b j := by
    conv_lhs => rw [← LinearMap.id_apply (R := k) n, ← FDComod.act_counit N]
    rw [FDComod.act_apply, hn]
    simp
  have hcd : ∀ i j, p (c i * d j) = y i * z j := fun i j => by
    rw [← hy i, ← hz j, ← map_mul, hp]
  have hpc : ∀ i, p (c i) = y i := fun i => by rw [← hy i, hp]
  have hpd : ∀ j, p (d j) = z j := fun j => by rw [← hz j, hp]
  set η := PointDerivation.toForm k K ξ
  have h1 : lieAct k hp M hM ξ m = ∑ i, η (y i) • a i := by
    change TensorProduct.rid k M ((η ∘ₗ p).lTensor M (M.coact m)) = _
    rw [hm]
    simp [hpc]
  have h2 : lieAct k hp N hN ξ n = ∑ j, η (z j) • b j := by
    change TensorProduct.rid k N ((η ∘ₗ p).lTensor N (N.coact n)) = _
    rw [hn]
    simp [hpd]
  have h3 : lieAct k hp (FDComod.tensorObj M N) hMN ξ (m ⊗ₜ[k] n) =
      ∑ i, ∑ j, η (y i * z j) • (a i ⊗ₜ[k] b j) := by
    change TensorProduct.rid k (M ⊗[k] N)
      ((η ∘ₗ p).lTensor (M ⊗[k] N) (FDComod.tensorCoact M N (m ⊗ₜ[k] n))) = _
    rw [FDComod.tensorCoact_tmul, hm, hn]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      FDComod.mulTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      TensorProduct.rid_tmul, hcd]
    exact Finset.sum_comm
  rw [h1, h2, h3]
  conv_rhs => rw [hm', hn']
  simp only [η, PointDerivation.toForm_mul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul, hεy, hεz]
  simp only [← TensorProduct.smul_tmul', smul_smul, Finset.smul_sum, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;>
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      module

/-- **Chevalley's theorem**: over a connected affine group scheme in characteristic zero the
tensor product of two simple comodules is act-semisimple. -/
theorem isActSemisimple_tensor_of_simple (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1)
    (V W : FDComod k H) [Simple V] [Simple W] :
    FDComod.IsActSemisimple (FDComod.tensorObj V W) := by
  obtain ⟨K, _, _, f, hf, _, hcoeff⟩ :=
    exists_finiteType_bialgHom (fun i : Fin 3 => ![V, W, FDComod.tensorObj V W] i)
  have hV : ∀ x ∈ FDComod.coeffSpan V, ∃ y, f y = x := hcoeff 0
  have hW : ∀ x ∈ FDComod.coeffSpan W, ∃ y, f y = x := hcoeff 1
  have hVW : ∀ x ∈ FDComod.coeffSpan (FDComod.tensorObj V W), ∃ y, f y = x := hcoeff 2
  obtain ⟨p, hp'⟩ := (f : K →ₗ[k] H).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hp : ∀ y, p (f y) = y := fun y => LinearMap.congr_fun hp' y
  have : Nontrivial K := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have := congrArg (counit (R := k)) h
    simp at this
  have : ConnectedSpace (PrimeSpectrum K) := by
    have : PreconnectedSpace (PrimeSpectrum K) := preconnectedSpace_iff_clopen.2 fun s hs => by
      obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
      rcases hH (f e) (he.map f) with h | h
      · left
        rw [hf (h.trans (map_zero f).symm), PrimeSpectrum.basicOpen_zero]
        rfl
      · right
        rw [hf (h.trans (map_one f).symm), PrimeSpectrum.basicOpen_one]
        rfl
    exact { toNonempty := inferInstance }
  let ρV := lieAct k hp V hV
  let ρW := lieAct k hp W hW
  let _ : LieRingModule (PointDerivation k K) V := LieRingModule.compLieHom V ρV
  let _ : LieModule k (PointDerivation k K) V := LieModule.compLieHom V ρV
  let _ : LieRingModule (PointDerivation k K) W := LieRingModule.compLieHom W ρW
  let _ : LieModule k (PointDerivation k K) W := LieModule.compLieHom W ρW
  have hlie : ∀ (ξ : PointDerivation k K) (t : V ⊗[k] W),
      ⁅ξ, t⁆ = lieAct k hp (FDComod.tensorObj V W) hVW ξ t := by
    intro ξ t
    induction t using TensorProduct.induction_on with
    | zero => rw [lie_zero, map_zero]
    | tmul v w =>
      rw [TensorProduct.LieModule.lie_tmul_right, lieAct_tensor hp V W hV hW hVW]
      rfl
    | add a b ha hb => rw [lie_add, ha, hb, map_add]
  have hirr : ∀ (X : FDComod k H) [Simple X] (hX : ∀ x ∈ FDComod.coeffSpan X, ∃ y, f y = x)
      (S : Submodule k X), (∀ ξ, ∀ v ∈ S, lieAct k hp X hX ξ v ∈ S) → S = ⊥ ∨ S = ⊤ :=
    fun X _ hX S hS => FDComod.eq_bot_or_eq_top_of_simple X S
      fun φ => act_mem_of_lieStable hp X hX hS φ
  have hnt : ∀ (X : FDComod k H) [Simple X], Nontrivial X := fun X _ =>
    Module.finrank_pos_iff.1 (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple X))
  have : LieModule.IsIrreducible k (PointDerivation k K) V := by
    have := hnt V
    refine .mk fun S hS => ?_
    rcases hirr V hV S.toSubmodule (fun ξ v hv => S.lie_mem hv) with h | h
    · exact absurd ((LieSubmodule.toSubmodule_eq_bot S).1 h) hS
    · exact (LieSubmodule.toSubmodule_eq_top S).1 h
  have : LieModule.IsIrreducible k (PointDerivation k K) W := by
    have := hnt W
    refine .mk fun S hS => ?_
    rcases hirr W hW S.toSubmodule (fun ξ v hv => S.lie_mem hv) with h | h
    · exact absurd ((LieSubmodule.toSubmodule_eq_bot S).1 h) hS
    · exact (LieSubmodule.toSubmodule_eq_top S).1 h
  intro S hS
  let S' : LieSubmodule k (PointDerivation k K) (V ⊗[k] W) :=
    { S with lie_mem := fun {ξ t} ht => by rw [hlie]; exact hS _ _ ht }
  obtain ⟨N', hN'⟩ := LieModule.exists_isCompl_lieSubmodule_tensor (k := k) S'
  refine ⟨N'.toSubmodule, LieSubmodule.isCompl_toSubmodule.2 hN', fun φ =>
    act_mem_of_lieStable hp (FDComod.tensorObj V W) hVW (fun ξ t ht => ?_) φ⟩
  rw [← hlie]
  exact N'.lie_mem ht

/-- **Chevalley's theorem**, categorical form. -/
theorem isSemisimpleObject_tensor_of_simple (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1)
    (V W : FDComod k H) [Simple V] [Simple W] :
    TensorCat.IsSemisimpleObject (FDComod.tensorObj V W) :=
  (isActSemisimple_tensor_of_simple hH V W).isSemisimpleObject

end SatakeCategory
