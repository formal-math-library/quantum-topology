/-
Coordinates on the big cell of a connected reductive group of a root datum.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.RegularRepresentation
import Canon.Lemmas.QuantumGroup.Classical.OrderedSpan
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.FiniteType

/-!
# Coordinates on `O(G)`

An element of the Lie algebra of nonzero weight gives a one-parameter subgroup, an algebra map
from `O(G)` to the polynomials, and the weights give an algebra map to the group algebra of the
lattice.  The convolution product of these maps sees the value of a function at every ordered
product of powers of such elements and of a polynomial in the coweights.

## Main results

* `ShortProofs.GoodLocus.exists_expHom`, `ShortProofs.GoodLocus.exists_torusHom`.
* `ShortProofs.GoodLocus.exists_cellHom`.
-/

noncomputable section

open TensorProduct WithConv QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization Polynomial

set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.GoodLocus

universe u v

variable {I : Type u} [Fintype I] {Λ : Type v} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The value of a product of functions. -/
theorem functional_mul (f g : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) :
    functional G (f * g) a = LinearMap.mul' ℂ ℂ
      (TensorProduct.map (functional G f) (functional G g) (Coalgebra.comul a)) :=
  Hopf.DualSubalgebra.val_mul f g a

/-- The value of a function at a product. -/
theorem mul'_map_comul (f : ClassicalFunctions G) (a b : G.envelopingAlgebra ℂ) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map (evalAt G a) (evalAt G b) (Coalgebra.comul f)) =
      functional G f (a * b) := by
  refine Eq.trans ?_ (Hopf.DualSubalgebra.tensor_comul
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f a b)
  have h : ∀ t : ClassicalFunctions G ⊗[ℂ] ClassicalFunctions G,
      LinearMap.mul' ℂ ℂ (TensorProduct.map (evalAt G a) (evalAt G b) t) =
        Hopf.DualSubalgebra.tensor (Hopf.FDRep.coeffSubalgebra (isGroupRep G)) t (a ⊗ₜ[ℂ] b) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show Hopf.DualSubalgebra.tensor (Hopf.FDRep.coeffSubalgebra (isGroupRep G)) 0 = 0 from
        LinearMap.map_zero (Hopf.DualSubalgebra.tensor (Hopf.FDRep.coeffSubalgebra (isGroupRep G)))]
      simp
    | add x y hx hy =>
      rw [show Hopf.DualSubalgebra.tensor (Hopf.FDRep.coeffSubalgebra (isGroupRep G)) (x + y) =
        Hopf.DualSubalgebra.tensor _ x + Hopf.DualSubalgebra.tensor _ y from
          LinearMap.map_add (Hopf.DualSubalgebra.tensor
            (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) x y]
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y => rfl
  exact h _

/-- The coproduct of a power of a primitive element. -/
theorem comul_pow_ι (y : G.lieAlgebra ℂ) (n : ℕ) :
    Coalgebra.comul (R := ℂ) (ι G ℂ y ^ n) = ∑ p ∈ Finset.antidiagonal n,
      n.choose p.1 • (ι G ℂ y ^ p.1) ⊗ₜ[ℂ] (ι G ℂ y ^ p.2) := by
  rw [show Coalgebra.comul (R := ℂ) (ι G ℂ y ^ n) =
    (Bialgebra.comulAlgHom ℂ (G.envelopingAlgebra ℂ)) (ι G ℂ y) ^ n by rw [← map_pow]; rfl,
      Bialgebra.comulAlgHom_apply,
    comul_ι, (show Commute (ι G ℂ y ⊗ₜ[ℂ] (1 : G.envelopingAlgebra ℂ))
      ((1 : G.envelopingAlgebra ℂ) ⊗ₜ[ℂ] ι G ℂ y) by
        simp [Commute, SemiconjBy]).add_pow']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul]

/-- A vector of the Lie algebra of nonzero weight acts nilpotently on every function. -/
theorem exists_pow_eq_zero {x : G.envelopingAlgebra ℂ} {β : Λ} (hβ : β ≠ 0)
    (hx : ∀ μ : Λ →+ ℤ, ι G ℂ (lieAlgebra.h G ℂ μ) * x - x * ι G ℂ (lieAlgebra.h G ℂ μ) =
      (μ β : ℂ) • x) (f : ClassicalFunctions G) :
    ∃ N : ℕ, ∀ n ≥ N, functional G f (x ^ n) = 0 := by
  classical
  let S : Submodule ℂ (ClassicalFunctions G) :=
    { carrier := {f | ∃ N : ℕ, ∀ n ≥ N, functional G f (x ^ n) = 0}
      add_mem' := by
        rintro a b ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, fun n hn => by
          rw [map_add, LinearMap.add_apply, hN n (le_of_max_le_left hn),
            hM n (le_of_max_le_right hn), add_zero]⟩
      zero_mem' := ⟨0, fun n _ => by simp⟩
      smul_mem' := by
        rintro c a ⟨N, hN⟩
        exact ⟨N, fun n hn => by rw [map_smul, LinearMap.smul_apply, hN n hn, smul_zero]⟩ }
  refine span_coeffAt S (fun M hM φ w => ?_) f
  have hshift : ∀ (n : ℕ) (z : Λ), ∀ v ∈ weightSpace G ℂ M.ρ z,
      M.ρ (x ^ n) v ∈ weightSpace G ℂ M.ρ (z + (n : ℤ) • β) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z v hv
      rw [pow_succ', map_mul, Module.End.mul_apply]
      refine mem_weightSpace.2 fun μ => ?_
      have h := congrArg (fun a => M.ρ a (M.ρ (x ^ n) v)) (hx μ)
      simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply, mem_weightSpace.1 (ih z v hv) μ, sub_eq_iff_eq_add] at h
      rw [h, ← add_smul, ← Int.cast_add]
      congr 2
      simp only [map_add, map_zsmul, Nat.cast_succ, smul_eq_mul]
      ring
  have hfin : {z : Λ | weightSpace G ℂ M.ρ z ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace M.ρ)
  have : Module.IsTorsionFree ℤ Λ := inferInstance
  have hw : w ∈ ⨆ z, weightSpace G ℂ M.ρ z := hM.symm ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem z v hv =>
    have hinj : Function.Injective fun n : ℕ => z + (n : ℤ) • β := fun n m hnm =>
      Int.ofNat_inj.1 (smul_left_injective ℤ hβ (add_left_cancel hnm))
    obtain ⟨N, hN⟩ := (hfin.preimage hinj.injOn).bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    have hbot : weightSpace G ℂ M.ρ (z + (n : ℤ) • β) = ⊥ := by
      by_contra hne
      have h1 := hN (show n ∈ (fun n : ℕ => z + (n : ℤ) • β) ⁻¹' _ from hne)
      omega
    have h1 := hshift n z v hv
    rw [hbot, Submodule.mem_bot] at h1
    rw [functional_coeffAt, h1, map_zero]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact S.add_mem hu hv

/-- **The one-parameter subgroup of a vector of nonzero weight.** -/
theorem exists_expHom {x : G.envelopingAlgebra ℂ} {β : Λ} (hβ : β ≠ 0)
    (hx : ∀ μ : Λ →+ ℤ, ι G ℂ (lieAlgebra.h G ℂ μ) * x - x * ι G ℂ (lieAlgebra.h G ℂ μ) =
      (μ β : ℂ) • x) (hmem : x ∈ LinearMap.range (ιLinear G ℂ)) :
    ∃ θ : ClassicalFunctions G →ₐ[ℂ] ℂ[X], ∀ f n,
      (θ f).coeff n = functional G f (x ^ n) / (n.factorial : ℂ) := by
  obtain ⟨y, rfl⟩ := hmem
  simp only [ιLinear_apply] at hx ⊢
  choose N hN using exists_pow_eq_zero hβ hx
  let P : ClassicalFunctions G → ℂ[X] := fun f => ∑ n ∈ Finset.range (N f),
    Polynomial.monomial n (functional G f (ι G ℂ y ^ n) / (n.factorial : ℂ))
  have hP : ∀ f n, (P f).coeff n = functional G f (ι G ℂ y ^ n) / (n.factorial : ℂ) := by
    intro f n
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [hN f n (not_lt.1 h), zero_div]
  let L : ClassicalFunctions G →ₗ[ℂ] ℂ[X] :=
    { toFun := P
      map_add' := fun f g => Polynomial.ext fun n => by
        rw [Polynomial.coeff_add, hP, hP, hP, map_add, LinearMap.add_apply, add_div]
      map_smul' := fun c f => Polynomial.ext fun n => by
        rw [RingHom.id_apply, Polynomial.coeff_smul, hP, hP, map_smul, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_div_assoc] }
  refine ⟨AlgHom.ofLinearMap L ?_ ?_, hP⟩
  · refine Polynomial.ext fun n => ?_
    change (P 1).coeff n = _
    rw [hP, Polynomial.coeff_one, show functional G (1 : ClassicalFunctions G) (ι G ℂ y ^ n) =
      Coalgebra.counit (R := ℂ) (ι G ℂ y ^ n) from Hopf.DualSubalgebra.val_one _,
      ← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_ι]
    cases n with
    | zero => simp
    | succ n => simp
  · intro f g
    refine Polynomial.ext fun n => ?_
    change (P (f * g)).coeff n = (P f * P g).coeff n
    rw [hP, Polynomial.coeff_mul, functional_mul, comul_pow_ι, map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_nsmul, map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply, hP, hP, nsmul_eq_mul]
    have hn := Finset.mem_antidiagonal.1 hp
    have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [hn, ← @Nat.cast_inj ℂ] at h
    push_cast at h
    have h1 : (p.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.1.factorial_ne_zero
    have h2 : (p.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.factorial_ne_zero
    have h3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    rw [div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h1 h2)]
    rw [Nat.choose_symm_of_eq_add hn.symm]
    linear_combination (functional G f (ι G ℂ y ^ p.1) * functional G g (ι G ℂ y ^ p.2)) * h

/-- Products of functions add weights. -/
theorem mul_mem_weightSpace {x y : Λ} {f g : ClassicalFunctions G}
    (hf : f ∈ weightSpace G ℂ (translate G) x) (hg : g ∈ weightSpace G ℂ (translate G) y) :
    f * g ∈ weightSpace G ℂ (translate G) (x + y) := by
  refine mem_weightSpace.2 fun μ => functional_injective G (LinearMap.ext fun b => ?_)
  set a := ι G ℂ (lieAlgebra.h G ℂ μ) with ha
  have hf' := mem_weightSpace.1 hf μ
  have hg' := mem_weightSpace.1 hg μ
  rw [← ha] at hf' hg'
  rw [functional_translate, map_smul, LinearMap.smul_apply, functional_mul, functional_mul,
    Bialgebra.comul_mul, ha, comul_ι, ← ha, map_add, Int.cast_add, smul_eq_mul]
  generalize Coalgebra.comul (R := ℂ) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [add_mul u v, map_add, map_add, map_add, map_add, hu, hv, ← mul_add]
  | tmul p q =>
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      ← functional_translate, ← functional_translate, hf', hg', map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- The constant function has weight zero. -/
theorem one_mem_weightSpace : (1 : ClassicalFunctions G) ∈ weightSpace G ℂ (translate G) 0 := by
  refine mem_weightSpace.2 fun μ => functional_injective G (LinearMap.ext fun b => ?_)
  rw [functional_translate, map_smul, LinearMap.smul_apply, map_zero, Int.cast_zero, zero_smul]
  change Coalgebra.counit (R := ℂ) (b * _) = 0
  rw [Bialgebra.counit_mul, counit_ι, mul_zero]

variable (G) in
/-- **The map to the functions on the torus.** -/
theorem exists_torusHom :
    ∃ θ : ClassicalFunctions G →ₐ[ℂ] AddMonoidAlgebra ℂ Λ,
      ∀ p ∈ Algebra.adjoin ℂ (Set.range fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)),
        ∃ L : AddMonoidAlgebra ℂ Λ →ₗ[ℂ] ℂ, ∀ f, functional G f p = L (θ f) := by
  classical
  have hint : DirectSum.IsInternal (weightSpace G ℂ (translate G)) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace _)
      (iSup_weightSpace_translate G)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace G ℂ (translate G))) hint
  let T : ClassicalFunctions G →ₗ[ℂ] AddMonoidAlgebra ℂ Λ :=
    DirectSum.toModule ℂ Λ _ (fun x => LinearMap.toSpanSingleton ℂ _
      (AddMonoidAlgebra.single x (1 : ℂ)) ∘ₗ evalAt G 1 ∘ₗ
        (weightSpace G ℂ (translate G) x).subtype) ∘ₗ e.symm.toLinearMap
  have hT : ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x,
      T f = functional G f 1 • AddMonoidAlgebra.single x (1 : ℂ) := fun x f hf => by
    have he : e.symm f = DirectSum.lof ℂ Λ (fun y => weightSpace G ℂ (translate G) y) x ⟨f, hf⟩ :=
      e.symm_apply_eq.2 (DirectSum.coeLinearMap_of (weightSpace G ℂ (translate G)) x ⟨f, hf⟩).symm
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof]
    rfl
  have hmem : ∀ f : ClassicalFunctions G, f ∈ ⨆ x, weightSpace G ℂ (translate G) x := fun f =>
    (iSup_weightSpace_translate G).symm ▸ Submodule.mem_top
  have hmul : ∀ f g, T (f * g) = T f * T g := by
    intro f g
    induction hmem f using Submodule.iSup_induction' with
    | mem x f hf =>
      induction hmem g using Submodule.iSup_induction' with
      | mem y g hg =>
        rw [hT _ _ hf, hT _ _ hg, hT _ _ (mul_mem_weightSpace hf hg), smul_mul_smul_comm,
          AddMonoidAlgebra.single_mul_single, one_mul, functional_mul]
        congr 1
        rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add u v _ _ hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add u v _ _ hu hv => rw [add_mul, map_add, map_add, add_mul, hu, hv]
  refine ⟨AlgHom.ofLinearMap T ?_ hmul, fun p hp => ?_⟩
  · rw [hT 0 1 one_mem_weightSpace, show functional G (1 : ClassicalFunctions G) 1 = 1 from
      (Hopf.DualSubalgebra.val_one _).trans Bialgebra.counit_one, one_smul,
      AddMonoidAlgebra.one_def]
  · have hχ : ∃ χ : Λ → ℂ, ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x,
        translate G p f = χ x • f := by
      induction hp using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨μ, rfl⟩ := ha
        exact ⟨fun x => (μ x : ℂ), fun x f hf => mem_weightSpace.1 hf μ⟩
      | algebraMap r =>
        exact ⟨fun _ => r, fun x f _ => by
          rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
      | add a b _ _ ha hb =>
        obtain ⟨χ, hχ⟩ := ha
        obtain ⟨χ', hχ'⟩ := hb
        exact ⟨χ + χ', fun x f hf => by
          rw [map_add, LinearMap.add_apply, hχ x f hf, hχ' x f hf, Pi.add_apply, add_smul]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨χ, hχ⟩ := ha
        obtain ⟨χ', hχ'⟩ := hb
        exact ⟨χ * χ', fun x f hf => by
          rw [map_mul, Module.End.mul_apply, hχ' x f hf, map_smul, hχ x f hf, Pi.mul_apply,
            smul_smul, mul_comm]⟩
    obtain ⟨χ, hχ⟩ := hχ
    refine ⟨(AddMonoidAlgebra.basis Λ ℂ).constr ℂ χ, fun f => ?_⟩
    change _ = (AddMonoidAlgebra.basis Λ ℂ).constr ℂ χ (T f)
    induction hmem f using Submodule.iSup_induction' with
    | mem x f hf =>
      rw [hT x f hf, map_smul, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis,
        ← one_mul p, ← functional_translate, hχ x f hf, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

variable (G) in
/-- **Coordinates on a cell.** -/
theorem exists_cellHom (n : ℕ) (x : Fin n → G.envelopingAlgebra ℂ)
    (hx : ∀ r, x r ∈ LinearMap.range (ιLinear G ℂ) ∧ ∃ β : Λ, β ≠ 0 ∧ ∀ μ : Λ →+ ℤ,
      ι G ℂ (lieAlgebra.h G ℂ μ) * x r - x r * ι G ℂ (lieAlgebra.h G ℂ μ) = (μ β : ℂ) • x r) :
    ∃ (R : Type v) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (_ : Algebra.FiniteType ℂ R) (θ : ClassicalFunctions G →ₐ[ℂ] R),
      ∀ (m : Fin n → ℕ), ∀ p ∈ Algebra.adjoin ℂ (Set.range fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)),
        ∃ L : R →ₗ[ℂ] ℂ, ∀ f, functional G f (Classical.orderedMonomial x m * p) = L (θ f) := by
  induction n with
  | zero =>
    obtain ⟨θ, hθ⟩ := exists_torusHom G
    have : AddMonoid.FG Λ := by
      have : AddGroup.FG Λ := Module.Finite.iff_addGroup_fg.1 inferInstance
      infer_instance
    have : TwoUniqueSums Λ :=
      TwoUniqueSums.of_injective_addHom (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.toAddHom
        (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance
    refine ⟨AddMonoidAlgebra ℂ Λ, inferInstance, NoZeroDivisors.to_isDomain _, inferInstance,
      inferInstance, θ, fun m p hp => ?_⟩
    rw [show m = fun _ => 0 from funext fun r => r.elim0, Classical.orderedMonomial_zero, one_mul]
    exact hθ p hp
  | succ n ih =>
    obtain ⟨R, _, _, _, _, θ, hθ⟩ := ih (fun r => x r.castSucc) fun r => hx _
    obtain ⟨hmem, β, hβ, hβx⟩ := hx (Fin.last n)
    obtain ⟨θe, hθe⟩ := exists_expHom hβ hβx hmem
    let θ₁ : ClassicalFunctions G →ₐ[ℂ] R[X] :=
      (Polynomial.mapAlgHom (Algebra.ofId ℂ R)).comp θe
    let θ₂ : ClassicalFunctions G →ₐ[ℂ] R[X] :=
      ((Polynomial.CAlgHom : R →ₐ[R] R[X]).restrictScalars ℂ).comp θ
    refine ⟨R[X], inferInstance, inferInstance, inferInstance,
      Algebra.FiniteType.trans (S := R) ‹_› inferInstance, (toConv θ₁ * toConv θ₂).ofConv,
      fun m p hp => ?_⟩
    obtain ⟨L, hL⟩ := hθ (fun r => m r.castSucc) p hp
    set k := m (Fin.last n) with hk
    set z := Classical.orderedMonomial (fun r => x r.castSucc) (fun r => m r.castSucc) * p with hz
    refine ⟨(k.factorial : ℂ) • L ∘ₗ (Polynomial.lcoeff R k).restrictScalars ℂ, fun f => ?_⟩
    rw [Classical.orderedMonomial_succ, mul_assoc, ← hz, ← hk, ← mul'_map_comul]
    change _ = (k.factorial : ℂ) • L (((toConv θ₁ * toConv θ₂) f).coeff k)
    rw [AlgHom.convMul_apply, ofConv_toConv, ofConv_toConv]
    generalize Coalgebra.comul (R := ℂ) f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, Polynomial.coeff_add, smul_add] at hu hv ⊢
      rw [hu, hv]
    | tmul a b =>
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.lift_tmul,
        evalAt_apply, evalAt_apply, hz, hL]
      change functional G a (x (Fin.last n) ^ k) * L (θ b) = (k.factorial : ℂ) •
        L (((θe a).map (Algebra.ofId ℂ R).toRingHom * Polynomial.C (θ b)).coeff k)
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, hθe]
      change _ = (k.factorial : ℂ) • L (algebraMap ℂ R _ * θ b)
      rw [← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀]
      exact Nat.cast_ne_zero.2 k.factorial_ne_zero

end ShortProofs.GoodLocus

end
