import Canon.Other.Proofs.Lemmas.Algebra.Lie.CompleteReducibility
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Deformation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Modules of a semisimple Lie algebra as weight representations at parameter one

In finite type a finite-dimensional module of Serre's Lie algebra over an algebraically closed
field of characteristic zero has, in every non-zero invariant subspace, a vector of integral
weight killed by every `e i`. So a complex module is the sum of its weight spaces of integral
weight and is a weight representation at the parameter one, which extends to any algebra.

## Main definitions

* `Canon.WeightRepresentation.ofLieModule`: a module as a weight representation.
* `Canon.WeightRepresentation.baseChangeOne`: extension of scalars at parameter one.

## Main results

* `Canon.SerreAlgebra.exists_highest`
* `Canon.WeightRepresentation.iSup_lieWeightSpace`
* `Canon.WeightRepresentation.serreAction_ofLieModule`
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace Canon

namespace SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {K : Type*} [Field K] [IsAlgClosed K]
  {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- Commuting operators that commute with an action are scalars on some non-zero invariant part
of every non-zero invariant subspace that they preserve. -/
theorem exists_invariant_scalar {L ι : Type*} [LieRing L] [LieAlgebra K L]
    (π : L →ₗ⁅K⁆ Module.End K M) (f : ι → Module.End K M)
    (hf : ∀ a x, Commute (f a) (π x)) (hff : ∀ a b, Commute (f a) (f b)) (s : Finset ι)
    {N : Submodule K M} (hN : ∀ x, ∀ n ∈ N, π x n ∈ N) (hfN : ∀ a, ∀ n ∈ N, f a n ∈ N)
    (hN0 : N ≠ ⊥) :
    ∃ N' ≤ N, N' ≠ ⊥ ∧ (∀ x, ∀ n ∈ N', π x n ∈ N') ∧ (∀ a, ∀ n ∈ N', f a n ∈ N') ∧
      ∀ a ∈ s, ∃ r : K, ∀ n ∈ N', f a n = r • n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨N, le_rfl, hN0, hN, hfN, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N', hle, h0, hπ, hfN', hs⟩ := ih
    have : Nontrivial N' := Submodule.nontrivial_iff_ne_bot.2 h0
    obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue ((f a).restrict (hfN' a))
    obtain ⟨⟨v, hvN⟩, hv⟩ := hr.exists_hasEigenvector
    have hcomm : ∀ {g : Module.End K M}, Commute (f a) g → ∀ n ∈ (f a).eigenspace r,
        g n ∈ (f a).eigenspace r := fun {g} hg n hn => by
      rw [Module.End.mem_eigenspace_iff] at hn ⊢
      rw [← Module.End.mul_apply, hg.eq, Module.End.mul_apply, hn, map_smul]
    refine ⟨N' ⊓ (f a).eigenspace r, inf_le_left.trans hle, ?_,
      fun x n hn => ⟨hπ x n hn.1, hcomm (hf a x) n hn.2⟩,
      fun b n hn => ⟨hfN' b n hn.1, hcomm (hff a b) n hn.2⟩, fun b hb => ?_⟩
    · refine (Submodule.ne_bot_iff _).2 ⟨v, ⟨hvN, ?_⟩, fun e => hv.2 (Subtype.ext e)⟩
      exact Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul)
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact ⟨r, fun n hn => Module.End.mem_eigenspace_iff.1 hn.2⟩
      · obtain ⟨r', hr'⟩ := hs b hb
        exact ⟨r', fun n hn => hr' n hn.1⟩

variable [CharZero K]

/-- A non-zero invariant subspace has a non-zero vector of integral weight killed by every
`e i`. -/
theorem exists_highest (hD : D.IsFiniteType) (π : D.lieAlgebra K →ₗ⁅K⁆ Module.End K M)
    {N : Submodule K M} (hN : ∀ x, ∀ n ∈ N, π x n ∈ N) (hN0 : N ≠ ⊥) :
    ∃ v ∈ N, v ≠ 0 ∧ (∀ i, π (genE K (Matrix.of D.a) i) v = 0) ∧
      ∃ μ : I → ℤ, ∀ i, π (genH K (Matrix.of D.a) i) v = (μ i : K) • v := by
  classical
  have := hD.1
  cases nonempty_fintype I
  have hgen := isSerreFamily_gen (k := K) (A := Matrix.of D.a)
  obtain ⟨N', hle, h0, -, -, hscal⟩ := exists_invariant_scalar (L := D.lieAlgebra K) 0
    (fun i => π (genH K (Matrix.of D.a) i)) (fun a x => Commute.zero_right _)
    (fun a b => by
      have h := π.map_lie (genH K (Matrix.of D.a) a) (genH K (Matrix.of D.a) b)
      rw [hgen.lie_H_H, map_zero, LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at h
      exact h)
    Finset.univ (N := N) (fun _ n _ => by simp) (fun a n hn => hN _ n hn) hN0
  obtain ⟨v₀, hv₀, hv₀0⟩ := (Submodule.ne_bot_iff _).1 h0
  choose r hr using fun i => hscal i (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := exists_vecMul_cartan (K := K) hD fun _ => 1
  set T : Module.End K M := π (∑ j, c j • genH K (Matrix.of D.a) j) with hT
  -- joint eigenvectors of the `h i` by the offset of their value of `T`
  let S : Set ℕ := {m | ∃ w ∈ N, w ≠ 0 ∧ ∃ e : I → K,
    (∀ i, π (genH K (Matrix.of D.a) i) w = e i • w) ∧ ∑ j, c j * e j = (∑ j, c j * r j) + m}
  have hS : S.Finite := by
    refine (T.finite_hasEigenvalue.preimage (f := fun m : ℕ => (∑ j, c j * r j) + (m : K))
      (fun a _ b _ e => Nat.cast_injective (add_left_cancel e))).subset ?_
    rintro m ⟨w, -, hw0, e, he, hsum⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := w)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hw0⟩
    beta_reduce
    rw [← hsum]
    simp [hT, LinearMap.sum_apply, he, smul_smul, Finset.sum_smul]
  obtain ⟨m, ⟨w, hw, hw0, e, he, hsum⟩, hmax⟩ := Set.Finite.exists_maximalFor id S hS
    ⟨0, v₀, hle hv₀, hv₀0, r, fun i => hr i v₀ hv₀, by simp⟩
  have hE : ∀ j, π (genE K (Matrix.of D.a) j) w = 0 := fun j => by
    by_contra hne
    have := hmax (j := m + 1) ⟨π (genE K (Matrix.of D.a) j) w, hN _ w hw, hne,
      fun i => e i + (D.a i j : K), fun i => ?_, ?_⟩ (Nat.le_succ m)
    · exact absurd this (by simp)
    · have h := LinearMap.congr_fun
        (π.map_lie (genH K (Matrix.of D.a) i) (genE K (Matrix.of D.a) j)) w
      rw [hgen.lie_H_E, ← Int.cast_smul_eq_zsmul K, map_smul] at h
      simp only [LinearMap.smul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply, he, map_smul, Matrix.of_apply] at h
      rw [add_smul, h]
      abel
    · simp only [mul_add, Finset.sum_add_distrib, hsum, hc j]
      push_cast
      ring
  refine ⟨w, hw, hw0, hE, ?_⟩
  -- the lowerings of `w` by one `f i` end, so its weight is natural
  have hint : ∀ i, ∃ n : ℕ, e i = n := fun i => by
    set f := π (genF K (Matrix.of D.a) i) with hfdef
    set h := π (genH K (Matrix.of D.a) i) with hhdef
    have hhf : h * f - f * h = -(2 : K) • f := by
      rw [← LieRing.of_associative_ring_bracket, ← π.map_lie, hgen.lie_H_F, map_neg,
        ← Int.cast_smul_eq_zsmul K, map_smul, Matrix.of_apply, D.a_self, neg_smul]
      norm_num [hfdef]
    have hef : π (genE K (Matrix.of D.a) i) * f - f * π (genE K (Matrix.of D.a) i) = h := by
      rw [← LieRing.of_associative_ring_bracket, ← π.map_lie, hgen.lie_E_F_self]
    obtain ⟨n, hn⟩ : ∃ n, (f ^ n) w = 0 := by
      by_contra hne
      refine (h.finite_hasEigenvalue.subset ?_).not_infinite
        (Set.infinite_range_of_injective (f := fun n : ℕ => e i - 2 * n) fun a b hab => by
          simpa using hab)
      rintro _ ⟨n, rfl⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := (f ^ n) w)
        ⟨Module.End.mem_eigenspace_iff.2 (h_apply_f_pow hhf (he i) n), fun h0 => hne ⟨n, h0⟩⟩
    induction n with
    | zero => exact absurd hn hw0
    | succ n ih =>
      by_cases h' : (f ^ n) w = 0
      · exact ih h'
      have := e_apply_f_pow hhf hef (he i) n
      rw [hn, hE, map_zero, map_zero, zero_add, eq_comm, smul_eq_zero, mul_eq_zero, sub_eq_zero]
        at this
      exact ⟨n, (this.resolve_right h').resolve_left (by exact_mod_cast n.succ_ne_zero)⟩
  choose μ hμ using hint
  exact ⟨fun i => (μ i : ℤ), fun i => by rw [he, hμ, Int.cast_natCast]⟩

end SerreAlgebra

namespace WeightRepresentation

open SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]

/-- Weight vectors are the joint eigenvectors of the `h i` of integral values. -/
theorem mem_lieWeightSpace {μ : I → ℤ} {v : V} :
    v ∈ lieWeightSpace (D := D) V μ ↔
      ∀ i, LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (genH ℂ (Matrix.of D.a) i) v = (μ i : ℂ) • v := by
  simp only [lieWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

/-- An element with the brackets of the weight `β` with the `h i` shifts weights by `β`. -/
theorem apply_mem_lieWeightSpace {x : D.lieAlgebra ℂ} {β : I → ℤ}
    (hx : ∀ i, ⁅genH ℂ (Matrix.of D.a) i, x⁆ = β i • x) {μ : I → ℤ} {v : V}
    (hv : v ∈ lieWeightSpace (D := D) V μ) :
    LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x v ∈ lieWeightSpace (D := D) V (μ + β) := by
  refine mem_lieWeightSpace.2 fun i => ?_
  have h := LinearMap.congr_fun
    ((LieModule.toEnd ℂ (D.lieAlgebra ℂ) V).map_lie (genH ℂ (Matrix.of D.a) i) x) v
  rw [hx, ← Int.cast_smul_eq_zsmul ℂ, map_smul] at h
  simp only [LinearMap.smul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, mem_lieWeightSpace.1 hv, map_smul] at h
  rw [Pi.add_apply, Int.cast_add, add_smul, h]
  abel

/-- The `e i` raise weights by the simple roots. -/
theorem genE_mem_lieWeightSpace (i : I) {μ : I → ℤ} {v : V}
    (hv : v ∈ lieWeightSpace (D := D) V μ) :
    LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (genE ℂ (Matrix.of D.a) i) v ∈
      lieWeightSpace (D := D) V (μ + D.weightLattice.root i) :=
  apply_mem_lieWeightSpace (fun j => by
    simpa [CartanDatum.weightLattice] using
      (isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_H_E j i) hv

/-- The `f i` lower weights by the simple roots. -/
theorem genF_mem_lieWeightSpace (i : I) {μ : I → ℤ} {v : V}
    (hv : v ∈ lieWeightSpace (D := D) V μ) :
    LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (genF ℂ (Matrix.of D.a) i) v ∈
      lieWeightSpace (D := D) V (μ - D.weightLattice.root i) := by
  rw [sub_eq_add_neg]
  exact apply_mem_lieWeightSpace (fun j => by
    simpa [CartanDatum.weightLattice] using
      (isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_H_F j i) hv

/-- Weight spaces of different weights are independent. -/
theorem iSupIndep_lieWeightSpace : iSupIndep fun μ => lieWeightSpace (D := D) V μ := by
  let f : I → Module.End ℂ V := fun i =>
    LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (genH ℂ (Matrix.of D.a) i)
  refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j φ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm ?_ φ).comp
      (f := fun μ : I → ℤ => fun i => (μ i : ℂ))
      fun μ ν e => funext fun i => Int.cast_injective (congrFun e i)).mono fun μ v hv => ?_
  · have h := (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V).map_lie (genH ℂ (Matrix.of D.a) j)
      (genH ℂ (Matrix.of D.a) i)
    rw [(isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_H_H, map_zero,
      LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at h
    exact h
  · simp only [Function.comp_apply, Submodule.mem_iInf]
    exact fun i => Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 (mem_lieWeightSpace.1 hv i))

variable [FiniteDimensional ℂ V]

/-- In finite type a finite-dimensional module is the sum of its weight spaces of integral
weight. -/
theorem iSup_lieWeightSpace (hD : D.IsFiniteType) :
    ⨆ μ, lieWeightSpace (D := D) V μ = ⊤ := by
  set π := LieModule.toEnd ℂ (D.lieAlgebra ℂ) V
  set S := ⨆ μ, lieWeightSpace (D := D) V μ
  have hS : ∀ x, ∀ n ∈ S, π x n ∈ S := serreAction_mem π
    (fun i n hn => (iSup_le fun μ v hv => Submodule.mem_iSup_of_mem _ (genE_mem_lieWeightSpace i hv)
        :
      S ≤ S.comap (π (genE ℂ (Matrix.of D.a) i))) hn)
    (fun i n hn => (iSup_le fun μ v hv => Submodule.mem_iSup_of_mem _ (genF_mem_lieWeightSpace i hv)
        :
      S ≤ S.comap (π (genF ℂ (Matrix.of D.a) i))) hn)
  have := finiteDimensional (k := ℂ) hD
  have := isKilling (k := ℂ) hD
  obtain ⟨C, hSC, hC⟩ := Whitehead.exists_isCompl_invariant π S hS
  by_contra hne
  have hC0 : C ≠ ⊥ := fun h => hne (by
    have := hSC.sup_eq_top
    rwa [h, sup_bot_eq] at this)
  obtain ⟨v, hvC, hv0, -, μ, hμ⟩ := exists_highest hD π hC hC0
  refine hv0 ((Submodule.mem_bot ℂ).1 (hSC.inf_eq_bot ▸ ⟨?_, hvC⟩))
  exact Submodule.mem_iSup_of_mem μ (mem_lieWeightSpace.2 hμ)

variable (V) in
/-- A finite-dimensional module of the Lie algebra of a datum of finite type as a weight
representation at the parameter one. -/
def ofLieModule (hD : D.IsFiniteType) : WeightRepresentation D.weightLattice (1 : ℂˣ) where
  space := V
  weightSpace μ := lieWeightSpace (D := D) V μ
  weightSpace_indep := iSupIndep_lieWeightSpace
  iSup_weightSpace := iSup_lieWeightSpace hD
  E i := LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (genE ℂ (Matrix.of D.a) i)
  F i := LieModule.toEnd ℂ (D.lieAlgebra ℂ) V (genF ℂ (Matrix.of D.a) i)
  E_mem i _ _ hv := genE_mem_lieWeightSpace i hv
  F_mem i _ _ hv := genF_mem_lieWeightSpace i hv
  E_F_self i μ v hv := by
    have h := LinearMap.congr_fun ((LieModule.toEnd ℂ (D.lieAlgebra ℂ) V).map_lie
      (genE ℂ (Matrix.of D.a) i) (genF ℂ (Matrix.of D.a) i)) v
    rw [(isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_self,
      mem_lieWeightSpace.1 hv] at h
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply] at h
    rw [one_pow, qInt_unit_one, ← h]
    rfl
  E_F_ne i j hij := by
    have h := (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V).map_lie (genE ℂ (Matrix.of D.a) i)
      (genF ℂ (Matrix.of D.a) j)
    rw [(isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).lie_E_F_ne i j hij, map_zero,
      LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at h
    exact h
  serre_E i j hij := by
    rw [D.quantumSerre_one, ← Nat.sub_one_add_one (a := (1 - D.a i j).toNat)
      (by have := D.a_nonpos hij; omega), pow_succ, Module.End.mul_apply]
    have h := congrArg (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V)
      ((isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).serre_E i j)
    rw [map_iterate_lie, LieHom.map_lie, map_zero, Matrix.of_apply,
      show (-D.a i j).toNat = (1 - D.a i j).toNat - 1 by omega] at h
    rw [← h, Module.End.pow_apply]
    rfl
  serre_F i j hij := by
    rw [D.quantumSerre_one, ← Nat.sub_one_add_one (a := (1 - D.a i j).toNat)
      (by have := D.a_nonpos hij; omega), pow_succ, Module.End.mul_apply]
    have h := congrArg (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V)
      ((isSerreFamily_gen (k := ℂ) (A := Matrix.of D.a)).serre_F i j)
    rw [map_iterate_lie, LieHom.map_lie, map_zero, Matrix.of_apply,
      show (-D.a i j).toNat = (1 - D.a i j).toNat - 1 by omega] at h
    rw [← h, Module.End.pow_apply]
    rfl

/-- The action of a module as a weight representation is its own action. -/
theorem serreAction_ofLieModule (hD : D.IsFiniteType) :
    serreAction (ofLieModule V hD) = LieModule.toEnd ℂ (D.lieAlgebra ℂ) V :=
  lieHom_ext (fun i => (serreAction_gen (ofLieModule V hD) i).2.1)
    fun i => (serreAction_gen (ofLieModule V hD) i).2.2

end WeightRepresentation

namespace WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] (T : Type u) [CommRing T] [Algebra S T]

/-- Extension of scalars of a weight representation at the parameter one, again at one. -/
def baseChangeOne (V : WeightRepresentation R (1 : Sˣ)) : WeightRepresentation R (1 : Tˣ) where
  space := T ⊗[S] V.space
  weightSpace := V.baseChangeWeightSpace T
  weightSpace_indep := V.baseChangeWeightSpace_indep T
  iSup_weightSpace := V.iSup_baseChangeWeightSpace T
  E i := (V.E i).baseChange T
  F i := (V.F i).baseChange T
  E_mem := (V.baseChange T).E_mem
  F_mem := (V.baseChange T).F_mem
  E_F_self i μ x hx := by
    have h := (V.baseChange T).E_F_self i μ x hx
    simp only [baseParameter, map_one] at h
    exact h
  E_F_ne := (V.baseChange T).E_F_ne
  serre_E i j h := by
    rw [show (1 : Tˣ) = baseParameter T (1 : Sˣ) from (map_one _).symm, quantumSerre_baseChange,
      V.serre_E i j h, LinearMap.baseChange_zero]
  serre_F i j h := by
    rw [show (1 : Tˣ) = baseParameter T (1 : Sˣ) from (map_one _).symm, quantumSerre_baseChange,
      V.serre_F i j h, LinearMap.baseChange_zero]

/-- The weight spaces of the extension have the ranks of those extended, over a field. -/
theorem finrank_baseChangeOne_weightSpace {k : Type u} [Field k] {T : Type u} [CommRing T]
    [Nontrivial T] [Algebra k T] (V : WeightRepresentation R (1 : kˣ)) (μ : X) :
    Module.finrank T ((V.baseChangeOne T).weightSpace μ) = Module.finrank k (V.weightSpace μ) :=
  (LinearMap.finrank_range_of_inj (f := (V.weightSpace μ).subtype.baseChange T)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := T) (V.weightSpace μ).subtype
      (Submodule.injective_subtype _))).trans Module.finrank_baseChange

end WeightRepresentation

end Canon
