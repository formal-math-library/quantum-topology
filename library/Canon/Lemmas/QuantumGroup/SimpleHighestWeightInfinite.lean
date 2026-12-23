/-
Infinite-dimensional simple highest weight modules and the sign of a highest weight.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.QuantumGroup.RestrictedVermaRankOne
import Canon.Lemmas.QuantumGroup.SimpleHighestWeightModules
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Mathlib.Algebra.Lie.Sl2
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Highest weights of simple modules of `𝔰𝔩₂` and of quantum `𝔰𝔩₂`

A finite-dimensional module has a dominant highest weight, while without finiteness every weight
occurs: `-1` is the highest weight of an infinite-dimensional simple module.

## Main results

* `QuantumGroup.CartanDatum.Enveloping.nonneg_of_highest`: finite dimension forces `0 ≤ x`.
* `QuantumGroup.CartanDatum.Enveloping.exists_irreducible_highest_neg_one`: the Verma module of
  weight `-1` of `𝔰𝔩₂` is simple.
* `QuantumGroup.RestrictedUq.nonneg_of_highest`: the same for quantum `𝔰𝔩₂`.
* `QuantumGroup.RestrictedUq.exists_irreducible_highest_neg_one`: at some parameter quantum
  `𝔰𝔩₂` has a simple module of highest weight `-1`.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

namespace CartanDatum.Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a finite-dimensional representation of `U(𝔰𝔩₂)` a highest weight is not negative. -/
theorem nonneg_of_highest {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : (typeA 1).Enveloping →ₐ[ℂ] Module.End ℂ V) {x : ℤ} {v : V} (hv : v ≠ 0)
    (hh : π (h (typeA 1) 0) v = (x : ℂ) • v) (he : π (e (typeA 1) 0) v = 0) : 0 ≤ x := by
  by_cases h0 : π (h (typeA 1) 0) = 0
  · rw [h0, LinearMap.zero_apply] at hh
    exact (Int.cast_eq_zero.1 ((smul_eq_zero.1 hh.symm).resolve_right hv)).ge
  have hc : (((typeA 1).cartan 0 0 : ℤ) : ℂ) = 2 := by rw [(typeA 1).cartan_diag]; norm_num
  have t : IsSl2Triple (π (h (typeA 1) 0)) (π (e (typeA 1) 0)) (π (f (typeA 1) 0)) :=
    { h_ne_zero := h0
      lie_e_f := by rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, lie_e_f, if_pos rfl]
      lie_h_e_nsmul := by
        rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, lie_h_e, map_smul, hc,
          ← Nat.cast_smul_eq_nsmul ℂ]
        rfl
      lie_h_f_nsmul := by
        rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, lie_h_f, map_smul, hc, neg_smul,
          ← Nat.cast_smul_eq_nsmul ℂ]
        rfl }
  obtain ⟨n, hn⟩ := (⟨hv, hh, he⟩ : t.HasPrimitiveVectorWith v (x : ℂ)).exists_nat
  have : x = (n : ℤ) := by exact_mod_cast hn
  omega

/-- `U(𝔰𝔩₂)` has a simple module of highest weight `-1`. -/
theorem exists_irreducible_highest_neg_one :
    ∃ π : (typeA 1).Enveloping →ₐ[ℂ] Module.End ℂ (ℕ →₀ ℂ), Hopf.IsIrreducibleRep π ∧
      ∃ v : ℕ →₀ ℂ, v ≠ 0 ∧ (∀ i, π (h (typeA 1) i) v = ((-1 : ℤ) : ℂ) • v) ∧
        ∀ i, π (e (typeA 1) i) v = 0 := by
  let b : Module.Basis ℕ ℂ (ℕ →₀ ℂ) := Finsupp.basisSingleOne
  let H : Module.End ℂ (ℕ →₀ ℂ) := b.constr ℂ fun n => (-1 - 2 * n : ℂ) • b n
  let E : Module.End ℂ (ℕ →₀ ℂ) := b.constr ℂ fun n => (-(n : ℂ) ^ 2) • b (n - 1)
  let F : Module.End ℂ (ℕ →₀ ℂ) := b.constr ℂ fun n => b (n + 1)
  have aH : ∀ n, H (b n) = (-1 - 2 * n : ℂ) • b n := fun n => b.constr_basis ℂ _ n
  have aE : ∀ n, E (b n) = (-(n : ℂ) ^ 2) • b (n - 1) := fun n => b.constr_basis ℂ _ n
  have aF : ∀ n, F (b n) = b (n + 1) := fun n => b.constr_basis ℂ _ n
  have hc : ∀ i j, (typeA 1).cartan i j = 2 := fun i j => Gauge.cartanA_one_apply i j
  obtain ⟨π, hH, hE, hF⟩ := exists_lift (typeA 1) (fun _ => H) (fun _ => E) (fun _ => F)
    (fun _ _ => sub_self _)
    (fun i j => b.ext fun n => by
      rw [if_pos (Subsingleton.elim i j)]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, aF, aE, aH, map_smul]
      rcases n with - | n
      · simp
      · simp only [Nat.add_sub_cancel, ← sub_smul]
        push_cast
        ring_nf)
    (fun i j => b.ext fun n => by
      simp only [hc, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, aE, aH,
        map_smul, smul_smul, ← sub_smul, ← Int.cast_smul_eq_zsmul ℂ]
      rcases n with - | n
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring_nf)
    (fun i j => b.ext fun n => by
      simp only [hc, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
        Module.End.mul_apply, aF, aH, map_smul, ← sub_smul,
        ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul]
      push_cast
      ring_nf)
    (fun i j => by simp [hc])
    (fun i j => by simp [hc])
  refine ⟨π, ⟨inferInstance, fun W hW => ?_⟩, b 0, b.ne_zero 0,
    fun i => by rw [hH, aH]; simp, fun i => by rw [hE, aE]; simp⟩
  have hWE : ∀ w ∈ W, E w ∈ W := fun w hw => hE 0 ▸ hW _ w hw
  have hWF : ∀ w ∈ W, F w ∈ W := fun w hw => hF 0 ▸ hW _ w hw
  refine (eq_or_ne W ⊥).imp id fun hne => ?_
  have h0 : b 0 ∈ W := by
    obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N < n → w n = 0 :=
      ⟨w.support.sup id, fun n hn => Finsupp.notMem_support_iff.1 fun hmem =>
        (Finset.le_sup (f := id) hmem).not_gt hn⟩
    induction N generalizing w with
    | zero =>
      have e0 : w = w 0 • b 0 := Finsupp.ext fun n => by
        rcases n with - | n
        · simp [b]
        · simp [b, hN (n + 1) n.succ_pos]
      have hw00 : w 0 ≠ 0 := fun h => hw0 (by rw [e0, h, zero_smul])
      exact (W.smul_mem_iff hw00).1 (e0 ▸ hw)
    | succ N ih =>
      have eE : ∀ u n, E u n = -((n + 1 : ℕ) : ℂ) ^ 2 * u (n + 1) := by
        intro u n
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]; ring
        | single m c =>
          rw [show Finsupp.single m c = c • b m by simp [b], map_smul, aE]
          rcases m with - | m
          · simp [b]
          · by_cases hmn : m = n <;> simp [b, hmn, mul_comm]
      by_cases h1 : ∃ n, w (n + 1) ≠ 0
      · obtain ⟨n, hn⟩ := h1
        refine ih (E w) (hWE w hw) (fun h => hn ?_) fun m hm => ?_
        · have := eE w n
          rw [h, Finsupp.zero_apply] at this
          exact (mul_eq_zero.1 this.symm).resolve_left
            (neg_ne_zero.2 (pow_ne_zero 2 (Nat.cast_ne_zero.2 n.succ_ne_zero)))
        · rw [eE, hN (m + 1) (by omega), mul_zero]
      · push Not at h1
        exact ih w hw hw0 fun m hm => by
          rcases m with - | m
          · omega
          · exact h1 m
  refine eq_top_iff.2 ?_
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact h0
  | succ n ih => exact aF n ▸ hWF _ ih

end CartanDatum.Enveloping

namespace RestrictedUq

open CartanDatum

namespace GenericVerma

set_option synthInstance.maxHeartbeats 400000 in
open Tilting.GenericVerma in
/-- Over a field receiving `ℚ(X)` the generator of the specialised generic Verma module at the
image of `X` is not zero. -/
theorem vector_ne_zero {I : Type*} (C : CartanDatum I) (x : I → ℤ) {B : Type*} [Field B]
    (ι : RatFunc ℚ →+* B) :
    vector C x B (Units.map (ι : RatFunc ℚ →* B) (genericParameter ℚ)) ≠ 0 := by
  let ζ := Units.map (ι : RatFunc ℚ →* B) (genericParameter ℚ)
  have key : ∀ a : laurentSubalgebra ℤ ℚ,
      @algebraMap (laurentSubalgebra ℤ ℚ) B _ _ (specializationAlgebra B ζ) a =
        ι (a : RatFunc ℚ) := fun a => by
    refine (@adjoinUnitEval_eq ℤ (RatFunc ℚ) _ _ _ B _ (Ring.toIntAlgebra _) (genericParameter ℚ)
      transcendental_int_ratFunc_X ζ a _
      (coe_laurentEquivAdjoin_symm (genericParameter ℚ) transcendental_int_ratFunc_X a)).trans ?_
    conv_rhs => rw [← coe_laurentEquivAdjoin_symm (genericParameter ℚ)
      transcendental_int_ratFunc_X a]
    induction ((laurentEquivAdjoin (genericParameter ℚ) transcendental_int_ratFunc_X).symm a)
      using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n r => simp [ζ, Units.val_zpow_eq_zpow_val]
  let := specializationAlgebra B ζ
  obtain ⟨g, hg⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (RatFunc ℚ)
    (genericVector C x)).1 (vermaVac_ne_zero _ _ _))
  let f : B ⊗[laurentSubalgebra ℤ ℚ]
      ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x}) →+ B :=
    TensorProduct.liftAddHom
      { toFun := fun b =>
          { toFun := fun w => b * ι (g w)
            map_zero' := by simp
            map_add' := fun w w' => by simp [mul_add] }
        map_zero' := by ext w; simp
        map_add' := fun b b' => by ext w; simp [add_mul] }
      fun a b w => by
        change (a • b) * ι (g w) = b * ι (g ((a • w :
          ↥(Submodule.span (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {genericVector C x})) : _))
        rw [Tilting.coe_smul_lattice, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, key,
          mul_assoc, mul_left_comm]
        rfl
  intro h
  have h0 : (1 : B) * ι (g (genericVector C x)) = 0 :=
    (TensorProduct.liftAddHom_tmul _ _ _ _).symm.trans ((congrArg f h).trans (map_zero f))
  exact hg (ι.injective (((one_mul _).symm.trans h0).trans (map_zero ι).symm))

end GenericVerma

/-- In a finite-dimensional representation of quantum `𝔰𝔩₂`, at any parameter, a highest weight
is not negative. -/
theorem nonneg_of_highest {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ζ : ℂˣ} (ρ : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ ζ →ₐ[ℂ] Module.End ℂ V)
    {x : Fin 1 → ℤ} {v : V} (hv : v ≠ 0) (hw : v ∈ weightSpace ρ x)
    (hE : ∀ r, r ≠ 0 → ρ (E (RootDatum.rootLattice (typeA 1)) ℂ ζ 0 r) v = 0) : 0 ≤ x 0 := by
  let : Module (RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ ζ) V :=
    Module.compHom V ρ.toRingHom
  have : IsScalarTower ℂ (RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ ζ) V :=
    ⟨fun c u w => by change ρ (c • u) w = c • ρ u w; rw [map_smul]; rfl⟩
  exact (Tilting.exists_linearMap_weylModule_of_highestWeight (typeA 1) ζ (v := v) hw hE hv).1 0

/-- The field `ℚ(X)` embeds in `ℂ`, by a Liouville number. -/
theorem exists_ringHom_ratFunc : Nonempty (RatFunc ℚ →+* ℂ) := by
  have hZ : Transcendental ℤ (algebraMap ℝ ℂ (liouvilleNumber (2 : ℕ))) :=
    (transcendental_algebraMap_iff Complex.ofReal_injective).2
      (transcendental_liouvilleNumber le_rfl)
  have hQ : Transcendental ℚ (algebraMap ℝ ℂ (liouvilleNumber (2 : ℕ))) :=
    fun h => hZ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h)
  exact ⟨RatFunc.liftRingHom (Polynomial.aeval (algebraMap ℝ ℂ (liouvilleNumber (2 : ℕ)))).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.1 hQ))⟩

/-- Quantum `𝔰𝔩₂` has at some parameter a simple module of type 1 of highest weight `-1`. -/
theorem exists_irreducible_highest_neg_one :
    ∃ (ζ : ℂˣ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ ζ →ₐ[ℂ] Module.End ℂ V),
      Hopf.IsIrreducibleRep ρ ∧ IsTypeOne ρ ∧
        ∃ v : V, v ≠ 0 ∧ v ∈ weightSpace ρ (fun _ => (-1 : ℤ)) ∧
          ∀ i n, n ≠ 0 → ρ (E (RootDatum.rootLattice (typeA 1)) ℂ ζ i n) v = 0 := by
  obtain ⟨ι⟩ := exists_ringHom_ratFunc
  let ζ : ℂˣ := Units.map (ι : RatFunc ℚ →* ℂ) (genericParameter ℚ)
  let x : Fin 1 → ℤ := fun _ => -1
  let C := typeA 1
  have hne : VermaModule.vector C ℂ ζ x ≠ 0 := by
    intro h
    have h1 := congrArg (VermaModule.lift (Tilting.GenericVerma.vector C x ℂ ζ)
      (fun i _ hr => Tilting.GenericVerma.E_smul_vector C x _ _ i hr)
      (Tilting.GenericVerma.K_smul_vector C x _ _)
      (Tilting.GenericVerma.kBinomial_smul_vector C x _ _)) h
    rw [VermaModule.lift_vector, map_zero] at h1
    exact GenericVerma.vector_ne_zero C x ι h1
  let U := RestrictedUq (RootDatum.rootLattice C) ℂ ζ
  have : Module.Finite U (VermaModule C ℂ ζ x) :=
    ⟨⟨{VermaModule.vector C ℂ ζ x}, by rw [Finset.coe_singleton, VermaModule.span_vector]⟩⟩
  obtain ⟨P, hP, -⟩ := (eq_top_or_exists_le_coatom
    (⊥ : Submodule U (VermaModule C ℂ ζ x))).resolve_left fun hbot => hne <| by
      simpa using (hbot.symm ▸ Submodule.mem_top :
        VermaModule.vector C ℂ ζ x ∈ (⊥ : Submodule U (VermaModule C ℂ ζ x)))
  let p := P.mkQ
  let ρ : U →ₐ[ℂ] Module.End ℂ (VermaModule C ℂ ζ x ⧸ P) := Algebra.lsmul ℂ ℂ _
  have hv0 : p (VermaModule.vector C ℂ ζ x) ≠ 0 := fun h => hP.1 <| eq_top_iff.2 <| by
    rw [← VermaModule.span_vector C ℂ ζ x, Submodule.span_le, Set.singleton_subset_iff]
    exact (Submodule.Quotient.mk_eq_zero P).1 h
  have hirr : Hopf.IsIrreducibleRep ρ := by
    refine ⟨⟨_, _, hv0⟩, fun W hW => ?_⟩
    let W' : Submodule U (VermaModule C ℂ ζ x ⧸ P) :=
      { W with smul_mem' := fun u w hw => hW u w hw }
    have : IsSimpleModule U (VermaModule C ℂ ζ x ⧸ P) :=
      isSimpleModule_iff_isCoatom.2 hP
    rcases eq_bot_or_eq_top W' with h | h
    · exact Or.inl (SetLike.ext fun w => SetLike.ext_iff.1 h w)
    · exact Or.inr (SetLike.ext fun w => SetLike.ext_iff.1 h w)
  refine ⟨ζ, _, inferInstance, inferInstance, ρ, hirr,
    isTypeOne_of_isIrreducibleRep hirr hv0 (VermaModule.apply_vector_mem_weightSpace p),
    _, hv0, VermaModule.apply_vector_mem_weightSpace p,
    fun i n hn => VermaModule.E_smul_apply_vector p i hn⟩

end RestrictedUq

end QuantumGroup
