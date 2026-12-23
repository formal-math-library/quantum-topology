/-
The action of `U(𝔤)` on the invariants of the small quantum group.
-/
import Canon.QuantumGroup.FrobeniusRoot
import Canon.QuantumGroup.SmallInvariants
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.QuantumGroup.FrobeniusHigherSerre
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.LusztigRep.BidegreeScale
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.Lie.AutomaticSerre

/-!
# The Lie algebra of `G` on the invariants of the small quantum group

Let `q` have odd order `ℓ > 1`, prime to the symmetrizers.  The invariants of the small quantum
group in an object `V` of `Rep_q(G)` are spanned by homogeneous vectors whose degrees lie in
`ℓ Λ`; the divided powers `E_i^(ℓ)`, `F_i^(ℓ)` preserve them, and with the operators `h_μ` that
multiply a vector of degree `x` by `⟨x, μ⟩ / ℓ` they satisfy the defining relations of the Lie
algebra of `G`.  On a locally finite-dimensional object this gives an action of `U(𝔤)`.
-/

open Finset

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace ReductiveDatum.IsFrobeniusOrder

variable (hq : G.IsFrobeniusOrder q)
include hq

/-- Each `q_i = q ^ d_i` has order `ℓ`. -/
theorem isPrimitiveRoot_pow_d (i : I) : IsPrimitiveRoot (q ^ G.cartan.d i) (orderOf q) :=
  (IsPrimitiveRoot.orderOf q).pow_of_coprime _ (hq.coprime i).symm

/-- The quantum factorials `[n]!` at `q_i` with `n < ℓ` are units. -/
theorem isUnit_qFactorial (i : I) {n : ℕ} (hn : n < orderOf q) :
    IsUnit (qFactorial (q ^ G.cartan.d i) n) :=
  isUnit_iff_ne_zero.2
    (qFactorial_ne_zero_of_isPrimitiveRoot _ hq.odd (hq.isPrimitiveRoot_pow_d i) hn)

/-- The Serre exponents are at most `ℓ`. -/
theorem serreExp_le {i j : I} (hij : i ≠ j) : G.cartan.serreExp i j ≤ orderOf q := by
  have h4 := G.isFiniteType.cartan_mul_cartan_lt_four hij
  have h1 := G.cartan.cartan_nonpos i j hij
  have h2 := G.cartan.cartan_nonpos j i hij.symm
  have hl := hq.one_lt
  obtain ⟨m, hm⟩ := hq.odd
  have h3 : G.cartan.cartan i j = 0 ∨ G.cartan.cartan j i ≤ -1 := by
    rcases eq_or_lt_of_le h2 with h | h
    · exact Or.inl ((G.cartan.cartan_eq_zero_iff j i).1 h)
    · exact Or.inr (by omega)
  have hlb : -3 ≤ G.cartan.cartan i j := by
    rcases h3 with h | h
    · omega
    · nlinarith
  rw [CartanDatum.serreExp]
  by_cases h : G.cartan.cartan i j = -3
  · have h5 : orderOf q ≠ 3 := by
      intro h3'
      have hd := (G.isFiniteType.cartan_eq_neg_one_of_cartan_eq_neg_three h).2
      have hc := hq.coprime j
      rw [h3'] at hc
      have : (3 : ℕ) ∣ G.cartan.d j := ⟨G.cartan.d i, by omega⟩
      have := hc.eq_one_of_dvd this
      omega
    omega
  · omega

end ReductiveDatum.IsFrobeniusOrder

namespace LusztigRep

open ReductiveDatum

variable (V : LusztigRep G ℂ q)

/-- A vector is invariant under the small quantum group when the `E_i`, `F_i` kill it and the
`K_μ` fix it. -/
theorem mem_smallInvariants {v : V.V} :
    v ∈ V.smallInvariants ↔
      (∀ i, V.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) v = 0) ∧
      (∀ i, V.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) v = 0) ∧
      ∀ μ, V.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) v = v := by
  refine ⟨fun hv => ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩, fun ⟨hE, hF, hK⟩ a ha => ?_⟩
  · rw [hv _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))), RestrictedUq.counit_E,
      if_neg one_ne_zero, zero_smul]
  · rw [hv _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))), RestrictedUq.counit_F,
      if_neg one_ne_zero, zero_smul]
  · rw [hv _ (Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)), RestrictedUq.counit_K, one_smul]
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
      · rw [hE, RestrictedUq.counit_E, if_neg one_ne_zero, zero_smul]
      · rw [hF, RestrictedUq.counit_F, if_neg one_ne_zero, zero_smul]
      · rw [hK, RestrictedUq.counit_K, one_smul]
    | algebraMap c =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply, Bialgebra.counit_algebraMap]
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
    | mul a b _ _ ha hb =>
      rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, Bialgebra.counit_mul,
        mul_comm]

/-- The linear map that multiplies the vectors of degree `x` by `c x`. -/
def degreeScale (c : Λ → ℂ) : Module.End ℂ V.V where
  toFun v := ∑ᶠ x, c x • V.proj x v
  map_add' v w := by
    rw [← finsum_add_distrib]
    · exact finsum_congr fun x => by rw [map_add, smul_add]
    · exact (V.finite_support_proj v).subset fun x hx h => hx (show c x • V.proj x v = 0 by
        rw [show V.proj x v = 0 from h, smul_zero])
    · exact (V.finite_support_proj w).subset fun x hx h => hx (show c x • V.proj x w = 0 by
        rw [show V.proj x w = 0 from h, smul_zero])
  map_smul' a v := by
    rw [RingHom.id_apply, smul_finsum' _ ((V.finite_support_proj v).subset fun x hx h =>
      hx (show c x • V.proj x v = 0 by rw [show V.proj x v = 0 from h, smul_zero]))]
    exact finsum_congr fun x => by rw [map_smul, smul_comm]

theorem degreeScale_of_mem (c : Λ → ℂ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.degreeScale c v = c x • v := by
  change ∑ᶠ y, c y • V.proj y v = _
  rw [finsum_eq_single _ x fun y hy => by rw [V.proj_of_mem_of_ne hv hy.symm, smul_zero],
    V.proj_of_mem hv]

/-- A vector is the sum of its homogeneous components. -/
theorem finsum_proj (v : V.V) : ∑ᶠ x, V.proj x v = v := by
  have h : V.degreeScale (fun _ => 1) = LinearMap.id :=
    V.linearMap_ext fun x w hw => by rw [V.degreeScale_of_mem _ hw, one_smul, LinearMap.id_apply]
  refine Eq.trans (finsum_congr fun x => ?_) (LinearMap.congr_fun h v)
  exact (one_smul ℂ _).symm

/-- A subspace that contains the components of a vector contains its images under the maps
`degreeScale V c`. -/
theorem degreeScale_mem (P : Submodule ℂ V.V) (c : Λ → ℂ) {v : V.V}
    (hv : ∀ x, V.proj x v ∈ P) : V.degreeScale c v ∈ P := by
  change ∑ᶠ x, c x • V.proj x v ∈ P
  exact finsum_induction (· ∈ P) P.zero_mem (fun _ _ ha hb => P.add_mem ha hb)
    fun x => P.smul_mem _ (hv x)

/-- A map that shifts the degree by `a` commutes with the projections up to that shift. -/
theorem apply_proj_of_shift (f : Module.End ℂ V.V) (a : Λ)
    (hf : ∀ z, ∀ w ∈ V.weight z, f w ∈ V.weight (z + a)) (x : Λ) (v : V.V) :
    f (V.proj x v) = V.proj (x + a) (f v) := by
  refine LinearMap.congr_fun (f := f ∘ₗ V.proj x) (g := V.proj (x + a) ∘ₗ f)
    (V.linearMap_ext fun z w hw => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hz : z = x
  · subst hz
    rw [V.proj_of_mem hw, V.proj_of_mem (hf z w hw)]
  · rw [V.proj_of_mem_of_ne hw hz, map_zero,
      V.proj_of_mem_of_ne (hf z w hw) fun h => hz (add_right_cancel h)]

/-- The homogeneous components of an invariant vector are invariant. -/
theorem proj_mem_smallInvariants {v : V.V} (hv : v ∈ V.smallInvariants) (x : Λ) :
    V.proj x v ∈ V.smallInvariants := by
  obtain ⟨hE, hF, hK⟩ := V.mem_smallInvariants.1 hv
  refine V.mem_smallInvariants.2 ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [V.apply_proj_of_shift _ (1 • G.root i) (fun z w hw => V.E_mem i 1 z w hw), hE, map_zero]
  · rw [V.apply_proj_of_shift _ (-(1 • G.root i))
      (fun z w hw => (sub_eq_add_neg z _) ▸ V.F_mem i 1 z w hw), hF, map_zero]
  · rw [V.apply_proj_of_shift _ 0 (fun z w hw => by
      rw [add_zero, V.K_apply μ z w hw]; exact (V.weight z).smul_mem _ hw), hK, add_zero]

/-- The homogeneous components of a vector of a graded subspace lie in it. -/
theorem proj_mem_of_le {N : Submodule ℂ V.V} (hN : N ≤ ⨆ x, N ⊓ V.weight x) {v : V.V}
    (hv : v ∈ N) (x : Λ) : V.proj x v ∈ N := by
  have hv' := hN hv
  clear hv
  induction hv' using Submodule.iSup_induction' with
  | mem y w hw =>
    by_cases hy : y = x
    · subst hy
      rw [V.proj_of_mem hw.2]
      exact hw.1
    · rw [V.proj_of_mem_of_ne hw.2 hy]
      exact N.zero_mem
  | zero => rw [map_zero]; exact N.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact N.add_mem ha hb

/-- Two linear maps on the invariants that agree on the homogeneous ones are equal. -/
theorem smallInvariants_linearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : V.smallInvariants →ₗ[ℂ] M}
    (h : ∀ x (v : V.V) (hv : v ∈ V.smallInvariants), v ∈ V.weight x → f ⟨v, hv⟩ = g ⟨v, hv⟩) :
    f = g := by
  refine LinearMap.ext fun v => ?_
  let S : Submodule ℂ V.V := (LinearMap.eqLocus f g).map V.smallInvariants.subtype
  suffices hS : (v : V.V) ∈ S by
    obtain ⟨w, hw, hwv⟩ := hS
    obtain rfl : w = v := Subtype.ext hwv
    exact hw
  rw [← V.finsum_proj (v : V.V)]
  exact finsum_induction (· ∈ S) S.zero_mem (fun _ _ ha hb => S.add_mem ha hb) fun x =>
    ⟨⟨_, V.proj_mem_smallInvariants v.2 x⟩, h x _ _ (V.proj_mem x _), rfl⟩

variable {V}

/-- A homogeneous invariant vector that is not zero has degree in `ℓ Λ`. -/
theorem exists_eq_nsmul_of_mem_smallInvariants {x : Λ} {v : V.V} (hv : v ∈ V.smallInvariants)
    (hx : v ∈ V.weight x) (h0 : v ≠ 0) : ∃ y : Λ, x = orderOf q • y := by
  have hdvd : ∀ μ : Λ →+ ℤ, (orderOf q : ℤ) ∣ μ x := by
    intro μ
    have h := (V.mem_smallInvariants.1 hv).2.2 μ
    rw [V.K_apply μ x v hx] at h
    have h1 : ((q ^ μ x : ℂˣ) : ℂ) = 1 := smul_left_injective ℂ h0 (h.trans (one_smul ℂ v).symm)
    exact orderOf_dvd_iff_zpow_eq_one.2 (Units.ext h1)
  set b := Module.Free.chooseBasis ℤ Λ
  refine ⟨∑ j, (b.repr x j / (orderOf q : ℤ)) • b j, b.ext_elem fun j => ?_⟩
  rw [map_nsmul, Finsupp.smul_apply, b.repr_sum_self, nsmul_eq_mul]
  exact (Int.mul_ediv_cancel' (hdvd (b.coord j).toAddMonoidHom)).symm

variable (hq : G.IsFrobeniusOrder q)
include hq

/-- The divided powers `E_i^(n)`, `0 < n < ℓ`, kill the invariants. -/
theorem E_apply_eq_zero {v : V.V} (hv : v ∈ V.smallInvariants) (i : I) {n : ℕ} (h0 : n ≠ 0)
    (hn : n < orderOf q) : V.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [RestrictedUq.E_eq_dividedPower _ _ _ _ _ (hq.isUnit_qFactorial i hn), dividedPowerB,
    pow_succ, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
    (V.mem_smallInvariants.1 hv).1 i, map_zero, smul_zero]

/-- The divided powers `F_i^(n)`, `0 < n < ℓ`, kill the invariants. -/
theorem F_apply_eq_zero {v : V.V} (hv : v ∈ V.smallInvariants) (i : I) {n : ℕ} (h0 : n ≠ 0)
    (hn : n < orderOf q) : V.ρ (RestrictedUq.F G.latticeDatum ℂ q i n) v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [RestrictedUq.F_eq_dividedPower _ _ _ _ _ (hq.isUnit_qFactorial i hn), dividedPowerB,
    pow_succ, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
    (V.mem_smallInvariants.1 hv).2.1 i, map_zero, smul_zero]

/-- The binomial element `[K_i; c choose t]` multiplies an invariant vector of degree `x` by a
scalar, so that a following divided power `F_i^(n)`, `0 < n < ℓ`, kills it. -/
theorem F_kBinomial_apply_eq_zero {x : Λ} {v : V.V} (hv : v ∈ V.smallInvariants)
    (hx : v ∈ V.weight x) (i : I) (c : ℤ) (t : ℕ) {n : ℕ} (h0 : n ≠ 0) (hn : n < orderOf q) :
    V.ρ (RestrictedUq.F G.latticeDatum ℂ q i n)
      (V.ρ (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) v) = 0 := by
  rw [V.kBinomial_apply i c t x v hx, map_smul, F_apply_eq_zero hq hv i h0 hn, smul_zero]

/-- `E_i^(ℓ)` preserves the invariants. -/
theorem E_order_mem_smallInvariants {v : V.V} (hv : v ∈ V.smallInvariants) (i : I) :
    V.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q)) v ∈ V.smallInvariants := by
  obtain ⟨hE, hF, hK⟩ := V.mem_smallInvariants.1 hv
  have hl := hq.one_lt
  refine V.mem_smallInvariants.2 ⟨fun j => ?_, fun j => ?_, fun μ => ?_⟩
  · by_cases hji : i = j
    · subst hji
      rw [← Module.End.mul_apply, ← map_mul,
        show RestrictedUq.E G.latticeDatum ℂ q i 1 * RestrictedUq.E _ ℂ q i (orderOf q) =
            RestrictedUq.E G.latticeDatum ℂ q i (orderOf q) * RestrictedUq.E _ ℂ q i 1 by
          rw [RestrictedUq.E_mul_E, RestrictedUq.E_mul_E, Nat.add_comm 1,
            ← qBinomial_symm _ (Nat.le_add_right (orderOf q) 1), Nat.add_sub_cancel_left],
        map_mul, Module.End.mul_apply, hE, map_zero]
    · have h := congrArg (fun a => V.ρ a v)
        (RestrictedUq.sum_higherSerre_E G.latticeDatum ℂ q hji (hq.serreExp_le hji))
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, map_zero, LinearMap.zero_apply] at h
      rw [Finset.sum_eq_single 0] at h
      · simpa [RestrictedUq.E_zero] using h
      · intro r hr hr0
        rw [Finset.mem_range] at hr
        by_cases hrl : r = orderOf q
        · rw [hrl, Nat.sub_self, RestrictedUq.E_zero, map_one, Module.End.one_apply, hE,
            map_zero, smul_zero]
        · rw [E_apply_eq_zero hq hv i (by omega) (by omega), map_zero, map_zero, smul_zero]
      · intro h'
        exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h'
  · by_cases hji : i = j
    · subst hji
      refine LinearMap.congr_fun (f := (V.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) ∘ₗ
        V.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q))) ∘ₗ V.smallInvariants.subtype)
        (g := 0) (V.smallInvariants_linearMap_ext fun x w hw hx => ?_) ⟨v, hv⟩
      have h := congrArg (fun a => V.ρ a w)
        (RestrictedUq.E_mul_F G.latticeDatum ℂ q i (orderOf q) 1)
      rw [min_eq_right hl.le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
        LinearMap.add_apply, Module.End.mul_apply, Nat.sub_zero, Nat.sub_self,
        RestrictedUq.kBinomial_zero, RestrictedUq.F_zero, map_one, Module.End.one_apply,
        (V.mem_smallInvariants.1 hw).2.1 i, map_zero,
        E_apply_eq_zero hq hw i (show orderOf q - 1 ≠ 0 by omega) (by omega), add_zero] at h
      exact h.symm
    · rw [← Module.End.mul_apply, ← map_mul,
        ← (RestrictedUq.commute_E_F G.latticeDatum ℂ q hji (orderOf q) 1).eq, map_mul,
        Module.End.mul_apply, hF, map_zero]
  · rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_E, map_smul, LinearMap.smul_apply,
      map_mul, Module.End.mul_apply, hK, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one,
      one_smul]

/-- `F_i^(ℓ)` preserves the invariants. -/
theorem F_order_mem_smallInvariants {v : V.V} (hv : v ∈ V.smallInvariants) (i : I) :
    V.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q)) v ∈ V.smallInvariants := by
  obtain ⟨hE, hF, hK⟩ := V.mem_smallInvariants.1 hv
  have hl := hq.one_lt
  refine V.mem_smallInvariants.2 ⟨fun j => ?_, fun j => ?_, fun μ => ?_⟩
  · by_cases hji : j = i
    · subst hji
      refine LinearMap.congr_fun (f := (V.ρ (RestrictedUq.E G.latticeDatum ℂ q j 1) ∘ₗ
        V.ρ (RestrictedUq.F G.latticeDatum ℂ q j (orderOf q))) ∘ₗ V.smallInvariants.subtype)
        (g := 0) (V.smallInvariants_linearMap_ext fun x w hw hx => ?_) ⟨v, hv⟩
      have h := congrArg (fun a => V.ρ a w)
        (RestrictedUq.E_mul_F G.latticeDatum ℂ q j 1 (orderOf q))
      rw [min_eq_left hl.le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
        LinearMap.add_apply, Module.End.mul_apply, Nat.sub_zero, Nat.sub_self,
        RestrictedUq.kBinomial_zero, RestrictedUq.E_zero, map_one, Module.End.one_apply,
        (V.mem_smallInvariants.1 hw).1 j, map_zero,
        F_kBinomial_apply_eq_zero hq hw hx j _ 1 (show orderOf q - 1 ≠ 0 by omega) (by omega),
        add_zero] at h
      exact h
    · rw [← Module.End.mul_apply, ← map_mul,
        (RestrictedUq.commute_E_F G.latticeDatum ℂ q hji 1 (orderOf q)).eq, map_mul,
        Module.End.mul_apply, hE, map_zero]
  · by_cases hji : i = j
    · subst hji
      rw [← Module.End.mul_apply, ← map_mul,
        show RestrictedUq.F G.latticeDatum ℂ q i 1 * RestrictedUq.F _ ℂ q i (orderOf q) =
            RestrictedUq.F G.latticeDatum ℂ q i (orderOf q) * RestrictedUq.F _ ℂ q i 1 by
          rw [RestrictedUq.F_mul_F, RestrictedUq.F_mul_F, Nat.add_comm 1,
            ← qBinomial_symm _ (Nat.le_add_right (orderOf q) 1), Nat.add_sub_cancel_left],
        map_mul, Module.End.mul_apply, hF, map_zero]
    · have h := congrArg (fun a => V.ρ a v)
        (RestrictedUq.sum_higherSerre_F G.latticeDatum ℂ q hji (hq.serreExp_le hji))
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, map_zero, LinearMap.zero_apply] at h
      rw [Finset.sum_eq_single 0] at h
      · simpa [RestrictedUq.F_zero] using h
      · intro r hr hr0
        rw [Finset.mem_range] at hr
        by_cases hrl : r = orderOf q
        · rw [hrl, Nat.sub_self, RestrictedUq.F_zero, map_one, Module.End.one_apply, hF,
            map_zero, smul_zero]
        · rw [F_apply_eq_zero hq hv i (by omega) (by omega), map_zero, map_zero, smul_zero]
      · intro h'
        exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h'
  · rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_F, map_smul, LinearMap.smul_apply,
      map_mul, Module.End.mul_apply, hK, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, Units.val_one,
      one_smul]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (V)

/-- The operator of `h_μ` on the invariants: `⟨x, μ⟩ / ℓ` on degree `x`. -/
def invH (μ : Λ →+ ℤ) : Module.End ℂ V.smallInvariants :=
  (V.degreeScale fun x => (μ x : ℂ) / orderOf q).restrict
    fun _ hv => V.degreeScale_mem _ _ fun x => V.proj_mem_smallInvariants hv x

/-- The operator of `e_i` on the invariants, `E_i^(ℓ)`. -/
def invE (i : I) : Module.End ℂ V.smallInvariants :=
  (V.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q))).restrict
    fun _ hv => E_order_mem_smallInvariants hq hv i

/-- The operator of `f_i` on the invariants, `F_i^(ℓ)`. -/
def invF (i : I) : Module.End ℂ V.smallInvariants :=
  (V.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q))).restrict
    fun _ hv => F_order_mem_smallInvariants hq hv i

omit hq in
theorem invH_apply_of_mem (μ : Λ →+ ℤ) {x : Λ} (v : V.smallInvariants)
    (hx : (v : V.V) ∈ V.weight x) :
    (V.invH μ v : V.V) = ((μ x : ℂ) / orderOf q) • (v : V.V) :=
  V.degreeScale_of_mem _ hx

omit hq in
theorem lie_invH_invH (μ ν : Λ →+ ℤ) : ⁅V.invH μ, V.invH ν⁆ = 0 := by
  refine V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.zero_apply, Submodule.coe_sub, Submodule.coe_zero]
  have hν : ((V.invH ν ⟨v, hv⟩ : V.smallInvariants) : V.V) ∈ V.weight x := by
    rw [V.invH_apply_of_mem ν ⟨v, hv⟩ hx]
    exact (V.weight x).smul_mem _ hx
  have hμ : ((V.invH μ ⟨v, hv⟩ : V.smallInvariants) : V.V) ∈ V.weight x := by
    rw [V.invH_apply_of_mem μ ⟨v, hv⟩ hx]
    exact (V.weight x).smul_mem _ hx
  rw [V.invH_apply_of_mem μ _ hν, V.invH_apply_of_mem ν _ hμ, V.invH_apply_of_mem μ ⟨v, hv⟩ hx,
    V.invH_apply_of_mem ν ⟨v, hv⟩ hx, smul_smul, smul_smul, mul_comm, sub_self]

theorem lie_invH_invE (μ : Λ →+ ℤ) (i : I) :
    ⁅V.invH μ, V.invE hq i⁆ = (μ (G.root i) : ℂ) • V.invE hq i := by
  refine V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext ?_
  have hl : (orderOf q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (lt_trans one_pos hq.one_lt))
  have he : ((V.invE hq i ⟨v, hv⟩ : V.smallInvariants) : V.V) ∈
      V.weight (x + orderOf q • G.root i) := V.E_mem i (orderOf q) x v hx
  have hh : (V.invE hq i (V.invH μ ⟨v, hv⟩) : V.V) =
      ((μ x : ℂ) / orderOf q) • (V.invE hq i ⟨v, hv⟩ : V.V) := by
    change V.ρ _ (V.invH μ ⟨v, hv⟩ : V.V) = _ • V.ρ _ v
    rw [V.invH_apply_of_mem μ ⟨v, hv⟩ hx, map_smul]
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul, hh,
    V.invH_apply_of_mem μ _ he, ← sub_smul]
  congr 1
  rw [map_add, map_nsmul, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem lie_invH_invF (μ : Λ →+ ℤ) (i : I) :
    ⁅V.invH μ, V.invF hq i⁆ = -((μ (G.root i) : ℂ) • V.invF hq i) := by
  refine V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext ?_
  have hl : (orderOf q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (lt_trans one_pos hq.one_lt))
  have hf : ((V.invF hq i ⟨v, hv⟩ : V.smallInvariants) : V.V) ∈
      V.weight (x - orderOf q • G.root i) := V.F_mem i (orderOf q) x v hx
  have hh : (V.invF hq i (V.invH μ ⟨v, hv⟩) : V.V) =
      ((μ x : ℂ) / orderOf q) • (V.invF hq i ⟨v, hv⟩ : V.V) := by
    change V.ρ _ (V.invH μ ⟨v, hv⟩ : V.V) = _ • V.ρ _ v
    rw [V.invH_apply_of_mem μ ⟨v, hv⟩ hx, map_smul]
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply, Submodule.coe_sub,
    Submodule.coe_neg, Submodule.coe_smul, hh, V.invH_apply_of_mem μ _ hf, ← sub_smul, ← neg_smul]
  congr 1
  rw [map_sub, map_nsmul, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem lie_invE_invF (i : I) : ⁅V.invE hq i, V.invF hq i⁆ = V.invH (G.coroot i) := by
  refine V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext ?_
  have hl := hq.one_lt
  have hlC : (orderOf q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_cases h0 : v = 0
  · subst h0
    rw [show (⟨0, hv⟩ : V.smallInvariants) = 0 from rfl, map_zero, map_zero]
  obtain ⟨y, hy⟩ := exists_eq_nsmul_of_mem_smallInvariants hv hx h0
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, Submodule.coe_sub, V.invH_apply_of_mem _ ⟨v, hv⟩ hx]
  change V.ρ _ (V.ρ _ v) - V.ρ _ (V.ρ _ v) = _
  rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.E_mul_F, map_sum, LinearMap.sum_apply,
    min_self, Finset.sum_eq_add 0 (orderOf q) (by omega)]
  · rw [RestrictedUq.kBinomial_zero, mul_one, Nat.sub_zero, map_mul,
      Module.End.mul_apply, Nat.sub_self, RestrictedUq.F_zero, RestrictedUq.E_zero, one_mul,
      mul_one, add_sub_cancel_left, V.kBinomial_apply i _ _ x v hx]
    congr 1
    rw [show G.coroot i x + (2 * ((orderOf q : ℕ) : ℤ) - orderOf q - orderOf q) =
        (orderOf q : ℤ) * G.coroot i y by rw [hy, map_nsmul, nsmul_eq_mul]; ring,
      qBinomialInt_mul_order_self (hq.isPrimitiveRoot_pow_d i) hl hq.odd, hy, map_nsmul,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hlC]
  · intro t ht hne
    rw [Finset.mem_range] at ht
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      E_apply_eq_zero hq hv i (by omega) (by omega), map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem lie_invE_invF_of_ne {i j : I} (hij : i ≠ j) : ⁅V.invE hq i, V.invF hq j⁆ = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, Submodule.coe_sub, LinearMap.zero_apply, Submodule.coe_zero]
  change V.ρ _ (V.ρ _ (v : V.V)) - V.ρ _ (V.ρ _ (v : V.V)) = 0
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
    (RestrictedUq.commute_E_F G.latticeDatum ℂ q hij _ _).eq, sub_self]

variable {V} (hV : isLocallyFiniteDim G ℂ q V)
include hV

/-- Every invariant lies in a finite-dimensional subspace stable under the operators of the
generators of the Lie algebra. -/
theorem exists_finite_invariants (v : V.smallInvariants) :
    ∃ P : Submodule ℂ V.smallInvariants, v ∈ P ∧ FiniteDimensional ℂ P ∧
      (∀ i, ∀ w ∈ P, V.invE hq i w ∈ P) ∧ (∀ i, ∀ w ∈ P, V.invF hq i w ∈ P) ∧
      ∀ μ, ∀ w ∈ P, V.invH μ w ∈ P := by
  obtain ⟨N, hv, hN, hρ, hg⟩ := hV (v : V.V)
  refine ⟨N.comap V.smallInvariants.subtype, hv, ?_, fun i w hw => hρ _ _ hw,
    fun i w hw => hρ _ _ hw, fun μ w hw => V.degreeScale_mem N _ fun x => V.proj_mem_of_le hg hw x⟩
  exact Module.Finite.of_injective
    ((V.smallInvariants.subtype ∘ₗ Submodule.subtype _).codRestrict N fun w => w.2)
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun w : N => (w : V.V)) h :))

theorem serre_invE {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ (Module.End ℂ V.smallInvariants) (V.invE hq i) ^ G.cartan.serreExp i j)
      (V.invE hq j) = 0 := by
  have ha := G.cartan.cartan_nonpos i j hij
  rw [show G.cartan.serreExp i j = (-G.cartan.cartan i j).toNat + 1 by
    rw [CartanDatum.serreExp]; omega]
  have hn : (G.cartan.cartan i j : ℂ) = -((-G.cartan.cartan i j).toNat : ℂ) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  refine LieAlgebra.ad_pow_succ_eq_zero_of_sl2_of_forall_exists (V.lie_invE_invF hq i) ?_ ?_ ?_ ?_
    fun v => ?_
  · rw [V.lie_invH_invE hq, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat]
  · rw [V.lie_invH_invF hq, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat]
  · rw [← lie_skew, V.lie_invE_invF_of_ne hq hij.symm, neg_zero]
  · rw [V.lie_invH_invE hq, G.coroot_root]
    exact LinearMap.ext fun w => (congrArg (· • V.invE hq j w) hn).trans (neg_smul _ _)
  · obtain ⟨P, hv, hP, hE, hF, hH⟩ := exists_finite_invariants hq hV v
    exact ⟨P, hv, hP, hE i, hF i, hH _, hE j⟩

theorem serre_invF {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ (Module.End ℂ V.smallInvariants) (V.invF hq i) ^ G.cartan.serreExp i j)
      (V.invF hq j) = 0 := by
  have ha := G.cartan.cartan_nonpos i j hij
  rw [show G.cartan.serreExp i j = (-G.cartan.cartan i j).toNat + 1 by
    rw [CartanDatum.serreExp]; omega]
  have hn : (G.cartan.cartan i j : ℂ) = -((-G.cartan.cartan i j).toNat : ℂ) := by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  refine LieAlgebra.ad_pow_succ_eq_zero_of_sl2_of_forall_exists (E := V.invF hq i)
    (F := V.invE hq i) (H := -V.invH (G.coroot i)) ?_ ?_ ?_ ?_ ?_ fun v => ?_
  · rw [← lie_skew, V.lie_invE_invF hq]
  · rw [neg_lie, V.lie_invH_invF hq, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat, neg_neg]
  · rw [neg_lie, V.lie_invH_invE hq, G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat]
  · exact V.lie_invE_invF_of_ne hq hij
  · rw [neg_lie, V.lie_invH_invF hq, G.coroot_root, neg_neg]
    exact LinearMap.ext fun w => (congrArg (· • V.invF hq j w) hn).trans (neg_smul _ _)
  · obtain ⟨P, hv, hP, hE, hF, hH⟩ := exists_finite_invariants hq hV v
    exact ⟨P, hv, hP, hF i, hE i, fun w hw => P.neg_mem (hH _ w hw), hF j⟩

/-- One action of `U(𝔤)` on the invariants of the small quantum group has `e_i`, `f_i` act as
`E_i^(ℓ)`, `F_i^(ℓ)` and `h_μ` multiply degree `x` by `⟨x, μ⟩ / ℓ`. -/
theorem existsUnique_invariantsAction :
    ∃! ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V.smallInvariants,
      (∀ μ x (v : V.smallInvariants), (v : V.V) ∈ V.weight x →
        (ρ (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) v : V.V) =
          ((μ x : ℂ) / orderOf q) • (v : V.V)) ∧
      (∀ i (v : V.smallInvariants), (ρ (envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i)) v : V.V) =
        V.ρ (RestrictedUq.E G.latticeDatum ℂ q i (orderOf q)) v) ∧
      ∀ i (v : V.smallInvariants), (ρ (envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i)) v : V.V) =
        V.ρ (RestrictedUq.F G.latticeDatum ℂ q i (orderOf q)) v := by
  refine ⟨envelopingAlgebra.lift G ℂ
    (lieAlgebra.lift G
      { toFun := V.invH
        map_zero' := V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext (by
          rw [V.invH_apply_of_mem 0 ⟨v, hv⟩ hx, AddMonoidHom.zero_apply, Int.cast_zero, zero_div,
            zero_smul, LinearMap.zero_apply, Submodule.coe_zero])
        map_add' := fun μ ν => V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext (by
          rw [LinearMap.add_apply, Submodule.coe_add, V.invH_apply_of_mem _ ⟨v, hv⟩ hx,
            V.invH_apply_of_mem μ ⟨v, hv⟩ hx, V.invH_apply_of_mem ν ⟨v, hv⟩ hx,
            AddMonoidHom.add_apply, Int.cast_add, add_div, add_smul]) }
      (V.invE hq) (V.invF hq) V.lie_invH_invH (V.lie_invH_invE hq) (V.lie_invH_invF hq)
      (V.lie_invE_invF hq) (fun _ _ => V.lie_invE_invF_of_ne hq)
      (fun _ _ => serre_invE hq hV) (fun _ _ => serre_invF hq hV)),
    ⟨fun μ x v hv => ?_, fun i v => ?_, fun i v => ?_⟩, ?_⟩
  · rw [envelopingAlgebra.lift_ι, lieAlgebra.lift_h]
    exact V.invH_apply_of_mem μ v hv
  · rw [envelopingAlgebra.lift_ι, lieAlgebra.lift_e]
    rfl
  · rw [envelopingAlgebra.lift_ι, lieAlgebra.lift_f]
    rfl
  intro σ ⟨hh, he, hf⟩
  refine AlgHom.ext fun a => LinearMap.ext fun v =>
    (envelopingAlgebra.isRepHom_of_generators (ρ := σ) LinearMap.id (fun μ w => ?_) (fun i w => ?_)
      (fun i w => ?_)).apply a v
  · rw [envelopingAlgebra.lift_ι, lieAlgebra.lift_h]
    exact LinearMap.congr_fun (f := σ _) (g := V.invH μ)
      (V.smallInvariants_linearMap_ext fun x u hu hx => Subtype.ext
        ((hh μ x ⟨u, hu⟩ hx).trans (V.invH_apply_of_mem μ ⟨u, hu⟩ hx).symm)) w
  · rw [envelopingAlgebra.lift_ι, lieAlgebra.lift_e]
    exact Subtype.ext (he i w)
  · rw [envelopingAlgebra.lift_ι, lieAlgebra.lift_f]
    exact Subtype.ext (hf i w)

/-- The action of `U(𝔤)` on the invariants: the one with the values of
`existsUnique_invariantsAction` on the generators. -/
def invariantsAction : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V.smallInvariants :=
  (existsUnique_invariantsAction hq hV).choose

@[simp]
theorem invariantsAction_h (μ : Λ →+ ℤ) :
    invariantsAction hq hV (envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ μ)) = V.invH μ :=
  V.smallInvariants_linearMap_ext fun x v hv hx => Subtype.ext
    (((existsUnique_invariantsAction hq hV).choose_spec.1.1 μ x ⟨v, hv⟩ hx).trans
      (V.invH_apply_of_mem μ ⟨v, hv⟩ hx).symm)

@[simp]
theorem invariantsAction_e (i : I) :
    invariantsAction hq hV (envelopingAlgebra.ι G ℂ (lieAlgebra.e G ℂ i)) = V.invE hq i :=
  LinearMap.ext fun v => Subtype.ext ((existsUnique_invariantsAction hq hV).choose_spec.1.2.1 i v)

@[simp]
theorem invariantsAction_f (i : I) :
    invariantsAction hq hV (envelopingAlgebra.ι G ℂ (lieAlgebra.f G ℂ i)) = V.invF hq i :=
  LinearMap.ext fun v => Subtype.ext ((existsUnique_invariantsAction hq hV).choose_spec.1.2.2 i v)

/-- The invariants are locally finite-dimensional over `U(𝔤)`. -/
theorem exists_finite_invariantsAction (v : V.smallInvariants) :
    ∃ P : Submodule ℂ V.smallInvariants, v ∈ P ∧ Module.Finite ℂ P ∧
      ∀ a, ∀ w ∈ P, invariantsAction hq hV a w ∈ P := by
  obtain ⟨P, hv, hP, hE, hF, hH⟩ := exists_finite_invariants hq hV v
  exact ⟨P, hv, hP, fun a w hw => envelopingAlgebra.map_mem_of_generators _ P
    (fun μ => by rw [invariantsAction_h]; exact hH μ)
    (fun i => by rw [invariantsAction_e]; exact hE i)
    (fun i => by rw [invariantsAction_f]; exact hF i) a hw⟩

/-- An invariant vector of degree `ℓ y` has weight `y`. -/
theorem mem_weightSpace_of_mem_weight {y : Λ} {v : V.smallInvariants}
    (hv : (v : V.V) ∈ V.weight (orderOf q • y)) :
    v ∈ envelopingAlgebra.weightSpace G ℂ (invariantsAction hq hV) y := by
  refine envelopingAlgebra.mem_weightSpace.2 fun μ => Subtype.ext ?_
  rw [invariantsAction_h, V.invH_apply_of_mem μ v hv, Submodule.coe_smul, map_nsmul, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.ne_of_gt (lt_trans one_pos hq.one_lt)))]

omit hq hV in
/-- The invariants are spanned by their homogeneous vectors of degrees in `ℓ Λ`. -/
theorem iSup_comap_weight_smallInvariants :
    ⨆ y : Λ, (V.weight (orderOf q • y)).comap V.smallInvariants.subtype = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  set S := ⨆ y : Λ, (V.weight (orderOf q • y)).comap V.smallInvariants.subtype
  have h : (v : V.V) ∈ S.map V.smallInvariants.subtype := by
    rw [← V.finsum_proj (v : V.V)]
    refine finsum_induction (· ∈ S.map V.smallInvariants.subtype) (Submodule.zero_mem _)
      (fun _ _ ha hb => Submodule.add_mem _ ha hb) fun x => ?_
    by_cases h0 : V.proj x (v : V.V) = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨y, hy⟩ := exists_eq_nsmul_of_mem_smallInvariants
        (V.proj_mem_smallInvariants v.2 x) (V.proj_mem x _) h0
      exact ⟨⟨_, V.proj_mem_smallInvariants v.2 x⟩,
        Submodule.mem_iSup_of_mem y (show V.proj x (v : V.V) ∈ V.weight (orderOf q • y) by rw [← hy]; exact V.proj_mem x _), rfl⟩
  obtain ⟨w, hw, hwv⟩ := h
  obtain rfl : w = v := Subtype.ext hwv
  exact hw

/-- The invariants are the sum of their weight spaces. -/
theorem iSup_weightSpace_invariantsAction :
    ⨆ y, envelopingAlgebra.weightSpace G ℂ (invariantsAction hq hV) y = ⊤ :=
  top_le_iff.1 ((iSup_comap_weight_smallInvariants (V := V)).ge.trans
    (iSup_mono fun _ _ hv => mem_weightSpace_of_mem_weight hq hV hv))

/-- An invariant vector has weight `y` only if it has degree `ℓ y`. -/
theorem mem_weight_of_mem_weightSpace {y : Λ} {v : V.smallInvariants}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ (invariantsAction hq hV) y) :
    (v : V.V) ∈ V.weight (orderOf q • y) :=
  Submodule.le_of_le_of_iSupIndep (fun _ _ hw => mem_weightSpace_of_mem_weight hq hV hw)
    (iSup_comap_weight_smallInvariants (V := V)) (envelopingAlgebra.iSupIndep_weightSpace _) y hv

end LusztigRep

end QuantumGroup

end
