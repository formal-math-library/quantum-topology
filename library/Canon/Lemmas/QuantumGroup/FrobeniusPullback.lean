/-
Modules over the enveloping algebra pulled back along the quantum Frobenius homomorphism.
-/
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorHopf

/-!
# Pull-back along the quantum Frobenius homomorphism

Let `Fr` have the laws of the quantum Frobenius homomorphism at a root of unity `q` of odd order
`ℓ > 1`, prime to the symmetrizers.  A module over `U(𝔤)` becomes a module over `U_q^L`, in
which a vector of weight `y` has degree `ℓ y`: the Cartan part acts through its evaluation at
`ℓ y`, and the divided powers shift the degree accordingly.
-/

open Finset TensorProduct

noncomputable section

namespace QuantumGroup.ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

namespace IsFrobeniusOrder

variable (hq : G.IsFrobeniusOrder q)
include hq

/-- Multiplication by `ℓ` on the weight lattice is injective. -/
theorem nsmul_injective : Function.Injective fun y : Λ => orderOf q • y := by
  intro a b hab
  refine (Module.Free.chooseBasis ℤ Λ).ext_elem fun j => ?_
  have h := congrArg (fun z => (Module.Free.chooseBasis ℤ Λ).repr z j) hab
  simp only [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (Nat.ne_of_gt (lt_trans one_pos hq.one_lt))) h

end IsFrobeniusOrder

namespace IsQuantumFrobenius

variable {Fr : G.HopfHom q} (hq : G.IsFrobeniusOrder q) (hFr : G.IsQuantumFrobenius q Fr)
include hq hFr

/-- `Fr (E_i^(n))` for `n = m ℓ`. -/
theorem map_E_mul (i : I) (m : ℕ) :
    Fr (RestrictedUq.E G.latticeDatum ℂ q i (m * orderOf q)) = envelopingAlgebra.E G ℂ i m :=
  hFr.map_E_mul_orderOf (Nat.ne_of_gt (lt_trans one_pos hq.one_lt)) i m

/-- `Fr (F_i^(n))` for `n = m ℓ`. -/
theorem map_F_mul (i : I) (m : ℕ) :
    Fr (RestrictedUq.F G.latticeDatum ℂ q i (m * orderOf q)) = envelopingAlgebra.F G ℂ i m :=
  hFr.map_F_mul_orderOf (Nat.ne_of_gt (lt_trans one_pos hq.one_lt)) i m

omit hq in
/-- `Fr [K_i; 0 choose t] = 0` for `0 < t < ℓ`. -/
theorem map_kBinomial_of_lt (i : I) {t : ℕ} (h0 : t ≠ 0) (ht : t < orderOf q) :
    Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 t) = 0 := by
  have hE : ∀ a, a ≠ 0 → a < orderOf q → Fr (RestrictedUq.E G.latticeDatum ℂ q i a) = 0 :=
    fun a ha ha' => hFr.map_E_of_not_dvd i (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) ha')
  have h := congrArg Fr (RestrictedUq.E_mul_F G.latticeDatum ℂ q i t t)
  rw [map_mul, hE t h0 ht, zero_mul, map_sum, min_self, Finset.sum_eq_single t] at h
  · rw [Nat.sub_self, RestrictedUq.F_zero, RestrictedUq.E_zero, one_mul, mul_one,
      show (2 * (t : ℤ) - t - t) = 0 by ring] at h
    exact h.symm
  · intro a ha hat
    rw [Finset.mem_range] at ha
    rw [map_mul, hE (t - a) (by omega) (by omega), mul_zero]
  · intro h'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self t)) h'

/-- `Fr [K_i; 0 choose ℓ] = h_(α_i^∨)`. -/
theorem map_kBinomial_order (i : I) :
    Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 (orderOf q)) =
      envelopingAlgebra.ι G ℂ (lieAlgebra.h G ℂ (G.coroot i)) := by
  have hl := hq.one_lt
  have h := congrArg Fr (RestrictedUq.E_mul_F G.latticeDatum ℂ q i (orderOf q) (orderOf q))
  have he := hFr.map_E_mul hq i 1
  have hf := hFr.map_F_mul hq i 1
  rw [one_mul, envelopingAlgebra.E_one] at he
  rw [one_mul, envelopingAlgebra.F_one] at hf
  rw [map_mul, he, hf, map_sum, min_self, Finset.sum_eq_add 0 (orderOf q) (by omega)] at h
  · rw [RestrictedUq.kBinomial_zero, mul_one, Nat.sub_zero, map_mul, he, hf, Nat.sub_self,
      RestrictedUq.F_zero, RestrictedUq.E_zero, one_mul, mul_one,
      show (2 * (orderOf q : ℤ) - orderOf q - orderOf q) = 0 by ring] at h
    rw [← lieAlgebra.lie_e_f G ℂ i, envelopingAlgebra.ι_lie, h, add_sub_cancel_left]
  · intro a ha hne
    rw [Finset.mem_range] at ha
    rw [map_mul, hFr.map_E_of_not_dvd i (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      mul_zero]
  · intro h'
    exact absurd (Finset.mem_range.2 (by omega)) h'
  · intro h'
    exact absurd (Finset.mem_range.2 (by omega)) h'

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V)

omit hq hFr in
/-- Every `K_μ` acts trivially on a module pulled back along `Fr`. -/
theorem pullback_K_apply (Fr : G.HopfHom q) (μ : Λ →+ ℤ) (v : V) :
    ρ (Fr (RestrictedUq.K G.latticeDatum ℂ q μ)) v = v := by
  rw [map_K_eq_one, map_one, Module.End.one_apply]

/-- On a vector of weight `y` the binomial element `[K_i; c choose t]` acts through `Fr` by
`[ℓ ⟨y, α_i^∨⟩ + c choose t]` at `q_i`. -/
theorem kBinomial_apply_of_mem_weightSpace {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) (i : I) (c : ℤ) (t : ℕ) :
    ρ (Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t)) v =
      qBinomialInt (q ^ G.cartan.d i) ((orderOf q : ℤ) * G.coroot i y + c) t • v := by
  have hl := hq.one_lt
  have hv' := hq.isPrimitiveRoot_pow_d i
  set M : ℤ := (orderOf q : ℤ) * G.coroot i y with hM
  have hM1 : (((q ^ G.cartan.d i) ^ M : ℂˣ) : ℂ) = 1 := by
    rw [hM, zpow_mul, zpow_natCast, hv'.pow_eq_one, one_zpow, Units.val_one]
  suffices h0 : ∀ t, ρ (Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i 0 t)) v =
      qBinomialInt (q ^ G.cartan.d i) M t • v by
    refine RestrictedUq.kBinomial_apply_of_zero
      (ρ.comp (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) i M ?_ h0 c t
    rw [hM1, one_smul]
    exact pullback_K_apply ρ Fr _ v
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases lt_trichotomy t (orderOf q) with ht | ht | ht
    · by_cases h0 : t = 0
      · subst h0
        rw [RestrictedUq.kBinomial_zero, map_one, map_one, Module.End.one_apply,
          qBinomialInt_zero_right, one_smul]
      · rw [hFr.map_kBinomial_of_lt i h0 ht, map_zero, LinearMap.zero_apply, hM,
          qBinomialInt_mul_order hv' hl hq.odd _ (Nat.pos_of_ne_zero h0) ht, zero_smul]
    · subst ht
      rw [hFr.map_kBinomial_order hq i, envelopingAlgebra.mem_weightSpace.1 hv, hM,
        qBinomialInt_mul_order_self hv' hl hq.odd]
    · obtain ⟨b, rfl⟩ : ∃ b, t = orderOf q + b := ⟨t - orderOf q, by omega⟩
      have hshift : ρ (Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i
          (0 - (orderOf q : ℤ)) b)) v =
          qBinomialInt (q ^ G.cartan.d i) (M - orderOf q) b • v := by
        rw [RestrictedUq.kBinomial_eq_sum, map_sum, map_sum, LinearMap.sum_apply, zero_sub,
          sub_eq_add_neg, qBinomialInt_add, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, LinearMap.smul_apply, map_mul, map_mul, Module.End.mul_apply,
          ih (b - j) (by omega), map_pow, map_K_eq_one, one_pow, map_one,
          Module.End.one_apply, smul_smul, hM1]
        congr 1
        ring
      have hc : qBinomial (q ^ G.cartan.d i) (orderOf q + b) (orderOf q) ≠ 0 := by
        rw [← Nat.div_add_mod (orderOf q + b) (orderOf q),
          qBinomial_mul_order_add hv' hl hq.odd _ (Nat.mod_lt _ (by omega)), Nat.cast_ne_zero]
        exact Nat.ne_of_gt (Nat.div_pos (by omega) (by omega))
      have h := congrArg (fun a => ρ (Fr a) v)
        (RestrictedUq.kBinomial_mul_kBinomial G.latticeDatum ℂ q i 0 (orderOf q) b)
      simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply, hshift] at h
      rw [ih (orderOf q) ht, smul_smul, mul_comm, ← qBinomial_mul_qBinomialInt, ← smul_smul]
        at h
      exact (smul_right_injective V hc h.symm)

variable (q) in
omit hq hFr in
/-- The degrees of a module pulled back along `Fr`: the vectors of weight `y` have degree
`ℓ y`. -/
def pullbackWeight (x : Λ) : Submodule ℂ V :=
  ⨆ (y : Λ) (_ : orderOf q • y = x), envelopingAlgebra.weightSpace G ℂ ρ y

omit hq hFr in
theorem weightSpace_le_pullbackWeight (y : Λ) :
    envelopingAlgebra.weightSpace G ℂ ρ y ≤ pullbackWeight q ρ (orderOf q • y) :=
  le_iSup₂ (f := fun z (_ : orderOf q • z = orderOf q • y) =>
    envelopingAlgebra.weightSpace G ℂ ρ z) y rfl

omit hFr in
/-- The piece of degree `ℓ y` consists of the vectors of weight `y`. -/
theorem pullbackWeight_nsmul (y : Λ) :
    pullbackWeight q ρ (orderOf q • y) = envelopingAlgebra.weightSpace G ℂ ρ y :=
  le_antisymm (iSup₂_le fun _ hz => (hq.nsmul_injective hz) ▸ le_rfl)
    (weightSpace_le_pullbackWeight ρ y)

omit hq hFr in
/-- A vector of a degree outside `ℓ Λ` is zero. -/
theorem pullbackWeight_eq_bot {x : Λ} (hx : ∀ y : Λ, orderOf q • y ≠ x) :
    pullbackWeight q ρ x = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun y hy => absurd hy (hx y))

omit hq hFr in
/-- To prove a closed property of the vectors of degree `x` it is enough to prove it for those
of weight `y` with `ℓ y = x`. -/
theorem pullbackWeight_induction {P : Submodule ℂ V} {x : Λ} {v : V}
    (hv : v ∈ pullbackWeight q ρ x)
    (h : ∀ y : Λ, orderOf q • y = x → ∀ w ∈ envelopingAlgebra.weightSpace G ℂ ρ y, w ∈ P) :
    v ∈ P :=
  (iSup₂_le h : pullbackWeight q ρ x ≤ P) hv

omit hFr in
/-- The pieces of the pulled back grading are independent. -/
theorem iSupIndep_pullbackWeight : iSupIndep (pullbackWeight q ρ) := by
  intro x
  by_cases hx : ∃ y : Λ, orderOf q • y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [pullbackWeight_nsmul hq]
    refine (envelopingAlgebra.iSupIndep_weightSpace ρ y).mono_right (iSup₂_le fun x' hx' =>
      iSup₂_le fun z hz => le_iSup₂ (f := fun z (_ : z ≠ y) =>
        envelopingAlgebra.weightSpace G ℂ ρ z) z ?_)
    rintro rfl
    exact hx' hz.symm
  · rw [pullbackWeight_eq_bot ρ fun y hy => hx ⟨y, hy⟩]
    exact disjoint_bot_left

omit hq hFr in
/-- The pieces of the pulled back grading span a module spanned by its weight vectors. -/
theorem iSup_pullbackWeight (htop : ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y = ⊤) :
    ⨆ x, pullbackWeight q ρ x = ⊤ :=
  top_le_iff.1 (htop ▸ iSup_le fun y =>
    (weightSpace_le_pullbackWeight ρ y).trans (le_iSup (pullbackWeight q ρ) _))

omit hq hFr in
/-- `e_i ^ m` raises the weight by `m α_i`. -/
theorem ι_e_pow_mem_weightSpace (i : I) (m : ℕ) {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) :
    ρ (envelopingAlgebra.E G ℂ i m) v ∈
      envelopingAlgebra.weightSpace G ℂ ρ (y + m • G.root i) := by
  rw [envelopingAlgebra.E, map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  induction m with
  | zero => rwa [pow_zero, map_one, Module.End.one_apply, zero_smul, add_zero]
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact envelopingAlgebra.ι_e_mem_weightSpace ρ i ih

omit hq hFr in
/-- `f_i ^ m` lowers the weight by `m α_i`. -/
theorem ι_f_pow_mem_weightSpace (i : I) (m : ℕ) {y : Λ} {v : V}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y) :
    ρ (envelopingAlgebra.F G ℂ i m) v ∈
      envelopingAlgebra.weightSpace G ℂ ρ (y - m • G.root i) := by
  rw [envelopingAlgebra.F, map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  induction m with
  | zero => rwa [pow_zero, map_one, Module.End.one_apply, zero_smul, sub_zero]
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, succ_nsmul, ← sub_sub]
    exact envelopingAlgebra.ι_f_mem_weightSpace ρ i ih

/-- `E_i^(n)` raises the pulled back degree by `n α_i`. -/
theorem E_mem_pullbackWeight (i : I) (n : ℕ) {x : Λ} {v : V} (hv : v ∈ pullbackWeight q ρ x) :
    ρ (Fr (RestrictedUq.E G.latticeDatum ℂ q i n)) v ∈
      pullbackWeight q ρ (x + n • G.root i) := by
  refine pullbackWeight_induction ρ (P := (pullbackWeight q ρ (x + n • G.root i)).comap _) hv
    fun y hy w hw => ?_
  rw [Submodule.mem_comap]
  by_cases hn : orderOf q ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [← hy, mul_comm (orderOf q) m, hFr.map_E_mul hq, mul_comm m, mul_nsmul', ← nsmul_add]
    exact weightSpace_le_pullbackWeight ρ _ (ι_e_pow_mem_weightSpace ρ i m hw)
  · rw [hFr.map_E_of_not_dvd i hn, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- `F_i^(n)` lowers the pulled back degree by `n α_i`. -/
theorem F_mem_pullbackWeight (i : I) (n : ℕ) {x : Λ} {v : V} (hv : v ∈ pullbackWeight q ρ x) :
    ρ (Fr (RestrictedUq.F G.latticeDatum ℂ q i n)) v ∈
      pullbackWeight q ρ (x - n • G.root i) := by
  refine pullbackWeight_induction ρ (P := (pullbackWeight q ρ (x - n • G.root i)).comap _) hv
    fun y hy w hw => ?_
  rw [Submodule.mem_comap]
  by_cases hn : orderOf q ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [← hy, mul_comm (orderOf q) m, hFr.map_F_mul hq, mul_comm m, mul_nsmul', ← nsmul_sub]
    exact weightSpace_le_pullbackWeight ρ _ (ι_f_pow_mem_weightSpace ρ i m hw)
  · rw [hFr.map_F_of_not_dvd i hn, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- `[K_i; c choose t]` acts on the piece of degree `x` by its value at `x`. -/
theorem kBinomial_apply_of_mem_pullbackWeight (i : I) (c : ℤ) (t : ℕ) {x : Λ} {v : V}
    (hv : v ∈ pullbackWeight q ρ x) :
    ρ (Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t)) v =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  refine pullbackWeight_induction ρ
    (P := LinearMap.eqLocus (ρ (Fr (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t)))
      (qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • (LinearMap.id : V →ₗ[ℂ] V))) hv fun y hy w hw => ?_
  change ρ (Fr _) w = qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • w
  rw [hFr.kBinomial_apply_of_mem_weightSpace hq ρ hw, ← hy, map_nsmul, nsmul_eq_mul]

omit hq hFr in
/-- A locally finite module has only finitely many weights `y + m α` among the images of a
vector. -/
theorem finite_setOf_ne_zero {N : Submodule ℂ V} [Module.Finite ℂ N] {y a : Λ} (ha : a ≠ 0)
    (f : ℕ → V) (hN : ∀ m, f m ∈ N)
    (hf : ∀ m, f m ∈ envelopingAlgebra.weightSpace G ℂ ρ (y + m • a)) :
    {m : ℕ | f m ≠ 0}.Finite := by
  let W : Λ → Submodule ℂ N := fun z => (envelopingAlgebra.weightSpace G ℂ ρ z).comap N.subtype
  have hW : iSupIndep W := fun z => by
    refine Submodule.disjoint_def.2 fun u hu hu' => Subtype.ext ?_
    refine Submodule.disjoint_def.1 (envelopingAlgebra.iSupIndep_weightSpace ρ z) _ hu
      (?_ : N.subtype u ∈ _)
    refine (Submodule.map_le_iff_le_comap.2 (iSup₂_le fun z' hz' => ?_)) ⟨u, hu', rfl⟩
    exact Submodule.comap_mono (le_iSup₂ (f := fun z' (_ : z' ≠ z) =>
      envelopingAlgebra.weightSpace G ℂ ρ z') z' hz')
  refine (((WellFoundedGT.finite_ne_bot_of_iSupIndep hW).preimage
    (Set.injOn_of_injective (f := fun m : ℕ => y + m • a) ?_))).subset fun m hm => ?_
  · intro m m' h
    have h' : ((m : ℤ) - m') • a = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_zero]
      exact add_left_cancel h
    have := (smul_eq_zero.1 h').resolve_right ha
    omega
  · intro hbot
    have hmem : (⟨f m, hN m⟩ : N) ∈ W (y + m • a) := hf m
    rw [hbot, Submodule.mem_bot] at hmem
    exact hm (congrArg Subtype.val hmem)

omit hq hFr in
theorem root_ne_zero (i : I) : G.root i ≠ 0 := fun h => by
  have := G.coroot_root i i
  rw [h, map_zero, G.cartan.cartan_diag] at this
  norm_num at this

/-- Only finitely many `E_i^(n)` do not kill a given vector of a pulled back module that is
locally finite and spanned by its weight vectors. -/
theorem finite_pullback_E
    (hfin : ∀ v, ∃ N : Submodule ℂ V, v ∈ N ∧ Module.Finite ℂ N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N)
    (htop : ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y = ⊤) (i : I) (v : V) :
    {n : ℕ | ρ (Fr (RestrictedUq.E G.latticeDatum ℂ q i n)) v ≠ 0}.Finite := by
  have hv : v ∈ ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y := htop ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem y v hv =>
    obtain ⟨N, hvN, _, hN⟩ := hfin v
    refine ((finite_setOf_ne_zero ρ (root_ne_zero (G := G) i)
      (fun m => ρ (envelopingAlgebra.E G ℂ i m) v) (fun m => hN _ v hvN)
      (fun m => ι_e_pow_mem_weightSpace ρ i m hv)).image (· * orderOf q)).subset fun n hn => ?_
    by_cases hd : orderOf q ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, fun h0 => hn (by rw [mul_comm, hFr.map_E_mul hq]; exact h0), mul_comm _ _⟩
    · exact absurd (by rw [hFr.map_E_of_not_dvd i hd, map_zero, LinearMap.zero_apply]) hn
  | zero => simp
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by rw [map_add, h.1, h.2, add_zero])

/-- Only finitely many `F_i^(n)` do not kill a given vector of a pulled back module that is
locally finite and spanned by its weight vectors. -/
theorem finite_pullback_F
    (hfin : ∀ v, ∃ N : Submodule ℂ V, v ∈ N ∧ Module.Finite ℂ N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N)
    (htop : ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y = ⊤) (i : I) (v : V) :
    {n : ℕ | ρ (Fr (RestrictedUq.F G.latticeDatum ℂ q i n)) v ≠ 0}.Finite := by
  have hv : v ∈ ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y := htop ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem y v hv =>
    obtain ⟨N, hvN, _, hN⟩ := hfin v
    refine ((finite_setOf_ne_zero ρ (neg_ne_zero.2 (root_ne_zero (G := G) i))
      (fun m => ρ (envelopingAlgebra.F G ℂ i m) v) (fun m => hN _ v hvN)
      (fun m => by
        rw [smul_neg, ← sub_eq_add_neg]
        exact ι_f_pow_mem_weightSpace ρ i m hv)).image (· * orderOf q)).subset fun n hn => ?_
    by_cases hd : orderOf q ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, fun h0 => hn (by rw [mul_comm, hFr.map_F_mul hq]; exact h0), mul_comm _ _⟩
    · exact absurd (by rw [hFr.map_F_of_not_dvd i hd, map_zero, LinearMap.zero_apply]) hn
  | zero => simp
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hn (by rw [map_add, h.1, h.2, add_zero])

omit hq hFr in
/-- A finite-dimensional subspace stable under `U(𝔤)` is graded for the pulled back degrees. -/
theorem le_iSup_inf_pullbackWeight (htop : ⨆ y, envelopingAlgebra.weightSpace G ℂ ρ y = ⊤)
    (N : Submodule ℂ V) (hN : ∀ a, ∀ w ∈ N, ρ a w ∈ N) :
    N ≤ ⨆ x, N ⊓ pullbackWeight q ρ x :=
  (envelopingAlgebra.le_iSup_inf_weightSpace ρ htop N fun _ => hN _).trans
    (iSup_le fun y => (inf_le_inf_left N (weightSpace_le_pullbackWeight ρ y)).trans
      (le_iSup (fun x => N ⊓ pullbackWeight q ρ x) _))

omit hq hFr in
/-- Pulling back along `Fr` commutes with the tensor product of representations. -/
theorem tensorRep_comp (Fr : G.HopfHom q) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ W) :
    RestrictedUq.tensorRep G.isFiniteType
        (ρ.comp (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ))
        (σ.comp (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) =
      (Hopf.tensorRep ρ σ).comp
        (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) := by
  refine AlgHom.ext fun a => ?_
  refine (AlgHom.congr_fun
    (RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType G.isFiniteType _ _) a).trans ?_
  refine (congrArg (fun z => Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map
      (ρ.comp (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ))
      (σ.comp (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) z))
    (RestrictedUq.comul_ofIsFiniteType_eq G.latticeDatum G.isFiniteType ℂ q a)).trans ?_
  rw [AlgHom.comp_apply, Hopf.tensorRep_apply]
  congr 1
  have h : Coalgebra.comul (R := ℂ) (Fr a) =
      TensorProduct.map (Fr : RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] G.envelopingAlgebra ℂ)
        (Fr : RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] G.envelopingAlgebra ℂ)
        (Coalgebra.comul (R := ℂ) a) := (CoalgHomClass.map_comp_comul_apply Fr a).symm
  erw [h]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => rfl
  | add b c hb hc => erw [map_add, map_add, map_add, hb, hc]

/-- `Fr (E_i^(1)) = 0`. -/
theorem map_E_one_eq_zero (i : I) : Fr (RestrictedUq.E G.latticeDatum ℂ q i 1) = 0 :=
  hFr.map_E_of_not_dvd i (Nat.not_dvd_of_pos_of_lt one_pos hq.one_lt)

/-- `Fr (F_i^(1)) = 0`. -/
theorem map_F_one_eq_zero (i : I) : Fr (RestrictedUq.F G.latticeDatum ℂ q i 1) = 0 :=
  hFr.map_F_of_not_dvd i (Nat.not_dvd_of_pos_of_lt one_pos hq.one_lt)

omit hq hFr in
/-- `Fr` does not change the counit. -/
theorem trivialRep_comp (Fr : G.HopfHom q) :
    (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)).comp
        (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) =
      RestrictedUq.trivialRep G.latticeDatum ℂ q := by
  have key : ∀ a, (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)).comp
      (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ) a =
        Coalgebra.counit (R := ℂ) a • 1 := fun a => LinearMap.ext fun r => by
    change Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ) (Fr a) r = _
    rw [Hopf.trivialRep_apply, CoalgHomClass.counit_comp_apply]
    rfl
  refine RestrictedUq.algHom_ext G.latticeDatum ℂ q (fun i n => ?_) (fun i n => ?_) fun μ => ?_
  · rw [key, RestrictedUq.trivialRep_E, RestrictedUq.counit_E]
    split_ifs <;> simp
  · rw [key, RestrictedUq.trivialRep_F, RestrictedUq.counit_F]
    split_ifs <;> simp
  · rw [key, RestrictedUq.trivialRep_K, RestrictedUq.counit_K, one_smul]

omit hq hFr in
/-- Tensors of weight vectors have the sum of the weights. -/
theorem tmul_mem_weightSpace {W : Type*} [AddCommGroup W] [Module ℂ W]
    {σ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ W} {y z : Λ} {v : V} {w : W}
    (hv : v ∈ envelopingAlgebra.weightSpace G ℂ ρ y)
    (hw : w ∈ envelopingAlgebra.weightSpace G ℂ σ z) :
    v ⊗ₜ[ℂ] w ∈ envelopingAlgebra.weightSpace G ℂ (Hopf.tensorRep ρ σ) (y + z) := by
  refine envelopingAlgebra.mem_weightSpace.2 fun μ => ?_
  rw [Hopf.tensorRep_of_comul_eq (g := 1) ρ σ (envelopingAlgebra.comul_ι G ℂ _), map_one,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, Module.End.one_apply,
    LinearMap.id_apply, envelopingAlgebra.mem_weightSpace.1 hv μ,
    envelopingAlgebra.mem_weightSpace.1 hw μ, map_add, Int.cast_add, add_smul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]

omit hq hFr in
/-- The tensor product grading of two pulled back gradings is contained in the pulled back
grading of the tensor product. -/
theorem tensorGrading_le_pullbackWeight {W : Type*} [AddCommGroup W] [Module ℂ W]
    {σ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ W} (x : Λ) :
    Submodule.tensorGrading (pullbackWeight q ρ) (pullbackWeight q σ) x ≤
      pullbackWeight q (Hopf.tensorRep ρ σ) x := by
  intro t ht
  refine Submodule.tensorGrading_induction
    (p := fun t => t ∈ pullbackWeight q (Hopf.tensorRep ρ σ) x) (Submodule.zero_mem _) ?_
    (fun _ _ hs ht => Submodule.add_mem _ hs ht) (fun c _ ht => Submodule.smul_mem _ c ht) ht
  rintro a b rfl v hv w hw
  refine pullbackWeight_induction ρ
    (P := (pullbackWeight q (Hopf.tensorRep ρ σ) (a + b)).comap
      ((TensorProduct.mk ℂ V W).flip w)) hv fun y hy v' hv' => ?_
  refine pullbackWeight_induction σ
    (P := (pullbackWeight q (Hopf.tensorRep ρ σ) (a + b)).comap (TensorProduct.mk ℂ V W v')) hw
    fun z hz w' hw' => ?_
  rw [← hy, ← hz, ← nsmul_add]
  exact weightSpace_le_pullbackWeight _ _ (tmul_mem_weightSpace ρ hv' hw')

omit hq hFr in
/-- An equivariant map carries the pulled back pieces into each other. -/
theorem map_mem_pullbackWeight {W : Type*} [AddCommGroup W] [Module ℂ W]
    {σ : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ W} {f : V →ₗ[ℂ] W}
    (hf : Hopf.IsRepHom ρ σ f) {x : Λ} {v : V} (hv : v ∈ pullbackWeight q ρ x) :
    f v ∈ pullbackWeight q σ x := by
  refine pullbackWeight_induction ρ (P := (pullbackWeight q σ x).comap f) hv fun y hy w hw => ?_
  rw [Submodule.mem_comap, ← hy]
  refine weightSpace_le_pullbackWeight σ y (envelopingAlgebra.mem_weightSpace.2 fun μ => ?_)
  rw [← hf.apply, envelopingAlgebra.mem_weightSpace.1 hw μ, map_smul]

/-- On the invariants of the small quantum group of a locally finite-dimensional object the
quantum group acts through `Fr`. -/
theorem rho_apply_smallInvariants {W : LusztigRep G ℂ q}
    (hW : LusztigRep.isLocallyFiniteDim G ℂ q W) (a : RestrictedUq G.latticeDatum ℂ q)
    (w : W.smallInvariants) :
    W.ρ a (w : W.V) = (LusztigRep.invariantsAction hq hW (Fr a) w : W.V) := by
  have hl := hq.one_lt
  have hgen : ∀ {a}, (∀ w : W.smallInvariants,
      W.ρ a (w : W.V) = (LusztigRep.invariantsAction hq hW (Fr a) w : W.V)) →
      ∀ p ∈ W.smallInvariants.subtype.graph, Hopf.prodRep
        ((LusztigRep.invariantsAction hq hW).comp
          (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) W.ρ a p ∈
        W.smallInvariants.subtype.graph := fun {a} h p hp => by
    rw [LinearMap.mem_graph_iff] at hp
    rw [Hopf.prodRep_apply, LinearMap.mem_graph_iff, LinearMap.prodMap_apply]
    change W.ρ a p.2 = (LusztigRep.invariantsAction hq hW (Fr a) p.1 : W.V)
    rw [hp]
    exact h p.1
  -- `E_i^(m ℓ)` and `F_i^(m ℓ)` on invariants
  have hpow : ∀ (X : I → ℕ → RestrictedUq G.latticeDatum ℂ q)
      (Y : I → ℕ → G.envelopingAlgebra ℂ),
      (∀ i r s, X i r * X i s = qBinomial (q ^ G.cartan.d i) (r + s) r • X i (r + s)) →
      (∀ i, X i 0 = 1) → (∀ i, Y i 0 = 1) →
      (∀ (i : I) (m : ℕ), ((m : ℂ) + 1) • Y i (m + 1) = Y i 1 * Y i m) →
      (∀ (i : I) (w : W.smallInvariants), W.ρ (X i (orderOf q)) (w : W.V) =
        (LusztigRep.invariantsAction hq hW (Y i 1) w : W.V)) →
      ∀ (i : I) (m : ℕ) (w : W.smallInvariants), W.ρ (X i (m * orderOf q)) (w : W.V) =
        (LusztigRep.invariantsAction hq hW (Y i m) w : W.V) := by
    intro X Y hXX hX0 hY0 hY h1 i m
    induction m with
    | zero =>
      intro w
      rw [zero_mul, hX0, hY0, map_one, map_one]
      rfl
    | succ m ih =>
      intro w
      have h := congrArg (fun a => W.ρ a (w : W.V)) (hXX i (orderOf q) (m * orderOf q))
      simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply, ih, h1] at h
      rw [show orderOf q + m * orderOf q = orderOf q * (m + 1) + 0 by ring,
        qBinomial_mul_order_add (hq.isPrimitiveRoot_pow_d i) hl hq.odd (m + 1) (by omega),
        Nat.cast_succ, add_zero] at h
      refine smul_right_injective W.V (Nat.cast_add_one_ne_zero (R := ℂ) m) ?_
      change _ • W.ρ _ _ = ((m : ℂ) + 1) • _
      rw [Nat.mul_comm, ← h, ← Submodule.coe_smul, ← LinearMap.smul_apply, ← map_smul, hY,
        map_mul, Module.End.mul_apply]
  -- every divided power on invariants
  have hall : ∀ (X : I → ℕ → RestrictedUq G.latticeDatum ℂ q),
      (∀ i r s, X i r * X i s = qBinomial (q ^ G.cartan.d i) (r + s) r • X i (r + s)) →
      (∀ i n, n ≠ 0 → n < orderOf q → ∀ w : W.smallInvariants, W.ρ (X i n) (w : W.V) = 0) →
      ∀ (i : I) (n : ℕ), ¬ orderOf q ∣ n → ∀ w : W.smallInvariants,
        W.ρ (X i n) (w : W.V) = 0 := by
    intro X hXX hsmall i n hn w
    have hr : n % orderOf q ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
    have hrl := Nat.mod_lt n (show orderOf q > 0 by omega)
    have h := congrArg (fun a => W.ρ a (w : W.V))
      (hXX i (orderOf q * (n / orderOf q)) (n % orderOf q))
    simp only [map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply,
      hsmall i _ hr hrl w, map_zero] at h
    rw [← qBinomial_symm _ (Nat.le_add_right _ (n % orderOf q)), Nat.add_sub_cancel_left,
      qBinomial_mul_order_add_self (hq.isPrimitiveRoot_pow_d i) hl hq.odd _ hrl, one_smul,
      Nat.div_add_mod] at h
    exact h.symm
  have hY : ∀ x : G.envelopingAlgebra ℂ, ∀ m : ℕ,
      ((m : ℂ) + 1) • (((m + 1).factorial : ℂ)⁻¹ • x ^ (m + 1)) =
        (((1 : ℕ).factorial : ℂ)⁻¹ • x ^ 1) * ((m.factorial : ℂ)⁻¹ • x ^ m) := fun x m => by
    rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, mul_smul_comm, ← pow_succ',
      smul_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]
  have h := RestrictedUq.map_mem_of_generators G.latticeDatum ℂ q
    (Hopf.prodRep ((LusztigRep.invariantsAction hq hW).comp
      (Fr : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) W.ρ)
    W.smallInvariants.subtype.graph
    (fun i n => hgen fun w => ?_) (fun i n => hgen fun w => ?_)
    (fun μ => hgen fun w => ?_) a (w := (w, (w : W.V)))
    ((LinearMap.mem_graph_iff _ (w, (w : W.V))).2 rfl)
  · rw [Hopf.prodRep_apply, LinearMap.mem_graph_iff, LinearMap.prodMap_apply] at h
    exact h
  · by_cases hn : orderOf q ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [mul_comm, hFr.map_E_mul hq]
      refine hpow _ _ (fun i r s => RestrictedUq.E_mul_E _ _ _ i r s)
        (fun i => RestrictedUq.E_zero _ _ _ i) (envelopingAlgebra.E_zero G ℂ) (fun i => hY _)
        (fun i w => ?_) i m w
      rw [envelopingAlgebra.E_one, LusztigRep.invariantsAction_e]
      rfl
    · rw [hFr.map_E_of_not_dvd i hn, map_zero, LinearMap.zero_apply, Submodule.coe_zero]
      exact hall _ (fun i r s => RestrictedUq.E_mul_E _ _ _ i r s)
        (fun i n h0 hn' w => LusztigRep.E_apply_eq_zero hq w.2 i h0 hn') i n hn w
  · by_cases hn : orderOf q ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [mul_comm, hFr.map_F_mul hq]
      refine hpow _ _ (fun i r s => RestrictedUq.F_mul_F _ _ _ i r s)
        (fun i => RestrictedUq.F_zero _ _ _ i) (envelopingAlgebra.F_zero G ℂ) (fun i => hY _)
        (fun i w => ?_) i m w
      rw [envelopingAlgebra.F_one, LusztigRep.invariantsAction_f]
      rfl
    · rw [hFr.map_F_of_not_dvd i hn, map_zero, LinearMap.zero_apply, Submodule.coe_zero]
      exact hall _ (fun i r s => RestrictedUq.F_mul_F _ _ _ i r s)
        (fun i n h0 hn' w => LusztigRep.F_apply_eq_zero hq w.2 i h0 hn') i n hn w
  · rw [map_K_eq_one, map_one, Module.End.one_apply]
    exact (W.mem_smallInvariants.1 w.2).2.2 μ

end IsQuantumFrobenius

end QuantumGroup.ReductiveDatum

end
