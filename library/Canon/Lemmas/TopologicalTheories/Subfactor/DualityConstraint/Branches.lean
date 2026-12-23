import Canon.Lemmas.TopologicalTheories.Subfactor.DualityConstraint.Click
import Canon.Lemmas.SmallIndexSubfactors.Duality.Vertices
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Branches
import Mathlib.LinearAlgebra.Trace

/-!
# The self-dual vertices past two chains of even depth

Let both principal graphs of a standard λ-lattice be chains up to an even depth `n` and let every
vertex of depth `n` be joined to the end of its chain by one edge. The click of the shifted level
identifies the combinations of trace zero of the branches of the two graphs and commutes with the
rotations, which permute the branches as duality does. So duality fixes equally many vertices of
depth `n` in the two graphs.

## Main results

* `FarTopology.Subf.card_evenDual_fixed_eq`: the self-dual vertices are equally many.
-/

namespace FarTopology.Subf

open LambdaLattice SmallIndexSubfactors Module

/-- Two permutations that a linear isomorphism of the spaces of functions intertwines fix equally
many points. -/
theorem card_fixed_eq_of_linearEquiv {ι κ : Type*} [Finite ι] [Finite κ] {σ : ι → ι} {τ : κ → κ}
    (Φ : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)) (h : ∀ r, Φ (r ∘ σ) = Φ r ∘ τ) :
    Nat.card {i // σ i = i} = Nat.card {j // τ j = j} := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hconj : Φ.conj (LinearMap.funLeft ℂ ℂ σ) = LinearMap.funLeft ℂ ℂ τ :=
    LinearMap.ext fun r => by
      rw [LinearEquiv.conj_apply_apply,
        show LinearMap.funLeft ℂ ℂ σ (Φ.symm r) = Φ.symm r ∘ σ from rfl, h, Φ.apply_symm_apply]
      rfl
  have key := LinearMap.trace_conj' (LinearMap.funLeft ℂ ℂ σ) Φ
  rw [hconj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ κ),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)] at key
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearMap.funLeft_apply, Pi.single_apply, Finset.sum_boole,
    Nat.cast_inj] at key
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using key.symm

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- A projection equivalent to an absorbing minimal projection is that projection. -/
theorem eq_of_projectionEquiv_of_absorbing (L : LambdaLattice 𝔄) {B : StarSubalgebra ℂ 𝔄}
    {p q : 𝔄} (hp : IsMinimalProjection B p) (hq : IsStarProjection q) (hq0 : q ≠ 0)
    (habs : ∀ x ∈ B, ∃ c : ℂ, x * p = c • p) (h : ProjectionEquiv B q p) : q = p := by
  obtain ⟨u, hu, hu1, hu2⟩ := h
  obtain ⟨c, hc⟩ := habs _ (star_mem hu)
  have hpu : p * u = u := L.mul_eq_self_of_mul_star_self hp.2.1 hu2
  have hsu : star u = c • p := by
    rw [← hc]
    conv_lhs => rw [← hpu]
    rw [star_mul, hp.2.1.isSelfAdjoint.star_eq]
  have hu' : u = star c • p := by
    rw [← star_star u, hsu, star_smul, hp.2.1.isSelfAdjoint.star_eq]
  have hqp : q = (c * star c) • p := by
    rw [← hu1, hsu, hu', smul_mul_smul_comm, hp.2.1.isIdempotentElem.eq]
  have hidem := hq.isIdempotentElem.eq
  rw [hqp, smul_mul_smul_comm, hp.2.1.isIdempotentElem.eq] at hidem
  have hc1 := smul_left_injective ℂ hp.2.2.1 hidem
  have hne : c * star c ≠ 0 := fun h0 => hq0 (by rw [hqp, h0, zero_smul])
  rw [hqp, mul_left_eq_self₀.1 hc1 |>.resolve_right hne, one_smul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {B B' : StarSubalgebra ℂ 𝔄} {I I' : Submodule ℂ 𝔄}
  {p : ι → 𝔄} {q : κ → 𝔄}

/-- A combination of branches paired with a branch gives its coefficient times the trace. -/
theorem tr_sum_smul_mul (L : LambdaLattice 𝔄) (hp : IsBranchFamily B I p) (r : ι → ℂ) (i : ι) :
    L.tr ((∑ j, r j • p j) * p i) = r i * L.tr (p i) := by
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i (fun j _ hji => by
    rw [smul_mul_assoc, hp.orth j i hji, smul_zero, map_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), smul_mul_assoc,
    (hp.minimal i).2.1.isIdempotentElem.eq, map_smul, smul_eq_mul]

/-- Combinations of branches determine their coefficients. -/
theorem coeff_eq_of_sum_smul_eq (L : LambdaLattice 𝔄) (hp : IsBranchFamily B I p) {r s : ι → ℂ}
    (h : ∑ j, r j • p j = ∑ j, s j • p j) : r = s :=
  funext fun i => mul_right_cancel₀ (hp.tr_ne_zero (L := L) i)
    (by rw [← tr_sum_smul_mul L hp r i, h, tr_sum_smul_mul L hp s i])

/-- The traces of a nonempty branch family do not add up to zero. -/
theorem sum_tr_ne_zero (L : LambdaLattice 𝔄) [Nonempty ι] (hp : IsBranchFamily B I p) :
    ∑ i, L.tr (p i) ≠ 0 := by
  choose r hr hr' using fun i => L.exists_tr_eq_pos (hp.minimal i).2.1 (hp.minimal i).2.2.1
  simp only [hr', ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty).ne'

/-- A linear map that carries the combinations of trace zero of one branch family injectively to
those of another extends to the coefficients, matching the sums of the two families. -/
theorem exists_coeffMap (L : LambdaLattice 𝔄) [Nonempty ι] [Nonempty κ]
    (hp : IsBranchFamily B I p) (hq : IsBranchFamily B' I' q) (f : 𝔄 →ₗ[ℂ] 𝔄)
    (hlow : ∀ y ∈ B, (∀ a ∈ I, a * y = 0) → L.tr y = 0 →
      ∃ s : κ → ℂ, ∑ j, s j * L.tr (q j) = 0 ∧ f y = ∑ j, s j • q j)
    (hinj : ∀ y ∈ B, f y = 0 → y = 0) :
    ∃ Φ : (ι → ℂ) →ₗ[ℂ] (κ → ℂ), Function.Injective Φ ∧ ∀ r, ∑ j, Φ r j • q j =
      f (∑ i, r i • p i - ((∑ i, r i * L.tr (p i)) / ∑ i, L.tr (p i)) • ∑ i, p i) +
        ((∑ i, r i * L.tr (p i)) / ∑ i, L.tr (p i)) • ∑ j, q j := by
  have hS := sum_tr_ne_zero L hp
  set S := ∑ i, p i with hSdef
  set comb := Fintype.linearCombination ℂ p with hcomb
  set mean : (ι → ℂ) →ₗ[ℂ] ℂ :=
    (∑ i, L.tr (p i))⁻¹ • (L.tr.comp comb) with hmean
  set X : (ι → ℂ) →ₗ[ℂ] 𝔄 :=
    f.comp (comb - mean.smulRight S) + mean.smulRight (∑ j, q j) with hX
  have hm : ∀ r, mean r = (∑ i, r i * L.tr (p i)) / ∑ i, L.tr (p i) := fun r => by
    simp [hmean, hcomb, Fintype.linearCombination_apply, map_sum, div_eq_inv_mul]
  have hXr : ∀ r, X r = f (∑ i, r i • p i - mean r • S) + mean r • ∑ j, q j := fun r => by
    simp [hX, hcomb, Fintype.linearCombination_apply]
  have hy : ∀ r, ∑ i, r i • p i - mean r • S ∈ B := fun r =>
    sub_mem (sum_mem fun i _ => B.smul_mem (hp.minimal i).1 _)
      (B.smul_mem (sum_mem fun i _ => (hp.minimal i).1) _)
  have hspan : ∀ r, ∃ s : κ → ℂ, ∑ j, s j • q j = X r ∧
      ∑ j, s j * L.tr (q j) = mean r * ∑ j, L.tr (q j) := fun r => by
    obtain ⟨s, hs0, hs⟩ := hlow _ (hy r) (fun a ha => by
        simp [mul_sub, Finset.mul_sum, hSdef, hp.ideal_mul _ a ha])
      (by simp [hSdef, map_sum, hm, div_mul_cancel₀ _ hS])
    refine ⟨fun j => s j + mean r, ?_, ?_⟩
    · rw [hXr, hs, Finset.smul_sum, ← Finset.sum_add_distrib]
      simp only [add_smul]
    · simp only [add_mul, Finset.sum_add_distrib, hs0, zero_add, Finset.mul_sum]
  set Φ : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) :=
    LinearMap.pi fun j => (L.tr (q j))⁻¹ • L.tr.comp ((LinearMap.mulRight ℂ (q j)).comp X)
    with hΦ
  have hΦs : ∀ r s, ∑ j, s j • q j = X r → Φ r = s := fun r s hs => funext fun j => by
    rw [hΦ, LinearMap.pi_apply]
    change _ * L.tr (X r * q j) = _
    rw [← hs, tr_sum_smul_mul L hq, mul_left_comm, inv_mul_cancel₀ (hq.tr_ne_zero (L := L) j),
      mul_one]
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).2 fun r hr => ?_, fun r => ?_⟩
  · obtain ⟨s, hs, hst⟩ := hspan r
    rw [hΦs r s hs] at hr
    simp only [hr, Pi.zero_apply, zero_smul, zero_mul, Finset.sum_const_zero] at hs hst
    have h0 : mean r = 0 :=
      (mul_eq_zero.1 hst.symm).resolve_right (sum_tr_ne_zero L hq)
    rw [hXr, h0, zero_smul, zero_smul, add_zero, sub_zero] at hs
    refine coeff_eq_of_sum_smul_eq L hp ?_
    rw [hinj _ (sum_mem fun i _ => B.smul_mem (hp.minimal i).1 _) hs.symm]
    simp
  · obtain ⟨s, hs, -⟩ := hspan r
    rw [hΦs r s hs, hs, hXr, hm]

omit [StarRing 𝔄] [StarModule ℂ 𝔄] in
/-- An involution of the index of a branch family that a linear map follows gives the action of
that map on the combinations. -/
theorem map_sum_smul_of_involution {σ : ι → ι} (hσ : Function.Involutive σ) (R : 𝔄 →ₗ[ℂ] 𝔄)
    (hR : ∀ i, R (p i) = p (σ i)) (r : ι → ℂ) :
    R (∑ i, r i • p i) = ∑ i, r (σ i) • p i := by
  simp only [map_sum, map_smul, hR]
  exact Fintype.sum_equiv (Equiv.ofBijective σ hσ.bijective) _ _ fun i => by
    simp [hσ i]

section Lattice

variable {n : ℕ} {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}

/-- The rotation of the representative of a vertex, when the representatives absorb. -/
theorem rotation_out_eq (hst : L.IsStandard) (hn : Even n)
    [Fintype {v : L.PrincipalVertex // v.1 = n}]
    (h : IsBranchFamily (L.alg 0 n) I fun v : {v : L.PrincipalVertex // v.1 = n} => v.1.2.out.1)
    (v : {v : L.PrincipalVertex // v.1 = n}) :
    rotation L n v.1.2.out.1 = (evenDual L hst hn v).1.2.out.1 :=
  have hr := rotation_isMinimalProjection_of_even hst hn (h.minimal v)
    (L.isMinimalProjection_out v.1 v.2).2
  eq_of_projectionEquiv_of_absorbing L (h.minimal _) hr.1.2.1 hr.1.2.2.1 (h.absorb _)
    (projectionEquiv_evenDual hst hn v)

/-- **The self-dual vertices past two chains of even depth are equally many.** -/
theorem card_evenDual_fixed_eq (hst : L.IsStandard) (hn : Even n) (hn2 : 2 ≤ n)
    (hc₁ : L.wgraph.IsChainOf n c₁) (hc₂ : L.dual.wgraph.IsChainOf n c₂)
    (hadj₁ : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c₁ (n - 1)) w = 1)
    (hadj₂ : ∀ w, L.dual.wgraph.depth w = n → L.dual.wgraph.adj (c₂ (n - 1)) w = 1)
    [Nonempty {v : L.PrincipalVertex // v.1 = n}]
    [Nonempty {v : L.dual.PrincipalVertex // v.1 = n}] :
    Nat.card {v // evenDual L hst hn v = v} =
      Nat.card {v // evenDual L.dual (L.dual_isStandard hst) hn v = v} := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hst' := L.dual_isStandard hst
  let _ : Fintype {v : L.PrincipalVertex // v.1 = k + 1} :=
    ((L.isGraded_wgraph hst).finite_depth (k + 1)).fintype
  let _ : Fintype {v : L.dual.PrincipalVertex // v.1 = k + 1} :=
    ((L.dual.isGraded_wgraph hst').finite_depth (k + 1)).fintype
  have hp := isBranchFamily_out hc₁
    (P := fun v : {v : L.PrincipalVertex // v.1 = k + 1} => v.1) Subtype.val_injective
    (fun w => ⟨fun h => ⟨⟨w, h⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact v.2⟩) (fun v => hadj₁ _ v.2)
  have hq₀ := isBranchFamily_out hc₂
    (P := fun v : {v : L.dual.PrincipalVertex // v.1 = k + 1} => v.1) Subtype.val_injective
    (fun w => ⟨fun h => ⟨⟨w, h⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact v.2⟩) (fun v => hadj₂ _ v.2)
  have hq := isBranchFamily_coe_out hc₂
    (Q := fun v : {v : L.dual.PrincipalVertex // v.1 = k + 1} => v.1) Subtype.val_injective
    (fun w => ⟨fun h => ⟨⟨w, h⟩, rfl⟩, by rintro ⟨v, rfl⟩; exact v.2⟩) (fun v => hadj₂ _ v.2)
  set T : 𝔄 →ₗ[ℂ] 𝔄 := (click L 1 (k + 1)).comp L.shiftHom.toAlgHom.toLinearMap with hT
  have hTa : ∀ a, T a = click L 1 (k + 1) (L.shift a) := fun a => rfl
  have hiso : ∀ (y y' : 𝔄) (i : ℕ), y ∈ L.alg (i + 1) (i + (k + 1) + 1) → y' = y →
      click L i (k + 1) y = 0 → y = 0 := fun y _ i hy _ h0 => by
    have h := tr_star_click_mul_click (L := L) (i := i) (k := k + 1) (by omega) hy hy
    rw [h0, star_zero, zero_mul, map_zero] at h
    exact L.eq_zero_of_tr_star_mul_self
      ((mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ L.inv_modulus_sq_ne_zero))
  obtain ⟨Φ, hΦ, hΦX⟩ := exists_coeffMap L hp hq T (fun y hy hI ht => by
      obtain ⟨h1, h0⟩ := click_shift_low_of_isChainOf hn2 hc₂ hy
        (fun j hj hjn => hI _ (e_mem_basicIdeal hj hjn)) ht
      obtain ⟨s, hs⟩ := exists_eq_sum_smul (fun j => (hq.minimal j).2.1) hq.absorb
        (show click L 1 (k + 1) (L.shift y) ∈ L.alg 1 (k + 1 + 1) by
          rw [Nat.add_comm (k + 1) 1]; exact click_mem 1 (k + 1) _)
        (sum_mul_eq_self_of_sub_mul (by
          obtain ⟨j, hj, hj'⟩ := hq.one_sub_sum_mem
          rw [← hj']
          exact map_basicIdeal_mul_eq_zero L.dualCarrier.subtype.toAlgHom
            (fun _ hm _ hx => L.dual.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₂ hm hx)
            (fun i h h' => by
              change ((L.dual.e i : L.dualCarrier) : 𝔄) * _ = 0
              rw [L.dual_e h]
              exact h1 (i + 1) (by omega) (by omega)) hj))
      exact ⟨s, by rw [← h0, hs, map_sum]; simp, hs⟩)
    (fun y hy h => shift_injective (by
      rw [shift_zero]
      exact hiso _ _ 1 (L.alg_mono _ _ _ _ le_rfl (by omega) (shift_mem hy)) rfl h))
  obtain ⟨Ψ, hΨ, -⟩ := exists_coeffMap L hq hp (click L 0 (k + 1)) (fun y hy hI ht => by
      obtain ⟨h1, h0⟩ := click_low_of_isChainOf hn2 hc₁ hy
        (fun j hj hjn => hI _ (e_mem_dualIdeal hj hjn)) ht
      obtain ⟨s, hs⟩ := exists_eq_sum_smul (fun j => (hp.minimal j).2.1) hp.absorb
        (show click L 0 (k + 1) y ∈ L.alg 0 (k + 1) by
          have := click_mem (L := L) 0 (k + 1) y
          rwa [Nat.zero_add] at this)
        (sum_mul_eq_self_of_sub_mul (map_basicIdeal_mul_eq_zero (AlgHom.id ℂ 𝔄)
          (fun _ hm _ hx => L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₁ hm hx) h1
          hp.one_sub_sum_mem))
      exact ⟨s, by rw [← h0, hs, map_sum]; simp, hs⟩)
    (fun y hy h => hiso _ _ 0 (by rwa [Nat.zero_add, Nat.zero_add]) rfl h)
  have hdim : finrank ℂ ({v : L.PrincipalVertex // v.1 = k + 1} → ℂ) =
      finrank ℂ ({v : L.dual.PrincipalVertex // v.1 = k + 1} → ℂ) :=
    (LinearMap.finrank_le_finrank_of_injective hΦ).antisymm
      (LinearMap.finrank_le_finrank_of_injective hΨ)
  refine card_fixed_eq_of_linearEquiv (LinearMap.linearEquivOfInjective Φ hΦ hdim) fun r => ?_
  change Φ (r ∘ evenDual L hst hn) = Φ r ∘ evenDual L.dual hst' hn
  have hRp := fun v => rotation_out_eq hst hn hp v
  have hRq : ∀ v : {v : L.dual.PrincipalVertex // v.1 = k + 1},
      rotationLinear L (k + 1 + 1) (v.1.2.out.1 : 𝔄) =
        ((evenDual L.dual hst' hn v).1.2.out.1 : 𝔄) := fun v =>
    (rotation_succ_of_mem_one hn (hq₀.minimal v).1).trans
      (congrArg Subtype.val (rotation_out_eq hst' hn hq₀ v))
  refine coeff_eq_of_sum_smul_eq L hq ?_
  have hperm := map_sum_smul_of_involution
    (evenDual_evenDual hst' hn) _ hRq (Φ r)
  rw [hΦX, show (∑ v, (Φ r ∘ evenDual L.dual hst' hn) v • (v.1.2.out.1 : 𝔄)) = _ from hperm.symm,
    hΦX]
  set c := (∑ v, r v * L.tr v.1.2.out.1) / ∑ v : {v : L.PrincipalVertex // v.1 = k + 1},
    L.tr v.1.2.out.1 with hc
  have hmean : ∑ v, (r ∘ evenDual L hst hn) v * L.tr v.1.2.out.1 =
      ∑ v, r v * L.tr v.1.2.out.1 := by
    refine Fintype.sum_equiv (Equiv.ofBijective _
      (Function.Involutive.bijective (evenDual_evenDual hst hn))) _ _ fun v => ?_
    change _ * _ = r (evenDual L hst hn v) * L.tr (evenDual L hst hn v).1.2.out.1
    rw [← hRp v, tr_rotation (hp.minimal v).1]
    rfl
  rw [hmean, ← hc, map_add, map_smul]
  congr 1
  · have hy : (∑ v, r v • v.1.2.out.1) - c • ∑ v : {v : L.PrincipalVertex // v.1 = k + 1},
        v.1.2.out.1 ∈ L.alg 0 (k + 1) :=
      sub_mem (sum_mem fun v _ => (L.alg _ _).smul_mem (hp.minimal v).1 _)
        ((L.alg _ _).smul_mem (sum_mem fun v _ => (hp.minimal v).1) _)
    rw [hTa, hTa]
    change _ = rotation L (k + 1 + 1) _
    rw [rotation_click_shift hst hn (by omega) hy]
    congr 2
    change _ = rotationLinear L (k + 1) _
    have h1 := map_sum_smul_of_involution (evenDual_evenDual hst hn) (rotationLinear L (k + 1))
      hRp (fun _ => (1 : ℂ))
    simp only [one_smul] at h1
    rw [map_sub, map_smul, h1,
      map_sum_smul_of_involution (evenDual_evenDual hst hn) _ hRp r]
    rfl
  · congr 1
    have h1 := map_sum_smul_of_involution (evenDual_evenDual hst' hn) _ hRq (fun _ => (1 : ℂ))
    simpa using h1.symm

end Lattice

end FarTopology.Subf
