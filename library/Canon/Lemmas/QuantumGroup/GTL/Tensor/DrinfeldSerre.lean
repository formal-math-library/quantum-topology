/-
The Serre relations of a Yangian in a finite-dimensional algebra.
-/
import Canon.Lemmas.QuantumGroup.GTL.SymmetricSerre
import Canon.Lemmas.QuantumGroup.GTL.Tensor.CurrentData
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogCommutator

/-!
# The Serre relations follow from the other relations in finite dimension

In a finite-dimensional algebra let families `Y^±_{i,r}`, `Ξ_{i,r}` satisfy the relations of a
Yangian other than the Serre relations.  At the indices `0` the Serre relation holds as `Y^±_{j,s}`
is a lowest weight vector of an `sl(2)` triple acting by commutators.  The logarithm of the series
of `Ξ_i` acts by derivations that multiply the arguments of the currents by polynomials of every
degree, which gives the relation at all indices.

## Main results

* `QuantumGroup.GTL.IsCurrentData.serreSum_eq_zero`: the Serre relations hold.
* `QuantumGroup.GTL.IsCurrentData.exists_hom_of_finiteDimensional`: such families come from a map
  out of the Yangian.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

open Yangian

/-- A lowest weight vector of weight `-n` is killed by the power `n + 1` of the raising
operator. -/
theorem IsTriple.pow_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e f h : Module.End ℂ V} (t : IsTriple e f h) {v : V} (n : ℕ)
    (hf : f v = 0) (hv : h v = -(n : ℂ) • v) : (e ^ (n + 1)) v = 0 := by
  have hn : (-h) v = (n : ℂ) • v := by simp [hv]
  have hker : f ((e ^ (n + 1)) v) = 0 := by rw [t.swap.e_pow_f hf, hn, sub_self, map_zero, smul_zero]
  have heig : (-h) ((e ^ (n + 1)) v) = (-(n : ℂ) - 2) • (e ^ (n + 1)) v := by
    rw [t.swap.h_pow_f, hn, map_smul]
    push_cast
    module
  by_contra hne
  obtain ⟨m, hm⟩ := (t.swap.eigen_of_ker (Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.2 heig)) hker).2 hne
  have := congrArg Complex.re hm
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- A linear map on polynomials that kills all `cPoly a k`, `a ≠ 0`, is zero. -/
theorem eq_zero_of_forall_cPoly {M : Type*} [AddCommGroup M] [Module ℂ M] (L : ℂ[X] →ₗ[ℂ] M)
    {a : ℂ} (ha : a ≠ 0) (h : ∀ k, L (cPoly a k) = 0) : L = 0 := by
  suffices ∀ n, L (X ^ n) = 0 from LinearMap.ext fun g => by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, this, smul_zero,
        LinearMap.zero_apply]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hterm : ∀ (b : ℂ) (k : ℕ),
        (X : ℂ[X]) ^ k * C b ^ (n + 1 - k) * ((n + 1).choose k : ℂ[X]) =
          (b ^ (n + 1 - k) * (n + 1).choose k) • X ^ k := fun b k => by
      rw [smul_eq_C_mul, map_mul, map_pow, map_natCast]
      ring
    have h1 := h n
    rw [cPoly, map_smul, smul_eq_zero, inv_eq_zero, or_iff_right hp, map_sub, sub_eq_zero,
      sub_eq_add_neg X, ← map_neg, add_pow, add_pow, map_sum, map_sum, sum_range_succ _ (n + 1),
      sum_range_succ _ (n + 1), sum_range_succ _ n, sum_range_succ _ n] at h1
    simp only [hterm, map_smul] at h1
    rw [sum_eq_zero fun k hk => by rw [ih k (mem_range.1 hk), smul_zero],
      sum_eq_zero fun k hk => by rw [ih k (mem_range.1 hk), smul_zero]] at h1
    simp only [zero_add, Nat.sub_self, pow_zero] at h1
    rw [add_left_inj, ← sub_eq_zero, ← sub_smul, Nat.choose_succ_self_right] at h1
    refine (smul_eq_zero.1 h1).resolve_left ?_
    rw [show n + 1 - n = 1 by omega, pow_one, pow_one, ← sub_mul, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) (by exact_mod_cast n.succ_ne_zero)

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [Ring R] [Algebra ℂ R]
  {X' : Bool → I → ℕ → R} {Ξ : I → ℕ → R}

/-- The commutator with an element, linear in the element. -/
def commutatorMap : R →ₗ[ℂ] Module.End ℂ R :=
  LinearMap.mul ℂ R - (LinearMap.mul ℂ R).flip

/-- The commutator map is the commutator. -/
@[simp]
theorem commutatorMap_apply (a b : R) : commutatorMap a b = a * b - b * a :=
  rfl

/-- The commutator map sends commutators to commutators. -/
theorem commutatorMap_commutator (a b : R) :
    commutatorMap a * commutatorMap b - commutatorMap b * commutatorMap a =
      commutatorMap (a * b - b * a) := by
  ext z
  simp only [LinearMap.sub_apply, Module.End.mul_apply, commutatorMap_apply]
  noncomm_ring

/-- The symmetrised product of the commutators with values of a sequence. -/
def symmAd (c : ℕ → R) (m : ℕ) : MultilinearMap ℂ (fun _ : Fin m => ℂ[X]) (Module.End ℂ R) :=
  ∑ π : Equiv.Perm (Fin m), ((MultilinearMap.mkPiAlgebraFin ℂ m (Module.End ℂ R)).compLinearMap
    fun _ => commutatorMap ∘ₗ evalSeq c).domDomCongr π

/-- The symmetrised product written out. -/
theorem symmAd_apply (c : ℕ → R) {m : ℕ} (f : Fin m → ℂ[X]) :
    symmAd c m f = ∑ π : Equiv.Perm (Fin m),
      (List.ofFn fun k => commutatorMap (evalSeq c (f (π k)))).prod := by
  simp [symmAd]

/-- The symmetrised product is symmetric. -/
theorem symmAd_comp (c : ℕ → R) {m : ℕ} (f : Fin m → ℂ[X]) (σ : Equiv.Perm (Fin m)) :
    symmAd c m (f ∘ σ) = symmAd c m f := by
  simp only [symmAd_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => rfl

/-- A derivation multiplying the arguments moves through the symmetrised product. -/
theorem commutatorMap_symmAd {c : ℕ → R} {t : R} {q : ℂ[X]}
    (ht : ∀ f, t * evalSeq c f - evalSeq c f * t = evalSeq c (q * f)) {m : ℕ}
    (f : Fin m → ℂ[X]) :
    commutatorMap t * symmAd c m f - symmAd c m f * commutatorMap t =
      ∑ p, symmAd c m (Function.update f p (q * f p)) := by
  simp only [symmAd_apply, mul_sum, sum_mul, ← sum_sub_distrib, commutator_prod_ofFn,
    commutatorMap_commutator, ht]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun π _ => Fintype.sum_equiv π _ _ fun p => ?_
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun k => ?_))
  rcases eq_or_ne k p with rfl | hne <;> simp [*, π.injective.ne_iff]

/-- **The Serre relation from the other relations.** -/
theorem IsCurrentData.symmAd_apply_eq_zero [FiniteDimensional ℂ R] (hħ : ħ ≠ 0)
    (hd₀ : IsCurrentData C ħ Ξ X') (ε : Bool) {i j : I} (hne : i ≠ j)
    (f : Fin (C.serreExp i j) → ℂ[X]) (g : ℂ[X]) :
    symmAd (X' ε i) (C.serreExp i j) f (evalSeq (X' ε j) g) = 0 := by
  classical
  have h0 : ∀ ε i j s,
      Ξ i 0 * X' ε j s = X' ε j s * Ξ i 0 + (sgn ε * C.pairing i j) • X' ε j s :=
    fun ε i j s => eq_add_of_sub_eq' (hd₀.weight ε i j s)
  set d : ℂ := (C.d i : ℂ) with hd'
  have hd : d ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hp : ∀ k, (C.pairing i k : ℂ) = d * C.cartan i k := fun k => by
    rw [CartanDatum.pairing, Int.cast_mul, Int.cast_natCast]
  have hss : sgn ε * sgn ε = 1 ∧ sgn (!ε) = -sgn ε := by cases ε <;> simp [sgn]
  have hwt : ∀ b k g', Ξ i 0 * evalSeq (X' b k) g' - evalSeq (X' b k) g' * Ξ i 0 =
      (sgn b * C.pairing i k) • evalSeq (X' b k) g' := fun b k g' => by
    refine (map_evalSeq (commutatorMap (Ξ i 0)) _ g').trans ?_
    refine Eq.trans ?_ (map_evalSeq ((sgn b * C.pairing i k : ℂ) • LinearMap.id) (X' b k) g').symm
    congr 2
    funext r
    simp [h0]
  set e := commutatorMap (X' ε i 0)
  set f' := d⁻¹ • commutatorMap (X' (!ε) i 0)
  set h' := (sgn ε * d⁻¹) • commutatorMap (Ξ i 0)
  have he : ∀ b (v : R), commutatorMap (Ξ i 0) (commutatorMap (X' b i 0) v) =
      commutatorMap (X' b i 0) (commutatorMap (Ξ i 0) v) +
        (sgn b * (2 * d)) • commutatorMap (X' b i 0) v := fun b v => by
    have h1 := LinearMap.congr_fun (commutatorMap_commutator (Ξ i 0) (X' b i 0)) v
    rw [h0, add_sub_cancel_left, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, Module.End.mul_apply, hp, C.cartan_diag] at h1
    rw [sub_eq_iff_eq_add'.1 h1]
    push_cast
    ring_nf
  have hX : X' ε i 0 * X' (!ε) i 0 - X' (!ε) i 0 * X' ε i 0 = sgn ε • Ξ i 0 := by
    cases ε <;> simp [sgn, ← hd₀.commutator i 0 0]
  have htri : IsTriple e f' h' := by
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · simp only [e, h', LinearMap.smul_apply, map_smul, he, smul_add, smul_smul]
      rw [show sgn ε * d⁻¹ * (sgn ε * (2 * d)) = sgn ε * sgn ε * 2 * (d⁻¹ * d) by ring, hss.1,
        inv_mul_cancel₀ hd, one_mul, mul_one]
    · simp only [f', h', LinearMap.smul_apply, map_smul, he, smul_add, smul_smul, hss.2]
      match_scalars <;> cases ε <;> simp [sgn] <;> field_simp
    · have h1 := LinearMap.congr_fun (commutatorMap_commutator (X' ε i 0) (X' (!ε) i 0)) v
      rw [hX, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
        Module.End.mul_apply] at h1
      simp only [e, f', h', LinearMap.smul_apply, map_smul]
      rw [sub_eq_iff_eq_add'.1 h1, smul_add, smul_smul, mul_comm (sgn ε)]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C.cartan i j = -n :=
    ⟨(-C.cartan i j).toNat, by have := C.cartan_nonpos i j hne; omega⟩
  have hexp : C.serreExp i j = n + 1 := by rw [CartanDatum.serreExp]; omega
  have hbase : ∀ g', (e ^ (n + 1)) (evalSeq (X' ε j) g') = 0 := fun g' => by
    refine htri.pow_apply_eq_zero n ?_ ?_
    · have hz : ∀ r, commutatorMap (X' (!ε) i 0) (X' ε j r) = 0 := fun r => by
        cases ε <;> simp only [commutatorMap_apply, Bool.not_false, Bool.not_true]
        exacts [sub_eq_zero.2 (hd₀.commute_of_ne i j hne 0 r).eq,
          sub_eq_zero.2 (hd₀.commute_of_ne j i hne.symm r 0).symm.eq]
      simp only [f', LinearMap.smul_apply, map_evalSeq, hz]
      simp [evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum]
    · simp only [h', LinearMap.smul_apply, commutatorMap_apply, hwt, smul_smul, hp, hn]
      congr 1
      push_cast
      rw [show sgn ε * d⁻¹ * (sgn ε * (d * -(n : ℂ))) = sgn ε * sgn ε * (d⁻¹ * d) * -(n : ℂ) by
        ring, hss.1, inv_mul_cancel₀ hd, one_mul, one_mul]
  set a : I → ℂ := fun k => sgn ε * shift C ħ i k
  have ha : a i ≠ 0 := by
    rw [show a i = sgn ε * shift C ħ i i from rfl, shift_self]
    exact mul_ne_zero (by cases ε <;> simp [sgn]) (mul_ne_zero hħ hd)
  set T : ℕ → R := fun p => logCoeff (unitSeries ħ (Ξ i)) (p + 1)
  have hT : ∀ k p f', T p * evalSeq (X' ε k) f' - evalSeq (X' ε k) f' * T p =
      evalSeq (X' ε k) (cPoly (a k) p * f') := fun k p f' =>
    logCoeff_unitSeries_commutator (fun r => by
      rw [h0, add_sub_cancel_left, smul_smul, shift]
      congr 1
      ring) (fun r s => hd₀.xi_exchange ε i k r s) p f'
  suffices ∀ (N : ℕ) (f : Fin (C.serreExp i j) → ℂ[X]) (g : ℂ[X]),
      (univ.filter fun p => f p ≠ 1).card ≤ N →
      symmAd (X' ε i) (C.serreExp i j) f (evalSeq (X' ε j) g) = 0 from this _ f g le_rfl
  rw [← hexp] at hbase
  intro N
  induction N with
  | zero =>
    intro f g hf
    have hf' : ∀ p, f p = 1 := fun p => by_contra fun hp' =>
      notMem_empty p (card_eq_zero.1 (Nat.le_zero.1 hf) ▸ mem_filter.2 ⟨mem_univ p, hp'⟩)
    simp only [symmAd_apply, hf', ← pow_zero X, evalSeq_X_pow, List.ofFn_const,
      List.prod_replicate, LinearMap.sum_apply, hbase, sum_const_zero, e]
  | succ N ih =>
    intro f g hf
    by_cases hle : (univ.filter fun p => f p ≠ 1).card ≤ N
    · exact ih f g hle
    obtain ⟨p₀, hp₀⟩ : (univ.filter fun p => f p ≠ 1).Nonempty := card_pos.1 (by omega)
    set v := Function.update f p₀ 1 with hv
    have hsupp : (univ.filter fun p => v p ≠ 1) = (univ.filter fun p => f p ≠ 1).erase p₀ := by
      ext p
      rcases eq_or_ne p p₀ with rfl | hne <;> simp [v, *]
    have hcard : (univ.filter fun p => v p ≠ 1).card ≤ N := by
      rw [hsupp, card_erase_of_mem hp₀]
      omega
    have hzero : (LinearMap.applyₗ (evalSeq (X' ε j) g)) ∘ₗ
        (symmAd (X' ε i) (C.serreExp i j)).toLinearMap v p₀ = 0 := by
      refine eq_zero_of_forall_cPoly _ ha fun p => ?_
      have key := LinearMap.congr_fun (commutatorMap_symmAd (hT i p) v) (evalSeq (X' ε j) g)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, commutatorMap_apply, hT, ih v _ hcard,
        mul_zero, zero_mul, sub_self, LinearMap.sum_apply] at key
      rw [← sum_filter_add_sum_filter_not univ (fun q => v q ≠ 1)] at key
      rw [sum_eq_zero fun q hq => ih _ g (le_trans (card_le_card fun k hk => ?_) hcard),
        zero_add] at key
      swap
      · simp only [mem_filter, mem_univ, true_and] at hq hk ⊢
        rcases eq_or_ne k q with rfl | hne'
        · exact hq
        · simpa [Function.update_of_ne hne'] using hk
      have hterm : ∀ q ∈ univ.filter (fun q => ¬v q ≠ 1),
          symmAd (X' ε i) (C.serreExp i j) (Function.update v q (cPoly (a i) p * v q))
              (evalSeq (X' ε j) g) =
            symmAd (X' ε i) (C.serreExp i j) (Function.update v p₀ (cPoly (a i) p))
              (evalSeq (X' ε j) g) := by
        intro q hq
        simp only [mem_filter, mem_univ, true_and, not_not] at hq
        rw [hq, mul_one, ← symmAd_comp _ (Function.update v p₀ _) (Equiv.swap p₀ q)]
        congr 2
        funext k
        rcases eq_or_ne k q with rfl | hk
        · simp
        rcases eq_or_ne k p₀ with rfl | hk'
        · simpa [v, hk, hk.symm] using hq.symm
        · simp [hk, hk', Equiv.swap_apply_of_ne_of_ne]
      rw [sum_congr rfl hterm, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, eq_comm,
        smul_eq_zero] at key
      refine key.resolve_left (Nat.cast_ne_zero.2 (card_pos.2 ⟨p₀, ?_⟩).ne')
      simp [v]
    have := LinearMap.congr_fun hzero (f p₀)
    simpa [v] using this

/-- A nested commutator is a product of commutator maps. -/
theorem foldr_commutator (y : R) {m : ℕ} (u : Fin m → R) :
    (List.ofFn u).foldr (fun a b => a * b - b * a) y =
      (List.ofFn fun k => commutatorMap (u k)).prod y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, List.ofFn_succ, List.prod_cons, Module.End.mul_apply,
      commutatorMap_apply]

/-- **The Serre sums of current data in a finite-dimensional algebra vanish.** -/
theorem IsCurrentData.serreSum_eq_zero [FiniteDimensional ℂ R] (hħ : ħ ≠ 0)
    (h : IsCurrentData C ħ Ξ X') (ε : Bool) {i j : I} (hne : i ≠ j)
    (rs : Fin (C.serreExp i j) → ℕ) (s : ℕ) : serreSum C X' ε i j rs s = 0 := by
  simpa [serreSum, foldr_commutator, symmAd_apply] using
    h.symmAd_apply_eq_zero hħ ε hne (fun k => X ^ rs k) (X ^ s)

/-- **Current data in a finite-dimensional algebra come from a representation.** -/
theorem IsCurrentData.exists_hom_of_finiteDimensional [FiniteDimensional ℂ R] (hħ : ħ ≠ 0)
    (h : IsCurrentData C ħ Ξ X') : ∃ Δ : Yangian C ħ →ₐ[ℂ] R, xiSeq Δ = Ξ ∧ xSeq Δ = X' :=
  h.exists_hom fun ε _ _ hne rs s => h.serreSum_eq_zero hħ ε hne rs s

end QuantumGroup.GTL
