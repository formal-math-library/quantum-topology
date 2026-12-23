import Canon.Lemmas.MainEquivalence.Frame.CyclicModules
import Canon.Lemmas.MainEquivalence.Frame.TensorDerivation
import Canon.Lemmas.MainEquivalence.Irregular.HighestWeightChain
import Canon.Lemmas.MainEquivalence.Irregular.Invariants
import Canon.Lemmas.MainEquivalence.Irregular.MovingRatio
import Canon.Lemmas.MainEquivalence.Irregular.StableSubmodules
import Canon.Lemmas.MainEquivalence.Irregular.SymbolLength

/-!
# Irregular modules of translations

Let `M` be a finitely generated module over the functions on a group and operators on a base, on
which the root datum acts along right translations. If every component of the characteristic variety
of every stable submodule is stable under some lowering operator and the lowering operators are
injective on `M`, then `M = 0`.

Indeed a singular vector `v` generates a stable submodule. Let `θ` be a component of the image of
its characteristic variety on the base. For invariant functions `a`, `c` whose ratio moves along a
lowering operator that keeps the component above `θ`, the vectors `a ^ j c ^ (N - j) v` satisfy no
relation at `θ`. Products of lowering operators and an invariant function carry them to
invariants of weight zero, where the number of such vectors is bounded.

## Main result

* `HopfAlgebra.TriangularFrame.IsTranslationModule.subsingleton`
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial RootPairing

universe u

namespace HopfAlgebra.TriangularFrame.IsTranslationModule

open PointDerivation (leftInvariant)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} {F : TriangularFrame φ b}
  {R D M : Type*} [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M]
  {ρ : Base.WeightRep k b M} (h : F.IsTranslationModule D ρ)

include h

/-- Products of invariant functions with singular vectors are singular. -/
theorem isSingular_smul {χ ψ : X} {a : H} (ha : a ∈ F.highestFunctions χ) {m : M}
    (hm : ρ.IsSingular ψ m) : ρ.IsSingular (χ + ψ) ((a ⊗ₜ[k] (1 : D)) • m) where
  mem := h.smul_mem 1 ha.1 hm.mem
  e_eq_zero i := by
    rw [h.e_smul, hm.e_eq_zero, smul_zero, add_zero,
      show F.functionRep.e i a = 0 from (Submodule.mem_iInf _).1 ha.2 i, TensorProduct.zero_tmul,
      zero_smul]

/-- Powers of invariant functions. -/
theorem isSingular_pow_smul {χ ψ : X} {a : H} (ha : a ∈ F.highestFunctions χ) {m : M}
    (hm : ρ.IsSingular ψ m) (j : ℕ) :
    ρ.IsSingular (j • χ + ψ) (((a ^ j) ⊗ₜ[k] (1 : D)) • m) := by
  induction j with
  | zero =>
    rw [pow_zero, zero_smul, zero_add, ← Algebra.TensorProduct.one_def, one_smul]
    exact hm
  | succ j ih =>
    have h1 := h.isSingular_smul ha ih
    rwa [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ', ← add_assoc,
      ← succ_nsmul'] at h1

/-- Products of lowering operators are linear over the operators on the base. -/
theorem map_smul_of_mem_closure {u : Module.End k M} (hu : u ∈ Submonoid.closure (Set.range ρ.f))
    (d : D) (m : M) : u (((1 : H) ⊗ₜ[k] d) • m) = ((1 : H) ⊗ₜ[k] d) • u m := by
  induction hu using Submonoid.closure_induction generalizing m with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    rw [h.f_smul, show F.functionRep.f i 1 = 0 from Derivation.map_one_eq_zero _,
      TensorProduct.zero_tmul, zero_smul, zero_add]
  | one => rfl
  | mul u v _ _ hu hv => rw [Module.End.mul_apply, Module.End.mul_apply, hv, hu]

variable [Algebra.FiniteType k H] [IsNoetherianRing R] {n : ℕ} (Φ : DifferentialFrame R D n)
  (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)

/-- **Operators that annihilate a generator** have symbols that vanish on the characteristic
variety. -/
theorem symbol_mem_of_smul_eq_zero {z : PrimeSpectrum (MvPolynomial (Fin n) (H ⊗[k] R))}
    (hz : z ∈ (Φ.withCoefficients hΦ H).characteristicPrimes M) {v : M}
    (hgen : ∀ T : Submodule (H ⊗[k] D) M, v ∈ T → (∀ i, ∀ m ∈ T, ρ.f i m ∈ T) → T = ⊤)
    {a : ℕ} {Q : H ⊗[k] D} (hQ : Q ∈ (Φ.withCoefficients hΦ H).orderLT (a + 1)) (hQv : Q • v = 0) :
    (Φ.withCoefficients hΦ H).symbol a Q ∈ z.asIdeal := by
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  by_contra hc
  obtain ⟨T, hT⟩ := (Φ.withCoefficients hΦ H).exists_submodule_off (M := M) z
  have hfT (i) (m) (hm : m ∈ T) : ρ.f i m ∈ T := by
    obtain ⟨a, A, hA, hAz, hAm⟩ := (hT m).1 hm
    have h1 (A : H ⊗[k] D) :
        ρ.f i (A • m) = (F.functionRep.f i).rTensor D A • m + A • ρ.f i m := by
      induction A using TensorProduct.induction_on with
      | zero => simp
      | tmul a d => exact h.f_smul i a d m
      | add A B hA hB => simp only [add_smul, map_add, hA, hB]; abel
    have h2 := h1 A
    rw [hAm, map_zero] at h2
    obtain ⟨b, B, hB, hBz, hBm⟩ := (hT (A • ρ.f i m)).1
      (neg_eq_of_add_eq_zero_right h2.symm ▸ neg_mem (T.smul_mem _ hm))
    exact (hT _).2 ⟨b + a, B * A, DifferentialFrame.mul_mem_orderLT (b := a + 1) _ hB hA, by
      rw [DifferentialFrame.symbol_mul _ hB hA]
      exact z.2.mul_notMem hBz hAz, by rw [mul_smul, hBm]⟩
  have hT' : T = ⊤ := hgen T ((hT v).2 ⟨a, Q, hQ, hc, hQv⟩) hfT
  exact DifferentialFrame.notMem_characteristicPrimes_iff.2
    (fun x => (hT x).1 (hT' ▸ Submodule.mem_top)) hz

variable [IsScalarTower k (H ⊗[k] D) M] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [Fintype ι] [P.IsReduced] [Module.Finite (H ⊗[k] D) M]

/-- Modules generated by a singular vector. -/
theorem false_of_isSingular
    (hst : ∀ z, Minimal (· ∈ (Φ.withCoefficients hΦ H).characteristicPrimes M) z →
      ∃ i, ∀ t ∈ z.asIdeal, coeffDerivation ((leftInvariant (F.f i)).tensorRight R) t ∈ z.asIdeal)
    (hf : ∀ i, Function.Injective (ρ.f i)) {ν : X} {v : M} (hv : ρ.IsSingular ν v) (hv0 : v ≠ 0)
    (hgen : ∀ T : Submodule (H ⊗[k] D) M, v ∈ T → (∀ i, ∀ m ∈ T, ρ.f i m ∈ T) → T = ⊤) :
    False := by
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  let _ : Algebra ℚ (MvPolynomial (Fin n) (H ⊗[k] R)) :=
    ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra
  let ι : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) (H ⊗[k] R) :=
    map (Algebra.TensorProduct.includeRight : R →ₐ[k] H ⊗[k] R)
  let κ : H →+* MvPolynomial (Fin n) (H ⊗[k] R) :=
    C.comp (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] R).toRingHom
  obtain ⟨G, hG⟩ := (Φ.withCoefficients hΦ H).exists_isGood M
  -- a component of the characteristic variety
  obtain ⟨θ, hθ⟩ := Ideal.nonempty_minimalPrimes (Ideal.comap_ne_top ι
    (K := Module.annihilator (MvPolynomial (Fin n) (H ⊗[k] R)) G.Gr) fun h => hv0
      ((G.subsingleton_gr_iff.1 (Module.annihilator_eq_top_iff.1 h)).elim v 0))
  obtain ⟨z, hz, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq ι θ hθ
  have := hz.1.1
  have hzM : Minimal (· ∈ (Φ.withCoefficients hΦ H).characteristicPrimes M) ⟨z, hz.1.1⟩ := by
    rw [hG.characteristicPrimes_eq]
    exact ⟨hz.1.2, fun y hy hyz => hz.2 ⟨y.2, hy⟩ hyz⟩
  -- it is stable under a lowering operator
  obtain ⟨i, hδ⟩ := hst _ hzM
  set δ := (leftInvariant (F.f i)).tensorRight R
  -- functions whose ratio moves
  obtain ⟨a, ha, c, hc, hac⟩ : ∃ a ∈ F.highestFunctions b.twoRho, ∃ c ∈ F.highestFunctions b.twoRho,
      κ (a * F.functionRep.f i c - c * F.functionRep.f i a) ∉ z := by
    by_contra! hcon
    have h1 : Ideal.span {x | ∃ a ∈ F.highestFunctions b.twoRho,
        ∃ c ∈ F.highestFunctions b.twoRho,
          x = a * F.functionRep.f i c - c * F.functionRep.f i a} ≤ z.comap κ :=
      Ideal.span_le.2 (by rintro _ ⟨a, ha, c, hc, rfl⟩; exact hcon a ha c hc)
    rw [F.span_wronskian (fun i hi => by rw [b.coroot'_twoRho hi]; exact two_pos) i,
      top_le_iff] at h1
    exact Ideal.comap_ne_top κ hz.1.1.ne_top h1
  have hδκ (a : H) : coeffDerivation δ (κ a) = κ (F.functionRep.f i a) := coeffDerivation_C δ _
  rw [map_sub, map_mul, map_mul, ← hδκ, ← hδκ] at hac
  -- the invariants of weight zero
  let _ : Module D M :=
    Module.compHom M (Algebra.TensorProduct.includeRight : D →ₐ[k] H ⊗[k] D).toRingHom
  obtain ⟨Q, hQ, hQfin, hQθ⟩ := h.exists_invariants Φ hΦ (fun d m => rfl) (0 : X)
  obtain ⟨N, hN⟩ := Φ.exists_forall_card_le (M := Q) (θ := ⟨z.comap ι, hz.1.1.comap ι⟩)
    fun θ₁ h1 h2 => by
      obtain ⟨z₁, hz₁, h3⟩ := hQθ θ₁ h1
      rw [hG.characteristicPrimes_eq] at hz₁
      exact PrimeSpectrum.ext (le_antisymm h2 (hθ.2 ⟨θ₁.2, fun p hp => h3 p (hz₁ hp)⟩ h2))
  -- a map to them
  obtain ⟨ν', hν', u, hu, huν⟩ := ρ.exists_isSingular_antidominant (N • b.twoRho + ν)
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ F.highestFunctions (-ν'), t ≠ 0 := by
    by_contra! hcon
    have h1 := F.span_highestFunctions (χ := - ν') fun i hi => by
      rw [map_neg]
      exact neg_nonneg.2 (hν' i hi).le
    rw [Ideal.span_eq_bot.2 hcon] at h1
    have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
    exact bot_ne_top h1
  have hsing (j : Fin (N + 1)) : ρ.IsSingular (N • b.twoRho + ν)
      (((a ^ (j : ℕ) * c ^ (N - j)) ⊗ₜ[k] (1 : D)) • v) := by
    have h1 := h.isSingular_pow_smul ha (h.isSingular_pow_smul hc hv (N - j)) j
    rwa [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← add_assoc, ← add_smul,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)] at h1
  have hQ' (j : Fin (N + 1)) : (t ⊗ₜ[k] (1 : D)) •
      u (((a ^ (j : ℕ) * c ^ (N - j)) ⊗ₜ[k] (1 : D)) • v) ∈ Q := by
    have h1 := h.isSingular_smul ht (huν _ (hsing j))
    rw [neg_add_cancel] at h1
    exact (hQ _).2 ⟨h1.mem, h1.e_eq_zero⟩
  refine (hN (N + 1) (fun j => ⟨_, hQ' j⟩) fun d p hp h0 j => ?_).not_gt (Nat.lt_succ_self N)
  -- a relation comes from one of the functions
  have hu0 : Function.Injective u := by
    clear huν hQ' hsing h0
    induction hu using Submonoid.closure_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact hf i
    | one => exact Function.injective_id
    | mul u v _ _ hu hv => exact hu.comp hv
  have h1 : (∑ j : Fin (N + 1), (a ^ (j : ℕ) * c ^ (N - j)) ⊗ₜ[k] p j : H ⊗[k] D) • v = 0 := by
    refine (map_eq_zero_iff u hu0).1 (h.eq_zero_of_smul_eq_zero Φ hΦ ht0
      (Eq.trans ?_ (congrArg Subtype.val h0)))
    rw [Finset.sum_smul, map_sum, Finset.smul_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit (q : H) (m : M) : (q ⊗ₜ[k] p j) • m = ((1 : H) ⊗ₜ[k] p j) • (q ⊗ₜ[k] (1 : D)) • m ∧
        (q ⊗ₜ[k] p j) • m = (q ⊗ₜ[k] (1 : D)) • ((1 : H) ⊗ₜ[k] p j) • m := by
      simp only [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, and_self]
    rw [(hsplit _ v).1, h.map_smul_of_mem_closure hu, ← (hsplit t _).2, (hsplit t _).1]
    rfl
  have h2 := h.symbol_mem_of_smul_eq_zero Φ hΦ hzM.1 hgen
    (sum_mem fun j _ => DifferentialFrame.tmul_mem_orderLT hΦ _ (hp j)) h1
  rw [map_sum] at h2
  refine (coeffDerivation δ).mem_of_sum_mul_pow_mem hδ hac (fun j => ι (Φ.symbol d (p j)))
    (fun j => (leftInvariant (F.f i)).coeffDerivation_tensorRight_map _) ?_ j
  convert h2 using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DifferentialFrame.symbol_tmul, mul_assoc, ← map_pow, ← map_pow, ← map_mul, mul_comm]
  rfl

/-- **Irregular modules of translations are zero**: let every component of the characteristic
variety of every stable submodule be stable under some lowering operator. If the lowering operators
are injective, the module is zero. -/
theorem subsingleton
    (hst : ∀ N : Submodule (H ⊗[k] D) M, ρ.IsStable (N.restrictScalars k) →
      ∀ z, Minimal (· ∈ (Φ.withCoefficients hΦ H).characteristicPrimes N) z →
        ∃ i, ∀ t ∈ z.asIdeal,
          coeffDerivation ((leftInvariant (F.f i)).tensorRight R) t ∈ z.asIdeal)
    (hf : ∀ i, Function.Injective (ρ.f i)) : Subsingleton M := by
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨ν, v, hv, hv0⟩ := h.exists_isSingular
  set S := Submodule.span (H ⊗[k] D) (ρ.lowerSpan v : Set M) with hS
  have hS' := h.isStable_span hv.isStable_lowerSpan
  have hvS : v ∈ S := Submodule.subset_span (ρ.self_mem_lowerSpan v)
  have : IsNoetherian (H ⊗[k] D) M := (Φ.withCoefficients hΦ H).isNoetherian_of_finite M
  have : Module.Finite (H ⊗[k] D) (S.restrictScalars k) := inferInstanceAs (Module.Finite _ S)
  have : IsScalarTower k (H ⊗[k] D) (S.restrictScalars k) :=
    ⟨fun c t m => Subtype.ext (smul_assoc c t (m : M))⟩
  refine (h.restrict hS').false_of_isSingular Φ hΦ (hst S hS')
    (fun i x y hxy => Subtype.ext (hf i (congrArg Subtype.val hxy)))
    (v := ⟨v, hvS⟩) (ν := ν) ⟨hv.mem, fun i => Subtype.ext (hv.e_eq_zero i)⟩
    (fun h0 => hv0 (congrArg Subtype.val h0)) fun T hvT hfT => ?_
  have hlow (w) : ρ.lowerVec v w ∈ T.map S.subtype := by
    induction w with
    | nil => exact ⟨_, hvT, rfl⟩
    | cons i w ih =>
      obtain ⟨x, hx, hxw⟩ := ih
      exact ⟨_, hfT i x hx, congrArg (ρ.f i) hxw⟩
  have hST : S ≤ T.map S.subtype := Submodule.span_le.2 fun x hx =>
    (Submodule.span_le (p := (T.map S.subtype).restrictScalars k)).2
      (by rintro _ ⟨w, rfl⟩; exact hlow w) hx
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := hST x.2
  rwa [← S.injective_subtype hyx]

end HopfAlgebra.TriangularFrame.IsTranslationModule
