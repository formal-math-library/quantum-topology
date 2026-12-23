/-
The schemes of the diagonal part and of the exponential of a simple root.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.SchemeBasic

/-!
# The schemes of the diagonal part and of the exponential of a simple root

* `QuantumGroup.Scheme.diag C s e`: the scheme of the diagonal element
  `∑ s ^ (e D (λ, μ)) • P_λ ⊗ P_μ`, which for `e = 1` is the diagonal part of the product
  formula (`QuantumGroup.diagFactor`) and for `e = -1` its inverse;
* `QuantumGroup.Scheme.theta i u`: the scheme of a sum `∑_t c t • E_i^(t) ⊗ F_i^(t)` over the
  divided powers of the generators of the index `i`, where `u` is the extension of `c` by zero to
  the negative integers.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The scheme of the diagonal element `∑ s ^ (e D (λ, μ)) • P_λ ⊗ P_μ`: its parameters are the
coordinates of the two weights `λ` and `μ`, numbered through `Fintype.equivFin I`. -/
def Scheme.diag (C : CartanDatum I) (s : Kˣ) (e : ℤ) : Scheme I K where
  V := Fin (Fintype.card I) ⊕ Fin (Fintype.card I)
  gA := fun z => ((s ^ (e * C.scaledWeightForm
      (fun i => z (Sum.inr (Sum.inl (Fintype.equivFin I i))))
      (fun i => z (Sum.inr (Sum.inr (Fintype.equivFin I i))))) : Kˣ) : K) *
    ∏ i, kron K (z (Sum.inl i) - z (Sum.inr (Sum.inl (Fintype.equivFin I i))))
  wA := []
  gB := fun z => 1 * ∏ i, kron K (z (Sum.inl i) - z (Sum.inr (Sum.inr (Fintype.equivFin I i))))
  wB := []

/-- The pair of weights whose coordinates are the parameters of the diagonal scheme. -/
def diagWeights (I : Type*) [Fintype I] :
    (Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ) ≃ (I → ℤ) × (I → ℤ) :=
  (Equiv.sumArrowEquivProdArrow (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℤ).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Fintype.equivFin I).symm (Equiv.refl ℤ))
      (Equiv.arrowCongr (Fintype.equivFin I).symm (Equiv.refl ℤ)))

omit [DecidableEq I] in
/-- The first weight of the parameters of the diagonal scheme. -/
theorem diagWeights_fst (κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ) :
    (diagWeights I κ).1 = fun i => κ (Sum.inl (Fintype.equivFin I i)) := by
  funext i
  simp [diagWeights, Equiv.arrowCongr]

omit [DecidableEq I] in
/-- The second weight of the parameters of the diagonal scheme. -/
theorem diagWeights_snd (κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ) :
    (diagWeights I κ).2 = fun i => κ (Sum.inr (Fintype.equivFin I i)) := by
  funext i
  simp [diagWeights, Equiv.arrowCongr]

/-- The scheme of a sum `∑_t c t • E_i^(t) ⊗ F_i^(t)`: its one parameter is `t`, and `u` is the
scalar function, to be taken zero on the negative integers. -/
def Scheme.theta (i : I) (u : ℤ → K) : Scheme I K where
  V := Unit
  gA := fun z => u (z (Sum.inr ()))
  wA := [(true, i, fun κ => κ ())]
  gB := fun _ => 1
  wB := [(false, i, fun κ => κ ())]

variable {C s ρ}

/-- The term of the diagonal scheme at the pair of weights given by the parameters. -/
theorem Scheme.term_diag (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (e : ℤ)
    (κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ) :
    (Scheme.diag C s e).term C s ρ κ =
      ((s ^ (e * C.scaledWeightForm (diagWeights I κ).1 (diagWeights I κ).2) : Kˣ) : K) •
        (weightProj C s ρ (diagWeights I κ).1 ⊗ₜ[K] weightProj C s ρ (diagWeights I κ).2) := by
  have hA := monoOp_proj (C := C) (s := s) (ρ := ρ) hq hW
    (fun κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ =>
      ((s ^ (e * C.scaledWeightForm (fun i => κ (Sum.inl (Fintype.equivFin I i)))
        (fun i => κ (Sum.inr (Fintype.equivFin I i)))) : Kˣ) : K))
    (fun κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ =>
      fun i => κ (Sum.inl (Fintype.equivFin I i))) κ
  have hB := monoOp_proj (C := C) (s := s) (ρ := ρ) hq hW
    (fun _ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ => (1 : K))
    (fun κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ =>
      fun i => κ (Sum.inr (Fintype.equivFin I i))) κ
  rw [diagWeights_fst, diagWeights_snd]
  change monoOp C s ρ _ ([] : PWord I (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))) κ ⊗ₜ[K]
    monoOp C s ρ _ ([] : PWord I (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))) κ = _
  erw [hA, hB]
  rw [one_smul, TensorProduct.smul_tmul']

/-- The diagonal scheme represents the diagonal element. -/
theorem Scheme.represents_diag (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (e : ℤ) :
    (Scheme.diag C s e).Represents C s ρ
      (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ (e * C.scaledWeightForm x.1 x.2) : Kˣ) : K) •
        (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2)) := by
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  set f : (I → ℤ) × (I → ℤ) → Matrix ι ι K ⊗[K] Matrix ι ι K := fun x =>
    ((s ^ (e * C.scaledWeightForm x.1 x.2) : Kˣ) : K) •
      (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2) with hf
  have e1 : (Scheme.diag C s e).term C s ρ =
      fun κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ => f (diagWeights I κ) :=
    funext fun κ => Scheme.term_diag hq hW e κ
  have hfinf : (Function.support f).Finite := by
    refine (hfin.prod hfin).subset fun x hx => ?_
    have hx' : f x ≠ 0 := hx
    refine ⟨fun h0 => hx' ?_, fun h0 => hx' ?_⟩
    · simp only [hf]
      rw [h0, TensorProduct.zero_tmul, smul_zero]
    · simp only [hf]
      rw [h0, TensorProduct.tmul_zero, smul_zero]
  have h1 : (Function.support fun κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ =>
      f (diagWeights I κ)).Finite :=
    hfinf.preimage (diagWeights I).injective.injOn
  have h2 : ∑ᶠ x, f x =
      ∑ᶠ κ : Fin (Fintype.card I) ⊕ Fin (Fintype.card I) → ℤ, f (diagWeights I κ) :=
    (finsum_comp_equiv (diagWeights I) (f := f)).symm
  exact ⟨e1 ▸ h1, e1 ▸ h2⟩

/-- The diagonal scheme with `e = 1` represents the diagonal part of the product formula. -/
theorem Scheme.represents_diagFactor (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    (Scheme.diag C s 1).Represents C s ρ (diagFactor C s ρ) := by
  have h := Scheme.represents_diag (C := C) (s := s) (ρ := ρ) hq hW 1
  simp only [one_mul] at h
  exact h

/-- The diagonal scheme is proper, when `s` is not a root of unity. -/
theorem Scheme.isProper_diag (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (e : ℤ) :
    (Scheme.diag C s e).IsProper s := by
  have h1 := isQProper_exp_bilinear (K := K) s
    (fun i j => e * (Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate) i j)
    (fun i : I => (Sum.inr (Sum.inl (Fintype.equivFin I i)) :
      I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))))
    (fun i : I => (Sum.inr (Sum.inr (Fintype.equivFin I i)) :
      I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))))
  have h2 := isQProper_prod_kron_coord (K := K) s hv
    (fun i : I => (Sum.inl i : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))))
    (fun i : I => (Sum.inr (Sum.inl (Fintype.equivFin I i)) :
      I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))))
  have h3 := h1.mul h2
  have e1 : (fun z : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) → ℤ =>
      ((s ^ (e * C.scaledWeightForm (fun i => z (Sum.inr (Sum.inl (Fintype.equivFin I i))))
        (fun i => z (Sum.inr (Sum.inr (Fintype.equivFin I i))))) : Kˣ) : K) *
          ∏ i, kron K (z (Sum.inl i) - z (Sum.inr (Sum.inl (Fintype.equivFin I i))))) =
      (fun z : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) → ℤ =>
        ((s ^ (∑ i, ∑ j, z (Sum.inr (Sum.inl (Fintype.equivFin I i))) *
          (e * (Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate) i j) *
            z (Sum.inr (Sum.inr (Fintype.equivFin I j)))) : Kˣ) : K)) *
        fun z : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) → ℤ =>
          ∏ i, kron K (z (Sum.inl i) - z (Sum.inr (Sum.inl (Fintype.equivFin I i)))) := by
    funext z
    rw [Pi.mul_apply]
    congr 3
    simp only [CartanDatum.scaledWeightForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h4 := isQProper_prod_kron_coord (K := K) s hv
    (fun i : I => (Sum.inl i : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))))
    (fun i : I => (Sum.inr (Sum.inr (Fintype.equivFin I i)) :
      I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I))))
  have e2 : (fun z : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) → ℤ =>
      (1 : K) * ∏ i, kron K (z (Sum.inl i) - z (Sum.inr (Sum.inr (Fintype.equivFin I i))))) =
      fun z : I ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card I)) → ℤ =>
        ∏ i, kron K (z (Sum.inl i) - z (Sum.inr (Sum.inr (Fintype.equivFin I i)))) := by
    funext z
    rw [one_mul]
  rw [← e1] at h3
  rw [← e2] at h4
  exact ⟨h3, h4, fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩


/-- The term of the scheme `Scheme.theta` at the parameter `t`. -/
theorem Scheme.term_theta (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (u : ℤ → K) (κ : Unit → ℤ) :
    (Scheme.theta i u).term C s ρ κ =
      u (κ ()) • (ρ (letterElt C s (true, i, κ ())) ⊗ₜ[K] ρ (letterElt C s (false, i, κ ()))) := by
  have hA := monoOp_const (C := C) (s := s) (ρ := ρ) hq hW (fun κ : Unit → ℤ => u (κ ()))
    ([(true, i, fun κ => κ ())] : PWord I Unit) κ
  have hB := monoOp_const (C := C) (s := s) (ρ := ρ) hq hW (fun _ : Unit → ℤ => (1 : K))
    ([(false, i, fun κ => κ ())] : PWord I Unit) κ
  change monoOp C s ρ _ ([(true, i, fun κ => κ ())] : PWord I Unit) κ ⊗ₜ[K]
    monoOp C s ρ _ ([(false, i, fun κ => κ ())] : PWord I Unit) κ = _
  erw [hA, hB]
  rw [one_smul, TensorProduct.smul_tmul']
  simp [PWord.eval]

/-- The scheme `Scheme.theta` represents the sum `∑_t c t • E_i^(t) ⊗ F_i^(t)`. -/
theorem Scheme.represents_theta (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (c : ℕ → K) :
    (Scheme.theta i fun z : ℤ => if 0 ≤ z then c z.toNat else 0).Represents C s ρ
      (∑ᶠ t : ℕ, c t • (eDiv C s ρ i t ⊗ₜ[K] fDiv C s ρ i t)) := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  set f : ℤ → Matrix ι ι K ⊗[K] Matrix ι ι K := fun z =>
    (if 0 ≤ z then c z.toNat else 0) •
      (ρ (letterElt C s (true, i, z)) ⊗ₜ[K] ρ (letterElt C s (false, i, z))) with hf
  have e1 : (Scheme.theta i fun z : ℤ => if 0 ≤ z then c z.toNat else 0).term C s ρ =
      fun κ : Unit → ℤ => f (κ ()) :=
    funext fun κ => Scheme.term_theta hq hW i _ κ
  have hneg : ∀ z : ℤ, z < 0 → f z = 0 := by
    intro z hz
    simp [hf, not_le.2 hz]
  have hnat : ∀ n : ℕ, f n = c n • (eDiv C s ρ i n ⊗ₜ[K] fDiv C s ρ i n) := by
    intro n
    simp [hf, letterElt, eDiv, fDiv]
  have hbig : ∀ z : ℤ, (N : ℤ) ≤ z → f z = 0 := by
    intro z hz
    have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg N) hz
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    rw [hnat]
    have hn : N ≤ n := by exact_mod_cast hz
    have h0 : eDiv C s ρ i n = 0 := (hN i n hn).1
    rw [h0, TensorProduct.zero_tmul, smul_zero]
  have hfinf : (Function.support f).Finite := by
    refine (Set.finite_Ico (0 : ℤ) N).subset fun z hz => ?_
    rw [Function.mem_support] at hz
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hz (hneg z (not_le.1 h))
    · by_contra h
      exact hz (hbig z (not_lt.1 h))
  have h1 : (Function.support fun κ : Unit → ℤ => f (κ ())).Finite :=
    hfinf.preimage (Equiv.funUnique Unit ℤ).injective.injOn
  have h2 : ∑ᶠ t : ℕ, c t • (eDiv C s ρ i t ⊗ₜ[K] fDiv C s ρ i t) =
      ∑ᶠ κ : Unit → ℤ, f (κ ()) := by
    have h3 : ∑ᶠ κ : Unit → ℤ, f (κ ()) = ∑ᶠ z : ℤ, f z :=
      finsum_comp_equiv (Equiv.funUnique Unit ℤ) (f := f)
    rw [h3, finsum_int_eq_finsum_nat f hneg]
    exact finsum_congr fun n => (hnat n).symm
  exact ⟨e1 ▸ h1, e1 ▸ h2⟩

/-- The scheme `Scheme.theta` is proper when its scalar function is `q`-proper. -/
theorem Scheme.isProper_theta (i : I) {u : ℤ → K} (hu : IsQProperOne s u) :
    (Scheme.theta i u).IsProper s := by
  refine ⟨hu.comp_aff (isAff_coord (Sum.inr ())), isQProper_const s 1, ?_, ?_⟩
  · intro l hl
    have hl' : l = (true, i, fun κ : Unit → ℤ => κ ()) := List.mem_singleton.1 hl
    subst hl'
    exact isAff_coord ()
  · intro l hl
    have hl' : l = (false, i, fun κ : Unit → ℤ => κ ()) := List.mem_singleton.1 hl
    subst hl'
    exact isAff_coord ()

end QuantumGroup

end
