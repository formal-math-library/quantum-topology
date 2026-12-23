import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.DualTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.WordSpan

/-!
# Vanishing for the functionals that kill a word

Over `ZMod p` let `J` be the functionals on the integrable quotient of weight `l` that kill the
monomials on a word `w`. Every Laurent functional with coefficients in `J` is the second chart of
one with exponents `≥ 0` up to one with exponents `≤ 0`: the two charts of `J` cover. A high power
`z ^ q`, `q = p ^ r`, is covered with `q - 1` to spare since the shifted sections generate and `J`
is an ideal, and the trace of the Frobenius takes it back to `z`.

## Main statements

* `Canon.DividedPresentation.exists_sub_dualChart_mem_valuesBelow`: the two charts cover.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I}

namespace DividedPresentation

variable {R : Type*} [CommRing R]

/-- The unit is a section of every weight. -/
lemma one_mem_chartSectionsDual (l : I → ℕ) (i : I) :
    (1 : LaurentDual C R) ∈ chartSectionsDual C R l i := by
  have h1 : pullback (LinearMap.mulLeft R (1 : DividedPresentation C R))
      (1 : WithConv (DividedPresentation C R →ₗ[R] R)) = 1 :=
    WithConv.ext (LinearMap.ext fun u => by simp)
  simpa [isDividedFamily_x.zero i, h1, -LinearMap.mulLeft_one] using
    sum_T_smul_mem_chartSectionsDual (i := i) (one_mem_dualPiece (C := C) (R := R) (A := R) l)

/-- The powers of a constant are combinations of shifted sections. -/
lemma constDual_pow_mem_span_chartSectionsDual {l : I → ℕ} (i : I) {ν : I →₀ ℕ}
    {ξ : WithConv (DividedPresentation C R →ₗ[R] R)} (hξ : ξ ∈ dualPiece C R R l ν) :
    ∀ k : ℕ, constDual C R ξ ^ k ∈ Submodule.span R (Set.image2
      (fun a f => (T a : R[T;T⁻¹]) • f) Set.univ
      (chartSectionsDual C R (k • l) i : Set (LaurentDual C R)))
  | 0 => Submodule.subset_span ⟨0, Set.mem_univ _, 1, one_mem_chartSectionsDual _ i, by simp⟩
  | k + 1 => by
    rw [pow_succ]
    refine Submodule.span_le.2 ?_ ((Submodule.span_mul_span (R := R) _ _).le (Submodule.mul_mem_mul
      (constDual_pow_mem_span_chartSectionsDual i hξ k)
      (constDual_mem_span_chartSectionsDual i hξ)))
    rintro _ ⟨_, ⟨a, -, f, hf, rfl⟩, _, ⟨b, -, g, hg, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨a + b, Set.mem_univ _, f * g, ?_, ?_⟩
    · rw [succ_nsmul]
      exact mul_mem_chartSectionsDual hf hg
    · simp only [smul_mul_smul_comm, T_add]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The two charts of the functionals that kill a word cover. -/
theorem exists_sub_dualChart_mem_valuesBelow (l : I → ℕ) (i : I) (w : Fin n → I)
    {f : LaurentDual C (ZMod p)}
    (hf : f ∈ laurentDualSpan C (ZMod p)
      (⨆ ν, dualPiece C (ZMod p) (ZMod p) l ν ⊓ wordAnnihilator C (ZMod p) w) Set.univ) :
    ∃ P ∈ laurentDualSpan C (ZMod p)
        (⨆ ν, dualPiece C (ZMod p) (ZMod p) l ν ⊓ wordAnnihilator C (ZMod p) w) {a | 0 ≤ a},
      f - dualChart C (ZMod p) (fun j => (l j : ℤ)) i P ∈ valuesBelow C (ZMod p) 0 := by
  let J : (I → ℕ) → Submodule (ZMod p)
      (WithConv (DividedPresentation C (ZMod p) →ₗ[ZMod p] ZMod p)) := fun l =>
    ⨆ ν, dualPiece C (ZMod p) (ZMod p) l ν ⊓ wordAnnihilator C (ZMod p) w
  let φ : (I → ℕ) → LaurentDual C (ZMod p) →ₗ[ZMod p] LaurentDual C (ZMod p) := fun l =>
    (dualChart C (ZMod p) (fun j => (l j : ℤ)) i).restrictScalars (ZMod p)
  suffices H : laurentDualSpan C (ZMod p) (J l) Set.univ ≤
      ((laurentDualSpan C (ZMod p) (J l) {a | 0 ≤ a}).map (φ l) ⊔ valuesBelow C (ZMod p) 0) by
    obtain ⟨_, ⟨P, hP, rfl⟩, Q, hQ, h⟩ := Submodule.mem_sup.1 (H hf)
    exact ⟨P, hP, by simpa [← h, φ] using hQ⟩
  refine (laurentDualSpan_le_map_dualChart
      (N := fun ν => dualPiece C (ZMod p) (ZMod p) l ν ⊓ wordAnnihilator C (ZMod p) w)
      (fun ν => inf_le_left)
    fun ν k ξ hξ => ⟨pullback_raising_mem_dualPiece hξ.1 i k,
      fun u hu => (show ∀ u ∈ wordSpan C (ZMod p) w, ξ u = 0 from hξ.2) _
        (raising_mem_wordSpan _ i w k hu)⟩).trans ?_
  rw [Submodule.map_le_iff_le_comap]
  refine laurentDualSpan_iSup_le fun ν a _ ξ hξ => ?_
  rw [Submodule.mem_comap]
  change φ l _ ∈ _
  obtain ⟨k, hk⟩ : ∃ k, p ^ ν i = k + 1 :=
    ⟨p ^ ν i - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
  have hνk : ν i ≤ k := by
    have := Nat.lt_pow_self (n := ν i) (Fact.out : p.Prime).one_lt
    omega
  have hone : (1 : LaurentDual C (ZMod p)) ∈ laurentDualSpan C (ZMod p)
      (⨆ μ, dualPiece C (ZMod p) (ZMod p) (fun _ => k) μ) {(0 : ℤ)} := by
    simpa using T_smul_constDual_mem_laurentDualSpan (C := C) (R := ZMod p)
      (Set.mem_singleton (0 : ℤ))
      (Submodule.mem_iSup_of_mem (0 : I →₀ ℕ) (one_mem_dualPiece (C := C) fun _ => k))
  -- the power is covered with `k` to spare
  have hcov : (T (((k + 1 : ℕ) : ℤ) * a) : (ZMod p)[T;T⁻¹]) •
      constDual C (ZMod p) ξ ^ (k + 1) ∈
        laurentDualSpan C (ZMod p) (J (k • l + l)) {b | -(k : ℤ) ≤ b} ⊔
          (laurentDualSpan C (ZMod p)
            (⨆ μ, dualPiece C (ZMod p) (ZMod p) (k • l + l) μ) Set.univ ⊓
              (valuesBelow C (ZMod p) 0).comap (φ (k • l + l))) := by
    rw [pow_succ]
    have h := constDual_pow_mem_span_chartSectionsDual i hξ.1 k
    revert h
    generalize constDual C (ZMod p) ξ ^ k = g
    intro h
    induction h using Submodule.span_induction with
    | zero => simp
    | add g g' _ _ hg hg' => rw [add_mul, smul_add]; exact add_mem hg hg'
    | smul c g _ hg =>
      rw [smul_mul_assoc, smul_comm]
      exact Submodule.smul_mem _ c hg
    | mem g hg =>
      obtain ⟨b, -, s, hs, rfl⟩ := hg
      rw [smul_mul_assoc, smul_smul, ← T_add]
      rcases le_or_gt (-(k : ℤ)) (((k + 1 : ℕ) : ℤ) * a + b) with hb | hb
      · refine Submodule.mem_sup_left (T_smul_mem_laurentDualSpan (S := {c | 0 ≤ c})
          (fun c hc => by simp only [Set.mem_ofPred_eq] at hc ⊢; omega) ?_)
        refine mul_mem_laurentDualSpan (fun c hc c' hc' => add_nonneg hc hc') ?_ hs.1
          (show constDual C (ZMod p) ξ ∈ laurentDualSpan C (ZMod p) (J l) {c : ℤ | 0 ≤ c} by
            simpa using T_smul_constDual_mem_laurentDualSpan (C := C)
              (show (0 : ℤ) ∈ {c : ℤ | 0 ≤ c} by simp) (Submodule.mem_iSup_of_mem ν hξ))
        intro μ μ' η hη η' hη'
        refine Submodule.mem_iSup_of_mem (μ + μ')
          ⟨mul_mem_dualPiece hη hη'.1, ?_⟩
        rw [mul_comm]
        exact mul_mem_wordAnnihilator hη'.2 η
      · have hξ' : constDual C (ZMod p) ξ ∈ laurentDualSpan C (ZMod p)
            (⨆ μ, dualPiece C (ZMod p) (ZMod p) l μ) {(0 : ℤ)} := by
          simpa using T_smul_constDual_mem_laurentDualSpan (C := C) (Set.mem_singleton (0 : ℤ))
            (Submodule.mem_iSup_of_mem ν hξ.1)
        refine Submodule.mem_sup_right ⟨T_smul_mem_laurentDualSpan (S := Set.univ)
          (fun c _ => Set.mem_univ _) (mul_mem_laurentDualSpan (fun _ _ _ _ => Set.mem_univ _)
            (fun μ μ' η hη η' hη' => Submodule.mem_iSup_of_mem _ (mul_mem_dualPiece hη hη'))
            hs.1 hξ'), ?_⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, φ, LinearMap.restrictScalars_apply,
          map_smul, dualChart_mul i hs.1 hξ']
        have h1 : dualChart C (ZMod p) (fun j => (l j : ℤ)) i (constDual C (ZMod p) ξ) ∈
            valuesBelow C (ZMod p) (ν i) := by
          simpa using dualChart_T_smul_mem_valuesBelow (i := i) hξ.1 0
        exact mem_valuesBelow_mono (by omega)
          (T_smul_mem_valuesBelow _ (mul_mem_valuesBelow hs.2 h1))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Submodule.mem_sup.1 hcov
  have hL : (k • l + l + fun _ => k : I → ℕ) = fun j => p ^ ν i * l j + (p ^ ν i - 1) := by
    funext j
    simp [hk]
    ring
  have hroot : dualTrace C (ZMod p) p (ν i)
      ((T (((k + 1 : ℕ) : ℤ) * a) : (ZMod p)[T;T⁻¹]) • constDual C (ZMod p) ξ ^ (k + 1)) =
        (T a : (ZMod p)[T;T⁻¹]) • constDual C (ZMod p) ξ := by
    conv_rhs => rw [← dualTrace_pow p (ν i) a ξ, hk]
    rw [smul_pow, T_pow]
  rw [← hroot, ← hPQ, map_add, map_add]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ?_) ?_
  · refine (laurentDualSpan_iSup_le fun μ b hb η hη => ?_ :
      laurentDualSpan C (ZMod p) (J (k • l + l)) {b | -(k : ℤ) ≤ b} ≤
        (laurentDualSpan C (ZMod p) (J l) {b | 0 ≤ b}).comap (dualTrace C (ZMod p) p (ν i))) hP
    rw [Submodule.mem_comap, dualTrace_T_smul_constDual]
    split_ifs with hd
    · have hη' : η ∈ dualPiece C (ZMod p) (ZMod p) (k • l + l + fun _ => k) μ := by
        simpa using mul_mem_dualPiece hη.1 (one_mem_dualPiece fun _ => k)
      refine T_smul_constDual_mem_laurentDualSpan ?_
        (pullback_frobeniusHom_mem p (ν i) (hL ▸ hη') hη.2)
      · obtain ⟨c, rfl⟩ := hd
        simp only [Set.mem_ofPred_eq, hk] at hb ⊢
        rw [Int.mul_ediv_cancel_left _ (by omega)]
        by_contra hc
        have : ((k + 1 : ℕ) : ℤ) * c ≤ ((k + 1 : ℕ) : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
        omega
    · exact zero_mem _
  · rw [show φ l (dualTrace C (ZMod p) p (ν i) Q) =
        dualChart C (ZMod p) (fun j => (l j : ℤ)) i (dualTrace C (ZMod p) p (ν i) Q) from rfl,
      dualChart_dualTrace]
    refine dualTrace_mem_valuesBelow p (ν i) (D := (k : ℤ)) (by rw [hk]; omega) ?_
    rw [← mul_one Q, show (fun j => ((p ^ ν i * l j + (p ^ ν i - 1) : ℕ) : ℤ)) =
        fun j => ((((k • l + l + fun _ => k : I → ℕ)) j : ℕ) : ℤ) from funext fun j => by rw [hL],
      dualChart_mul i hQ.1 hone, hk, show k + 1 - 1 = k by omega]
    simpa [φ, -nsmul_eq_mul] using T_smul_mem_valuesBelow (k : ℤ)
      (mul_mem_valuesBelow hQ.2 (one_mem_chartSectionsDual (fun _ => k) i).2)

end DividedPresentation

end Canon

end
