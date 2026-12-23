import Canon.Lemmas.MainEquivalence.Frame.ComponentDimension
import Canon.Lemmas.MainEquivalence.Koszul.CohomologyGrowth
import Canon.Lemmas.MainEquivalence.Koszul.LengthGrowth
import Canon.Lemmas.MainEquivalence.Koszul.LocalisedSupport
import Canon.Lemmas.MainEquivalence.Vacuum.CleanCohomology

/-!
# Growth of the cohomology for a clean intersection

Let the operators of weighted coordinates over a field meet the characteristic variety of a finitely
generated module cleanly. Replacing the operators by their `k`-th powers multiplies the length of
the cohomology of the Koszul complex by a power of `k`. The cohomology of the symbols does not grow
like this, except in one degree.

## Main results

* `WeightedCoordinates.IsClean.subsingleton_homology_of_finite`: exactness in the other degrees.
* `WeightedCoordinates.IsClean.subsingleton_homology_of_forall_ne`: exactness if the origin is not
  in the characteristic variety.
* `WeightedCoordinates.IsClean.not_subsingleton_homology_of_finite`: non-vanishing if it is.
-/

noncomputable section

open Koszul MvPolynomialModule

namespace DifferentialFrame.WeightedCoordinates

section Partner

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n d : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {ι : Fin d ↪ Fin n}
  {M : Type*} [AddCommGroup M] [Module A M] [Module D M] [IsScalarTower A D M]

variable (W) in
theorem commute_op_partner {i j : Fin n} (h : i ≠ j) : Commute (Φ.op i) (W.partner j) := by
  by_cases hj : 0 < W.weight j
  · rw [W.partner_of_pos hj, Commute, SemiconjBy, W.op_mul_coord, if_neg h, add_zero]
  · rw [W.partner_of_nonpos hj]
    exact (Φ.op_commute i j).neg_right

/-- The operators whose powers are taken have partners. -/
theorem exists_partner (hι : ∀ l, W.weight (ι l) ≤ 0) {k : ℕ} {i : Fin (d + n)}
    (hi : exponent ι k i ≠ 1) : ∃ v : Module.End A (MvPolynomialModule (Fin d) M),
      W.cleanOperator ι M i * v = v * W.cleanOperator ι M i + 1 ∧
        ∀ j, j ≠ i → Commute (W.cleanOperator ι M j) v := by
  let ψ : D →+* Module.End A (MvPolynomialModule (Fin d) M) :=
    coeffs.comp (Algebra.lsmul A A M).toRingHom
  have key {c : Module.End A (MvPolynomialModule (Fin d) M)} {a b r : D} (hc : Commute c (ψ b))
      (h : a * b = b * a + r) : (c + ψ a) * ψ b = ψ b * (c + ψ a) + ψ r := by
    rw [add_mul, mul_add, hc.eq, ← map_mul, h, map_add, map_mul, add_assoc]
  have hl (l : Fin d) : W.cleanOperator ι M (Fin.castAdd n l) = var A M l + ψ (Φ.op (ι l)) :=
    Fin.append_left _ _ l
  have hr (i : Fin n) : W.cleanOperator ι M (Fin.natAdd d i) =
      indexDer A M ι i + ψ (W.operator i) := (Fin.append_right _ _ i).trans (add_comm _ _)
  have hv (b : D) (l : Fin d) : Commute (var A M l) (ψ b) := (commute_coeffs_var _ l).symm
  have hd (b : D) (i : Fin n) : Commute (indexDer A M ι i) (ψ b) :=
    (commute_coeffs_indexDer ι _ i).symm
  induction i using Fin.addCases with
  | left l =>
    refine ⟨ψ (W.operator (ι l)), ?_, fun j hj => ?_⟩
    · rw [hl, key (hv _ l) (op_mul_operator (hι l) (ι l)), if_pos rfl, map_one]
    induction j using Fin.addCases with
    | left l' =>
      rw [hl, Commute, SemiconjBy, key (hv _ l') (op_mul_operator (hι l') (ι l)), if_neg, map_zero,
        add_zero]
      exact fun h => hj (congrArg _ (ι.injective h))
    | right j =>
      rw [hr]
      exact (hd _ j).add_left ((W.commute_operator _ _).map ψ)
  | right i =>
    have h : ∀ l, ι l ≠ i := by
      by_contra! h
      exact hi ((Fin.append_right _ _ i).trans (if_pos h))
    refine ⟨ψ (W.partner i), ?_, fun j hj => ?_⟩
    · rw [hr, key (hd _ i) (W.operator_mul_partner i i), if_pos rfl, map_one]
    induction j using Fin.addCases with
    | left l =>
      rw [hl]
      exact (hv _ l).add_left ((W.commute_op_partner (h l)).map ψ)
    | right j =>
      rw [hr, Commute, SemiconjBy, key (hd _ j) (W.operator_mul_partner j i), if_neg, map_zero,
        add_zero]
      rintro rfl
      exact hj rfl

end Partner

theorem prod_exponent {n d : ℕ} (ι : Fin d ↪ Fin n) (k : ℕ) : ∏ i, exponent ι k i = k ^ n := by
  have h1 : (Finset.univ.filter fun i => ∃ l, ι l = i).card = d :=
    (congrArg _ (Finset.ext fun i => by simp)).trans
      ((Finset.card_map (s := Finset.univ) ι).trans (Finset.card_fin d))
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n => ∃ l, ι l = i
  rw [h1, Finset.card_fin] at h2
  simp only [exponent, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
    Finset.card_fin, Finset.prod_ite, one_pow, one_mul, ← pow_add, h2]

section Origin

variable {K R D : Type*} [Field K] [CommRing R] [Ring D] [Algebra K R] [Algebra K D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates K}

/-- Symbols that do not vanish at the origin are invertible there. -/
theorem exists_mul_sub_one_mem_origin {r : MvPolynomial (Fin n) R} (hr : r ∉ W.origin) :
    ∃ c, c * r - 1 ∈ W.origin := by
  obtain ⟨a, ha⟩ := W.exists_sub_mem_origin r
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at ha
    exact hr ha
  refine ⟨algebraMap K _ a⁻¹, ?_⟩
  rw [← map_one (algebraMap K (MvPolynomial (Fin n) R)), ← inv_mul_cancel₀ ha0, map_mul, ← mul_sub]
  exact Ideal.mul_mem_left _ _ ha

theorem isMaximal_origin (h : W.origin ≠ ⊤) : W.origin.IsMaximal := by
  refine ⟨⟨h, fun I hI => ?_⟩⟩
  obtain ⟨r, hr, hr'⟩ := SetLike.exists_of_lt hI
  obtain ⟨c, hc⟩ := exists_mul_sub_one_mem_origin hr'
  rw [Ideal.eq_top_iff_one, ← sub_sub_cancel (c * r) 1]
  exact sub_mem (I.mul_mem_left c hr) (hI.le hc)

end Origin

section Field

variable {K R D : Type*} [Field K] [CharZero K] [CommRing R] [Ring D] [Algebra K R] [Algebra K D]
  {n d : ℕ} {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates K} {ι : Fin d ↪ Fin n}
  {M : Type*} [AddCommGroup M] [Module K M] [Module D M] [IsScalarTower K D M]

/-- The cohomology of the powers consists of copies of that of the operators. -/
theorem length_cohomology_cleanOperator_pow (hι : ∀ l, W.weight (ι l) ≤ 0) (k : ℕ) {m l : ℤ}
    (hl : m + (d + n : ℕ) = l) :
    Module.length K (Cohomology (fun i => W.cleanOperator ι M i ^ exponent ι k i) l) =
      (k ^ n : ℕ) * Module.length K ((CochainComplex.koszulComplex n
        (fun i => ModuleCat.ofHom (W.toEnd M i)) W.ofHom_toEnd_comm).homology m) := by
  obtain ⟨φ, hφ⟩ := exists_quasiIso_endKoszul M hι
  rw [← CochainComplex.length_homology_eq_of_quasiIso φ m, ← prod_exponent ι k,
    ← CochainComplex.length_homology_endKoszul_pow _ _ _ fun i => exists_partner hι]
  exact (homologyEquiv _ _ hl).length_eq.symm

variable [Module ℚ M] [IsNoetherianRing R] [Module.Finite D M]

/-- **The cohomology of the operators and of the symbols**: the symbols that cut out the origin have
at least as much cohomology as the operators, and by how much is bounded at the top. -/
theorem IsClean.exists_length_cohomology_le (hM : W.IsClean (Finset.univ.map ι) M)
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) :
    ∃ G : Φ.Filtration M, G.IsGood ∧
      ∀ [Module K G.Gr] [IsScalarTower K (MvPolynomial (Fin n) R) G.Gr]
        {T : Submonoid (MvPolynomial (Fin n) R)}, (∀ r, r - 1 ∈ W.origin → r ∈ T) →
        (∀ r ∈ T, ∃ c, c * r - 1 ∈ W.origin) → ∀ {Q : Type*} [AddCommGroup Q] [Module K Q]
          [Module (MvPolynomial (Fin n) R) Q] [IsScalarTower K (MvPolynomial (Fin n) R) Q]
          (ℓ : G.Gr →ₗ[MvPolynomial (Fin n) R] Q) [IsLocalizedModule T ℓ] (k : ℕ),
        (∀ m : ℤ, (k ^ n : ℕ) * Module.length K ((CochainComplex.koszulComplex n
          (fun i => ModuleCat.ofHom (W.toEnd M i)) W.ofHom_toEnd_comm).homology m) ≤
            Module.length K (Cohomology (fun i => Algebra.lsmul K K Q (W.cleanSymbol ι i ^ k))
              (m + (d + n : ℕ)))) ∧
        Module.length K (Cohomology (fun i => Algebra.lsmul K K Q (W.cleanSymbol ι i ^ k)) n) ≤
          (k ^ n : ℕ) * Module.length K ((CochainComplex.koszulComplex n
            (fun i => ModuleCat.ofHom (W.toEnd M i)) W.ofHom_toEnd_comm).homology (-d)) +
          Module.length K (Cohomology (fun i => Algebra.lsmul K K Q (W.cleanSymbol ι i ^ k))
            (n - 1)) := by
  have hι (l : Fin d) : W.weight (ι l) ≤ 0 :=
    hM.weight_nonpos _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))
  obtain ⟨G, hG, h⟩ := exists_hasSymbols hE hι
  refine ⟨G, hG, fun {_ _ T} hT hT' {Q _ _ _ _} ℓ _ k => ?_⟩
  let : Module ℚ Q := Module.compHom _ (algebraMap ℚ K)
  obtain ⟨F, e, p, σ, hF, hF'⟩ := h k
  have hf (i j) := (commute_cleanOperator M hι i j).pow_pow (exponent ι k i) (exponent ι k j)
  have h1 (l : ℤ) := (hM.nonempty_cohomologyEquiv hG hT hT' ℓ k l).some
  refine ⟨fun m => ?_, ?_⟩
  · rw [← length_cohomology_cleanOperator_pow hι k rfl, ← (h1 _).length_eq]
    exact hF.length_cohomology_le hf hF' _
  · have := subsingleton_cohomology (fun i => Algebra.lsmul K K Q (W.cleanSymbol ι i ^ k))
      (lt_add_one (n : ℤ))
    have := (h1 (n + 1)).toEquiv.subsingleton
    rw [← length_cohomology_cleanOperator_pow hι k (l := n) (by push_cast; ring),
      ← (h1 _).length_eq, ← (h1 _).length_eq]
    exact hF.length_cohomology_symbols_le hf hF' _

/-- **Exactness** for finitely generated modules. -/
theorem IsClean.subsingleton_homology_of_finite (hM : W.IsClean (Finset.univ.map ι) M)
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {m : ℤ} (hm : m ≠ -d) :
    Subsingleton ((CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).homology m) := by
  obtain ⟨G, hG, h⟩ := hM.exists_length_cohomology_le hE
  let T := W.oneAtOrigin
  let : Module K G.Gr := Module.compHom _ (algebraMap K (MvPolynomial (Fin n) R))
  have : IsScalarTower K (MvPolynomial (Fin n) R) G.Gr := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  have hB := hM.finite_quotient (B := Localization T) hG (fun _ => mem_oneAtOrigin.2)
    (fun _ => exists_mul_sub_one_mem) (LocalizedModule.mkLinearMap T G.Gr)
  obtain ⟨C, hC⟩ := exists_length_cohomology_lsmul_pow_le (K := K) (B := Localization T)
    (Q := LocalizedModule T G.Gr) (W.cleanSymbol ι)
  refine Module.length_eq_zero_iff (R := K).1 (by_contra fun h0 => ?_)
  have h1 := (h (fun _ => mem_oneAtOrigin.2) (fun _ => exists_mul_sub_one_mem)
    (LocalizedModule.mkLinearMap T G.Gr) (C + 1)).1 m
  replace h1 := (mul_le_mul_right ((mul_le_mul_right (Order.one_le_iff_ne_zero.2 h0) _).trans h1)
    _).trans (hC (C + 1) C.succ_pos (m + (d + n : ℕ)) (by omega))
  have h2 : (C + 1) * (C + 1) ^ n ≤ C * (C + 1) ^ n := by
    rw [mul_one] at h1
    exact_mod_cast h1
  have := Nat.le_of_mul_le_mul_right h2 (by positivity)
  omega

/-- **Vanishing** for finitely generated modules away from the origin. -/
theorem IsClean.subsingleton_homology_of_forall_ne (hM : W.IsClean (Finset.univ.map ι) M)
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (h0 : ∀ P ∈ Φ.characteristicPrimes M, P.asIdeal ≠ W.origin) (m : ℤ) :
    Subsingleton ((CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).homology m) := by
  obtain ⟨G, hG, h⟩ := hM.exists_length_cohomology_le hE
  let T := W.oneAtOrigin
  let : Module K G.Gr := Module.compHom _ (algebraMap K (MvPolynomial (Fin n) R))
  have : IsScalarTower K (MvPolynomial (Fin n) R) G.Gr := .of_algebraMap_smul fun _ _ => rfl
  have h1 : Module.annihilator (MvPolynomial (Fin n) R) G.Gr ⊔ W.origin = ⊤ := by
    by_contra h1
    obtain ⟨P, hP, hP'⟩ := Ideal.exists_le_maximal _ h1
    have h2 : W.origin ≤ P := le_sup_right.trans hP'
    exact h0 ⟨P, hP.isPrime⟩ (hG.characteristicPrimes_eq ▸ le_sup_left.trans hP')
      ((isMaximal_origin (ne_top_of_le_ne_top hP.ne_top h2)).eq_of_le hP.ne_top h2).symm
  obtain ⟨a, ha, o, ho, hao⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h1)
  have : Subsingleton (LocalizedModule T G.Gr) := LocalizedModule.subsingleton_iff.2 fun x =>
    ⟨a, mem_oneAtOrigin.2 (by rw [← hao, sub_add_cancel_left]; exact neg_mem ho),
      Module.mem_annihilator.1 ha x⟩
  have h2 := ((h (fun _ => mem_oneAtOrigin.2) (fun _ => exists_mul_sub_one_mem)
    (LocalizedModule.mkLinearMap T G.Gr) 1).1 m).trans_eq Module.length_eq_zero
  rwa [one_pow, Nat.cast_one, one_mul, nonpos_iff_eq_zero, Module.length_eq_zero_iff] at h2

/-- **Non-vanishing** for finitely generated modules. -/
theorem IsClean.not_subsingleton_homology_of_finite [Algebra.FiniteType K R] (hΦ : Φ.IsCoordinate K)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    (hM : W.IsClean (Finset.univ.map ι) M) (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M)
    (hPW : P.asIdeal = W.origin) :
    ¬ Subsingleton ((CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (W.toEnd M i))
      W.ofHom_toEnd_comm).homology (-d)) := by
  intro h0
  obtain ⟨G, hG, h⟩ := hM.exists_length_cohomology_le hE
  have hT (r) (hr : r - 1 ∈ W.origin) : r ∈ P.asIdeal.primeCompl := fun hr' =>
    P.isPrime.one_notMem (by rw [← sub_sub_cancel r 1]; exact sub_mem hr' (hPW ▸ hr))
  have hT' (r) (hr : r ∈ P.asIdeal.primeCompl) : ∃ c, c * r - 1 ∈ W.origin :=
    exists_mul_sub_one_mem_origin (hPW ▸ hr)
  have hP' : P.asIdeal.IsMaximal := hPW ▸ isMaximal_origin (hPW ▸ P.isPrime.ne_top)
  let : Module K G.Gr := Module.compHom _ (algebraMap K (MvPolynomial (Fin n) R))
  have : IsScalarTower K (MvPolynomial (Fin n) R) G.Gr := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  let B := Localization.AtPrime P.asIdeal
  let Q := LocalizedModule P.asIdeal.primeCompl G.Gr
  let ℓ : G.Gr →ₗ[MvPolynomial (Fin n) R] Q := LocalizedModule.mkLinearMap _ G.Gr
  have hB := hM.finite_quotient (B := B) hG hT hT' ℓ
  obtain ⟨C, hC⟩ := exists_length_cohomology_lsmul_pow_le (K := K) (B := B) (Q := Q)
    (W.cleanSymbol ι)
  refine not_exists_length_mul_le (B := B) (Q := Q) (n := n)
    (fun i => algebraMap _ B (W.cleanSymbol ι i)) (fun i => ?_)
    (Module.le_supportDim_of_isLocalizedModule (K := K) P.asIdeal ℓ ?_ fun q hq =>
      Φ.le_ringKrullDim_quotient hΦ hreg hdim hG hq) ⟨C, fun k hk => ?_⟩
  · rw [IsLocalization.AtPrime.to_map_mem_maximal_iff B P.asIdeal, hPW, cleanSymbol]
    split_ifs with hi
    · obtain ⟨l, rfl⟩ := hi
      exact Ideal.subset_span (.inr ⟨ι l, if_neg
        (hM.weight_nonpos _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).not_gt⟩)
    · exact Ideal.subset_span (.inl ⟨i, rfl⟩)
  · rwa [hG.characteristicPrimes_eq] at hP
  · have h1 := (h hT hT' ℓ k).2
    rw [Module.length_eq_zero_iff.2 h0, mul_zero, zero_add] at h1
    refine le_trans (mul_le_mul_right (le_trans ?_ h1) _) ((hC k hk (n - 1) (by omega)).trans_eq ?_)
    · let U : Submodule B Q := Ideal.span (Set.range fun i =>
        algebraMap (MvPolynomial (Fin n) R) B (W.cleanSymbol ι i) ^ k) • ⊤
      have h2 (i : Fin n) (x : Q) : W.cleanSymbol ι i ^ k • x ∈ U := by
        rw [← algebraMap_smul B, map_pow]
        exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
      refine le_trans ?_ (length_quotient_le_length_cohomology
        (fun i => Algebra.lsmul K K Q (W.cleanSymbol ι i ^ k)) (U := U.restrictScalars K) h2)
      rw [Module.length_quotient, Module.length_quotient]
      exact Order.coheight_le_coheight_apply_of_strictMono _
        (Submodule.restrictScalarsEmbedding K B Q).strictMono U
    · push_cast
      rfl

end Field

end DifferentialFrame.WeightedCoordinates

end
