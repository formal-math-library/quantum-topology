import Canon.Lemmas.MainEquivalence.Koszul.LocalisedCochains
import Canon.Lemmas.MainEquivalence.Vacuum.Clean
import Canon.Lemmas.MainEquivalence.Vacuum.PolynomialOperators

/-!
# Symbols for a clean intersection
-/

noncomputable section

open Koszul MvPolynomial MvPolynomialModule

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n d : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A) (ι : Fin d ↪ Fin n)

/-- The exponents of powers of all operators but those of the chosen coordinates. -/
def exponent (k : ℕ) : Fin (d + n) → ℕ :=
  Fin.append (fun _ => k) fun i => if ∃ l, ι l = i then 1 else k

/-- The symbols that cut out the origin. -/
def cleanSymbol (i : Fin n) : MvPolynomial (Fin n) R := if ∃ l, ι l = i then X i else W.symbol i

section Swap

/-- The exchange of the derivations `∂_i` with the chosen coordinates `x_i`. -/
def swap : Fin (d + n) → Fin (d + n) :=
  Fin.append (fun l => Fin.natAdd d (ι l)) fun i =>
    (Function.partialInv ι i).elim (Fin.natAdd d i) (Fin.castAdd n)

theorem swap_castAdd (l : Fin d) : swap ι (Fin.castAdd n l) = Fin.natAdd d (ι l) := by
  simp [swap]

theorem swap_natAdd (l : Fin d) : swap ι (Fin.natAdd d (ι l)) = Fin.castAdd n l := by
  simp [swap, Function.partialInv_left ι.injective]

variable {ι} in
theorem swap_natAdd_of_ne {i : Fin n} (h : ∀ l, ι l ≠ i) :
    swap ι (Fin.natAdd d i) = Fin.natAdd d i := by
  simp [swap, Function.partialInv, h]

theorem involutive_swap : Function.Involutive (swap ι) := fun i => by
  induction i using Fin.addCases with
  | left l => rw [swap_castAdd, swap_natAdd]
  | right i =>
    by_cases h : ∃ l, ι l = i
    · obtain ⟨l, rfl⟩ := h
      rw [swap_natAdd, swap_castAdd]
    · rw [swap_natAdd_of_ne (not_exists.1 h), swap_natAdd_of_ne (not_exists.1 h)]

end Swap

variable (G : Type*) [AddCommGroup G] [Module A G] [Module (MvPolynomial (Fin n) R) G]
  [IsScalarTower A (MvPolynomial (Fin n) R) G]

/-- The symbols of the operators on polynomials. -/
def symbolOperator : Fin (d + n) → Module.End A (MvPolynomialModule (Fin d) G) :=
  Fin.append (fun l => coeffs (Algebra.lsmul A A G (X (ι l) : MvPolynomial (Fin n) R)))
    fun i => coeffs (Algebra.lsmul A A G (W.symbol i)) + indexDer A G ι i

theorem symbolOperator_pow_swap (k : ℕ) (i : Fin (d + n)) :
    W.symbolOperator ι G (swap ι i) ^ exponent ι k (swap ι i) =
      (Koszul.polynomialOperator (G := G) (fun l => W.symbol (ι l))
        (fun i => W.cleanSymbol ι i ^ k) i).restrictScalars A := by
  have hs (s : MvPolynomial (Fin n) R) (x : MvPolynomialModule (Fin d) G) :
      coeffs (Algebra.lsmul A A G s) x = s • x := Finsupp.ext fun β => coeffs_apply _ _ _
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.restrictScalars_apply]
  induction i using Fin.addCases with
  | left l =>
    rw [swap_castAdd, symbolOperator, exponent, Fin.append_right, Fin.append_right, if_pos ⟨l, rfl⟩,
      pow_one, polynomialOperator_castAdd, LinearMap.add_apply, hs, indexDer_apply]
    exact congrArg _ (Finsupp.ext fun β => by rw [der_apply, der_apply])
  | right i =>
    rw [polynomialOperator_natAdd]
    by_cases hi : ∃ l, ι l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [swap_natAdd, symbolOperator, exponent, Fin.append_left, Fin.append_left, cleanSymbol,
        if_pos ⟨l, rfl⟩, ← map_pow, ← map_pow, hs]
    · rw [swap_natAdd_of_ne (not_exists.1 hi), symbolOperator, exponent, Fin.append_right,
        Fin.append_right, if_neg hi, indexDer_eq_zero (not_exists.1 hi), add_zero, cleanSymbol,
        if_neg hi, ← map_pow, ← map_pow, hs]

variable {W ι} {M : Type*} [AddCommGroup M] [Module D M]

theorem IsClean.exists_embedding {J : Finset (Fin n)} (hM : W.IsClean J M) :
    ∃ ι : Fin J.card ↪ Fin n, W.IsClean (Finset.univ.map ι) M :=
  ⟨(J.orderEmbOfFin rfl).toEmbedding, (J.map_orderEmbOfFin_univ rfl).symm ▸ hM⟩

variable [IsNoetherianRing R]

/-- Near the origin the symbols that cut it out have no other common zeros. -/
theorem IsClean.le_radical (hM : W.IsClean (Finset.univ.map ι) M) {G : Φ.Filtration M}
    (hG : G.IsGood) (k : ℕ) : W.origin ≤ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr ⊔
      Ideal.span (Set.range fun i => W.cleanSymbol ι i ^ k) ⊔
        Ideal.span (Set.range fun l => W.symbol (ι l))).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hP, hP'⟩ => ?_
  have h1 : (⟨P, hP'⟩ : PrimeSpectrum _) ∈ Φ.characteristicPrimes M := by
    rw [hG.characteristicPrimes_eq]
    exact (le_sup_left.trans le_sup_left).trans hP
  have h2 (i : Fin n) : W.cleanSymbol ι i ∈ P := hP'.mem_of_pow_mem k
    (hP (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))))
  have h3 (i : Fin n) : W.symbol i ∈ P := by
    by_cases hi : ∃ l, ι l = i
    · obtain ⟨l, rfl⟩ := hi
      exact hP (Ideal.mem_sup_right (Ideal.subset_span ⟨l, rfl⟩))
    · simpa [cleanSymbol, hi] using h2 i
  have h4 := hM.partnerSymbol_mem ⟨P, hP'⟩ h1 h3 fun j hj => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hj
    have h5 := h2 (ι l)
    rw [cleanSymbol, if_pos ⟨l, rfl⟩] at h5
    rwa [partnerSymbol, if_neg (hM.weight_nonpos _ hj).not_gt]
  refine Ideal.span_le.2 ?_
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  exacts [h3 i, h4 i]

theorem IsClean.symbol_mem_of_disjoint (hM : W.IsClean (Finset.univ.map ι) M) {G : Φ.Filtration M}
    (hG : G.IsGood) (k : ℕ) {T : Submonoid (MvPolynomial (Fin n) R)}
    (hT : ∀ r, r - 1 ∈ W.origin → r ∈ T) (P : Ideal (MvPolynomial (Fin n) R)) (hP : P.IsPrime)
    (hPG : Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P)
    (hw : ∀ i, W.cleanSymbol ι i ^ k ∈ P) (hPT : Disjoint (P : Set (MvPolynomial (Fin n) R)) T)
    (l : Fin d) : W.symbol (ι l) ∈ P := by
  have h1 : (⟨P, hP⟩ : PrimeSpectrum _) ∈ Φ.characteristicPrimes M := by
    rw [hG.characteristicPrimes_eq]
    exact hPG
  refine hM.symbol_mem ⟨P, hP⟩ h1 (fun h => ?_) (fun i hi => ?_) (ι l)
    (Finset.mem_map_of_mem _ (Finset.mem_univ l))
  · obtain ⟨p, hp, o, ho, hpo⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
    refine Set.disjoint_left.1 hPT hp (hT p ?_)
    rw [← hpo, sub_add_cancel_left]
    exact neg_mem ho
  · have h2 := hP.mem_of_pow_mem k (hw i)
    rwa [cleanSymbol, if_neg fun ⟨l, hl⟩ => hi (Finset.mem_map.2 ⟨l, Finset.mem_univ l, hl⟩)] at h2

/-- **The cohomology of the symbols** is that of the symbols that cut out the origin, on the
localisation of the graded module. -/
theorem IsClean.nonempty_cohomologyEquiv (hM : W.IsClean (Finset.univ.map ι) M)
    {G : Φ.Filtration M} (hG : G.IsGood) [Module A G.Gr]
    [IsScalarTower A (MvPolynomial (Fin n) R) G.Gr] {T : Submonoid (MvPolynomial (Fin n) R)}
    (hT : ∀ r, r - 1 ∈ W.origin → r ∈ T) (hT' : ∀ r ∈ T, ∃ c, c * r - 1 ∈ W.origin)
    {Q : Type*} [AddCommGroup Q] [Module A Q] [Module (MvPolynomial (Fin n) R) Q]
    [IsScalarTower A (MvPolynomial (Fin n) R) Q] [Module ℚ Q]
    (ℓ : G.Gr →ₗ[MvPolynomial (Fin n) R] Q) [IsLocalizedModule T ℓ] (k : ℕ) (l : ℤ) :
    Nonempty (Cohomology (fun i => W.symbolOperator ι G.Gr i ^ exponent ι k i) l ≃ₗ[A]
      Cohomology (fun i => Algebra.lsmul A A Q (W.cleanSymbol ι i ^ k)) l) := by
  obtain ⟨e⟩ := nonempty_cohomologyEquiv_localisation T ℓ
    (hM.symbol_mem_of_disjoint hG k hT) hT' (hM.le_radical hG k) l
  have h1 := cohomologyReorder (Function.Involutive.toPerm _ (involutive_swap ι))
    (fun i => W.symbolOperator ι G.Gr i ^ exponent ι k i) l
  have h2 : (fun i => W.symbolOperator ι G.Gr i ^ exponent ι k i) ∘
      Function.Involutive.toPerm _ (involutive_swap ι) =
        fun i => (Koszul.polynomialOperator (G := G.Gr) (fun l => W.symbol (ι l))
          (fun i => W.cleanSymbol ι i ^ k) i).restrictScalars A :=
    funext fun i => W.symbolOperator_pow_swap ι G.Gr k i
  rw [h2] at h1
  exact ⟨h1 ≪≫ₗ cohomologyRestrictScalars _ l ≪≫ₗ e.restrictScalars A ≪≫ₗ
    (cohomologyRestrictScalars _ l).symm⟩

/-- **Symbols for powers of the operators on polynomials.** In low levels their cocycles are
coboundaries. -/
theorem exists_hasSymbols [Module A M] [IsScalarTower A D M] [Algebra ℚ A] [Module ℚ M]
    [Module.Finite D M] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (hι : ∀ l, W.weight (ι l) ≤ 0) :
    ∃ G : Φ.Filtration M, G.IsGood ∧
      ∀ [Module A G.Gr] [IsScalarTower A (MvPolynomial (Fin n) R) G.Gr] (k : ℕ),
        ∃ (F : ℤ → Submodule A (MvPolynomialModule (Fin d) M)) (e : Fin (d + n) → ℤ)
          (p : ℤ → Module.End A (MvPolynomialModule (Fin d) G.Gr))
          (σ : ∀ m, F m →ₗ[A] MvPolynomialModule (Fin d) G.Gr),
          HasSymbols F e (fun i => W.cleanOperator ι M i ^ exponent ι k i) p
            (fun i => W.symbolOperator ι G.Gr i ^ exponent ι k i) σ ∧
          IsLowAcyclic F e fun i => W.cleanOperator ι M i ^ exponent ι k i := by
  obtain ⟨G, hG, h⟩ := exists_isGraded (W := W) hE
  refine ⟨G, hG, fun {_ _} k => ?_⟩
  obtain ⟨F, p, σ, h, hW, hop, hF⟩ := h
  have h1 := isSymbolOf_shiftedOp (ι := ι) h hι hop
  have h2 := isSymbolOf_polyOperator (ι := ι) hW
  refine ⟨_, _, _, _, h.polynomial.hasSymbols fun i => IsSymbolOf.pow ?_ (exponent ι k i),
    (isLowAcyclic_polyOperator hW hF).append_pow (commute_cleanOperator M hι)
      (fun m i => (h2 i).apply_mem m) (fun m l => (h1 l).apply_mem m) (exponent ι k)⟩
  induction i using Fin.addCases with
  | left l => simpa only [cleanOperator, symbolOperator, Fin.append_left] using h1 l
  | right i => simpa only [cleanOperator, symbolOperator, Fin.append_right] using h2 i

end DifferentialFrame.WeightedCoordinates

end
