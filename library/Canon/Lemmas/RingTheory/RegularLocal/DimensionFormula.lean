/-
The dimension formula for domains of finite type over a regular ring.
-/
import Canon.Lemmas.Port.Algebra.PolynomialHeight
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Canon.Lemmas.RingTheory.CohenMacaulay.Unmixed
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.Surjective

/-!
# The dimension formula over a regular ring

Let `R` be a regular ring, `O` a domain of finite type that contains `R`, `P` a prime of `O` and `ξ`
the prime of `R` below it. The height of `ξ` is at most the height of `P` plus the transcendence
degree of `O ⧸ P` over `R ⧸ ξ`.

## Main results

* `IsCohenMacaulayLocalRing.ringKrullDim_le_add_height`: the dimension of a Cohen-Macaulay local
  ring is at most the height of a prime plus the dimension of the quotient.
* `MvPolynomial.height_ker_le_and_le_add_trdeg`: bounds for the height of a prime of a polynomial
  ring over a domain that contains no constants.
* `Ideal.height_comap_le_height_add_height_ker`: heights along a surjection from a regular ring.
* `Ideal.height_le_height_add_of_trdeg_le`: the dimension formula.
-/

open Cardinal

universe u

/-- In a Cohen-Macaulay local ring the dimension is at most the height of a prime plus the
dimension of the quotient by it. -/
theorem IsCohenMacaulayLocalRing.ringKrullDim_le_add_height {R : Type u} [CommRing R]
    (h : IsCohenMacaulayLocalRing R) (q : Ideal R) [q.IsPrime] :
    ringKrullDim R ≤ ringKrullDim (R ⧸ q) + q.height := by
  have hloc := h.isLocalRing
  have hnoeth := h.isNoetherianRing
  obtain ⟨J, hJq, hJ, hJh⟩ := q.exists_spanRank_eq_and_height_eq Ideal.IsPrime.ne_top'
  have hfg : Submodule.FG J := J.fg_of_isNoetherianRing
  have hn : (J.spanFinrank : ℕ∞) = q.height := by
    have := congrArg toENat (hfg.spanRank_eq_spanFinrank.symm.trans hJ)
    simpa using this
  have hfin := hfg.finite_generators
  let fs := hfin.toFinset.toList
  have hfs : Ideal.ofList fs = J := by
    refine Eq.trans ?_ J.span_generators
    simp [Ideal.ofList, fs]
  have hlen : fs.length = J.spanFinrank := by
    rw [Finset.length_toList, ← hfg.generators_ncard, Set.ncard_eq_toFinset_card _ hfin]
  have hne : J ≠ ⊤ := fun hT => Ideal.IsPrime.ne_top' (top_le_iff.1 (hT ▸ hJq))
  have hCM : IsCohenMacaulayLocalRing (R ⧸ J) := by
    have := h.quotient_ofList fs (hfs ▸ hne) fun q' hq' => by
      rw [hlen, hn, ← hJh, ← hfs]
      exact Ideal.height_mono hq'.1.2
    rwa [hfs] at this
  have hmin : q ∈ J.minimalPrimes := Ideal.mem_minimalPrimes_of_height_le hJq hJh.ge
  have hass : q.map (Ideal.Quotient.mk J) ∈ associatedPrimes (R ⧸ J) (R ⧸ J) := by
    have := hCM.isNoetherianRing
    rw [Ideal.minimalPrimes_eq_comap] at hmin
    obtain ⟨q', hq', hq⟩ := hmin
    rw [← hq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    refine Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ ?_
    rwa [Module.annihilator_eq_bot.2 inferInstance]
  have hdim := hCM.ringKrullDim_quotient_eq hass
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJq)] at hdim
  rw [hdim, ← hn]
  exact ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
    ((IsLocalRing.le_maximalIdeal hne).trans_eq (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm)

/-- Let `D → B` be an injective map of domains and `f` a map of `D`-algebras from the polynomial
ring in `n` variables over `D` to `B`. The height of the kernel of `f` is at most `n`, and `n` is
at most this height plus the transcendence degree of `B` over `D`. -/
theorem MvPolynomial.height_ker_le_and_le_add_trdeg {D B : Type u} [CommRing D] [CommRing B]
    [IsDomain B] [Algebra D B] [FaithfulSMul D B] {n : ℕ} (f : MvPolynomial (Fin n) D →ₐ[D] B) :
    (RingHom.ker f).height ≤ n ∧
      (n : ℕ∞) ≤ (RingHom.ker f).height + toENat (Algebra.trdeg D B) := by
  have : IsDomain D := (FaithfulSMul.algebraMap_injective D B).isDomain _
  let K := FractionRing D
  let L := FractionRing B
  have : FaithfulSMul D L := FaithfulSMul.trans D B L
  let : Algebra K L := FractionRing.liftAlgebra D L
  have : IsScalarTower D K L := FractionRing.isScalarTower_liftAlgebra D L
  let := MvPolynomial.algebraMvPolynomial (R := D) (S := K) (σ := Fin n)
  let g : MvPolynomial (Fin n) K →ₐ[K] L := aeval fun i => algebraMap B L (f (X i))
  have hg : (RingHom.ker g).under (MvPolynomial (Fin n) D) = RingHom.ker f := by
    ext p
    have hp : g (algebraMap _ _ p) = algebraMap B L (f p) := by
      have : (g.toRingHom.comp (algebraMap _ _)) = (algebraMap B L).comp f.toRingHom := by
        ext x
        · simp [g, ← IsScalarTower.algebraMap_apply]
        · simp [g]
      exact congr($this p)
    rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, hp,
      FaithfulSMul.algebraMap_eq_zero_iff]
  have hheight : (RingHom.ker g).height = (RingHom.ker f).height := by
    rw [← hg]
    exact (IsLocalization.height_under ((nonZeroDivisors D).map (C (σ := Fin n))) _).symm
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  constructor
  · rw [← hheight]
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := RingHom.ker g)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_fin] at this
    exact_mod_cast this
  · have h1 := Port.Lemmas.natCard_le_height_add_trdeg (RingHom.ker g)
    rw [hheight, Nat.card_fin] at h1
    refine h1.trans (add_le_add le_rfl (toENat.monotone' ?_))
    have h2 : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ RingHom.ker g) ≤ Algebra.trdeg K L :=
      trdeg_le_of_injective (Ideal.kerLiftAlg g) (Ideal.kerLiftAlg_injective g)
    refine h2.trans (le_of_eq ?_)
    have : Algebra.IsAlgebraic D K := IsLocalization.isAlgebraic K (nonZeroDivisors D)
    have : Algebra.IsAlgebraic B L := IsLocalization.isAlgebraic L (nonZeroDivisors B)
    have h3 := trdeg_add_eq D K (A := L)
    have h4 := trdeg_add_eq D B (A := L)
    rw [trdeg_eq_zero, zero_add] at h3
    rw [trdeg_eq_zero (R := B), add_zero] at h4
    rw [h3, h4]

/-- For a surjective map `f` from a regular ring to a domain, the height of the preimage of a
prime `P` is at most the height of `P` plus that of the kernel. -/
theorem Ideal.height_comap_le_height_add_height_ker {S O : Type u} [CommRing S] [IsRegularRing S]
    [CommRing O] [IsDomain O] (f : S →+* O) (hf : Function.Surjective f) (P : Ideal O)
    [P.IsPrime] :
    (P.comap f).height ≤ P.height + (RingHom.ker f).height := by
  let φ := Localization.localRingHom (P.comap f) P f rfl
  have hφ : Function.Surjective φ := RingHom.surjective_localRingHom_of_surjective f hf P
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  have h := (IsRegularLocalRing.isCohenMacaulayLocalRing
    (Localization.AtPrime (P.comap f))).ringKrullDim_le_add_height (RingHom.ker φ)
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ),
    IsLocalization.AtPrime.ringKrullDim_eq_height (P.comap f),
    IsLocalization.AtPrime.ringKrullDim_eq_height P,
    ← IsLocalization.height_under (P.comap f).primeCompl (RingHom.ker φ)] at h
  have hker : (RingHom.ker φ).under S = RingHom.ker f := by
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker,
      Localization.localRingHom_to_map, FaithfulSMul.algebraMap_eq_zero_iff]
  rw [hker] at h
  exact_mod_cast h

/-- **The dimension formula.** Let `P` be a prime of a domain `O` of finite type over a regular ring
`R` that it contains, and `ξ` the prime of `R` below `P`. If `O ⧸ P` has transcendence degree at
most `e` over `R ⧸ ξ`, the height of `ξ` is at most the height of `P` plus `e`. -/
theorem Ideal.height_le_height_add_of_trdeg_le {R O : Type u} [CommRing R] [IsRegularRing R]
    [CommRing O] [IsDomain O] [Algebra R O] [FaithfulSMul R O] [Algebra.FiniteType R O]
    {ξ : Ideal R} (P : Ideal O) [P.IsPrime] [P.LiesOver ξ] {e : ℕ}
    (he : Algebra.trdeg (R ⧸ ξ) (O ⧸ P) ≤ e) :
    ξ.height ≤ P.height + e := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType R O›
  have hξ : ξ.IsPrime := Ideal.LiesOver.over (p := ξ) (P := P) ▸ inferInstance
  have : (P.comap f).LiesOver ξ := ⟨by
    rw [Ideal.LiesOver.over (p := ξ) (P := P)]
    ext x
    simp [Ideal.under_def]⟩
  have h1 := (MvPolynomial.height_ker_le_and_le_add_trdeg f).1
  have h2 := Ideal.height_comap_le_height_add_height_ker f.toRingHom hf P
  have h3 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown ξ (P.comap f)
  let g : MvPolynomial (Fin n) (R ⧸ ξ) →ₐ[R ⧸ ξ] O ⧸ P :=
    MvPolynomial.aeval fun i => Ideal.Quotient.mk P (f (MvPolynomial.X i))
  have h4 := (MvPolynomial.height_ker_le_and_le_add_trdeg g).2
  let σ := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin n) ξ
  have hle : ξ.map (algebraMap R (MvPolynomial (Fin n) R)) ≤ P.comap f :=
    Ideal.map_le_iff_le_comap.2 (Ideal.LiesOver.over (p := ξ) (P := P.comap f)).le
  have hσ (y : MvPolynomial (Fin n) R) :
      g (σ.symm (Ideal.Quotient.mk _ y)) = Ideal.Quotient.mk P (f y) := by
    have : g.toRingHom.comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Ideal.Quotient.mk ξ)) MvPolynomial.X) =
        (Ideal.Quotient.mk P).comp f.toRingHom := by
      ext
      · simp [g]
      · simp [g]
    exact congr($this y)
  have hg : (RingHom.ker g).comap σ.symm.toRingEquiv =
      (P.comap f).map (Ideal.Quotient.mk (ξ.map (algebraMap R (MvPolynomial (Fin n) R)))) := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change g (σ.symm (Ideal.Quotient.mk _ y)) = 0 ↔ _
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_quotient_iff_mem hle).symm
  have h6 : ((P.comap f).map (Ideal.Quotient.mk
      (ξ.map (algebraMap R (MvPolynomial (Fin n) R))))).height = (RingHom.ker g).height :=
    (congrArg Ideal.height hg).symm.trans (σ.symm.toRingEquiv.height_comap _)
  rw [h6] at h3
  have h5 : (n : ℕ∞) ≤ (RingHom.ker g).height + e :=
    h4.trans (add_le_add le_rfl (by simpa using toENat.monotone' he))
  refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).1 ?_
  calc ξ.height + n ≤ ξ.height + ((RingHom.ker g).height + e) := add_le_add le_rfl h5
    _ = (P.comap f).height + e := by rw [h3, add_assoc]
    _ ≤ P.height + n + e := add_le_add (h2.trans (add_le_add le_rfl h1)) le_rfl
    _ = P.height + e + n := add_right_comm _ _ _
