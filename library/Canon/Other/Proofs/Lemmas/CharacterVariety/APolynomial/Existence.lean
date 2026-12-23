import Canon.Other.Proofs.Lemmas.Algebra.ComplexAutomorphism
import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot

/-!
# Existence of an A-polynomial

Two elements of a group have an A-polynomial as soon as some non-zero polynomial vanishes on
their eigenvalue pairs: these pairs are stable under the automorphisms of `ℂ`, so the product of
the irreducible polynomials that divide all the vanishing ones has, after scaling, rational
coefficients.
-/

noncomputable section

open Polynomial Cardinal
open scoped Classical MatrixGroups

namespace Canon.CharacterVariety

/-- A complex number fixed by every automorphism of `ℂ` is rational. -/
theorem exists_rat_of_fixed {x : ℂ} (hx : ∀ σ : ℂ ≃+* ℂ, σ x = x) : ∃ q : ℚ, (q : ℂ) = x := by
  by_contra hne
  have : Countable ℚ[X] :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  by_cases halg : IsAlgebraic ℚ x
  · have hint := halg.isIntegral
    have := Fact.mk (minpoly.irreducible hint)
    obtain ⟨y, hy, hyx⟩ : ∃ y, aeval y (minpoly ℚ x) = 0 ∧ y ≠ x := by
      by_contra h
      push Not at h
      refine hne (minpoly.mem_range_of_degree_eq_one ℚ x ?_)
      have hsep := ((minpoly.irreducible hint).separable).map (f := algebraMap ℚ ℂ)
      have hspl : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
      have hroots : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots ≤ {x} := by
        refine (Multiset.le_iff_subset (nodup_roots hsep)).2 fun y hy => Multiset.mem_singleton.2 ?_
        rw [mem_roots', IsRoot.def, eval_map, ← aeval_def] at hy
        exact h y hy.2
      have hle : (minpoly ℚ x).natDegree ≤ 1 := by
        rw [← natDegree_map (algebraMap ℚ ℂ), hspl.natDegree_eq_card_roots]
        exact (Multiset.card_le_card hroots).trans_eq (Multiset.card_singleton x)
      have hpos := minpoly.natDegree_pos hint
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      norm_cast
      omega
    have : Countable (AdjoinRoot (minpoly ℚ x)) := AdjoinRoot.mk_surjective.countable
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq
      (AdjoinRoot.lift (algebraMap ℚ ℂ) x (minpoly.aeval ℚ x))
      (AdjoinRoot.lift (algebraMap ℚ ℂ) y hy)
    refine hyx ?_
    have := hσ (AdjoinRoot.root _)
    erw [AdjoinRoot.lift_root, AdjoinRoot.lift_root, hx] at this
    exact this.symm
  · have hx1 : Transcendental ℚ (x + 1) := fun h => halg (by
      simpa using h.sub (isAlgebraic_one (R := ℚ) (A := ℂ)))
    have hinj : ∀ {z : ℂ}, Transcendental ℚ z →
        nonZeroDivisors ℚ[X] ≤ (nonZeroDivisors ℂ).comap (aeval z : ℚ[X] →ₐ[ℚ] ℂ) := fun hz p hp =>
      mem_nonZeroDivisors_iff_ne_zero.2 fun h =>
        nonZeroDivisors.ne_zero hp (transcendental_iff.1 hz p h)
    have : Countable (RatFunc ℚ) := by
      refine Function.Surjective.countable (f := fun a : ℚ[X] × ℚ[X] =>
        algebraMap ℚ[X] (RatFunc ℚ) a.1 / algebraMap ℚ[X] (RatFunc ℚ) a.2) fun z => ?_
      obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := ℚ[X]) z
      exact ⟨(a, b), h⟩
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq
      (RatFunc.liftRingHom (aeval x : ℚ[X] →ₐ[ℚ] ℂ).toRingHom (hinj halg))
      (RatFunc.liftRingHom (aeval (x + 1) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom (hinj hx1))
    have := hσ RatFunc.X
    simp [RatFunc.liftRingHom_apply, hx] at this

/-- The eigenvalue pairs are stable under the automorphisms of `ℂ`. -/
theorem map_mem_eigenvalueSet {G : Type*} [Group G] {μ lam : G} (σ : ℂ →+* ℂ) {x : ℂ × ℂ}
    (h : x ∈ eigenvalueSet μ lam) : (σ x.1, σ x.2) ∈ eigenvalueSet μ lam := by
  obtain ⟨ρ, v, hv, hl, hm⟩ := h
  have key : ∀ (g : G) (a : ℂ), (ρ g).1.mulVec v = a • v →
      ((Matrix.SpecialLinearGroup.map σ).comp ρ g).1.mulVec (σ ∘ v) = σ a • (σ ∘ v) := by
    intro g a hg
    ext i
    refine (RingHom.map_mulVec σ (ρ g).1 v i).symm.trans ?_
    rw [hg]
    simp
  refine ⟨(Matrix.SpecialLinearGroup.map σ).comp ρ, σ ∘ v, fun h0 => hv ?_, key _ _ hl, key _ _ hm⟩
  funext i
  exact σ.injective (by simpa using congrFun h0 i)

/-- An automorphism of `ℂ` on the coefficients of the polynomials in two variables. -/
def mapCoeffs (σ : ℂ ≃+* ℂ) : ℂ[X][X] ≃+* ℂ[X][X] :=
  mapEquiv (mapEquiv σ)

theorem coeff_coeff_mapCoeffs (σ : ℂ ≃+* ℂ) (f : ℂ[X][X]) (i j : ℕ) :
    ((mapCoeffs σ f).coeff i).coeff j = σ ((f.coeff i).coeff j) := by
  simp [mapCoeffs]

theorem mapCoeffs_mem_planeVanishingIdeal {G : Type*} [Group G] {μ lam : G} (σ : ℂ ≃+* ℂ)
    {f : ℂ[X][X]} (hf : f ∈ planeVanishingIdeal (eigenvalueSet μ lam)) :
    mapCoeffs σ f ∈ planeVanishingIdeal (eigenvalueSet μ lam) := by
  intro x hx
  have h := hf _ (map_mem_eigenvalueSet σ.symm.toRingHom hx)
  simp only at h
  have e : ∀ m l : ℂ, (mapCoeffs σ f).evalEval (σ m) (σ l) = σ (f.evalEval m l) := fun m l => by
    exact map_mapRingHom_evalEval σ.toRingHom f m l
  have := e (σ.symm x.2) (σ.symm x.1)
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at this
  rw [this]
  simpa using congrArg σ h

/-- A polynomial in two variables which every automorphism of `ℂ` carries to an associate is a
multiple of an integral polynomial with coprime coefficients. -/
theorem exists_int_multiple {A : ℂ[X][X]} (hA : A ≠ 0)
    (h : ∀ σ : ℂ ≃+* ℂ, Associated (mapCoeffs σ A) A) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ B : ℤ[X][X], B.map (mapRingHom (Int.castRingHom ℂ)) = C (C c) * A ∧
      ∀ n : ℤ, C (C n) ∣ B → IsUnit n := by
  obtain ⟨i₀, hi⟩ := Polynomial.support_nonempty.2 hA
  obtain ⟨j₀, hj⟩ := Polynomial.support_nonempty.2 (Polynomial.mem_support_iff.1 hi)
  have ha : (A.coeff i₀).coeff j₀ ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hrat : ∀ i j, ∃ q : ℚ, (q : ℂ) = ((A.coeff i₀).coeff j₀)⁻¹ * (A.coeff i).coeff j := by
    refine fun i j => exists_rat_of_fixed fun σ => ?_
    obtain ⟨u, hu⟩ := (h σ).symm
    obtain ⟨w, hw, hwu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    obtain ⟨c, hc, hcw⟩ := Polynomial.isUnit_iff.1 hw
    have e : ∀ a b, σ ((A.coeff a).coeff b) = c * (A.coeff a).coeff b := fun a b => by
      rw [← coeff_coeff_mapCoeffs, ← hu, ← hwu, ← hcw, mul_comm A, coeff_C_mul, coeff_C_mul]
    rw [map_mul, map_inv₀, e, e]
    field_simp [hc.ne_zero]
  choose q hq using hrat
  -- an integral multiple
  set s : Finset (ℕ × ℕ) := A.support.biUnion fun i => (A.coeff i).support.image fun j => (i, j)
  set N : ℕ := ∏ e ∈ s, (q e.1 e.2).den
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => (q e.1 e.2).den_nz
  have hint : ∀ i j, ∃ z : ℤ, (z : ℂ) = N * ((A.coeff i₀).coeff j₀)⁻¹ * (A.coeff i).coeff j := by
    intro i j
    by_cases hs : (i, j) ∈ s
    · obtain ⟨d, hd⟩ : (q i j).den ∣ N :=
        Finset.dvd_prod_of_mem (fun e : ℕ × ℕ => (q e.1 e.2).den) hs
      refine ⟨d * (q i j).num, ?_⟩
      rw [mul_assoc, ← hq, hd]
      have := (q i j).den_nz
      rw [Rat.cast_def (q i j)]
      push_cast
      field_simp
    · refine ⟨0, ?_⟩
      have : (A.coeff i).coeff j = 0 := by
        by_contra h0
        exact hs (Finset.mem_biUnion.2 ⟨i, Polynomial.mem_support_iff.2 fun h1 => h0 (by simp [h1]),
          Finset.mem_image.2 ⟨j, Polynomial.mem_support_iff.2 h0, rfl⟩⟩)
      simp [this]
  have hlift : (C (C ((N : ℂ) * ((A.coeff i₀).coeff j₀)⁻¹)) * A) ∈
      lifts (mapRingHom (Int.castRingHom ℂ)) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    refine (lifts_iff_coeff_lifts (f := Int.castRingHom ℂ) _).2 fun j => ?_
    obtain ⟨z, hz⟩ := hint i j
    exact ⟨z, by rw [coeff_C_mul, coeff_C_mul, eq_intCast]; simpa [mul_assoc] using hz⟩
  obtain ⟨B₀, hB₀⟩ := hlift
  let P : ℕ → Prop := fun n => ∃ c : ℂ, c ≠ 0 ∧ ∃ B : ℤ[X][X],
    B.map (mapRingHom (Int.castRingHom ℂ)) = C (C c) * A ∧ ((B.coeff i₀).coeff j₀).natAbs = n
  have hP : ∃ n, P n := ⟨_, (N : ℂ) * ((A.coeff i₀).coeff j₀)⁻¹,
    mul_ne_zero (Nat.cast_ne_zero.2 hN) (inv_ne_zero ha), B₀, hB₀, rfl⟩
  obtain ⟨c, hc, B, hB, hBn⟩ := Nat.find_spec hP
  refine ⟨c, hc, B, hB, fun n hn => ?_⟩
  obtain ⟨B', hB'⟩ := hn
  have hB0 : (B.coeff i₀).coeff j₀ ≠ 0 := fun h0 => by
    have := congrArg (fun p : ℂ[X][X] => (p.coeff i₀).coeff j₀) hB
    simp [h0, hc, ha] at this
  have hcoeff : (B.coeff i₀).coeff j₀ = n * (B'.coeff i₀).coeff j₀ := by
    rw [hB', coeff_C_mul, coeff_C_mul]
  have hn0 : n ≠ 0 := fun h0 => hB0 (by rw [hcoeff, h0, zero_mul])
  have hlt : P ((B'.coeff i₀).coeff j₀).natAbs := by
    refine ⟨(n : ℂ)⁻¹ * c, mul_ne_zero (inv_ne_zero (Int.cast_ne_zero.2 hn0)) hc, B', ?_, rfl⟩
    rw [hB', Polynomial.map_mul] at hB
    simp only [Polynomial.map_C, coe_mapRingHom, Polynomial.map_intCast, eq_intCast] at hB
    rw [map_mul, map_mul, mul_assoc, ← hB]
    simp only [← map_intCast (C : ℂ →+* ℂ[X])]
    rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hn0),
      map_one, map_one, one_mul]
  have hle := Nat.find_min' hP hlt
  rw [← hBn, hcoeff, Int.natAbs_mul] at hle
  have hpos : 0 < ((B'.coeff i₀).coeff j₀).natAbs :=
    Int.natAbs_pos.2 fun h0 => hB0 (by rw [hcoeff, h0, mul_zero])
  have : n.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right (by rwa [one_mul]) hpos
  exact Int.isUnit_iff_natAbs_eq.2 (le_antisymm this (Int.natAbs_pos.2 hn0))

/-- If some non-zero polynomial vanishes on the eigenvalue pairs, there is an A-polynomial. -/
theorem exists_isAPolynomialOf {G : Type*} [Group G] {μ lam : G}
    (h : planeVanishingIdeal (eigenvalueSet μ lam) ≠ ⊥) : ∃ A, IsAPolynomialOf μ lam A := by
  set I := planeVanishingIdeal (eigenvalueSet μ lam) with hI
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  set T : Finset ℂ[X][X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset.filter
    fun p => ∀ g ∈ I, p ∣ g
  set A₀ : ℂ[X][X] := ∏ p ∈ T, p with hA₀
  have hT : ∀ p ∈ T, Irreducible p ∧ normalize p = p ∧ ∀ g ∈ I, p ∣ g := fun p hp => by
    obtain ⟨hp, hpI⟩ := Finset.mem_filter.1 hp
    rw [Multiset.mem_toFinset] at hp
    exact ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp,
      UniqueFactorizationMonoid.normalize_normalized_factor p hp, hpI⟩
  have hA0 : A₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hT p hp).1.ne_zero
  have hdvd : ∀ r, Irreducible r → (r ∣ A₀ ↔ ∀ g ∈ I, r ∣ g) := by
    intro r hr
    constructor
    · intro hrA
      obtain ⟨p, hp, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).1 hrA
      exact fun g hg => hrp.trans ((hT p hp).2.2 g hg)
    · intro hrI
      obtain ⟨p, hp, hrp⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf0 hr
        (hrI f hfI)
      exact hrp.dvd.trans (Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_filter.2
        ⟨Multiset.mem_toFinset.2 hp, fun g hg => hrp.symm.dvd.trans (hrI g hg)⟩))
  have hsq : Squarefree A₀ := by
    suffices ∀ U ⊆ T, Squarefree (∏ p ∈ U, p) from this T subset_rfl
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp
    | insert p U hpU ih =>
      rw [Finset.insert_subset_iff] at hU
      rw [Finset.prod_insert hpU, squarefree_mul_iff]
      refine ⟨IsRelPrime.prod_right fun q hq => ?_, (hT p hU.1).1.squarefree, ih hU.2⟩
      refine (hT p hU.1).1.isRelPrime_iff_not_dvd.2 fun hd => ?_
      have h1 := normalize_eq_normalize_iff_associated.2
        ((hT p hU.1).1.associated_of_dvd (hT q (hU.2 hq)).1 hd)
      rw [(hT p hU.1).2.1, (hT q (hU.2 hq)).2.1] at h1
      exact hpU (h1 ▸ hq)
  have hgal : ∀ σ, Associated (mapCoeffs σ A₀) A₀ := by
    intro σ
    have hle : ∀ τ : ℂ ≃+* ℂ, mapCoeffs τ A₀ ∣ A₀ := fun τ => by
      have hτsq : Squarefree (mapCoeffs τ A₀) := by
        intro z hz
        obtain ⟨z, rfl⟩ := (mapCoeffs τ).surjective z
        rw [← map_mul, map_dvd_iff] at hz
        exact (hsq z hz).map _
      refine PlaneCurve.dvd_of_irreducible_dvd hτsq
        ((map_ne_zero_iff _ (mapCoeffs τ).injective).2 hA0) fun r hr hrA => ?_
      obtain ⟨p, rfl⟩ := (mapCoeffs τ).surjective r
      rw [map_dvd_iff] at hrA
      refine (hdvd _ hr).2 fun g hg => ?_
      have hp : Irreducible p := (MulEquiv.irreducible_iff (mapCoeffs τ)).1 hr
      have h' := (hdvd p hp).1 hrA _ (mapCoeffs_mem_planeVanishingIdeal τ.symm hg)
      have := map_dvd (mapCoeffs τ) h'
      rwa [show mapCoeffs τ (mapCoeffs τ.symm g) = g from
        Polynomial.ext fun i => Polynomial.ext fun j => by simp [coeff_coeff_mapCoeffs]] at this
    refine associated_of_dvd_dvd (hle σ) ?_
    have := map_dvd (mapCoeffs σ) (hle σ.symm)
    rwa [show mapCoeffs σ (mapCoeffs σ.symm A₀) = A₀ from
      Polynomial.ext fun i => Polynomial.ext fun j => by simp [coeff_coeff_mapCoeffs]] at this
  obtain ⟨c, hc, B, hB, hBprim⟩ := exists_int_multiple hA0 hgal
  have hu : IsUnit (C (C c) : ℂ[X][X]) := ((isUnit_iff_ne_zero.2 hc).map C).map C
  have hax : ∀ r, Irreducible r → r ∣ A₀ → ¬r ∣ X * C X := fun r hr hrA =>
    not_dvd_axes (fun _ => ne_zero_of_mem_eigenvalueSet) h hr ((hdvd r hr).1 hrA)
  refine ⟨C (C c) * A₀, ?_, fun hd => hax X irreducible_X ?_ (dvd_mul_right _ _),
    fun hd => hax (C X) (Polynomial.prime_C_iff.2 (prime_X (R := ℂ))).irreducible ?_
      (dvd_mul_left _ _), fun p hp hpax => ?_, B, hB, hBprim⟩
  · exact Associated.squarefree_iff (associated_unit_mul_left A₀ _ hu) |>.2 hsq
  · exact hu.dvd_mul_left.1 hd
  · exact hu.dvd_mul_left.1 hd
  · rw [hu.dvd_mul_left, hdvd p hp]
    refine ⟨fun hpI x hx g hg => ?_, fun hsub g hg => ?_⟩
    · obtain ⟨k, rfl⟩ := hpI g hg
      simp [hx.2.2]
    · exact PlaneCurve.dvd_of_torus_zeros_subset hp hpax fun m l hm hl hml =>
        hsub (show (l, m) ∈ torusZeroLocus p from ⟨hl, hm, hml⟩) g hg

end Canon.CharacterVariety
