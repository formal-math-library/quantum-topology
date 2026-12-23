/-
Families of systems of linear equations.
-/
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Components of a family of systems of linear equations

Let `A x = s` be `a` linear equations over an affine domain `R`. By Krull's height theorem a
component of the space of solutions that lies over a prime ideal `q` of `R` satisfies
`height q + rank A(q) ≤ a`: the fibres are affine spaces. So if the rank is `a` wherever this
inequality holds, the space of solutions has only one component, and that dominates `Spec R`.

## Main results

* `Algebra.trdeg_add_rank_le`: linear equations among generators bound the transcendence degree.
* `Algebra.FiniteType.height_add_rank_le`: the inequality.
* `Algebra.FiniteType.subsingleton_minimalPrimes`: the criterion for one component.
-/

open Algebra Module MvPolynomial

/-- The rank of a matrix over a larger field. -/
theorem Matrix.rank_map_le {K L m n : Type*} [Field K] [Field L] [Fintype m] [Fintype n]
    (A : Matrix m n K) (f : K →+* L) : (A.map f).rank ≤ A.rank := by
  let _ := f.toAlgebra
  obtain ⟨J, c, hc, hspan, hli⟩ := exists_linearIndependent' L (A.map f).col
  have : Finite J := Finite.of_injective c hc
  have := Fintype.ofFinite J
  have hK : LinearIndependent K (A.col ∘ c) := .of_comp ((Algebra.linearMap K L).compLeft m)
    (hli.restrict_scalars (R := K) fun r r' hr ↦ by simpa using hr)
  rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli,
    ← finrank_span_eq_card hK, Matrix.rank_eq_finrank_span_cols]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- **Linear equations among the generators of a domain**: their rank over any field containing the
coefficients is at most the number of the generators less the transcendence degree. -/
theorem Algebra.trdeg_add_rank_le {D E L : Type*} [CommRing D] [IsDomain D] [CommRing E]
    [IsDomain E] [Algebra D E] [FaithfulSMul D E] [Field L] [Algebra D L] [FaithfulSMul D L]
    {a p : ℕ} {x : Fin p → E} (hx : Algebra.adjoin D (Set.range x) = ⊤)
    {A : Matrix (Fin a) (Fin p) D} {s : Fin a → D}
    (h : ∀ i, ∑ j, A i j • x j = algebraMap D E (s i)) :
    Algebra.trdeg D E + (A.map (algebraMap D L)).rank ≤ p := by
  classical
  let K := FractionRing D
  let _ : Algebra K L := FractionRing.liftAlgebra D L
  have : IsScalarTower D K L := FractionRing.isScalarTower_liftAlgebra D L
  have hL : A.map (algebraMap D L) = (A.map (algebraMap D K)).map (algebraMap K L) := by
    ext i j
    exact IsScalarTower.algebraMap_apply D K L _
  obtain ⟨J, c, hc, hspan, hli⟩ := exists_linearIndependent' K (A.map (algebraMap D K)).col
  have : Finite J := Finite.of_injective c hc
  have := Fintype.ofFinite J
  have hcard : (A.map (algebraMap D L)).rank ≤ Fintype.card J := by
    refine (hL ▸ Matrix.rank_map_le _ _).trans_eq ?_
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination K fun j ↦ (A.map (algebraMap D K)).col (c j))
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hli))
  -- the other generators
  let F : Finset (Fin p) := Finset.univ.image c
  let t : Finset E := Fᶜ.image x
  have halg (j : J) : IsAlgebraic (Algebra.adjoin D (t : Set E)) (x (c j)) := by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors D)
      fun i ↦ g (Pi.single i 1) j
    choose z hz using hd
    have hcol (j' : J) : ∑ i, z i * A i (c j') = if j' = j then (d : D) else 0 := by
      refine IsFractionRing.injective D K ?_
      have h₁ := congrFun (LinearMap.congr_fun hg (Pi.single j' 1)) j
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        ← Finset.univ_sum_single ((A.map (algebraMap D K)).col (c j')), map_sum, Finset.sum_apply,
        LinearMap.id_apply, Pi.single_apply] at h₁
      have h₂ (i : Fin a) : g (Pi.single i ((A.map (algebraMap D K)).col (c j') i)) j =
          g (Pi.single i 1) j * algebraMap D K (A i (c j')) := by
        rw [mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul,
          mul_one]
        rfl
      simp only [h₂] at h₁
      rw [map_sum]
      simp only [map_mul, hz, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, h₁]
      rcases eq_or_ne j' j with rfl | hj
      · simp
      · simp [hj, hj.symm]
    have hsum : (d : D) • x (c j) = algebraMap D E (∑ i, z i * s i) -
        ∑ l ∈ Fᶜ, (∑ i, z i * A i l) • x l := by
      rw [eq_sub_iff_add_eq, map_sum]
      simp only [map_mul, ← h, Finset.mul_sum, ← Algebra.smul_def, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      rw [← Finset.sum_add_sum_compl F, Finset.sum_image fun _ _ _ _ h ↦ hc h]
      simp only [hcol, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hmem : (d : D) • x (c j) ∈ Algebra.adjoin D (t : Set E) := hsum ▸
      sub_mem (Subalgebra.algebraMap_mem _ _) (sum_mem fun l hl ↦ Subalgebra.smul_mem _
        (Algebra.subset_adjoin (Finset.mem_image_of_mem x hl)) _)
    refine IsAlgebraic.of_smul (y := algebraMap D (Algebra.adjoin D (t : Set E)) d)
      (mem_nonZeroDivisors_of_ne_zero fun h₀ ↦ nonZeroDivisors.ne_zero d.2 ?_) ?_
    · exact FaithfulSMul.algebraMap_injective D (Algebra.adjoin D (t : Set E))
        (by rw [h₀, map_zero])
    · rw [algebraMap_smul]
      exact isAlgebraic_algebraMap (A := E) (⟨_, hmem⟩ : Algebra.adjoin D (t : Set E))
  have : Algebra.IsAlgebraic (Algebra.adjoin D (t : Set E)) E := by
    refine ⟨fun e ↦ IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range x) ?_ ?_⟩
    · rintro _ ⟨⟨l, rfl⟩, hl⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (by_contra fun h' ↦
        hl (Finset.mem_image_of_mem x (Finset.mem_compl.2 h')) : l ∈ F)
      exact halg j
    · exact isAlgebraic_algebraMap (A := E)
        (⟨e, hx ▸ Algebra.mem_top⟩ : Algebra.adjoin D (Set.range x))
  have h₁ := Algebra.IsAlgebraic.trdeg_le_cardinalMk D (t : Set E)
  have h₂ : t.card + Fintype.card J ≤ p := by
    have h₃ : F.card = Fintype.card J := Finset.card_image_of_injective _ hc
    have h₄ : t.card ≤ Fᶜ.card := Finset.card_image_le
    have h₅ := F.card_add_card_compl
    rw [Fintype.card_fin] at h₅
    omega
  refine (add_le_add h₁ (Nat.cast_le.2 hcard)).trans ?_
  rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
  exact_mod_cast h₂

/-- **Components of a family of systems of linear equations.** -/
theorem Algebra.FiniteType.height_add_rank_le (k : Type*) {R L : Type*} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] [Field L] {a p : ℕ}
    {A : Matrix (Fin a) (Fin p) R} {s : Fin a → R} {Q : Ideal (MvPolynomial (Fin p) R)}
    (hQ : Q ∈ (Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))).minimalPrimes)
    {f : R →+* L} (hf : RingHom.ker f = Q.comap C) :
    (RingHom.ker f).height + (A.map f).rank ≤ a := by
  have := hQ.isPrime
  have := Algebra.FiniteType.isNoetherianRing k R
  have hQa : Q.height ≤ a := by
    classical
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      (s := Finset.univ.image fun i ↦ ∑ j, C (A i j) * X j - C (s i)) ?_).trans ?_
    · simpa using hQ
    · exact_mod_cast Finset.card_image_le.trans (by simp)
  have hmem (i : Fin a) : ∑ j, C (A i j) * X j - C (s i) ∈ Q :=
    hQ.1.2 (Ideal.subset_span ⟨i, rfl⟩)
  let q := Q.comap (C : R →+* MvPolynomial (Fin p) R)
  let D := R ⧸ q
  let E := MvPolynomial (Fin p) R ⧸ Q
  let _ : Algebra D E := (Ideal.quotientMap Q C le_rfl).toAlgebra
  have : FaithfulSMul D E :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.quotientMap_injective)
  let _ : Algebra D L :=
    (Ideal.Quotient.lift q f fun r hr ↦ by rwa [← RingHom.mem_ker, hf]).toAlgebra
  have : FaithfulSMul D L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.injective_lift_iff _ |>.2 hf)
  have : IsScalarTower k D E := .of_algebraMap_eq fun c ↦ rfl
  have hgen (P : MvPolynomial (Fin p) R) : (Ideal.Quotient.mk Q P : E) ∈
      Algebra.adjoin D (Set.range fun j ↦ (Ideal.Quotient.mk Q (X j) : E)) := by
    induction P using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem (R := D) (A := E) _ (Ideal.Quotient.mk q r)
    | add P P' hP hP' => exact map_add (Ideal.Quotient.mk Q) P P' ▸ add_mem hP hP'
    | mul_X P j hP =>
      exact map_mul (Ideal.Quotient.mk Q) P (X j) ▸ mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)
  have h := Algebra.trdeg_add_rank_le (L := L) (A := A.map (Ideal.Quotient.mk q))
    (Algebra.eq_top_iff.2 fun e ↦ (Ideal.Quotient.mk_surjective e).elim fun P hP ↦ hP ▸ hgen P)
    (s := fun i ↦ Ideal.Quotient.mk q (s i)) fun i ↦ by
      have h := (Ideal.Quotient.eq_zero_iff_mem).2 (hmem i)
      rw [map_sub, sub_eq_zero, map_sum] at h
      simp only [Algebra.smul_def]
      refine .trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
      rw [map_mul]
      rfl
  have hA : (A.map (Ideal.Quotient.mk q)).map (algebraMap D L) = A.map f := by
    ext i j
    rfl
  rw [hA] at h
  obtain ⟨d, hd, hd'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := D)
  obtain ⟨e, he, he'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := E)
  obtain ⟨c, hc⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := R)
  have h₁ := Algebra.FiniteType.height_add_ringKrullDim_quotient k q
  have h₂ := Algebra.FiniteType.height_add_ringKrullDim_quotient k Q
  have h₃ := trdeg_add_eq k D (A := E)
  have hq : q.height ≠ ⊤ := q.height_ne_top (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hq
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 (Q.height_ne_top (Ideal.IsPrime.ne_top inferInstance))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_fin, he', hc, ← hM] at h₂
  rw [hd', hc, ← hm] at h₁
  rw [hd, he] at h₃
  rw [← hM] at hQa
  rw [hf, ← hm]
  have h₁' : m + d = c := by exact_mod_cast h₁
  have h₂' : M + e = c + p := by exact_mod_cast h₂
  have hQa' : M ≤ a := by exact_mod_cast hQa
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt (self_le_add_right _ _)
    (h.trans_lt (Cardinal.natCast_lt_aleph0 (n := p))))
  rw [hr] at h h₃
  have h' : r + (A.map f).rank ≤ p := by exact_mod_cast h
  have h₃' : d + r = e := by exact_mod_cast h₃
  exact_mod_cast (by omega : m + (A.map f).rank ≤ a)

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Independent linear equations have one prime ideal over the generic point of the coefficients. -/
theorem MvPolynomial.eq_ker_of_mem_minimalPrimes {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {a p : ℕ} {A : Matrix (Fin a) (Fin p) R} {s : Fin a → R}
    {G : Matrix (Fin p) (Fin a) K} (hG : A.map (algebraMap R K) * G = 1)
    {Q : Ideal (MvPolynomial (Fin p) R)}
    (hQ : Q ∈ (Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))).minimalPrimes)
    (hQ' : Q.comap C = ⊥) :
    Q = RingHom.ker (aeval fun j ↦ X j - ∑ i, C (G j i) *
      (∑ l, C (algebraMap R K (A i l)) * X l - C (algebraMap R K (s i))) :
        MvPolynomial (Fin p) R →ₐ[R] MvPolynomial (Fin p) K) := by
  set I := Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))
  let e (i : Fin a) : MvPolynomial (Fin p) K :=
    ∑ l, C (algebraMap R K (A i l)) * X l - C (algebraMap R K (s i))
  let θ : MvPolynomial (Fin p) R →ₐ[R] MvPolynomial (Fin p) K :=
    aeval fun j ↦ X j - ∑ i, C (G j i) * e i
  let J := I.map (algebraMap (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) K))
  have he (i : Fin a) : algebraMap (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) K)
      (∑ j, C (A i j) * X j - C (s i)) = e i := by
    rw [MvPolynomial.algebraMap_def]
    simp [e]
  have heJ (i : Fin a) : e i ∈ J := he i ▸ Ideal.mem_map_of_mem
    (algebraMap (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) K)) (Ideal.subset_span ⟨i, rfl⟩)
  have := hQ.isPrime
  have hI : I ≤ RingHom.ker θ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have h (m : Fin a) : ∑ l, algebraMap R K (A i l) * G l m = if i = m then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hG i) m
    have h' : ∑ l, C (algebraMap R K (A i l)) * ∑ m, C (G l m) * e m = e i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, h]
      simp
    have h₁ : θ (∑ j, C (A i j) * X j - C (s i)) =
        ∑ l, C (algebraMap R K (A i l)) * (X l - ∑ m, C (G l m) * e m) -
          C (algebraMap R K (s i)) := by
      simp [θ, MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin p) K)]
    rw [h₁]
    simp only [mul_sub, Finset.sum_sub_distrib, h']
    simp [e])
  have hle : RingHom.ker θ ≤ Q := fun P hP ↦ by
    have hJ : (Ideal.Quotient.mkₐ R J).comp θ =
        (Ideal.Quotient.mkₐ R J).comp (IsScalarTower.toAlgHom R _ (MvPolynomial (Fin p) K)) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      refine (Ideal.Quotient.eq (I := J)).2 ?_
      have h : θ (X j) - algebraMap (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) K) (X j) =
          - ∑ i, C (G j i) * e i := by
        rw [MvPolynomial.algebraMap_def]
        simp [θ]
      exact h ▸ neg_mem (sum_mem fun i _ ↦ J.mul_mem_left _ (heJ i))
    have h₁ : algebraMap (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) K) P ∈ J := by
      have h := AlgHom.congr_fun hJ P
      rw [AlgHom.comp_apply, RingHom.mem_ker.1 hP, map_zero] at h
      exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm
    obtain ⟨⟨⟨u, hu⟩, ⟨_, d, hd, rfl⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
      ((nonZeroDivisors R).map (C : R →+* MvPolynomial (Fin p) R)) _).1 h₁
    rw [← map_mul] at h
    have h₂ : P * C d = u := by
      refine MvPolynomial.map_injective _ (IsFractionRing.injective R K) ?_
      simpa only [MvPolynomial.algebraMap_def] using h
    refine (Ideal.IsPrime.mem_or_mem ‹_› (h₂ ▸ hQ.1.2 hu)).resolve_right fun hd' ↦ ?_
    exact nonZeroDivisors.ne_zero hd (Ideal.mem_bot.1 (hQ' ▸ Ideal.mem_comap.2 hd'))
  exact le_antisymm (hQ.2 ⟨RingHom.ker_isPrime _, hI⟩ hle) hle

end

/-- **One component**: if a family of systems of `a` linear equations has rank `a` at every point
where a component can lie, its space of solutions has one component, over the generic point. -/
theorem Algebra.FiniteType.subsingleton_minimalPrimes (k : Type*) {R : Type*} [Field k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {a p : ℕ}
    {A : Matrix (Fin a) (Fin p) R} {s : Fin a → R}
    (h : ∀ Q ∈ (Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))).minimalPrimes,
      ∃ (L : Type*) (_ : Field L) (f : R →+* L), RingHom.ker f = Q.comap C ∧
        ((RingHom.ker f).height + (A.map f).rank ≤ a → (A.map f).rank = a)) :
    (Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))).minimalPrimes.Subsingleton ∧
      ∀ Q ∈ (Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))).minimalPrimes,
        Q.comap C = ⊥ := by
  let K := FractionRing R
  have key : ∀ Q ∈ (Ideal.span (Set.range fun i ↦ ∑ j, C (A i j) * X j - C (s i))).minimalPrimes,
      Q.comap C = ⊥ ∧ ∃ G : Matrix (Fin p) (Fin a) K, A.map (algebraMap R K) * G = 1 := by
    intro Q hQ
    obtain ⟨L, _, f, hf, hr⟩ := h Q hQ
    have h₁ := Algebra.FiniteType.height_add_rank_le k hQ hf
    have h₂ := hr h₁
    have := RingHom.ker_isPrime f
    have h₃ : RingHom.ker f = ⊥ := Ideal.height_eq_zero_iff_eq_bot.1 (by
      rw [h₂] at h₁
      exact nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_right (ENat.natCast_ne_top a)).1
        (h₁.trans_eq (zero_add _).symm)))
    refine ⟨hf ▸ h₃, Matrix.mulVec_surjective_iff_exists_right_inverse.1 ?_⟩
    let _ := f.toAlgebra
    have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).2
      ((RingHom.injective_iff_ker_eq_bot f).2 h₃)
    let _ : Algebra K L := FractionRing.liftAlgebra R L
    have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
    have hL : A.map f = (A.map (algebraMap R K)).map (algebraMap K L) := by
      ext i j
      exact IsScalarTower.algebraMap_apply R K L _
    have h₄ : LinearMap.range (A.map (algebraMap R K)).mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [Module.finrank_fin_fun]
      exact h₂.symm.trans_le (hL ▸ Matrix.rank_map_le _ _)
    exact LinearMap.range_eq_top.1 h₄
  refine ⟨fun Q hQ Q' hQ' ↦ ?_, fun Q hQ ↦ (key Q hQ).1⟩
  obtain ⟨h₁, G, hG⟩ := key Q hQ
  rw [eq_ker_of_mem_minimalPrimes hG hQ h₁, eq_ker_of_mem_minimalPrimes hG hQ' (key Q' hQ').1]
