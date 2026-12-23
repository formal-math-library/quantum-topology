import Canon.Other.Proofs.Lemmas.Algebra.ComplexAutomorphism
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Absolute irreducibility from the part of highest degree

A monic polynomial in `Y` over `ℚ[X]` that is irreducible stays irreducible over `ℂ` when the
multiplicities with which the lines `Y = 0` and `Y = X` occur in its part of highest total degree
are coprime: the factors over `ℂ` are exchanged by the automorphisms of `ℂ`, and these fix both
lines.

## Main results

* `Canon.mem_range_of_forall_ringEquiv`
* `Canon.irreducible_map_of_coprime_rootMultiplicity`
-/

noncomputable section

open Polynomial

namespace Canon

/-- A complex number fixed by all automorphisms of `ℂ` is rational. -/
theorem mem_range_of_forall_ringEquiv {z : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) :
    z ∈ (algebraMap ℚ ℂ).range := by
  have : Countable ℚ[X] :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  by_cases hz : IsAlgebraic ℚ z
  · by_contra hz'
    have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible hz.isIntegral).separable
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ (minpoly ℚ z).rootSet ℂ, w ≠ z := by
      by_contra hall
      push Not at hall
      have hcard := card_rootSet_eq_natDegree hsep
        (IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ ℂ)))
      have hle : Fintype.card ((minpoly ℚ z).rootSet ℂ) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.2
          ⟨fun a b => Subtype.ext ((hall _ a.2).trans (hall _ b.2).symm)⟩
      have h2 := minpoly.natDegree_pos hz.isIntegral
      exact hz' (minpoly.mem_range_of_degree_eq_one ℚ z
        (degree_eq_iff_natDegree_eq_of_pos one_pos |>.2 (by omega)))
    have := Fact.mk (minpoly.irreducible hz.isIntegral)
    have : Countable (AdjoinRoot (minpoly ℚ z)) := AdjoinRoot.mk_surjective.countable
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq
      (AdjoinRoot.lift (algebraMap ℚ ℂ) z (minpoly.aeval ℚ z))
      (AdjoinRoot.lift (algebraMap ℚ ℂ) w (mem_rootSet.1 hw).2)
    have := hσ (AdjoinRoot.root _)
    erw [AdjoinRoot.lift_root, AdjoinRoot.lift_root] at this
    rw [h σ] at this
    exact hwz this.symm
  · have : Countable (FractionRing ℚ[X]) := (IsLocalization.mk'_surjective
      (nonZeroDivisors ℚ[X]) (S := FractionRing ℚ[X])).countable
    have hinj : Function.Injective (aeval z : ℚ[X] →ₐ[ℚ] ℂ) :=
      transcendental_iff_injective.1 hz
    have hz1 : Transcendental ℚ (z + 1) := fun h1 => hz (by
      simpa using h1.sub (isAlgebraic_one (R := ℚ) (A := ℂ)))
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq
      (IsFractionRing.lift (g := (aeval z : ℚ[X] →ₐ[ℚ] ℂ).toRingHom) hinj)
      (IsFractionRing.lift (K := FractionRing ℚ[X])
        (g := (aeval (z + 1) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom) (transcendental_iff_injective.1 hz1))
    have := hσ (algebraMap ℚ[X] _ X)
    rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at this
    simp [h σ] at this

section Top

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Substitution of `T` for `X` and of `Y T` for `Y`: the degree in `T` becomes the total degree
and the leading coefficient the part of highest degree at `X = 1`. -/
def topHom (R : Type*) [CommRing R] : R[X][X] →+* R[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X)

theorem topHom_C_X : topHom R (C X) = X := by simp [topHom]

theorem topHom_X : topHom R X = C X * X := by simp [topHom]

theorem topHom_map (φ : R →+* S) (f : R[X][X]) :
    topHom S (f.map (mapRingHom φ)) = (topHom R f).map (mapRingHom φ) := by
  refine congrFun (congrArg DFunLike.coe (show (topHom S).comp (mapRingHom (mapRingHom φ)) =
    (mapRingHom (mapRingHom φ)).comp (topHom R) from ?_)) f
  refine ringHom_ext (fun q => ?_) (by simp [topHom])
  simp only [RingHom.comp_apply, coe_mapRingHom, map_C, topHom, coe_eval₂RingHom, eval₂_C,
    Polynomial.map_map]
  congr 1
  ext r
  simp

/-- The coefficient at `Y ^ j T ^ (i + j)` is that at `X ^ i Y ^ j`. -/
theorem coeff_coeff_topHom (f : R[X][X]) (i j : ℕ) :
    ((topHom R f).coeff (i + j)).coeff j = (f.coeff j).coeff i := by
  have hterm : ∀ k, (((f.coeff k).map C * (C X * X) ^ k : R[X][X]).coeff (i + j)).coeff j =
      if k = j then (f.coeff j).coeff i else 0 := by
    intro k
    rw [mul_pow, ← map_pow, ← mul_assoc, coeff_mul_X_pow', apply_ite (fun q : R[X] => q.coeff j),
      coeff_mul_C, coeff_map, coeff_zero, coeff_C_mul_X_pow]
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk, Ne.symm hk]
  simp only [topHom, coe_eval₂RingHom, eval₂_def, sum_def, finsetSum_coeff, coe_mapRingHom, hterm,
    Finset.sum_ite_eq']
  by_cases hj : j ∈ f.support
  · simp [hj]
  · simp [notMem_support_iff.1 hj]

theorem topHom_injective : Function.Injective (topHom R) :=
  (injective_iff_map_eq_zero _).2 fun f hf => Polynomial.ext fun j => Polynomial.ext fun i => by
    rw [← coeff_coeff_topHom, hf]
    simp

/-- A coefficient in `Y ^ j` has degree at most the total degree less `j`. -/
theorem natDegree_coeff_add_le_topHom {f : R[X][X]} {j : ℕ} (h : f.coeff j ≠ 0) :
    (f.coeff j).natDegree + j ≤ (topHom R f).natDegree := by
  refine le_natDegree_of_ne_zero fun h0 => leadingCoeff_ne_zero.2 h ?_
  rw [leadingCoeff, ← coeff_coeff_topHom, h0, coeff_zero]

end Top

/-- The multiplicity of `Y = t X` in the part of highest degree. -/
private def topMultiplicity (t : ℂ) (g : ℂ[X][X]) : ℕ :=
  (topHom ℂ g).leadingCoeff.rootMultiplicity t

private theorem topMultiplicity_prod (t : ℂ) (s : Finset ℂ[X][X]) (hs : ∀ g ∈ s, g ≠ 0) :
    topMultiplicity t (∏ g ∈ s, g) = ∑ g ∈ s, topMultiplicity t g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [topMultiplicity]
  | insert a s ha ih =>
    have hne : ∀ g ∈ s, g ≠ 0 := fun g hg => hs g (Finset.mem_insert_of_mem hg)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih hne, topMultiplicity, map_mul,
      leadingCoeff_mul, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero
        (leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ topHom_injective).2
          (hs a (Finset.mem_insert_self _ _))))
        (leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ topHom_injective).2
          (Finset.prod_ne_zero_iff.2 hne)))

/-- An automorphism of `ℂ` on the coefficients. -/
private def conj (σ : ℂ ≃+* ℂ) : ℂ[X][X] ≃+* ℂ[X][X] :=
  mapEquiv (mapEquiv σ)

private theorem conj_apply (σ : ℂ ≃+* ℂ) (q : ℂ[X][X]) :
    conj σ q = q.map (mapRingHom σ.toRingHom) := rfl

private theorem coeff_coeff_conj (σ : ℂ ≃+* ℂ) (q : ℂ[X][X]) (j i : ℕ) :
    ((conj σ q).coeff j).coeff i = σ ((q.coeff j).coeff i) := by
  rw [conj_apply, coeff_map, coe_mapRingHom, coeff_map]
  rfl

private theorem conj_map (σ : ℂ ≃+* ℂ) (f : ℚ[X][X]) :
    conj σ (f.map (mapRingHom (algebraMap ℚ ℂ))) = f.map (mapRingHom (algebraMap ℚ ℂ)) := by
  refine Polynomial.ext fun j => Polynomial.ext fun i => ?_
  rw [coeff_coeff_conj, coeff_map, coe_mapRingHom, coeff_map]
  exact map_ratCast σ _

private theorem conj_trans (σ τ : ℂ ≃+* ℂ) (q : ℂ[X][X]) :
    conj σ (conj τ q) = conj (τ.trans σ) q := by
  refine Polynomial.ext fun j => Polynomial.ext fun i => ?_
  simp only [coeff_coeff_conj, RingEquiv.trans_apply]

private theorem topMultiplicity_conj (σ : ℂ ≃+* ℂ) (t : ℚ) (q : ℂ[X][X]) :
    topMultiplicity (t : ℂ) (conj σ q) = topMultiplicity (t : ℂ) q := by
  rw [topMultiplicity, conj_apply, topHom_map,
    leadingCoeff_map_of_injective (map_injective _ σ.injective), coe_mapRingHom,
    show (t : ℂ) = σ.toRingHom t from (map_ratCast σ t).symm, ← eq_rootMultiplicity_map σ.injective]
  rw [show σ.toRingHom t = (t : ℂ) from map_ratCast σ t]
  rfl

/-- A monic irreducible factor of a polynomial with rational coefficients: the product of its
conjugates has rational coefficients. -/
private theorem exists_conjugates {f : ℚ[X][X]} (hf : f.Monic) {g : ℂ[X][X]} (hgm : g.Monic)
    (hgi : Irreducible g) (hgF : g ∣ f.map (mapRingHom (algebraMap ℚ ℂ))) :
    ∃ (s : Finset ℂ[X][X]) (P₀ : ℚ[X][X]), g ∈ s ∧ P₀.Monic ∧ P₀ ∣ f ∧
      P₀.map (mapRingHom (algebraMap ℚ ℂ)) = ∏ q ∈ s, q ∧
      ∀ q ∈ s, q.Monic ∧ ∀ t : ℚ, topMultiplicity (t : ℂ) q = topMultiplicity (t : ℂ) g := by
  classical
  set ι : ℚ[X] →+* ℂ[X] := mapRingHom (algebraMap ℚ ℂ)
  have hι : Function.Injective ι := map_injective _ (algebraMap ℚ ℂ).injective
  let orbit : Set ℂ[X][X] := Set.range fun σ : ℂ ≃+* ℂ => conj σ g
  have hmem : ∀ q ∈ orbit, q.Monic ∧ Irreducible q ∧ q ∣ f.map ι := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨by simpa only [conj_apply] using hgm.map _,
      (MulEquiv.irreducible_iff (conj σ).toMulEquiv (x := g)).2 hgi, ?_⟩
    exact (map_dvd (conj σ) hgF).trans (dvd_of_eq (conj_map σ f))
  have hfin : orbit.Finite := by
    have : Finite {q : ℂ[X][X] // q.Monic ∧ q ∣ f.map ι} :=
      @Finite.of_fintype _ (fintypeSubtypeMonicDvd _ (hf.map ι).ne_zero)
    exact (Set.finite_range (Subtype.val : {q : ℂ[X][X] // q.Monic ∧ q ∣ f.map ι} → _)).subset
      fun q hq => ⟨⟨q, (hmem q hq).1, (hmem q hq).2.2⟩, rfl⟩
  have hs : ∀ q, q ∈ hfin.toFinset ↔ ∃ σ, conj σ g = q := fun q => hfin.mem_toFinset
  have hinv : ∀ σ, conj σ (∏ q ∈ hfin.toFinset, q) = ∏ q ∈ hfin.toFinset, q := fun σ => by
    rw [map_prod]
    refine Finset.prod_bij (fun q _ => conj σ q) (fun q hq => ?_)
      (fun q _ r _ h => (conj σ).injective h) (fun q hq => ?_) (fun q _ => rfl)
    · obtain ⟨τ, rfl⟩ := (hs q).1 hq
      exact (hs _).2 ⟨τ.trans σ, (conj_trans σ τ g).symm⟩
    · obtain ⟨τ, rfl⟩ := (hs q).1 hq
      refine ⟨conj (τ.trans σ.symm) g, (hs _).2 ⟨_, rfl⟩, ?_⟩
      rw [conj_trans]
      exact congrArg (conj · g) (RingEquiv.ext fun z => σ.apply_symm_apply (τ z))
  obtain ⟨P₀, hP₀⟩ : ∏ q ∈ hfin.toFinset, q ∈ lifts ι := by
    refine (lifts_iff_coeff_lifts _).2 fun j => ?_
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    refine mem_range_of_forall_ringEquiv fun σ => ?_
    rw [← coeff_coeff_conj, hinv σ]
  rw [coe_mapRingHom] at hP₀
  have hPm : (∏ q ∈ hfin.toFinset, q).Monic :=
    monic_prod_of_monic _ _ fun q hq => (hmem q (hfin.mem_toFinset.1 hq)).1
  have hP₀m : P₀.Monic := monic_of_injective hι (hP₀.symm ▸ hPm)
  have hPF : ∏ q ∈ hfin.toFinset, q ∣ f.map ι := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq r hr hne => ?_)
      fun q hq => (hmem q (hfin.mem_toFinset.1 hq)).2.2
    obtain ⟨hqm, hqi, -⟩ := hmem q (hfin.mem_toFinset.1 hq)
    obtain ⟨hrm, hri, -⟩ := hmem r (hfin.mem_toFinset.1 hr)
    exact hqi.isRelPrime_iff_not_dvd.2 fun h =>
      hne (eq_of_monic_of_associated hqm hrm (hqi.associated_of_dvd hri h))
  refine ⟨_, P₀, (hs g).2 ⟨RingEquiv.refl ℂ, ?_⟩, hP₀m, (map_dvd_map ι hι hP₀m).1 (hP₀.symm ▸ hPF),
    hP₀, fun q hq => ?_⟩
  · refine Polynomial.ext fun j => Polynomial.ext fun i => ?_
    rw [coeff_coeff_conj]
    rfl
  · obtain ⟨σ, rfl⟩ := (hs q).1 hq
    exact ⟨(hmem _ ⟨σ, rfl⟩).1, fun t => topMultiplicity_conj σ t g⟩

/-- A monic polynomial irreducible over `ℚ` is irreducible over `ℂ` if the multiplicities of `0`
and of `1` in its part of highest degree are coprime. -/
theorem irreducible_map_of_coprime_rootMultiplicity {f : ℚ[X][X]} (hm : f.Monic)
    (hirr : Irreducible f)
    (hab : Nat.Coprime ((topHom ℚ f).leadingCoeff.rootMultiplicity 0)
      ((topHom ℚ f).leadingCoeff.rootMultiplicity 1)) :
    Irreducible (f.map (mapRingHom (algebraMap ℚ ℂ))) := by
  classical
  set ι : ℚ[X] →+* ℂ[X] := mapRingHom (algebraMap ℚ ℂ)
  have hι : Function.Injective ι := map_injective _ (algebraMap ℚ ℂ).injective
  have hF : (f.map ι).Monic := hm.map ι
  have hFu : ¬ IsUnit (f.map ι) := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_map_eq_of_injective hι] at this
    exact hirr.not_isUnit (hm.natDegree_eq_zero.1 this ▸ isUnit_one)
  obtain ⟨g₀, hg₀, k, hk⟩ := WfDvdMonoid.exists_irreducible_factor hFu hF.ne_zero
  have hlead : IsUnit g₀.leadingCoeff :=
    IsUnit.of_mul_eq_one k.leadingCoeff (by rw [← leadingCoeff_mul, ← hk, hF.leadingCoeff])
  obtain ⟨u, hu⟩ := hlead
  have hgm : (C (↑u⁻¹ : ℂ[X]) * g₀).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.inv_mul]
  have hassoc : Associated g₀ (C (↑u⁻¹ : ℂ[X]) * g₀) :=
    (associated_unit_mul_left g₀ _ (isUnit_C.2 u⁻¹.isUnit)).symm
  obtain ⟨s, P₀, hgs, hP₀m, hP₀f, hP₀, hs⟩ := exists_conjugates hm hgm (hassoc.irreducible hg₀)
    (hassoc.dvd_iff_dvd_left.1 ⟨k, hk⟩)
  have hP₀f' : P₀ = f := by
    refine eq_of_monic_of_associated hP₀m hm ((hirr.dvd_iff.1 hP₀f).resolve_left fun h => ?_).symm
    refine (hassoc.irreducible hg₀).not_isUnit
      (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun q => q) hgs) ?_)
    rw [← hP₀, ← coe_mapRingHom]
    exact h.map _
  rw [hP₀f'] at hP₀
  -- every factor takes the same share of both lines
  have hmult : ∀ t : ℚ, (topHom ℚ f).leadingCoeff.rootMultiplicity t =
      s.card * topMultiplicity (t : ℂ) (C (↑u⁻¹ : ℂ[X]) * g₀) := by
    intro t
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl fun q hq => (hs q hq).2 t,
      ← topMultiplicity_prod _ _ fun q hq => (hs q hq).1.ne_zero, ← hP₀, topMultiplicity,
      topHom_map, leadingCoeff_map_of_injective hι, coe_mapRingHom,
      eq_rootMultiplicity_map (algebraMap ℚ ℂ).injective t]
    rfl
  have h0 := hmult 0
  have h1 := hmult 1
  rw [Rat.cast_zero] at h0
  rw [Rat.cast_one] at h1
  rw [h0, h1] at hab
  have hcard : s.card = 1 := Nat.eq_one_of_dvd_coprimes hab (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hcard
  obtain rfl := Finset.mem_singleton.1 hgs
  rw [hP₀, Finset.prod_singleton]
  exact hassoc.irreducible hg₀

end Canon

end
