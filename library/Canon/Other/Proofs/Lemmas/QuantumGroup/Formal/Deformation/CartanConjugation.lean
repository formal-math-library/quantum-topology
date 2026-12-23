import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.ClassicalTrace
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Fixing the Cartan part of a trivialisation

A solution of the relations of `U_ℏ` by series over the classical limit, congruent to the
generators modulo `ℏ`, is conjugate to one in which every `H i` is constant. Degree by degree, the
part of non-zero weight is removed by conjugation. What remains is invariant, and `[E_i, F_i]`
shows it to be a sum of commutators, hence zero.

## Main statements

* `Canon.FormalQuantumGroup.Classical.exists_conjugate_H_eq`
-/

noncomputable section

open Finset

namespace Canon.FormalQuantumGroup.Classical

open PowerSeries

section Congruence

variable {R : Type*} [Semiring R]

/-- Agreement of two series below degree `n`. -/
def CongrBelow (n : ℕ) (u v : PowerSeries R) : Prop := ∀ q < n, coeff q u = coeff q v

/-- Agreement below a degree passes to products. -/
theorem CongrBelow.mul {n : ℕ} {u u' v v' : PowerSeries R} (hu : CongrBelow n u u')
    (hv : CongrBelow n v v') : CongrBelow n (u * v) (u' * v') := fun q hq ↦ by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hu p.1 (by omega), hv p.2 (by omega)]

/-- Agreement below a degree is reflexive. -/
theorem CongrBelow.refl (n : ℕ) (u : PowerSeries R) : CongrBelow n u u := fun _ _ ↦ rfl

end Congruence

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]

/-- The projections to the weight spaces. -/
theorem exists_weightProjection :
    ∃ p : (I → ℤ) → Classical D.a k →ₗ[k] Classical D.a k,
      (∀ β, ∀ x ∈ weightSpace D k β, p β x = x) ∧
      (∀ β x, p β x ∈ weightSpace D k β) ∧
      (∀ x, ∃ S : Finset (I → ℤ), ∀ T, S ⊆ T → ∑ β ∈ T, p β x = x) ∧
      ∀ i β x, p β (H D.a k i * x - x * H D.a k i) = (β i : k) • p β x := by
  classical
  let W := weightSpace D k
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_weightSpace
      iSup_weightSpace
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint
  let p : (I → ℤ) → Classical D.a k →ₗ[k] Classical D.a k := fun β ↦
    (W β).subtype ∘ₗ (DirectSum.component k (I → ℤ) (fun γ ↦ W γ) β) ∘ₗ e.symm.toLinearMap
  have hcomp : ∀ β γ, ∀ x ∈ W γ, p β x = if γ = β then x else 0 := fun β γ x hx ↦ by
    have : e.symm x = DirectSum.lof k (I → ℤ) (fun γ ↦ W γ) γ ⟨x, hx⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of W γ ⟨x, hx⟩).symm
    simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rw [DirectSum.component.of]
    split
    · subst γ; rfl
    · simp
  have hmem : ∀ β x, p β x ∈ W β := fun β x ↦ Submodule.coe_mem _
  have hsum : ∀ x, ∃ S : Finset (I → ℤ), ∀ T, S ⊆ T → ∑ β ∈ T, p β x = x := fun x ↦ by
    have hx : x ∈ ⨆ β, W β := by
      rw [show ⨆ β, W β = ⊤ from iSup_weightSpace]; exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem γ v hv =>
      refine ⟨{γ}, fun T hT ↦ ?_⟩
      simp [hcomp _ γ v hv, Finset.singleton_subset_iff.1 hT]
    | zero => exact ⟨∅, fun T _ ↦ by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨S, hS⟩ := hv
      obtain ⟨S', hS'⟩ := hw
      refine ⟨S ∪ S', fun T hT ↦ ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hS T (Finset.union_subset_left hT), hS' T (Finset.union_subset_right hT)]
  refine ⟨p, fun β x hx ↦ by rw [hcomp β β x hx, if_pos rfl], hmem, hsum, fun i β x ↦ ?_⟩
  have hx : x ∈ ⨆ γ, W γ := by
    rw [show ⨆ γ, W γ = ⊤ from iSup_weightSpace]; exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem γ v hv =>
    rw [mem_weightSpace.1 hv i, map_smul, hcomp β γ v hv]
    split
    · subst γ; rfl
    · simp
  | zero => simp
  | add v w _ _ hv hw =>
    rw [mul_add, add_mul, add_sub_add_comm, map_add, hv, hw, map_add, smul_add]

variable [Algebra ℚ k] {d : I → kˣ} (ψ : Free I k →ₐ[k] PowerSeries (Classical D.a k))
  (hψ : ∀ x, constantCoeff (ψ x) = mk D.a k x)
  (hrel : ∀ r, Rel d D.a r → HAdic.extend ψ r = 0)
  {n : ℕ} (hlow : ∀ i m, 0 < m → m < n → coeff m (ψ (freeH i)) = 0)

omit [CharZero k] [Algebra ℚ k] in
include hψ hlow in
/-- Below degree `n` the image of `H i` is constant. -/
private theorem congrBelow_H (i : I) :
    CongrBelow n (ψ (freeH i)) (PowerSeries.C (H D.a k i)) := fun q hq ↦ by
  rcases Nat.eq_zero_or_pos q with rfl | h
  · simp [coeff_zero_eq_constantCoeff_apply, hψ]
  · rw [hlow i q h hq, coeff_C, if_neg h.ne']

omit [CharZero k] [Algebra ℚ k] in
/-- A product with a series constant below degree `n`, in degree `n`. -/
private theorem coeff_mul_of_congr {u v : PowerSeries (Classical D.a k)} {a : Classical D.a k}
    (hn : 0 < n) (hu : CongrBelow n u (PowerSeries.C a)) :
    coeff n (u * v) = a * coeff n v + coeff n u * coeff 0 v ∧
      coeff n (v * u) = coeff n v * a + coeff 0 v * coeff n u := by
  refine ⟨?_, ?_⟩
  · rw [coeff_mul, Finset.sum_eq_add (0, n) (n, 0)
      (by simp [Prod.ext_iff, hn.ne'])]
    · rw [hu 0 hn, coeff_C, if_pos rfl]
    · rintro ⟨p, q⟩ hpq ⟨h1, h2⟩
      rw [HasAntidiagonal.mem_antidiagonal] at hpq
      simp only [ne_eq, Prod.ext_iff, not_and] at h1 h2
      rw [hu p (by omega), coeff_C, if_neg (by omega), zero_mul]
    all_goals simp
  · rw [coeff_mul, Finset.sum_eq_add (n, 0) (0, n)
      (by simp [Prod.ext_iff, hn.ne'])]
    · rw [hu 0 hn, coeff_C, if_pos rfl]
    · rintro ⟨p, q⟩ hpq ⟨h1, h2⟩
      rw [HasAntidiagonal.mem_antidiagonal] at hpq
      simp only [ne_eq, Prod.ext_iff, not_and] at h1 h2
      rw [hu q (by omega), coeff_C, if_neg (by omega), mul_zero]
    all_goals simp

include hrel in
omit [CharZero k] in
/-- The relations between constants hold for the images. -/
private theorem map_rel_C {x : Free I k} (h : Rel d D.a (PowerSeries.C x)) : ψ x = 0 := by
  rw [← HAdic.extend_apply_C ψ x]; exact hrel _ h

include hψ hrel hlow in
/-- The part of non-zero weight in the first varying degree of the images of the `H i` is a
commutator with one element. -/
private theorem exists_sub_mem_weightSpace_zero [Finite I] (hn : 0 < n) :
    ∃ u, ∀ i, coeff n (ψ (freeH i)) - (H D.a k i * u - u * H D.a k i) ∈ weightSpace D k 0 := by
  classical
  obtain ⟨p, hp, hpmem, hsum, had⟩ := exists_weightProjection (D := D) (k := k)
  set z : I → Classical D.a k := fun i ↦ coeff n (ψ (freeH i)) with hz
  have hcomm : ∀ i j, H D.a k i * z j - z j * H D.a k i =
      H D.a k j * z i - z i * H D.a k j := fun i j ↦ by
    have e := congrArg (coeff n) (map_rel_C ψ hrel (.H_H (a := D.a) (d := d) i j))
    rw [map_sub, map_mul, map_mul, map_sub,
      (coeff_mul_of_congr (v := ψ (freeH j)) hn (congrBelow_H ψ hψ hlow i)).1,
      (coeff_mul_of_congr (v := ψ (freeH i)) hn (congrBelow_H ψ hψ hlow j)).1, map_zero] at e
    simp only [coeff_zero_eq_constantCoeff_apply, hψ, mk_freeH] at e
    linear_combination (norm := (simp only [z]; abel)) e
  have heq : ∀ i j β, (β i : k) • p β (z j) = (β j : k) • p β (z i) := fun i j β ↦ by
    rw [← had, ← had, hcomm]
  choose S hS using fun i ↦ hsum (z i)
  have := Fintype.ofFinite I
  let T : Finset (I → ℤ) := Finset.univ.biUnion S ∪ {0}
  let c : (I → ℤ) → Classical D.a k := fun β ↦
    if h : β ≠ 0 then
      ((β (Function.ne_iff.1 h).choose : k))⁻¹ • p β (z (Function.ne_iff.1 h).choose)
    else 0
  refine ⟨∑ β ∈ T, c β, fun i ↦ ?_⟩
  have hc : ∀ β, H D.a k i * c β - c β * H D.a k i = if β = 0 then 0 else p β (z i) := fun β ↦ by
    by_cases h : β = 0
    · simp [c, h]
    · rw [if_neg h]
      have hi := (Function.ne_iff.1 (h : β ≠ 0)).choose_spec
      simp only [c, dif_pos (h : β ≠ 0), mul_smul_comm, smul_mul_assoc, ← smul_sub]
      rw [mem_weightSpace.1 (hpmem β _) i, heq i _ β, smul_smul, inv_mul_cancel₀, one_smul]
      simpa using hi
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun β _ ↦ hc β]
  have hzi : z i = ∑ β ∈ T, p β (z i) :=
    (hS i T fun β hβ ↦ Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, mem_univ i, hβ⟩)).symm
  change z i - _ ∈ _
  rw [show z i - _ = ∑ β ∈ T, (p β (z i) - if β = 0 then 0 else p β (z i)) by
    rw [Finset.sum_sub_distrib, ← hzi]]
  refine sum_mem fun β _ ↦ ?_
  split
  · subst β; simpa using hpmem 0 (z i)
  · simp

omit [CharZero k] in
/-- The coefficients of `kRatio` at the symbol `H i` are polynomials in it. -/
private theorem exists_coeff_kRatio (i : I) (m : ℕ) :
    ∃ P : Polynomial k, coeff m (kRatio d i (freeH (k := k) i)) = Polynomial.aeval (freeH i) P ∧
      ∀ {A : Type _} [Ring A] [Algebra k A] (x : A),
        coeff m (kRatio d i x) = Polynomial.aeval x P := by
  refine ⟨coeff m (kRatio d i (Polynomial.X : Polynomial k)), ?_, fun {A} _ _ x ↦ ?_⟩
  · rw [← Polynomial.aeval_X (R := k) (freeH i),
      ← mapAlgHom_kRatio d (Polynomial.aeval (freeH (k := k) i)) i Polynomial.X,
      mapAlgHom_apply, coeff_map, Polynomial.aeval_X]
    rfl
  · conv_lhs => rw [← Polynomial.aeval_X (R := k) x,
      ← mapAlgHom_kRatio d (Polynomial.aeval x) i Polynomial.X, mapAlgHom_apply, coeff_map]
    rfl

omit [CharZero k] [Algebra ℚ k] in
/-- Congruent series have congruent polynomial values. -/
private theorem congrBelow_aeval {u v : PowerSeries (Classical D.a k)} (h : CongrBelow n u v)
    (P : Polynomial k) : CongrBelow n (Polynomial.aeval u P) (Polynomial.aeval v P) := by
  induction P using Polynomial.induction_on with
  | C a => simp [CongrBelow.refl]
  | add P Q hP hQ => intro q hq; simp [hP q hq, hQ q hq]
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval u), map_mul (Polynomial.aeval v),
      Polynomial.aeval_X, Polynomial.aeval_X]
    exact ih.mul h

include hψ hrel hlow in
/-- A weight-zero first variation of the images of the `H i` vanishes, if the invariants meet the
commutators only in zero. -/
private theorem eq_zero_of_mem_weightSpace_zero (hn : 0 < n)
    (hcentral : ∀ z : Classical D.a k, (∀ x, Commute x z) → z ∈ commutatorSpan D k → z = 0)
    (i : I) (hz : ∀ j, coeff n (ψ (freeH j)) ∈ weightSpace D k 0) :
    coeff n (ψ (freeH i)) = 0 := by
  obtain ⟨p, hp, hpmem, -, had⟩ := exists_weightProjection (D := D) (k := k)
  set z := coeff n (ψ (freeH i)) with hzdef
  have hH := congrBelow_H ψ hψ hlow
  have hzH : ∀ j, Commute (H D.a k j) z := fun j ↦
    sub_eq_zero.1 (by simpa using mem_weightSpace.1 (hz i) j)
  have hgen : ∀ (g : Free I k) (β : I → ℤ),
      Rel d D.a (PowerSeries.C (freeH i * g - g * freeH i - ((β i : k) • g))) →
      mk D.a k g ∈ weightSpace D k β → Commute (mk D.a k g) z := fun g β hg hw ↦ by
    have e := congrArg (coeff n) (map_rel_C ψ hrel hg)
    rw [map_sub ψ, map_sub ψ, map_mul, map_mul, map_smul, map_sub, map_sub,
      (coeff_mul_of_congr (v := ψ g) hn (hH i)).1, (coeff_mul_of_congr (v := ψ g) hn (hH i)).2,
      LinearMap.map_smul_of_tower, map_zero] at e
    simp only [coeff_zero_eq_constantCoeff_apply, hψ, ← hzdef] at e
    have hw' : z * mk D.a k g - mk D.a k g * z ∈ weightSpace D k β := by
      simpa using commutator_mem_weightSpace (hz i) hw
    have e' := congrArg (p β) (show (H D.a k i * coeff n (ψ g) - coeff n (ψ g) * H D.a k i) -
      (β i : k) • coeff n (ψ g) + (z * mk D.a k g - mk D.a k g * z) = 0 by
        rw [← e]; abel)
    rw [map_add, map_sub, had, map_smul, sub_self, zero_add, hp _ _ hw', map_zero] at e'
    exact (sub_eq_zero.1 e').symm
  have hE : ∀ j, Commute (E D.a k j) z := fun j ↦
    hgen (freeE j) (fun l ↦ D.a l j) (Rel.H_E i j)
      (by simpa using E_mem_weightSpace (k := k) j)
  have hF : ∀ j, Commute (F D.a k j) z := fun j ↦
    hgen (freeF j) (fun l ↦ -D.a l j) (by simpa using Rel.H_F (d := d) (a := D.a) i j)
      (by simpa using F_mem_weightSpace (k := k) j)
  have hcent : ∀ x, Commute x z := fun x ↦ by
    have hall : Subalgebra.centralizer k {z} = ⊤ :=
      eq_top_of_generators _
        (fun j ↦ by simpa [Subalgebra.mem_centralizer_iff, Commute, SemiconjBy] using (hzH j).symm)
        (fun j ↦ by simpa [Subalgebra.mem_centralizer_iff, Commute, SemiconjBy] using (hE j).symm)
        (fun j ↦ by simpa [Subalgebra.mem_centralizer_iff, Commute, SemiconjBy] using (hF j).symm)
    have hx : x ∈ Subalgebra.centralizer k {z} := hall ▸ Algebra.mem_top
    exact ((Subalgebra.mem_centralizer_iff k).1 hx z rfl).symm
  refine hcentral z hcent ?_
  -- the relation of `E i` and `F i`
  have e := congrArg (coeff n) (hrel _ (Rel.E_F (a := D.a) (d := d) i i))
  rw [if_pos rfl, map_sub, HAdic.extend_apply_C, map_sub, map_sub, map_zero, sub_eq_zero,
    HAdic.coeff_extend] at e
  have hC : ∀ P : Polynomial k, Polynomial.aeval (PowerSeries.C (H D.a k i)) P =
      PowerSeries.C (Polynomial.aeval (H D.a k i) P) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial m a => simp [Polynomial.aeval_monomial, PowerSeries.algebraMap_apply]
  have hterm : ∀ q ∈ HasAntidiagonal.antidiagonal n,
      coeff q.2 (ψ (coeff q.1 (kRatio d i (freeH i)))) =
        (if q.1 = 0 then z else 0) +
          (if q.2 = 0 then coeff n (kRatio d i (H D.a k i)) else 0) := by
    rintro ⟨a, b⟩ hab
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    obtain ⟨P, hP, hP'⟩ := exists_coeff_kRatio (d := d) (k := k) i a
    rcases eq_or_ne a 0 with rfl | ha
    · obtain rfl : b = n := by simpa using hab
      rw [if_pos rfl, if_neg hn.ne', add_zero, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_kRatio]
    · simp only at hab ⊢
      have hb : b < n := by omega
      rw [if_neg ha, zero_add, hP, ← Polynomial.aeval_algHom_apply,
        congrBelow_aeval (hH i) P b hb, hC, coeff_C, ← hP']
      split
      · subst b; rw [add_zero] at hab; rw [hab]
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_eq_single (0, n)
      (by rintro ⟨a, b⟩ hab hne; rw [HasAntidiagonal.mem_antidiagonal] at hab
          exact if_neg fun ha ↦ hne (Prod.ext ha (by simp only at ha hab ⊢; omega)))
      (by simp),
    Finset.sum_eq_single (n, 0)
      (by rintro ⟨a, b⟩ hab hne; rw [HasAntidiagonal.mem_antidiagonal] at hab
          exact if_neg fun hb ↦ hne (Prod.ext (by simp only at hb hab ⊢; omega) hb))
      (by simp), if_pos rfl, if_pos rfl] at e
  rw [eq_sub_of_add_eq e.symm]
  refine sub_mem ?_ (coeff_kRatio_mem_commutatorSpan d i n)
  rw [map_sub, map_mul ψ, map_mul ψ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun q ↦ coeff q.1 (ψ (freeF i)) * coeff q.2 (ψ (freeE i))),
    ← Finset.sum_sub_distrib]
  exact sum_mem fun q _ ↦ Submodule.subset_span ⟨_, _, rfl⟩

omit [CharZero k] [Algebra ℚ k] in
/-- The conjugate of a solution by a unit of the series. -/
def conjHom (u : (PowerSeries (Classical D.a k))ˣ) :
    Free I k →ₐ[k] PowerSeries (Classical D.a k) where
  toFun x := u * ψ x * ↑u⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [map_add, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← Algebra.commutes r (u : PowerSeries (Classical D.a k)), mul_assoc,
      Units.mul_inv, mul_one]

include hψ hrel in
/-- A trivialisation is conjugate, by a series congruent to one, to one that leaves every `H i`
constant. -/
theorem exists_conjugate_H_eq [Finite I]
    (hcentral : ∀ z : Classical D.a k, (∀ x, Commute x z) → z ∈ commutatorSpan D k → z = 0) :
    ∃ u : (PowerSeries (Classical D.a k))ˣ, constantCoeff u.val = 1 ∧
      ∀ i, u * ψ (freeH i) * ↑u⁻¹ = PowerSeries.C (H D.a k i) := by
  let Good (n : ℕ) (u : PowerSeries (Classical D.a k)) : Prop := constantCoeff u = 1 ∧
    ∀ i, CongrBelow (n + 1) (u * ψ (freeH i)) (PowerSeries.C (H D.a k i) * u)
  have unitOf : ∀ u : PowerSeries (Classical D.a k), constantCoeff u = 1 →
      ∃ v : (PowerSeries (Classical D.a k))ˣ, v.val = u := fun u hu ↦
    ⟨⟨u, invOfUnit u 1, mul_invOfUnit _ _ (by simpa using hu),
      invOfUnit_mul _ _ (by simpa using hu)⟩, rfl⟩
  have step : ∀ n u, Good n u → ∃ w, Good (n + 1) ((1 + X ^ (n + 1) * PowerSeries.C w) * u) := by
    intro n u hu
    obtain ⟨v, rfl⟩ := unitOf u hu.1
    set φ := conjHom ψ v with hφdef
    have hφ : ∀ x, constantCoeff (φ x) = mk D.a k x := fun x ↦ by
      have hinv : constantCoeff (↑v⁻¹ : PowerSeries (Classical D.a k)) = 1 := by
        have := congrArg constantCoeff v.mul_inv
        rwa [map_mul, map_one, hu.1, one_mul] at this
      change constantCoeff (v.val * ψ x * v⁻¹.val) = _
      rw [map_mul, map_mul, hu.1, hinv, hψ, one_mul, mul_one]
    have hφrel : ∀ r, Rel d D.a r → HAdic.extend φ r = 0 := fun r hr ↦ by
      rw [HAdic.extend_conj ψ φ v.val (↑v⁻¹) (fun a ↦ rfl) r, hrel r hr, mul_zero, zero_mul]
    have hcongr : ∀ i, CongrBelow (n + 1) (φ (freeH i)) (PowerSeries.C (H D.a k i)) := fun i ↦ by
      have := (hu.2 i).mul (CongrBelow.refl (n + 1) (↑v⁻¹ : PowerSeries (Classical D.a k)))
      rw [mul_assoc (PowerSeries.C (H D.a k i)), Units.mul_inv, mul_one] at this
      exact this
    have hlow : ∀ i m, 0 < m → m < n + 1 → coeff m (φ (freeH i)) = 0 := fun i m hm hm' ↦ by
      rw [hcongr i m hm', coeff_C, if_neg hm.ne']
    obtain ⟨w, hw⟩ := exists_sub_mem_weightSpace_zero φ hφ hφrel hlow n.succ_pos
    set P : PowerSeries (Classical D.a k) := 1 + X ^ (n + 1) * PowerSeries.C w with hP
    have hP0 : constantCoeff P = 1 := by simp [hP]
    obtain ⟨Q, hQ⟩ := unitOf P hP0
    set φ' := conjHom ψ (Q * v) with hφ'def
    have hφ' : ∀ x, constantCoeff (φ' x) = mk D.a k x := fun x ↦ by
      have hinv : constantCoeff (↑(Q * v)⁻¹ : PowerSeries (Classical D.a k)) = 1 := by
        have := congrArg constantCoeff (Q * v).mul_inv
        rwa [map_mul, map_one, Units.val_mul, map_mul, hQ, hP0, hu.1, one_mul, one_mul] at this
      change constantCoeff ((Q * v).val * ψ x * (Q * v)⁻¹.val) = _
      rw [map_mul, map_mul, Units.val_mul, map_mul, hQ, hP0, hu.1, hinv, hψ, mul_one, one_mul,
        one_mul]
    have hφ'rel : ∀ r, Rel d D.a r → HAdic.extend φ' r = 0 := fun r hr ↦ by
      rw [HAdic.extend_conj ψ φ' (Q * v).val (↑(Q * v)⁻¹) (fun a ↦ rfl) r, hrel r hr, mul_zero,
        zero_mul]
    have hconj : ∀ i, φ' (freeH i) * P = P * φ (freeH i) := fun i ↦ by
      change (Q * v).val * ψ (freeH i) * (Q * v)⁻¹.val * P = P * (v.val * ψ (freeH i) * v⁻¹.val)
      rw [mul_inv_rev, Units.val_mul, Units.val_mul, ← hQ]
      simp only [mul_assoc, Units.inv_mul, mul_one]
    have hlow' : ∀ i m, 0 < m → m < n + 1 → coeff m (φ' (freeH i)) = 0 := fun i m hm hm' ↦ by
      have hP1 : CongrBelow (n + 1) P 1 := fun q hq ↦ by
        rw [hP, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
      have h1 := (CongrBelow.refl (n + 1) (φ' (freeH i))).mul hP1 m hm'
      have h2 := hP1.mul (hcongr i) m hm'
      rw [mul_one] at h1
      rw [one_mul] at h2
      rw [← h1, hconj, h2, coeff_C, if_neg hm.ne']
    have htop : ∀ i, coeff (n + 1) (φ' (freeH i)) =
        coeff (n + 1) (φ (freeH i)) - (H D.a k i * w - w * H D.a k i) := fun i ↦ by
      have e := congrArg (coeff (n + 1)) (hconj i)
      have hX : ∀ y, coeff 0 y = constantCoeff (R := Classical D.a k) y := fun y ↦
        coeff_zero_eq_constantCoeff_apply y
      rw [hP, mul_add, add_mul, mul_one, one_mul, map_add, map_add, mul_assoc (X ^ (n + 1)),
        ← mul_assoc (φ' (freeH i)), (commute_X_pow (φ' (freeH i)) (n + 1)).eq,
        mul_assoc (X ^ (n + 1)), coeff_X_pow_mul', if_pos le_rfl, coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, hX, hX, map_mul, map_mul, constantCoeff_C, hφ, hφ', mk_freeH] at e
      linear_combination (norm := abel) e
    have hzero : ∀ i, coeff (n + 1) (φ' (freeH i)) = 0 := fun i ↦
      eq_zero_of_mem_weightSpace_zero φ' hφ' hφ'rel hlow' n.succ_pos hcentral i fun j ↦ by
        rw [htop]; exact hw j
    refine ⟨w, by rw [map_mul, hP0, hu.1, one_mul], fun i ↦ ?_⟩
    have hfull : CongrBelow (n + 1 + 1) (φ' (freeH i)) (PowerSeries.C (H D.a k i)) := fun q hq ↦ by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp [coeff_zero_eq_constantCoeff_apply, hφ']
      · rcases (Nat.lt_succ_iff_lt_or_eq.1 hq) with hq | rfl
        · rw [hlow' i q h hq, coeff_C, if_neg h.ne']
        · rw [hzero i, coeff_C, if_neg h.ne']
    have := hfull.mul (CongrBelow.refl (n + 1 + 1) (↑(Q * v) : PowerSeries (Classical D.a k)))
    have e : φ' (freeH i) * (Q * v).val = (Q * v).val * ψ (freeH i) := by
      change (Q * v).val * ψ (freeH i) * (Q * v)⁻¹.val * (Q * v).val = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    rwa [e, Units.val_mul, hQ] at this
  choose! w hw using step
  let us : ℕ → PowerSeries (Classical D.a k) := fun n ↦ n.rec 1
    fun m u ↦ (1 + X ^ (m + 1) * PowerSeries.C (w m u)) * u
  have hgood : ∀ n, Good n (us n) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨map_one _, fun i q hq ↦ ?_⟩
      obtain rfl : q = 0 := by omega
      simp [us, coeff_zero_eq_constantCoeff_apply, hψ]
    | succ n ih => exact hw n _ ih
  have hstable : ∀ m q, CongrBelow (m + 1) (us (m + q)) (us m) := fun m q ↦ by
    induction q with
    | zero => exact CongrBelow.refl _ _
    | succ q ih =>
      intro j hj
      rw [← ih j hj]
      change coeff j ((1 + X ^ (m + q + 1) * PowerSeries.C (w (m + q) (us (m + q)))) * us (m + q))
          = _
      rw [add_mul, one_mul, map_add, mul_assoc, coeff_X_pow_mul', if_neg (by omega), add_zero]
  let U : PowerSeries (Classical D.a k) := PowerSeries.mk fun m ↦ coeff m (us m)
  have hU : ∀ n, CongrBelow (n + 1) U (us n) := fun n j hj ↦ by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hj)
    rw [coeff_mk]
    exact (hstable j q j (Nat.lt_succ_self j)).symm
  obtain ⟨u, hu⟩ := unitOf U (by
    rw [← coeff_zero_eq_constantCoeff_apply, hU 0 0 Nat.one_pos, coeff_zero_eq_constantCoeff_apply,
      (hgood 0).1])
  refine ⟨u, ?_, fun i ↦ ?_⟩
  · rw [hu, ← coeff_zero_eq_constantCoeff_apply, hU 0 0 Nat.one_pos,
      coeff_zero_eq_constantCoeff_apply, (hgood 0).1]
  · have e : u.val * ψ (freeH i) = PowerSeries.C (H D.a k i) * u.val := by
      refine PowerSeries.ext fun n ↦ ?_
      rw [hu, ((hU n).mul (CongrBelow.refl _ _)) n (Nat.lt_succ_self n),
        ((CongrBelow.refl _ _).mul (hU n)) n (Nat.lt_succ_self n),
        (hgood n).2 i n (Nat.lt_succ_self n)]
    rw [e, mul_assoc, Units.mul_inv, mul_one]

end Canon.FormalQuantumGroup.Classical

end
