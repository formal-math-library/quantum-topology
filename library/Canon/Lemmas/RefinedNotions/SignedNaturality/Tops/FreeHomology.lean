/-
Complexes of free modules whose homology has no torsion.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Homology without torsion

The homology of a complex of free modules has no torsion exactly when the quotient by the boundaries
has none.  A complex has this property when a map to a complex with the property has a left inverse
on homology, and when the transposed complex has it.

## Main results

* `RefinedNotions.SignedNaturality.isTorsionFree_quotient_iff`: the property in words.
* `RefinedNotions.SignedNaturality.isTorsionFree_of_comp`: maps with a left inverse.
* `RefinedNotions.SignedNaturality.isTorsionFree_of_transpose`: transposed matrices.
-/

open Module

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {R C C' C'' : Type*} [CommRing R] [IsDomain R] [AddCommGroup C] [Module R C]
  [AddCommGroup C'] [Module R C'] [AddCommGroup C''] [Module R C'']

/-- A quotient has no torsion exactly when the submodule contains each vector of which it contains
a multiple. -/
theorem isTorsionFree_quotient_iff {N : Submodule R C} :
    IsTorsionFree R (C ⧸ N) ↔ ∀ r : R, r ≠ 0 → ∀ s, r • s ∈ N → s ∈ N := by
  constructor
  · intro h r hr s hs
    rw [← Submodule.Quotient.mk_eq_zero] at hs ⊢
    exact (smul_eq_zero_iff_right hr).1 hs
  · intro h
    refine ⟨fun r hr x y hxy => ?_⟩
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    refine (Submodule.Quotient.eq N).2 (h r hr.ne_zero _ ?_)
    rw [smul_sub]
    exact (Submodule.Quotient.eq N).1 hxy

/-- **A map that another one and a bijection make injective on homology.** -/
theorem isTorsionFree_of_comp [IsTorsionFree R C] {d : C →ₗ[R] C} {d' : C' →ₗ[R] C'}
    {d'' : C'' →ₗ[R] C''} (hsq : ∀ s, d (d s) = 0) {f : C →ₗ[R] C'} {g : C' →ₗ[R] C''}
    {h : C →ₗ[R] C''} (hf : ∀ s, f (d s) ∈ LinearMap.range d')
    (hg : ∀ s, g (d' s) ∈ LinearMap.range d'') (hh : Function.Bijective h)
    (hd : ∀ s, d'' (h s) = h (d s)) {u : Rˣ}
    (hu : ∀ s, d s = 0 → g (f s) - u • h s ∈ LinearMap.range d'')
    (h' : IsTorsionFree R (C' ⧸ LinearMap.range d')) :
    IsTorsionFree R (C ⧸ LinearMap.range d) := by
  rw [isTorsionFree_quotient_iff] at h' ⊢
  rintro r hr s ⟨t, ht⟩
  have hs : d s = 0 := (smul_eq_zero_iff_right hr).1 (by rw [← map_smul, ← ht, hsq])
  obtain ⟨p, hp⟩ := h' r hr (f s) (by rw [← map_smul, ← ht]; exact hf t)
  have h₁ : (u : R) • h s ∈ LinearMap.range d'' := by
    have := sub_mem (hg p) (hu s hs)
    rwa [hp, sub_sub_cancel] at this
  have h₂ := Submodule.smul_mem _ (↑u⁻¹ : R) h₁
  rw [smul_smul, u.inv_mul, one_smul] at h₂
  obtain ⟨q, hq⟩ := h₂
  obtain ⟨q, rfl⟩ := hh.2 q
  exact ⟨q, hh.1 (by rw [← hd, hq])⟩

variable [IsPrincipalIdealRing R]

/-- Functionals of which a multiple factors through a map. -/
theorem exists_eq_comp_of_smul_eq [Free R C'] [Module.Finite R C'] {d : C →ₗ[R] C'}
    (h : IsTorsionFree R (C' ⧸ LinearMap.range d)) {r : R} (hr : r ≠ 0) {ψ : C →ₗ[R] R}
    {φ : C' →ₗ[R] R} (hφ : r • ψ = φ ∘ₗ d) : ∃ φ' : C' →ₗ[R] R, ψ = φ' ∘ₗ d := by
  obtain ⟨i, hi⟩ := projective_lifting_property (LinearMap.range d).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  obtain ⟨a, ha⟩ := projective_lifting_property d.rangeRestrict
    ((LinearMap.id - i ∘ₗ (LinearMap.range d).mkQ).codRestrict (LinearMap.range d) fun v =>
      (Submodule.Quotient.eq _).1 (LinearMap.congr_fun hi ((LinearMap.range d).mkQ v)).symm)
    d.surjective_rangeRestrict
  have had : ∀ s, d (a (d s)) = d s := fun s => by
    have := congrArg Subtype.val (LinearMap.congr_fun ha (d s))
    have h0 : (LinearMap.range d).mkQ (d s) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨s, rfl⟩
    simpa [h0] using this
  have hr' : ∀ s, r * ψ s = φ (d s) := LinearMap.congr_fun hφ
  exact ⟨ψ ∘ₗ a, LinearMap.ext fun s => mul_left_cancel₀ hr (by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hr', hr', had])⟩

/-- **The transposed matrix**, up to units. -/
theorem isTorsionFree_of_transpose {G G' H H' : Type*} [Finite G'] [Finite H] [Finite H']
    {c : G → G' → R} {c' : H' → H → R} (e : G ≃ H) (e' : G' ≃ H') (ε : G → Rˣ)
    (ε' : G' → Rˣ) (hc : ∀ x y, c' (e' y) (e x) = ε x * ε' y * c x y)
    (h : IsTorsionFree R ((G' →₀ R) ⧸ LinearMap.range (matrixMap c))) :
    IsTorsionFree R ((H →₀ R) ⧸ LinearMap.range (matrixMap c')) := by
  have := Fintype.ofFinite G'
  have hφc : ∀ (φ : (G' →₀ R) →ₗ[R] R) x, φ (matrixMap c (Finsupp.single x 1)) =
      ∑ y, c x y * φ (Finsupp.single y 1) := fun φ x => by
    rw [matrixMap, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun y _ => by
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
  have hc' : ∀ (s : H' →₀ R) x, matrixMap c' s (e x) =
      ε x * ∑ y, c x y * (ε' y * s (e' y)) := fun s x => by
    rw [matrixMap_apply, ← finsum_comp_equiv e', finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hc]; ring
  rw [isTorsionFree_quotient_iff]
  rintro r hr t ⟨s, hs⟩
  obtain ⟨φ, hφ⟩ := exists_eq_comp_of_smul_eq h hr
    (ψ := Finsupp.linearCombination R fun x => ↑(ε x)⁻¹ * t (e x))
    (φ := Finsupp.linearCombination R fun y => ε' y * s (e' y)) <|
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    have := hc' s x
    rw [hs, Finsupp.smul_apply, smul_eq_mul] at this
    simp [hφc, mul_left_comm r, this]
  refine ⟨Finsupp.equivFunOnFinite.symm fun y => ↑(ε' (e'.symm y))⁻¹ *
    φ (Finsupp.single (e'.symm y) 1), Finsupp.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  have := LinearMap.congr_fun hφ (Finsupp.single x 1)
  rw [LinearMap.comp_apply, hφc, Finsupp.linearCombination_single, one_smul] at this
  simp [hc', ← this]

end RefinedNotions.SignedNaturality
