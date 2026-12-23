import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulExact
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Regularity of triangular columns

A column whose first entry is monic in one variable and whose other entries lie in the ring
without that variable is regular as soon as these are. Regularity is kept by isomorphisms of
rings and by adding to an entry a combination of the earlier ones.
-/

namespace Canon.LinkHomology.KhovanovRozansky

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- The empty column is regular. -/
lemma isRegularColumn_zero (b : Fin 0 → R) : IsRegularColumn b := fun r => r.elim0

/-- An isomorphism of rings keeps regularity. -/
lemma IsRegularColumn.map_equiv {b : Fin m → R} (hb : IsRegularColumn b) (e : R ≃+* S) :
    IsRegularColumn (fun i => e (b i)) := by
  intro r x hx
  have hmap : Ideal.span ((fun i => e (b i)) '' Set.Iio r) =
      (Ideal.span (b '' Set.Iio r)).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_image]
    rfl
  rw [hmap] at hx ⊢
  obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hx
  refine (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).2
    ⟨e.symm x, hb r _ ?_, e.apply_symm_apply x⟩
  have : b r * e.symm x = y := e.injective (by
    rw [map_mul, e.apply_symm_apply]
    exact hyx.symm)
  rwa [this]

/-- Entries congruent modulo the earlier ones give the same regularity. -/
lemma IsRegularColumn.congr {b b' : Fin m → R} (hb : IsRegularColumn b)
    (h : ∀ r, b' r - b r ∈ Ideal.span (b '' Set.Iio r)) : IsRegularColumn b' := by
  have key : ∀ (N : ℕ) (r : Fin m), (r : ℕ) < N →
      Ideal.span (b' '' Set.Iio r) = Ideal.span (b '' Set.Iio r) := by
    intro N
    induction N with
    | zero => exact fun r hr => absurd hr (by omega)
    | succ N ih =>
      intro r hr
      apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, hi, rfl⟩
      · have hle : Ideal.span (b '' Set.Iio i) ≤ Ideal.span (b '' Set.Iio r) :=
          Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hi)))
        rw [SetLike.mem_coe, ← sub_add_cancel (b' i) (b i)]
        exact Ideal.add_mem _ (hle (h i)) (Ideal.subset_span ⟨i, hi, rfl⟩)
      · have hlt : (i : ℕ) < (r : ℕ) := hi
        have hle : Ideal.span (b' '' Set.Iio i) ≤ Ideal.span (b' '' Set.Iio r) :=
          Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hi)))
        rw [SetLike.mem_coe, ← sub_sub_cancel (b' i) (b i)]
        refine Ideal.sub_mem _ (Ideal.subset_span ⟨i, hi, rfl⟩) (hle ?_)
        rw [ih i (by omega)]
        exact h i
  intro r x hx
  rw [key m r r.2] at hx ⊢
  refine hb r x ?_
  rw [show b r * x = b' r * x - (b' r - b r) * x by ring]
  exact Ideal.sub_mem _ hx (Ideal.mul_mem_right _ _ (h r))

/-- Unit multiples of the entries give the same regularity. -/
lemma IsRegularColumn.of_unit {b b' : Fin m → R} (hb : IsRegularColumn b)
    (h : ∀ r, ∃ u : Rˣ, b' r = u * b r) : IsRegularColumn b' := by
  choose u hu using h
  have hset : ∀ r, Ideal.span (b' '' Set.Iio r) = Ideal.span (b '' Set.Iio r) := by
    intro r
    apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, hi, rfl⟩
    · rw [hu]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · rw [SetLike.mem_coe, show b i = (↑(u i)⁻¹ : R) * b' i by rw [hu, Units.inv_mul_cancel_left]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  intro r x hx
  rw [hset] at hx ⊢
  refine hb r x ?_
  rw [show b r * x = (↑(u r)⁻¹ : R) * (b' r * x) by
    rw [← mul_assoc, hu, Units.inv_mul_cancel_left]]
  exact Ideal.mul_mem_left _ _ hx

/-- Membership in the ideal of a monic polynomial and of constants, read on the remainder. -/
theorem mem_span_insert_monic_iff {g : R[X]} (hg : g.Monic) (t : Set R) (y : R[X]) :
    y ∈ Ideal.span (insert g (C '' t)) ↔ ∀ k, (y %ₘ g).coeff k ∈ Ideal.span t := by
  rw [Ideal.span_insert, ← Ideal.map_span]
  constructor
  · intro hy k
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    rw [Polynomial.add_modByMonic, (modByMonic_eq_zero_iff_dvd hg).2 (dvd_mul_right g c),
      zero_add]
    have hv' : ∀ j, v.coeff j ∈ (Ideal.span t) := Ideal.mem_map_C_iff.1 hv
    rw [v.as_sum_support_C_mul_X_pow, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
    refine Submodule.sum_mem (Ideal.span t) fun j _ => ?_
    rw [modByMonicHom_apply, ← smul_eq_C_mul, smul_modByMonic, coeff_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (hv' j)
  · intro hy
    rw [← modByMonic_add_div y g, add_comm]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton.2 (dvd_mul_right g _))
      (Ideal.mem_map_C_iff.2 hy)

/-- A monic polynomial before a regular column of the coefficient ring. -/
theorem IsRegularColumn.cons_monic {a : Fin m → R} (ha : IsRegularColumn a) {g : R[X]}
    (hg : g.Monic) : IsRegularColumn (Fin.cons g fun i => C (a i)) := by
  intro r x hx
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r, rfl⟩
  · have h0 : (Set.Iio (0 : Fin (m + 1))) = ∅ := Set.ext fun i => by simp
    rw [h0, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hx ⊢
    rw [Fin.cons_zero] at hx
    exact hg.mul_right_eq_zero_iff.1 hx
  · set J := Ideal.span (a '' Set.Iio r)
    have hset : (Fin.cons g fun i => C (a i) : Fin (m + 1) → R[X]) '' Set.Iio r.succ =
        insert g (C '' (a '' Set.Iio r)) := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨a j, ⟨j, by simpa using hi, rfl⟩, by simp⟩
      · rintro (rfl | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
        · exact ⟨0, Fin.succ_pos r, by simp⟩
        · exact ⟨j.succ, by simpa using hj, by simp⟩
    have hmem := mem_span_insert_monic_iff hg (a '' Set.Iio r)
    rw [hset, hmem] at hx ⊢
    intro k
    refine ha r _ ?_
    have := hx k
    rwa [Fin.cons_succ, ← smul_eq_C_mul, smul_modByMonic, coeff_smul, smul_eq_mul] at this

/-- An entry monic in one variable before a regular column in the other variables. -/
theorem IsRegularColumn.cons_option {τ : Type*} {a : Fin m → MvPolynomial τ R}
    (ha : IsRegularColumn a) {g : MvPolynomial (Option τ) R}
    (hg : (MvPolynomial.optionEquivLeft R τ g).Monic) :
    IsRegularColumn (Fin.cons g fun i => MvPolynomial.rename Option.some (a i)) := by
  refine ((ha.cons_monic hg).map_equiv (MvPolynomial.optionEquivLeft R τ).symm.toRingEquiv).congr
    fun r => ?_
  suffices h : (Fin.cons g fun i => MvPolynomial.rename Option.some (a i) :
      Fin (m + 1) → MvPolynomial (Option τ) R) r =
      (MvPolynomial.optionEquivLeft R τ).symm
        ((Fin.cons (MvPolynomial.optionEquivLeft R τ g) fun i => C (a i) :
          Fin (m + 1) → (MvPolynomial τ R)[X]) r) by
    rw [h]
    simp only [AlgEquiv.coe_ringEquiv, sub_self]
    exact Ideal.zero_mem _
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
  · simp
  · simp only [Fin.cons_succ]
    rw [AlgEquiv.eq_symm_apply]
    exact DFunLike.congr_fun (show ((MvPolynomial.optionEquivLeft R τ).toAlgHom.comp
      (MvPolynomial.rename Option.some)) = IsScalarTower.toAlgHom R (MvPolynomial τ R)
        (MvPolynomial τ R)[X] from MvPolynomial.algHom_ext fun i => by
      simp) (a j)

end Canon.LinkHomology.KhovanovRozansky
