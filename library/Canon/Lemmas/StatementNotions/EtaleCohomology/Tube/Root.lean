import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Roots
import Canon.Lemmas.StatementNotions.EtaleCohomology.Tube.Section

/-!
# Roots of fractions in a strict localisation of the affine line

Let `V` be a normal domain with algebraically closed fraction field over a perfect field, and `C` a
strict localisation of `V[X]` whose closed point is closed in its fibre over `V`. Fractions of `C`
whose divisor is divisible by `N`, away from elements of `V`, are `N`-th powers.

## Main result

* `EtaleTube.exists_pow_eq_of_mem_span`.
-/

universe u

open Polynomial StatementNotions.EtaleCohomology

namespace StatementNotions.EtaleTube

/-- The products `b * b'` of a fraction do not change if it is multiplied by an `N`-th power. -/
theorem rootProducts_subset_mul_pow {R L : Type*} [CommRing R] [Field L] [Algebra R L] {N : ℕ}
    (f : L) {h : L} (hh : h ≠ 0) : rootProducts R N f ⊆ rootProducts R N (f * h ^ N) := by
  rintro _ ⟨b, b', rfl, hb, hb'⟩
  refine ⟨b / h, b' * h, by field_simp, ?_, ?_⟩
  · rwa [show (b / h) ^ N * (f * h ^ N) = b ^ N * f by rw [div_pow]; field_simp]
  · rwa [show (b' * h) ^ N * (f * h ^ N)⁻¹ = b' ^ N * f⁻¹ by rw [mul_pow]; field_simp]

/-- Sums of the products `b * b'` of a fraction exist over every subring that contains a suitable
finite set. -/
theorem exists_finite_mem_span {C : Type u} {L : Type*} [CommRing C] [IsDomain C] [Field L]
    [Algebra C L] [IsFractionRing C L] {N : ℕ} {f x : L}
    (hx : x ∈ Submodule.span C (rootProducts C N f)) :
    ∃ S : Set C, S.Finite ∧ ∀ (D F : Type u) [CommRing D] [Field F] [Algebra D F] (φ : D →+* C)
      (j : F →+* L) (f₀ : F), (∀ d, j (algebraMap D F d) = algebraMap C L (φ d)) → S ⊆ φ.range →
      j f₀ = f → ∃ x₀ ∈ Submodule.span D (rootProducts D N f₀), j x₀ = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, b', rfl, ⟨c, hc⟩, ⟨c', hc'⟩⟩ := hx
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := C) b
    obtain ⟨u', v', hv', rfl⟩ := IsFractionRing.div_surjective (A := C) b'
    refine ⟨{c, c', u, v, u', v'}, Set.toFinite _, fun D F _ _ _ φ j f₀ hj hS hf => ?_⟩
    obtain ⟨c, rfl⟩ := hS (.inl rfl)
    obtain ⟨c', rfl⟩ := hS (.inr (.inl rfl))
    obtain ⟨u, rfl⟩ := hS (.inr (.inr (.inl rfl)))
    obtain ⟨v, rfl⟩ := hS (.inr (.inr (.inr (.inl rfl))))
    obtain ⟨u', rfl⟩ := hS (.inr (.inr (.inr (.inr (.inl rfl)))))
    obtain ⟨v', rfl⟩ := hS (.inr (.inr (.inr (.inr (.inr rfl)))))
    refine ⟨_, Submodule.subset_span ⟨algebraMap D F u / algebraMap D F v,
      algebraMap D F u' / algebraMap D F v', rfl, ⟨c, j.injective ?_⟩, ⟨c', j.injective ?_⟩⟩, ?_⟩
    · simp [hj, hc, hf]
    · simp [hj, hc', hf]
    · simp [hj]
  | zero => exact ⟨∅, Set.finite_empty, fun D F _ _ _ φ j f₀ _ _ _ => ⟨0, zero_mem _, map_zero j⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, h⟩ := hx
    obtain ⟨S', hS', h'⟩ := hy
    refine ⟨S ∪ S', hS.union hS', fun D F _ _ _ φ j f₀ hj hSS hf => ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := h D F φ j f₀ hj (Set.subset_union_left.trans hSS) hf
    obtain ⟨y₀, hy₀, rfl⟩ := h' D F φ j f₀ hj (Set.subset_union_right.trans hSS) hf
    exact ⟨x₀ + y₀, add_mem hx₀ hy₀, map_add j _ _⟩
  | smul a x _ hx =>
    obtain ⟨S, hS, h⟩ := hx
    refine ⟨insert a S, hS.insert a, fun D F _ _ _ φ j f₀ hj hSS hf => ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := h D F φ j f₀ hj ((Set.subset_insert a S).trans hSS) hf
    obtain ⟨a, rfl⟩ := hSS (.inl rfl)
    exact ⟨a • x₀, Submodule.smul_mem _ a hx₀, by
      rw [Algebra.smul_def, map_mul, hj, Algebra.smul_def]⟩

variable (k K : Type*) {V C : Type u} {L : Type*} [Field k] [PerfectField k] [CommRing V]
  [Algebra k V] [IsDomain V] [IsIntegrallyClosed V] [Field K] [IsAlgClosed K] [Algebra V K]
  [IsFractionRing V K] [CommRing C] [Algebra V[X] C] (hC : IsStrictLocalization V[X] C) {a b : V}
  (hb : IsUnit (algebraMap V[X] C (.C b))) (ha : ¬ IsUnit (algebraMap V[X] C (.C b * X - .C a)))
  [Field L] [Algebra C L] [IsFractionRing C L] {N : ℕ} (hN : (N : k) ≠ 0)

include k K hC hb ha hN

/-- Fractions `x / y` with `y` in `V`, congruent to `1` on the section `b * X = a`, whose divisor is
divisible by `N` away from elements of `V`, are `N`-th powers. -/
theorem exists_pow_eq_div_of_mem_span {x : C} {y s : V} (hy : y ≠ 0) (hxy : algebraMap V[X] C
    (.C b * X - .C a) ∣ x - algebraMap V[X] C (.C y)) (hs : s ≠ 0)
    (H : algebraMap C L (algebraMap V[X] C (.C s)) ∈ Submodule.span C (rootProducts C N
      (algebraMap C L x / algebraMap C L (algebraMap V[X] C (.C y))))) :
    ∃ g : L, g ^ N = algebraMap C L x / algebraMap C L (algebraMap V[X] C (.C y)) := by
  have := hC.isLocalRing
  have := hC.isDomain
  obtain ⟨z, hz⟩ := hxy
  obtain ⟨S, hS, hSH⟩ := exists_finite_mem_span H
  obtain ⟨A, D, _, _, _, _, _, a₀, φ, ⟨_, _, _, _⟩, h₁, h₂, hφ, hτ, hSφ, hT⟩ := exists_level k K hC
    hb ha (hS.union (Set.toFinite {x, algebraMap V[X] C (.C b) * z})) (Set.toFinite {y, s})
  obtain ⟨x, rfl⟩ := hSφ (.inr (.inl rfl))
  obtain ⟨z', hz'⟩ := hSφ (.inr (.inr rfl))
  obtain ⟨y', hy'⟩ := hT y (.inl rfl)
  obtain ⟨s', hs'⟩ := hT s (.inr rfl)
  let _ : Algebra A D := ((algebraMap A[X] D).comp Polynomial.C).toAlgebra
  have : IsScalarTower A A[X] D := .of_algebraMap_eq' rfl
  set t := algebraMap A[X] D (X - .C a₀) with ht
  have htC : ¬ IsUnit (φ t) := fun h => ha (hτ ▸ hb.mul h)
  -- the fraction field of the finite level
  let F := FractionRing D
  let j : F →+* L := IsFractionRing.lift (g := (algebraMap C L).comp φ)
    ((IsFractionRing.injective C L).comp hφ)
  have hj (d : D) : j (algebraMap D F d) = algebraMap C L (φ d) :=
    IsFractionRing.lift_algebraMap _ d
  have hjf : j (algebraMap D F x / algebraMap D F (algebraMap A D y')) =
      algebraMap C L (φ x) / algebraMap C L (algebraMap V[X] C (.C y)) := by
    rw [map_div₀, hj, hj, ← hy']
    rfl
  obtain ⟨s₀, hs₀, hs₀j⟩ := hSH D F φ j _ hj (Set.subset_union_left.trans hSφ) hjf
  have hunit (w : D) (hw : t ∣ w - 1) : IsUnit (φ w) := by
    obtain ⟨r, hr⟩ := hw
    refine IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ ?_
    have h : 1 - φ w = φ t * -φ r := by
      rw [mul_neg, ← map_mul, ← hr, map_sub, map_one, neg_sub]
    rw [h]
    exact mul_mem_nonunits_left htC
  replace hy' : φ (algebraMap A D y') = algebraMap V[X] C (.C y) := hy'
  replace hs' : φ (algebraMap A D s') = algebraMap V[X] C (.C s) := hs'
  have hs0 : s' ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, eq_comm, map_eq_zero_iff _ hC.algebraMap_injective, C_eq_zero] at hs'
    exact hs hs'
  obtain ⟨u, v, h, hu, hv, huv⟩ := exists_mul_eq_mul_pow_of_etale (L := F) (x := x)
    (y := algebraMap A D y') (by simpa using (isUnit_iff_ne_zero.2 hN).map (algebraMap k A))
    (fun h => hy (eq_zero_of_section_dvd k K hC hb ha (by
      rw [← hy', ← hτ, hb.mul_left_dvd]
      exact map_dvd φ h)))
    ⟨z', hφ (by rw [map_mul, hz', map_sub, hy', hz, ← hτ]; ring)⟩ hs0
    ((j.injective (by rw [hj, hs', hs₀j]) : algebraMap D F (algebraMap A D s') = s₀) ▸ hs₀)
  obtain ⟨u, hu⟩ := hunit u hu
  obtain ⟨v, hv⟩ := hunit v hv
  have := hC.hasEtaleSections
  obtain ⟨w, hw⟩ := HasEtaleSections.exists_pow_eq C (N := N)
    (by rintro rfl; exact hN Nat.cast_zero) (by
      simpa using (isUnit_iff_ne_zero.2 hN).map (((algebraMap V[X] C).comp Polynomial.C).comp
        (algebraMap k V))) (v / u)
  refine ⟨algebraMap C L w * j h, ?_⟩
  have huL : algebraMap C L u ≠ 0 := (u.isUnit.map _).ne_zero
  have hwL : algebraMap C L w ^ N = algebraMap C L v / algebraMap C L u := by
    rw [eq_div_iff huL, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, hw, ← Units.val_mul,
      div_mul_cancel]
  have h := congrArg j huv
  rw [map_mul, map_mul, map_pow, hjf, hj, hj, ← hu, ← hv] at h
  rw [mul_pow, hwL, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ huL]

/-- Fractions whose divisor is divisible by `N`, away from elements of `V`, are `N`-th powers. -/
theorem exists_pow_eq_of_mem_span {f : L} (hf : f ≠ 0) {s : V} (hs : s ≠ 0)
    (H : algebraMap C L (algebraMap V[X] C (.C s)) ∈ Submodule.span C (rootProducts C N f)) :
    ∃ g, g ^ N = f := by
  have := hC.isDomain
  have := hC.isIntegrallyClosed
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hN Nat.cast_zero)
  have hp := prime_section k K hC hb ha
  -- the divisor of `f` is divisible by `N` at the section
  obtain ⟨e, c, hc, hτc⟩ : ∃ (e : L) (c : C), algebraMap C L c = e ^ N * f ∧
      ¬ algebraMap V[X] C (.C b * X - .C a) ∣ c := by
    by_contra! h
    have hle : Submodule.span C (rootProducts C N f) ≤ Submodule.map (Algebra.linearMap C L)
        (Ideal.span {algebraMap V[X] C (.C b * X - .C a)}) := by
      rw [Submodule.span_le]
      rintro _ ⟨e, e', rfl, ⟨c, hc⟩, ⟨c', hc'⟩⟩
      have hd : algebraMap C L (c * c') = (e * e') ^ N := by
        rw [map_mul, hc, hc', mul_pow]
        field_simp
      obtain ⟨d, hd'⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := C) hN0
        (hd ▸ isIntegral_algebraMap)
      refine ⟨d, Ideal.mem_span_singleton.2 (hp.dvd_of_dvd_pow (n := N) ?_), hd'⟩
      rw [← IsFractionRing.injective C L (by rw [hd, map_pow, hd'] : _ = algebraMap C L (d ^ N))]
      exact (h e c hc).mul_right c'
    obtain ⟨d, hd, hds⟩ := hle H
    rw [IsFractionRing.injective C L hds, SetLike.mem_coe, Ideal.mem_span_singleton] at hd
    exact hs (eq_zero_of_section_dvd k K hC hb ha hd)
  -- on the section, it is a power of a fraction of elements of `V`
  obtain ⟨p, q, hp0, hq0, hpq⟩ := exists_section_dvd_sub k K hC hb ha hτc
  have hroot (v : V) : ∃ w : V, w ^ N = v := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap V K v) hN0
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := V) hN0
      (hz ▸ isIntegral_algebraMap)
    exact ⟨w, IsFractionRing.injective V K (by rw [map_pow, hz])⟩
  obtain ⟨p, rfl⟩ := hroot p
  obtain ⟨q, rfl⟩ := hroot q
  let i : V →+* L := (algebraMap C L).comp ((algebraMap V[X] C).comp Polynomial.C)
  have hi : Function.Injective i := (IsFractionRing.injective C L).comp
    (hC.algebraMap_injective.comp C_injective)
  have hpi : i p ≠ 0 := (map_ne_zero_iff i hi).2 (ne_zero_pow hN0.ne' hp0)
  have hqi : i q ≠ 0 := (map_ne_zero_iff i hi).2 (ne_zero_pow hN0.ne' hq0)
  have he : e ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0.ne', zero_mul, map_eq_zero_iff _ (IsFractionRing.injective C L)] at hc
    exact hτc (hc ▸ dvd_zero _)
  have hh : e * i q / i p ≠ 0 := div_ne_zero (mul_ne_zero he hqi) hpi
  have hf₂ : algebraMap C L (algebraMap V[X] C (.C (q ^ N)) * c) /
      algebraMap C L (algebraMap V[X] C (.C (p ^ N))) = f * (e * i q / i p) ^ N := by
    rw [map_mul, hc]
    change i (q ^ N) * _ / i (p ^ N) = _
    rw [map_pow, map_pow, div_pow, mul_pow]
    ring
  obtain ⟨g, hg⟩ := exists_pow_eq_div_of_mem_span k K (L := L) hC hb ha hN hp0 hpq hs
    (hf₂ ▸ Submodule.span_mono (rootProducts_subset_mul_pow f hh) H)
  exact ⟨g / (e * i q / i p), by rw [div_pow, hg, hf₂, mul_div_cancel_right₀ _ (pow_ne_zero N hh)]⟩

end StatementNotions.EtaleTube
