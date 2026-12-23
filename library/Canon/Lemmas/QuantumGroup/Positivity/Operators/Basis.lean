import Canon.Lemmas.QuantumGroup.Positivity.Operators.Crossing

/-!
# The products of crossings form a basis

An operator that is linear over the colour symmetric polynomials and maps multiples of the roots
of the layout `p` to multiples of the roots of `p'` is in exactly one way a combination, with
polynomial coefficients, of products of crossings, one for each colour preserving permutation.
In particular it lifts to the line layer.

* `QuantumGroup.PositivityRoute.Young.exists_crossingBasis`: the basis.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute.Young

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {J : Type*} [LinearOrder J]
  (c : Fin (n + 1) → J) (a : J → J → ℕ)

/-- The colour preserving permutations of the variables. -/
abbrev Preserving : Type := {u : Perm (Fin (n + 1)) // IsPreserving c u}

noncomputable instance instFintypePreserving : Fintype (Preserving c) := Fintype.ofFinite _

omit [LinearOrder J] in
/-- A combination is a sum over the colour preserving permutations. -/
theorem combination_eq_sum (P : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R) :
    combination c P = ∑ u : Preserving c, P u.1 • divDiffOfPerm R u.1 := by
  classical
  exact Finset.sum_subtype _ (by simp) fun u => P u • divDiffOfPerm R u

open scoped Classical in
/-- The part of length `L` of a combination. -/
def topPart (L : ℕ) (P : Preserving c → MvPolynomial (Fin (n + 1)) R) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  ∑ u ∈ Finset.univ.filter (fun u : Preserving c => Perm.coxeterLength n u.1 = L),
    P u • divDiffOfPerm R u.1

omit [LinearOrder J] in
/-- The coefficients of length `L` of a top part plus shorter terms are divisible by whatever
divides the values. -/
theorem dvd_of_topPart_add {L : ℕ} {P : Preserving c → MvPolynomial (Fin (n + 1)) R}
    {r : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hr : r ∈ below R c L)
    {e : MvPolynomial (Fin (n + 1)) R} (h : ∀ f, e ∣ (topPart c L P + r) f) {u : Preserving c}
    (hu : Perm.coxeterLength n u.1 = L) : e ∣ P u := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := exists_combination_of_mem_below c hr
  let P' : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R := fun v =>
    if hv : IsPreserving c v ∧ Perm.coxeterLength n v = L then P ⟨v, hv.1⟩ else Q v
  have heq : topPart c L P + combination c Q = combination c P' := by
    rw [combination_eq_sum, combination_eq_sum, topPart, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : Perm.coxeterLength n v.1 = L
    · simp [P', hv, v.2, hQ v.1 hv.ge]
    · simp [P', hv]
  have h' := dvd_coeff c (P := P') (fun f => by rw [← heq]; exact h f) u.2
  simpa [P', hu, u.2] using h'

variable {c}

/-- The roots of entries have a nonzero product. -/
theorem rootProduct_ne_zero {Z : Finset (Fin (n + 1) × Fin (n + 1))}
    (hZ : ∀ z ∈ Z, c z.1 < c z.2) : rootProduct (R := R) c a Z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun z hz => pow_ne_zero _
    (prime_X_sub_X (R := R) fun e => absurd (congrArg c e) (hZ z hz).ne).ne_zero

/-- Moving a multiplication by the roots of `p` to the left of a top part. -/
theorem topPart_mul_sub_mem_below (hc : Monotone c) {L : ℕ}
    (P : Preserving c → MvPolynomial (Fin (n + 1)) R) (e : MvPolynomial (Fin (n + 1)) R) :
    topPart c L P * LinearMap.mulLeft R e - topPart c L (fun u => P u * rename u.1 e) ∈
      below R c L := by
  classical
  rw [topPart, topPart, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun u hu => ?_
  have h : (P u • divDiffOfPerm R u.1) * LinearMap.mulLeft R e -
      (P u * rename u.1 e) • divDiffOfPerm R u.1 =
        P u • (divDiffOfPerm R u.1 * LinearMap.mulLeft R e -
            rename u.1 e • divDiffOfPerm R u.1) := by
    rw [smul_sub, smul_smul]
    rfl
  rw [h]
  refine Submodule.smul_mem _ _ ?_
  exact (Finset.mem_filter.1 hu).2 ▸ divDiffOfPerm_mul_sub_mem_below c hc u.2 e

/-- A member of a step of the filtration stays there after a multiplication. -/
theorem below_mul_mulLeft_mem (hc : Monotone c) {L : ℕ}
    {r : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hr : r ∈ below R c L)
    (e : MvPolynomial (Fin (n + 1)) R) : r * LinearMap.mulLeft R e ∈ below R c L := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨v, ⟨hv, hl⟩, rfl⟩ := hr
    rw [← sub_add_cancel (divDiffOfPerm R v * LinearMap.mulLeft R e)
      (rename v e • divDiffOfPerm R v)]
    exact add_mem (below_mono c hl.le (divDiffOfPerm_mul_sub_mem_below c hc hv e))
      (Submodule.smul_mem _ _ (divDiffOfPerm_mem_below c hv hl))
  | zero => simp
  | add r s _ _ hr hs => rw [add_mul]; exact add_mem hr hs
  | smul p r _ hr =>
    have h : (p • r) * LinearMap.mulLeft R e = p • (r * LinearMap.mulLeft R e) := rfl
    rw [h]
    exact Submodule.smul_mem _ _ hr

omit [LinearOrder J] in
/-- Every member of a step of the filtration is a top part plus shorter terms. -/
theorem exists_topPart_add {L : ℕ} {F : Module.End R (MvPolynomial (Fin (n + 1)) R)}
    (hF : F ∈ below R c (L + 1)) :
    ∃ P : Preserving c → MvPolynomial (Fin (n + 1)) R, F - topPart c L P ∈ below R c L := by
  classical
  obtain ⟨P, hP, rfl⟩ := exists_combination_of_mem_below c hF
  refine ⟨fun u => P u.1, ?_⟩
  rw [combination_eq_sum, topPart, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Preserving c => Perm.coxeterLength n u.1 = L), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun u hu => ?_
  have hne := (Finset.mem_filter.1 hu).2
  by_cases hlt : Perm.coxeterLength n u.1 < L
  · exact Submodule.smul_mem _ _ (divDiffOfPerm_mem_below c u.2 hlt)
  · rw [hP u.1 (by omega), zero_smul]
    exact zero_mem _

/-- An operator between two layouts is a sum of members of any additive family with the leading
terms of the products of crossings. -/
theorem exists_sum_of_leading (hc : Monotone c) {p p' : Perm (Fin (n + 1))}
    (Ψ : Preserving c → MvPolynomial (Fin (n + 1)) R →+ Module.End R (MvPolynomial (Fin (n + 1)) R))
    (hlin : ∀ u P, IsSymmetricLinear c (Ψ u P))
    (hdvd : ∀ u P f, rootProduct c a (entries c p') ∣ Ψ u P (rootProduct c a (entries c p) * f))
    (hlead : ∀ u P, Ψ u P - (P * rootProduct c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1 ∈
      below R c (Perm.coxeterLength n u.1))
    {F : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : IsSymmetricLinear c F)
    (hFdvd : ∀ f, rootProduct c a (entries c p') ∣ F (rootProduct c a (entries c p) * f)) :
    ∃ P : Preserving c → MvPolynomial (Fin (n + 1)) R, F = ∑ u, Ψ u (P u) := by
  classical
  suffices ∀ k F, F ∈ below R c k → IsSymmetricLinear c F →
      (∀ f, rootProduct c a (entries c p') ∣ F (rootProduct c a (entries c p) * f)) →
        ∃ P : Preserving c → MvPolynomial (Fin (n + 1)) R, F = ∑ u, Ψ u (P u) by
    refine this (Perm.coxeterLength n (Perm.longestElement n) + 1) F ?_ hF hFdvd
    obtain ⟨P, rfl⟩ := exists_eq_combination c hc hF
    rw [combination_eq_sum]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
      (divDiffOfPerm_mem_below c u.2 (Nat.lt_succ_of_le (coxeterLength_le_longestElement n _)))
  intro k
  induction k with
  | zero =>
    intro F hF _ _
    obtain ⟨P, hP, rfl⟩ := exists_combination_of_mem_below c hF
    exact ⟨0, by simp [combination, hP _ (Nat.zero_le _)]⟩
  | succ L ih =>
    intro F hF hFlin hFdvd
    obtain ⟨P, hP⟩ := exists_topPart_add hF
    set e := rootProduct (R := R) c a (entries c p) with he
    have hT : ∀ u : Preserving c, Perm.coxeterLength n u.1 = L →
        rootProduct c a (leadingSet c p p' u.1) ∣ P u := by
      intro u hu
      have hr : (F - topPart c L P) * LinearMap.mulLeft R e +
          (topPart c L P * LinearMap.mulLeft R e -
            topPart c L (fun v => P v * rename v.1 e)) ∈ below R c L :=
        add_mem (below_mul_mulLeft_mem hc hP e) (topPart_mul_sub_mem_below hc P e)
      have h := dvd_of_topPart_add (c := c) (P := fun v => P v * rename v.1 e) hr
        (e := rootProduct c a (entries c p')) (fun f => by
          simpa [sub_mul] using hFdvd f) hu
      rw [he, rename_rootProduct c a u.1 u.2, map_entries c u.1 u.2] at h
      exact rootProduct_dvd_cancel c a (fun z hz => (mem_entries.1 hz).1)
        (fun z hz => (mem_entries.1 hz).1) h
    choose Q hQ using hT
    let Q' : Preserving c → MvPolynomial (Fin (n + 1)) R := fun u =>
      if h : Perm.coxeterLength n u.1 = L then Q u h else 0
    let top := Finset.univ.filter (fun u : Preserving c => Perm.coxeterLength n u.1 = L)
    let S := ∑ u ∈ top, Ψ u (Q' u)
    have hS : F - S ∈ below R c L := by
      have h2 : topPart c L P = ∑ u ∈ top,
          (Q' u * rootProduct (R := R) c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Q', dif_pos (Finset.mem_filter.1 hu).2]
        rw [mul_comm, ← hQ u (Finset.mem_filter.1 hu).2]
      have h : F - S = (F - topPart c L P) - ∑ u ∈ top,
          (Ψ u (Q' u) -
            (Q' u * rootProduct (R := R) c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1) := by
        rw [Finset.sum_sub_distrib, ← h2]
        simp only [S]
        abel
      rw [h]
      refine sub_mem hP (Submodule.sum_mem _ fun u hu => ?_)
      exact (Finset.mem_filter.1 hu).2 ▸ hlead u _
    obtain ⟨P', hP'⟩ := ih (F - S) hS (fun s hs f => by
        simp only [S, LinearMap.sub_apply, LinearMap.sum_apply, hFlin s hs, hlin _ _ s hs,
          mul_sub, Finset.mul_sum])
      (fun f => by
        rw [LinearMap.sub_apply]
        refine dvd_sub (hFdvd f) ?_
        simp only [S, LinearMap.sum_apply]
        exact Finset.dvd_sum fun u _ => hdvd u _ f)
    refine ⟨fun u => P' u + Q' u, ?_⟩
    rw [eq_add_of_sub_eq hP']
    simp only [S, map_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    have hu' : ¬ Perm.coxeterLength n u.1 = L := by simpa [top] using hu
    simp [Q', hu']

/-- A combination of a family with the leading terms of the products of crossings that lies in a
step of the filtration has no coefficients beyond that step. -/
theorem eq_zero_of_sum_mem_below {p p' : Perm (Fin (n + 1))}
    (Ψ : Preserving c → MvPolynomial (Fin (n + 1)) R →+ Module.End R (MvPolynomial (Fin (n + 1)) R))
    (hlead : ∀ u P, Ψ u P - (P * rootProduct c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1 ∈
      below R c (Perm.coxeterLength n u.1))
    {P : Preserving c → MvPolynomial (Fin (n + 1)) R} {k : ℕ} (hP : ∑ u, Ψ u (P u) ∈ below R c k)
    {u₀ : Preserving c} (hk : k ≤ Perm.coxeterLength n u₀.1) : P u₀ = 0 := by
  classical
  by_contra hu₀
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun u : Preserving c => P u ≠ 0)
    (fun u => Perm.coxeterLength n u.1) ⟨u₀, by simpa using hu₀⟩
  set L := Perm.coxeterLength n v.1 with hL
  have hr : ∑ u, Ψ u (P u) -
      topPart c L (fun u => P u * rootProduct c a (leadingSet c p p' u.1)) ∈ below R c L := by
    rw [topPart, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun u _ => ?_
    by_cases hu : Perm.coxeterLength n u.1 = L
    · rw [if_pos hu]
      exact hu ▸ hlead u _
    · rw [if_neg hu, sub_zero]
      by_cases hP0 : P u = 0
      · simp [hP0]
      have hlt : Perm.coxeterLength n u.1 < L :=
        lt_of_le_of_ne (hmax u (by simpa using hP0)) hu
      rw [← sub_add_cancel (Ψ u (P u))
        ((P u * rootProduct (R := R) c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1)]
      exact add_mem (below_mono c hlt.le (hlead u _))
        (Submodule.smul_mem _ _ (divDiffOfPerm_mem_below c u.2 hlt))
  have h := dvd_of_topPart_add (c := c)
    (P := fun u => P u * rootProduct c a (leadingSet c p p' u.1))
    (sub_mem hr (below_mono c (hk.trans (hmax u₀ (by simpa using hu₀))) hP)) (e := 0)
    (fun f => by simp) (u := v) rfl
  rcases mul_eq_zero.1 (zero_dvd_iff.1 h) with h0 | h0
  · exact (Finset.mem_filter.1 hv).2 h0
  · exact rootProduct_ne_zero a
      (fun z hz => (mem_entries.1 (Finset.mem_sdiff.1 hz).1).1) h0

/-- A family with the leading terms of the products of crossings is independent. -/
theorem eq_zero_of_sum_eq_zero {p p' : Perm (Fin (n + 1))}
    (Ψ : Preserving c → MvPolynomial (Fin (n + 1)) R →+ Module.End R (MvPolynomial (Fin (n + 1)) R))
    (hlead : ∀ u P, Ψ u P - (P * rootProduct c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1 ∈
      below R c (Perm.coxeterLength n u.1))
    {P : Preserving c → MvPolynomial (Fin (n + 1)) R} (hP : ∑ u, Ψ u (P u) = 0) : P = 0 :=
  funext fun _ => eq_zero_of_sum_mem_below a Ψ hlead (k := 0) (hP ▸ zero_mem _) (Nat.zero_le _)

/-- The products of crossings form a basis over the polynomials of the operators between two
layouts. -/
theorem exists_crossingBasis (hc : Monotone c) {p p' : Perm (Fin (n + 1))}
    (hp : IsLayout c p) (hp' : IsLayout c p') :
    ∃ ψ : Preserving c → Module.End R (MvPolynomial (Fin (n + 1)) R),
      (∀ u, Lifts {s : MvPolynomial (Fin (n + 1)) R | IsColourSymmetric c s}
          (lineProduct c a (entries c p)) (lineProduct c a (entries c p')) (ψ u) ∧
        ShiftsDegree (ψ u) (crossingShift c a p p' u.1)) ∧
      (∀ F, IsSymmetricLinear c F →
        (∀ f, rootProduct c a (entries c p') ∣ F (rootProduct c a (entries c p) * f)) →
          ∃ P : Preserving c → MvPolynomial (Fin (n + 1)) R, F = ∑ u, P u • ψ u) ∧
      ∀ P : Preserving c → MvPolynomial (Fin (n + 1)) R, ∑ u, P u • ψ u = 0 → P = 0 := by
  classical
  choose ψ hψ hdeg hlead using fun u : Preserving c =>
    exists_crossingProduct (R := R) a hc hp hp' u.2
  let Ψ : Preserving c → MvPolynomial (Fin (n + 1)) R →+
      Module.End R (MvPolynomial (Fin (n + 1)) R) := fun u =>
    ((LinearMap.id : MvPolynomial (Fin (n + 1)) R →ₗ[MvPolynomial (Fin (n + 1)) R] _).smulRight
      (ψ u)).toAddMonoidHom
  have hΨ : ∀ u P, Ψ u P - (P * rootProduct c a (leadingSet c p p' u.1)) • divDiffOfPerm R u.1 ∈
      below R c (Perm.coxeterLength n u.1) := fun u P => by
    have h := Submodule.smul_mem _ P (hlead u)
    rwa [smul_sub, smul_smul] at h
  refine ⟨ψ, fun u => ⟨hψ u, hdeg u⟩, fun F hF hdvd => ?_, fun P hP => ?_⟩
  · exact exists_sum_of_leading a hc Ψ (fun u P s hs f => by
        simp [Ψ, (hψ u).linear hs, mul_left_comm])
      (fun u P f => by
        have h := (hψ u).dvd f
        rw [coeff_zero_lineProduct, coeff_zero_lineProduct] at h
        simpa [Ψ] using Dvd.dvd.mul_left h P) hΨ hF hdvd
  · exact eq_zero_of_sum_eq_zero a Ψ hΨ hP

end QuantumGroup.PositivityRoute.Young

end
