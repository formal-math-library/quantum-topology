import Canon.RingTheory.NilHecke.Schubert.Leaves
import Canon.Lemmas.Soergel.Demazure

/-!
# Operators linear over the invariants of a Young subgroup

Let `c` be a monotone colouring of the variables `X 0, …, X n` over a domain.  A polynomial is
colour symmetric when it is fixed by every permutation of the variables that preserves `c`.  The
Schubert polynomials of the colour preserving permutations span the polynomials over the colour
symmetric ones, and every operator linear over the colour symmetric polynomials is in exactly one
way a combination, with polynomial coefficients, of the divided differences `∂_u` of these
permutations.  The combinations of the `∂_u` with `ℓ u < k` are the `k`-th step of a filtration,
in which `∂_u (P g) ≡ (u P) ∂_u g`.

* `QuantumGroup.PositivityRoute.Young.IsPreserving`: the colour preserving permutations.
* `QuantumGroup.PositivityRoute.Young.below`: the filtration.
* `QuantumGroup.PositivityRoute.Young.exists_eq_sum`: every linear operator is a combination.
* `QuantumGroup.PositivityRoute.Young.dvd_coeff`: the coefficients of an operator with values in
  the multiples of `e` are multiples of `e`.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute.Young

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {J : Type*} [PartialOrder J]
  (c : Fin (n + 1) → J)

/-- The permutation preserves the colours. -/
def IsPreserving (u : Perm (Fin (n + 1))) : Prop := ∀ x, c (u x) = c x

/-- The polynomial is fixed by every colour preserving permutation of the variables. -/
def IsColourSymmetric (f : MvPolynomial (Fin (n + 1)) R) : Prop :=
  ∀ u : Perm (Fin (n + 1)), IsPreserving c u → rename u f = f

omit [PartialOrder J] in
theorem isPreserving_coxeterGen_iff (i : Fin n) :
    IsPreserving c (Perm.coxeterGen n i) ↔ c i.castSucc = c i.succ := by
  rw [Perm.coxeterGen]
  refine ⟨fun h => ?_, fun h x => ?_⟩
  · have h' := h i.castSucc
    rwa [swap_apply_left, eq_comm] at h'
  · rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl

variable {c} in
omit [PartialOrder J] in
theorem IsPreserving.mul {u v : Perm (Fin (n + 1))} (hu : IsPreserving c u)
    (hv : IsPreserving c v) : IsPreserving c (u * v) := fun x => (hu (v x)).trans (hv x)

/-- A colour preserving permutation other than the identity has a colour preserving descent. -/
theorem exists_preserving_descent (hc : Monotone c) {u : Perm (Fin (n + 1))}
    (hu : IsPreserving c u) (h1 : u ≠ 1) :
    ∃ i : Fin n, c i.castSucc = c i.succ ∧
      Perm.coxeterLength n (Perm.coxeterGen n i * u) + 1 = Perm.coxeterLength n u ∧
      IsPreserving c (Perm.coxeterGen n i * u) := by
  obtain ⟨i, hi⟩ := exists_descent n u h1
  have hcol : ∀ x, c (u⁻¹ x) = c x := fun x => by
    conv_rhs => rw [← apply_inv_apply n u x]
    rw [hu]
  have he : c i.castSucc = c i.succ :=
    le_antisymm (hc (Fin.castSucc_lt_succ (i := i)).le)
      (by have h := hc hi.le; rwa [hcol, hcol] at h)
  refine ⟨i, he, ?_, ((isPreserving_coxeterGen_iff c i).2 he).mul hu⟩
  have h := inversionCount_coxeterGen_mul_of_gt n i u hi
  rw [hLenInv n, hLenInv n]
  omega

/-- Induction on the colour preserving permutations along ascents. -/
theorem preserving_induction (hc : Monotone c) {P : Perm (Fin (n + 1)) → Prop} (h1 : P 1)
    (hs : ∀ (i : Fin n) (u : Perm (Fin (n + 1))), c i.castSucc = c i.succ → IsPreserving c u →
      Perm.coxeterLength n (Perm.coxeterGen n i * u) = Perm.coxeterLength n u + 1 → P u →
        P (Perm.coxeterGen n i * u))
    (u : Perm (Fin (n + 1))) (hu : IsPreserving c u) : P u := by
  induction hk : Perm.coxeterLength n u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    by_cases hu1 : u = 1
    · exact hu1 ▸ h1
    obtain ⟨i, he, hl, hp⟩ := exists_preserving_descent c hc hu hu1
    have h := hs i _ he hp (by rw [coxeterGen_mul_coxeterGen_mul]; omega) (ih _ (by omega) _ hp rfl)
    rwa [coxeterGen_mul_coxeterGen_mul] at h

/-- A divided difference after the divided difference of a permutation. -/
theorem divDiff_mul_divDiffOfPerm (i : Fin n) (u : Perm (Fin (n + 1))) :
    divDiff R i * divDiffOfPerm R u =
      if Perm.coxeterLength n (Perm.coxeterGen n i * u) = Perm.coxeterLength n u + 1
      then divDiffOfPerm R (Perm.coxeterGen n i * u) else 0 := by
  rw [← divDiffOfPerm_coxeterGen R n i, (leaves R n).mul, coxeterLength_coxeterGen, add_comm 1]

/-- The divided difference is the Demazure operator of the two variables. -/
theorem divDiff_eq_demazure (i : Fin n) (f : MvPolynomial (Fin (n + 1)) R) :
    divDiff R i f = Soergel.demazure i.castSucc i.succ f :=
  divDiff_eq R n i f _ (Soergel.demazure_spec i.castSucc i.succ f)

/-- The Leibniz rule of a divided difference. -/
theorem divDiff_mul (i : Fin n) (f g : MvPolynomial (Fin (n + 1)) R) :
    divDiff R i (f * g) =
      divDiff R i f * g + rename (Perm.coxeterGen n i) f * divDiff R i g := by
  simp only [divDiff_eq_demazure, Perm.coxeterGen_eq_swap]
  exact Soergel.demazure_mul (Fin.castSucc_lt_succ (i := i)).ne f g

/-- The operators of the colour preserving permutations are linear over the colour symmetric
polynomials. -/
theorem divDiffOfPerm_mul_of_symmetric (hc : Monotone c) {u : Perm (Fin (n + 1))}
    (hu : IsPreserving c u) {s : MvPolynomial (Fin (n + 1)) R} (hs : IsColourSymmetric c s)
    (f : MvPolynomial (Fin (n + 1)) R) :
    divDiffOfPerm R u (s * f) = s * divDiffOfPerm R u f := by
  refine preserving_induction c hc (P := fun u => ∀ f, divDiffOfPerm R u (s * f) =
    s * divDiffOfPerm R u f) (fun f => ?_) (fun i u he _ hl ih f => ?_) u hu f
  · simp [divDiffOfPerm_one]
  ·
    have h := divDiff_mul_divDiffOfPerm (R := R) i u
    rw [if_pos hl] at h
    have hsi := hs _ ((isPreserving_coxeterGen_iff c i).2 he)
    have hsi0 : divDiff R i s = 0 := divDiff_eq R n i s 0 (by rw [mul_zero, hsi, sub_self])
    rw [← h, Module.End.mul_apply, Module.End.mul_apply, ih, divDiff_mul, hsi0, hsi, zero_mul,
      zero_add]

/-- The value of `∂_u` at the Schubert polynomial of `v` for `ℓ v ≤ ℓ u`. -/
theorem divDiffOfPerm_schubert_of_le (u v : Perm (Fin (n + 1)))
    (h : Perm.coxeterLength n v ≤ Perm.coxeterLength n u) :
    divDiffOfPerm R u (schubertPolynomial R v) = if v = u then 1 else 0 :=
  divDiffOfPerm_schubertPolynomial_of_le R n (leaves R n).trans (leaves R n).top (hLenZero n) u v h

/-- A polynomial killed by the colour preserving divided differences is colour symmetric. -/
theorem isColourSymmetric_of_divDiff_eq_zero (hc : Monotone c)
    {f : MvPolynomial (Fin (n + 1)) R}
    (hf : ∀ i : Fin n, c i.castSucc = c i.succ → divDiff R i f = 0) : IsColourSymmetric c f := by
  refine preserving_induction c hc ?_ fun i u he _ _ ih => ?_
  · simp
  ·
    have h := mul_divDiff_eq_sub_rename R i f
    rw [hf i he, mul_zero] at h
    rw [Perm.coe_mul, ← rename_rename, ih, Perm.coxeterGen_eq_swap]
    exact (sub_eq_zero.1 h.symm).symm

/-- An operator linear over the colour symmetric polynomials. -/
def IsSymmetricLinear (F : Module.End R (MvPolynomial (Fin (n + 1)) R)) : Prop :=
  ∀ s, IsColourSymmetric c s → ∀ f, F (s * f) = s * F f

variable {c} in
/-- A linear operator that vanishes on the Schubert polynomials of the colour preserving
permutations vanishes. -/
theorem IsSymmetricLinear.eq_zero (hc : Monotone c)
    {F : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : IsSymmetricLinear c F)
    (h0 : ∀ u, IsPreserving c u → F (schubertPolynomial R u) = 0) : F = 0 := by
  classical
  suffices ∀ (k : ℕ) (f : MvPolynomial (Fin (n + 1)) R), (∀ u, IsPreserving c u →
      k ≤ Perm.coxeterLength n u → divDiffOfPerm R u f = 0) → F f = 0 from
    LinearMap.ext fun f => this (Perm.coxeterLength n (Perm.longestElement n) + 1) f
      fun u _ hu => absurd hu (by have := coxeterLength_le_longestElement n u; omega)
  intro k
  induction k with
  | zero =>
    intro f hf
    have h := hf 1 (fun _ => rfl) (Nat.zero_le _)
    rw [divDiffOfPerm_one, Module.End.one_apply] at h
    rw [h, map_zero]
  | succ k ih =>
    intro f hf
    set S := Finset.univ.filter fun u => IsPreserving c u ∧ Perm.coxeterLength n u = k with hS
    have hmem : ∀ u, u ∈ S ↔ IsPreserving c u ∧ Perm.coxeterLength n u = k := by simp [hS]
    have hsym : ∀ u ∈ S, IsColourSymmetric c (divDiffOfPerm R u f) := by
      intro u hu
      obtain ⟨hu, hl⟩ := (hmem u).1 hu
      refine isColourSymmetric_of_divDiff_eq_zero c hc fun i he => ?_
      rw [← Module.End.mul_apply, divDiff_mul_divDiffOfPerm]
      split_ifs with h
      · exact hf _ (((isPreserving_coxeterGen_iff c i).2 he).mul hu) (by omega)
      · rfl
    have hrest : F (f - ∑ u ∈ S, divDiffOfPerm R u f * schubertPolynomial R u) = 0 := by
      refine ih _ fun v hv hvl => ?_
      rw [map_sub, map_sum, Finset.sum_congr rfl (g := fun u =>
        if u = v then divDiffOfPerm R u f else 0) fun u hu => ?_, Finset.sum_ite_eq']
      · by_cases hk : v ∈ S
        · rw [if_pos hk, sub_self]
        · rw [if_neg hk, sub_zero]
          exact hf v hv (lt_of_le_of_ne hvl fun h => hk ((hmem v).2 ⟨hv, h.symm⟩))
      · rw [divDiffOfPerm_mul_of_symmetric c hc hv (hsym u hu), divDiffOfPerm_schubert_of_le v u
          (by rw [((hmem u).1 hu).2]; exact hvl)]
        split_ifs <;> simp
    have hsum : ∀ u ∈ S, F (divDiffOfPerm R u f * schubertPolynomial R u) = 0 := fun u hu => by
      rw [hF _ (hsym u hu), h0 u ((hmem u).1 hu).1, mul_zero]
    rwa [map_sub, map_sum, Finset.sum_eq_zero hsum, sub_zero] at hrest

open scoped Classical in
/-- The combination of the divided differences of the colour preserving permutations with the
polynomial coefficients `P`. -/
def combination (P : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R) :
    Module.End R (MvPolynomial (Fin (n + 1)) R) :=
  ∑ u ∈ Finset.univ.filter (IsPreserving c), P u • divDiffOfPerm R u

theorem combination_isSymmetricLinear (hc : Monotone c)
    (P : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R) :
    IsSymmetricLinear c (combination c P) := by
  classical
  intro s hs f
  simp only [combination, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [divDiffOfPerm_mul_of_symmetric c hc (Finset.mem_filter.1 hu).2 hs, mul_left_comm]

omit [PartialOrder J] in
/-- The value of a combination at the Schubert polynomial of `v` is the coefficient of `v` plus
the contribution of the shorter permutations. -/
theorem combination_schubert [DecidablePred (IsPreserving c)]
    (P : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R)
    {v : Perm (Fin (n + 1))} (hv : IsPreserving c v) :
    combination c P (schubertPolynomial R v) = P v +
      ∑ u ∈ Finset.univ.filter
          (fun u => IsPreserving c u ∧ Perm.coxeterLength n u < Perm.coxeterLength n v),
        P u * divDiffOfPerm R u (schubertPolynomial R v) := by
  classical
  rw [combination, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun u => Perm.coxeterLength n u < Perm.coxeterLength n v)]
  refine (add_comm _ _).trans ?_
  congr 1
  · rw [Finset.sum_eq_single v]
    · rw [divDiffOfPerm_schubert_of_le v v le_rfl, if_pos rfl, mul_one]
    · intro u hu hne
      rw [divDiffOfPerm_schubert_of_le u v (not_lt.1 (Finset.mem_filter.1 hu).2),
        if_neg (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (by simp [hv]) h
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp

/-- Every operator linear over the colour symmetric polynomials is a combination. -/
theorem exists_eq_combination (hc : Monotone c)
    {F : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : IsSymmetricLinear c F) :
    ∃ P, F = combination c P := by
  classical
  suffices ∀ k, ∃ P, ∀ v, IsPreserving c v → Perm.coxeterLength n v < k →
      combination c P (schubertPolynomial R v) = F (schubertPolynomial R v) by
    obtain ⟨P, hP⟩ := this (Perm.coxeterLength n (Perm.longestElement n) + 1)
    refine ⟨P, sub_eq_zero.1 (IsSymmetricLinear.eq_zero hc (c := c) (fun s hs f => ?_) fun v hv =>
      ?_)⟩
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, hF s hs,
        combination_isSymmetricLinear c hc P s hs, mul_sub]
    · rw [LinearMap.sub_apply, hP v hv (by have := coxeterLength_le_longestElement n v; omega),
        sub_self]
  intro k
  induction k with
  | zero => exact ⟨0, fun v _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    let Q : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R := fun v =>
      if Perm.coxeterLength n v = k then
        F (schubertPolynomial R v) - (combination c P (schubertPolynomial R v) - P v)
      else P v
    refine ⟨Q, fun v hv hl => ?_⟩
    have key : combination c Q (schubertPolynomial R v) - Q v =
        combination c P (schubertPolynomial R v) - P v := by
      rw [combination_schubert c Q hv, combination_schubert c P hv, add_sub_cancel_left,
        add_sub_cancel_left]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := (Finset.mem_filter.1 hu).2.2
      simp only [Q]
      rw [if_neg (by omega)]
    rw [eq_add_of_sub_eq key]
    simp only [Q]
    split_ifs with h
    · ring
    · rw [sub_add_cancel]
      exact hP v hv (by omega)

omit [PartialOrder J] in
/-- The coefficients of an operator whose values are multiples of `e` are multiples of `e`. -/
theorem dvd_coeff {e : MvPolynomial (Fin (n + 1)) R}
    {P : Perm (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) R}
    (h : ∀ f, e ∣ combination c P f) {v : Perm (Fin (n + 1))} (hv : IsPreserving c v) :
    e ∣ P v := by
  classical
  induction hk : Perm.coxeterLength n v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have h' := h (schubertPolynomial R v)
    rw [combination_schubert c P hv] at h'
    refine (dvd_add_left (Finset.dvd_sum fun u hu => ?_)).1 h'
    exact Dvd.dvd.mul_right
      (ih _ (hk ▸ (Finset.mem_filter.1 hu).2.2) (Finset.mem_filter.1 hu).2.1 rfl) _

variable (R) in
/-- The combinations of the divided differences of the colour preserving permutations of length
less than `k`. -/
def below (k : ℕ) :
    Submodule (MvPolynomial (Fin (n + 1)) R) (Module.End R (MvPolynomial (Fin (n + 1)) R)) :=
  Submodule.span _ (divDiffOfPerm R '' {u | IsPreserving c u ∧ Perm.coxeterLength n u < k})

omit [PartialOrder J] in
theorem below_mono {k l : ℕ} (h : k ≤ l) : below R c k ≤ below R c l :=
  Submodule.span_mono (Set.image_mono fun _ hu => ⟨hu.1, lt_of_lt_of_le hu.2 h⟩)

omit [PartialOrder J] in
theorem divDiffOfPerm_mem_below {u : Perm (Fin (n + 1))} (hu : IsPreserving c u) {k : ℕ}
    (h : Perm.coxeterLength n u < k) : divDiffOfPerm R u ∈ below R c k :=
  Submodule.subset_span ⟨u, ⟨hu, h⟩, rfl⟩

omit [PartialOrder J] in
/-- A member of the filtration is the combination of coefficients supported below `k`. -/
theorem exists_combination_of_mem_below {k : ℕ}
    {F : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : F ∈ below R c k) :
    ∃ P, (∀ u, k ≤ Perm.coxeterLength n u → P u = 0) ∧ F = combination c P := by
  classical
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨v, ⟨hv, hvk⟩, rfl⟩ := hF
    refine ⟨Pi.single v 1, fun u hu => Pi.single_eq_of_ne (by rintro rfl; omega) _, ?_⟩
    rw [combination, Finset.sum_eq_single v]
    · rw [Pi.single_eq_same, one_smul]
    · intro u _ hne
      rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro h
      exact absurd (by simp [hv]) h
  | zero => exact ⟨0, fun _ _ => rfl, by simp [combination]⟩
  | add F G _ _ hF hG =>
    obtain ⟨P, hP, rfl⟩ := hF
    obtain ⟨Q, hQ, rfl⟩ := hG
    exact ⟨P + Q, fun u hu => by simp [hP u hu, hQ u hu],
      by simp [combination, add_smul, Finset.sum_add_distrib]⟩
  | smul a F _ hF =>
    obtain ⟨P, hP, rfl⟩ := hF
    exact ⟨a • P, fun u hu => by simp [hP u hu], by simp [combination, Finset.smul_sum, smul_smul]⟩

omit [PartialOrder J] in
/-- A colour preserving divided difference after a member of the filtration is a member of the
next step. -/
theorem divDiff_mul_mem_below {i : Fin n} (he : c i.castSucc = c i.succ) {k : ℕ}
    {F : Module.End R (MvPolynomial (Fin (n + 1)) R)} (hF : F ∈ below R c k) :
    divDiff R i * F ∈ below R c (k + 1) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨v, ⟨hv, hvk⟩, rfl⟩ := hF
    rw [divDiff_mul_divDiffOfPerm]
    split_ifs with h
    · exact divDiffOfPerm_mem_below c (((isPreserving_coxeterGen_iff c i).2 he).mul hv) (by omega)
    · exact zero_mem _
  | zero => simp
  | add F G _ _ hF hG => rw [mul_add]; exact add_mem hF hG
  | smul a F hF' hF =>
    have h : divDiff R i * (a • F) =
        rename (Perm.coxeterGen n i) a • (divDiff R i * F) + divDiff R i a • F := by
      refine LinearMap.ext fun f => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      rw [divDiff_mul]
      exact add_comm _ _
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ hF)
      (Submodule.smul_mem _ _ (below_mono c (Nat.le_succ k) hF'))

/-- The commutation of `∂_u` past a multiplication in the associated graded. -/
theorem divDiffOfPerm_mul_sub_mem_below (hc : Monotone c) {u : Perm (Fin (n + 1))}
    (hu : IsPreserving c u) (p : MvPolynomial (Fin (n + 1)) R) :
    divDiffOfPerm R u * LinearMap.mulLeft R p - rename u p • divDiffOfPerm R u ∈
      below R c (Perm.coxeterLength n u) := by
  refine preserving_induction c hc (P := fun u => divDiffOfPerm R u * LinearMap.mulLeft R p -
    rename u p • divDiffOfPerm R u ∈ below R c (Perm.coxeterLength n u)) ?_
    (fun i u he hu hl ih => ?_) u hu
  · convert zero_mem (below R c (Perm.coxeterLength n 1)) using 1
    refine LinearMap.ext fun f => ?_
    simp [divDiffOfPerm_one]
  ·
    have hD := divDiff_mul_divDiffOfPerm (R := R) i u
    rw [if_pos hl] at hD
    have h : divDiffOfPerm R (Perm.coxeterGen n i * u) * LinearMap.mulLeft R p -
          rename (⇑(Perm.coxeterGen n i * u)) p • divDiffOfPerm R (Perm.coxeterGen n i * u) =
        divDiff R i * (divDiffOfPerm R u * LinearMap.mulLeft R p -
          rename u p • divDiffOfPerm R u) + divDiff R i (rename u p) • divDiffOfPerm R u := by
      refine LinearMap.ext fun f => ?_
      rw [← hD, Perm.coe_mul]
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.add_apply, LinearMap.mulLeft_apply, smul_eq_mul, map_sub]
      rw [divDiff_mul, rename_rename]
      ring
    rw [h, hl]
    exact add_mem (divDiff_mul_mem_below c he ih)
      (Submodule.smul_mem _ _ (divDiffOfPerm_mem_below c hu (Nat.lt_succ_self _)))

end QuantumGroup.PositivityRoute.Young

end
