/-
A homogeneous map into a single tower that is not zero is onto.
-/
import Canon.Lemmas.NegativeDefiniteFilling.TowerMap
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Maps into a single tower

Over a field, when `HF^∞` is a copy of the Laurent polynomials, any two homogeneous classes differ
by a scalar and a power of `U` once one of them is not zero.  So a homogeneous map given by
coefficients into such a tower is onto as soon as some cycle is not sent to a boundary.  This is
how the map of a negative definite cobordism between rational homology spheres is seen to be onto.

## Main results

* `FloerAnalysis.GradedTower.exists_pow_smul_eq`: comparison of two homogeneous classes.
* `FloerAnalysis.GradedTower.IsTowerMap.onto_of_ne_zero`: non-zero implies onto.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

open FlavourLevels PolynomialHomology

variable {K : Type*} [Field K] {G G' : Type*} [Finite G']

omit [Finite G'] in
/-- A power of `U` lowers the degree by twice its exponent. -/
theorem pow_smul_mem_infinityPiece [Finite G] {c : G → G → ℤ → K} {M : G → ℤ}
    (H : IsGradedBy c M) {k : ℤ} {h : (levelHomology c Flavour.infinity.levels)} (hh : h ∈ levelInfinityPiece c M k) (i : ℕ) :
    (X : K[X]) ^ i • h ∈ levelInfinityPiece c M (k - 2 * i) := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    have := X_smul_mem_piece H Flavour.infinity ih
    rw [show k - 2 * ((i + 1 : ℕ) : ℤ) = k - 2 * (i : ℤ) - 2 by push_cast; ring, pow_succ',
      mul_smul]
    exact this

omit [Finite G'] in
/-- **Two homogeneous classes of a single tower** differ by a scalar and a power of `U`. -/
theorem exists_pow_smul_eq [Finite G] {c : G → G → ℤ → K} {M : G → ℤ} (H : IsGradedBy c M)
    (e : (levelHomology c Flavour.infinity.levels) ≃ₗ[K[X]] K[T;T⁻¹]) {k k' : ℤ} {h h' : (levelHomology c Flavour.infinity.levels)}
    (hh : h ∈ levelInfinityPiece c M k) (hh' : h' ∈ levelInfinityPiece c M k') (hne : h ≠ 0) :
    ∃ (i j : ℕ) (b : K), (X : K[X]) ^ i • h' = C b • (X : K[X]) ^ j • h := by
  classical
  by_cases h0 : h' = 0
  · exact ⟨0, 0, 0, by simp [h0]⟩
  obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow (e h')
  obtain ⟨m, Q, hQ⟩ := LaurentPolynomial.exists_T_pow (e h)
  have heq : (X ^ n * Q) • h' = (X ^ m * P) • h := e.injective <| by
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
      LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
      map_mul, map_mul, hP, hQ, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow]
    ring
  have hA : X ^ n * Q ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) fun hQ0 => hne <| by
    rw [hQ0, map_zero] at hQ
    exact e.map_eq_zero_iff.1
      ((mul_eq_zero.1 hQ.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero)
  set A := X ^ n * Q
  set B := X ^ m * P
  obtain ⟨i, hi⟩ : ∃ i, A.coeff i ≠ 0 := by
    by_contra hc
    exact hA (Polynomial.ext fun i => by simpa using not_exists_not.1 hc i)
  have hint : DirectSum.IsInternal (levelInfinityPiece c M) := isInternal_piece H Flavour.infinity
  let dec := hint.chooseDecomposition
  let π : (levelHomology c Flavour.infinity.levels) →+ (levelHomology c Flavour.infinity.levels) :=
    (AddSubgroup.subtype _).comp
      ((DFinsupp.evalAddMonoidHom (β := fun l => ↥(levelInfinityPiece c M l)) (k' - 2 * (i : ℤ))).comp
        (DirectSum.decomposeAddEquiv (levelInfinityPiece c M)).toAddMonoidHom)
  have hsame : ∀ {x}, x ∈ levelInfinityPiece c M (k' - 2 * (i : ℤ)) → π x = x := fun hx =>
    DirectSum.decompose_of_mem_same _ hx
  have hother : ∀ {l x}, x ∈ levelInfinityPiece c M l → l ≠ k' - 2 * (i : ℤ) → π x = 0 := fun hx hl =>
    DirectSum.decompose_of_mem_ne _ hx hl
  have hterm : ∀ (S : K[X]) (l : ℤ) (g : (levelHomology c Flavour.infinity.levels)), g ∈ levelInfinityPiece c M l →
      π (S • g) = ∑ j ∈ S.support, π (C (S.coeff j) • (X : K[X]) ^ j • g) := by
    intro S l g _
    conv_lhs => rw [S.as_sum_support, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← C_mul_X_pow_eq_monomial, mul_smul]
  have hmem : ∀ (r : K) {l : ℤ} {g : (levelHomology c Flavour.infinity.levels)}, g ∈ levelInfinityPiece c M l → ∀ j : ℕ,
      C r • (X : K[X]) ^ j • g ∈ levelInfinityPiece c M (l - 2 * j) := fun r _ _ hg j =>
    C_smul_mem_piece (H.commute Flavour.infinity) r (pow_smul_mem_infinityPiece H hg j)
  have hleft : π (A • h') = C (A.coeff i) • (X : K[X]) ^ i • h' := by
    rw [hterm A k' h' hh', Finset.sum_eq_single i]
    · exact hsame (hmem _ hh' i)
    · exact fun j _ hj => hother (hmem _ hh' j) (by omega)
    · exact fun hn => absurd (Polynomial.mem_support_iff.2 hi) hn
  have hcx : C (A.coeff i) • (X : K[X]) ^ i • h' ≠ 0 := fun hc => h0 <| e.map_eq_zero_iff.1 <| by
    have := congrArg e hc
    rw [map_smul, map_smul, map_zero, smul_smul, Algebra.smul_def,
      LaurentPolynomial.algebraMap_eq_toLaurent, mul_eq_zero, Polynomial.toLaurent_eq_zero] at this
    exact this.resolve_left (mul_ne_zero (C_ne_zero.2 hi) (pow_ne_zero _ X_ne_zero))
  obtain ⟨j, hj, hjne⟩ : ∃ j ∈ B.support, π (C (B.coeff j) • (X : K[X]) ^ j • h) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← hterm B k h hh, ← heq, hleft])
  have hjk : k - 2 * (j : ℤ) = k' - 2 * (i : ℤ) := by
    by_contra hl
    exact hjne (hother (hmem _ hh j) hl)
  have hright : π (B • h) = C (B.coeff j) • (X : K[X]) ^ j • h := by
    rw [hterm B k h hh, Finset.sum_eq_single j]
    · exact hsame (hjk ▸ hmem _ hh j)
    · exact fun l _ hl => hother (hmem _ hh l) (by omega)
    · exact fun hn => absurd hj hn
  refine ⟨i, j, (A.coeff i)⁻¹ * B.coeff j, ?_⟩
  have key : C (A.coeff i) • (X : K[X]) ^ i • h' = C (B.coeff j) • (X : K[X]) ^ j • h := by
    rw [← hleft, ← hright, heq]
  rw [map_mul, mul_smul (C (A.coeff i)⁻¹), ← key, smul_smul (C (A.coeff i)⁻¹), ← map_mul,
    inv_mul_cancel₀ hi, map_one, one_smul]

open Classical in
/-- The shift of the levels by `e`, which discards what leaves the levels `L'`. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, (⟨(p.2 : ℤ) + e, h⟩ : L')) (1 : R) else 0

open Classical in
/-- The coefficients of a shifted chain. -/
private theorem levelShift_apply {G : Type*} (e : ℤ) (L L' : Set ℤ) (v : G × L →₀ K) (x : G)
    (i : L') : levelShift K G e L L' v (x, i) =
      if h : (i : ℤ) - e ∈ L then v (x, (⟨(i : ℤ) - e, h⟩ : L)) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [(levelShift K G e L L').map_add, Finsupp.add_apply, ha, hb]
    split_ifs <;> simp
  | single p r =>
    obtain ⟨y, j⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hxy : y = x ∧ (j : ℤ) + e = i
    · obtain ⟨rfl, hi⟩ := hxy
      have h1 : (j : ℤ) + e ∈ L' := by rw [hi]; exact i.2
      have h2 : (i : ℤ) - e ∈ L := by rw [← hi, add_sub_cancel_right]; exact j.2
      have e1 : (⟨(j : ℤ) + e, h1⟩ : L') = i := Subtype.ext hi
      have e2 : (⟨(i : ℤ) - e, h2⟩ : L) = j := Subtype.ext (show (i : ℤ) - e = j by omega)
      rw [dif_pos h1, dif_pos h2, e1, e2, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
    · have hl : ∀ h1 : (j : ℤ) + e ∈ L',
          Finsupp.single (y, (⟨(j : ℤ) + e, h1⟩ : L')) (1 : K) (x, i) = 0 := by
        intro h1
        rw [Finsupp.single_apply]
        refine if_neg fun h => ?_
        obtain ⟨h3, h4⟩ := Prod.mk.inj h
        exact hxy ⟨h3, congrArg Subtype.val h4⟩
      have hr : ∀ h2 : (i : ℤ) - e ∈ L,
          Finsupp.single (y, j) r (x, (⟨(i : ℤ) - e, h2⟩ : L)) = 0 := by
        intro h2
        rw [Finsupp.single_apply]
        refine if_neg fun h => ?_
        obtain ⟨h3, h4⟩ := Prod.mk.inj h
        have h5 : (j : ℤ) = i - e := congrArg Subtype.val h4
        exact hxy ⟨h3, by omega⟩
      split_ifs <;> simp only [hl, hr, mul_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- On the infinity complex `U` is the shift by `-1`. -/
private theorem lowerLevel_eq {G : Type*} : lowerLevel K G Flavour.infinity.levels =
    levelShift K G (-1) Flavour.infinity.levels Flavour.infinity.levels := by
  refine Finsupp.lhom_ext fun p r => ?_
  obtain ⟨x, i⟩ := p
  have hs : levelShift K G (-1) Flavour.infinity.levels Flavour.infinity.levels
      (Finsupp.single (x, i) r) = Finsupp.single (x, ⟨(i : ℤ) + -1, trivial⟩) r := by
    simp only [levelShift, Finsupp.linearCombination_single]
    rw [dif_pos (show (i : ℤ) + -1 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
      smul_eq_mul, mul_one]
  rw [hs]
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_pos (show (i : ℤ) - 1 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
    smul_eq_mul, mul_one]
  all_goals
    exact congrArg (fun l : Flavour.infinity.levels => Finsupp.single (x, l) r)
      (Subtype.ext (show (i : ℤ) - 1 = i + -1 by ring))

/-- The shift of the infinity complex by `e` after the shift by `e'` is the shift by `e' + e`. -/
theorem infinityShift_infinityShift {G : Type*} (e e' : ℤ)
    (v : G × Flavour.infinity.levels →₀ K) :
    levelShift K G e Flavour.infinity.levels Flavour.infinity.levels
      (levelShift K G e' Flavour.infinity.levels Flavour.infinity.levels v) =
      levelShift K G (e' + e) Flavour.infinity.levels Flavour.infinity.levels v := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  rw [levelShift_apply, dif_pos (show (i : ℤ) - e ∈ Flavour.infinity.levels from trivial),
    levelShift_apply, dif_pos (show (i : ℤ) - e - e' ∈ Flavour.infinity.levels from trivial),
    levelShift_apply, dif_pos (show (i : ℤ) - (e' + e) ∈ Flavour.infinity.levels from trivial)]
  exact congrArg (fun l => v (x, l)) (Subtype.ext (show (i : ℤ) - e - e' = i - (e' + e) by ring))

/-- A power of `U` on the infinity complex is a shift down, and the shift up undoes it. -/
theorem infinityShift_pow {G : Type*} (n : ℕ) (v : G × Flavour.infinity.levels →₀ K) :
    levelShift K G n Flavour.infinity.levels Flavour.infinity.levels
      ((lowerLevel K G Flavour.infinity.levels ^ n) v) = v := by
  have hp : ∀ n : ℕ, (lowerLevel K G Flavour.infinity.levels ^ n) v =
      levelShift K G (-(n : ℤ)) Flavour.infinity.levels Flavour.infinity.levels v := by
    intro n
    induction n with
    | zero =>
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      rw [levelShift_apply,
        dif_pos (show (i : ℤ) - -((0 : ℕ) : ℤ) ∈ Flavour.infinity.levels from trivial)]
      simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, lowerLevel_eq, infinityShift_infinityShift]
      push_cast
      ring_nf
  rw [hp, infinityShift_infinityShift, neg_add_cancel]
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  rw [levelShift_apply, dif_pos (show (i : ℤ) - 0 ∈ Flavour.infinity.levels from trivial)]
  simp

/-- A power of `U` on the infinity complex undoes the shift up. -/
private theorem pow_infinityShift {G : Type*} (n : ℕ) (v : G × Flavour.infinity.levels →₀ K) :
    (lowerLevel K G Flavour.infinity.levels ^ n)
      (levelShift K G n Flavour.infinity.levels Flavour.infinity.levels v) = v := by
  induction n with
  | zero => simpa using infinityShift_pow 0 v
  | succ n ih =>
    have h : lowerLevel K G Flavour.infinity.levels
        (levelShift K G ((n + 1 : ℕ) : ℤ) Flavour.infinity.levels Flavour.infinity.levels v) =
          levelShift K G n Flavour.infinity.levels Flavour.infinity.levels v := by
      rw [lowerLevel_eq, infinityShift_infinityShift,
        show ((n + 1 : ℕ) : ℤ) + -1 = n by omega]
    rw [pow_succ, Module.End.mul_apply, h, ih]

/-- The differential of the infinity complex commutes with the shifts up. -/
private theorem levelDifferential_infinityShift {G : Type*} [Finite G] {c : G → G → ℤ → K}
    {M : G → ℤ} (H : IsGradedBy c M) (n : ℕ) (v : G × Flavour.infinity.levels →₀ K) :
    levelDifferential c Flavour.infinity.levels
      (levelShift K G n Flavour.infinity.levels Flavour.infinity.levels v) =
      levelShift K G n Flavour.infinity.levels Flavour.infinity.levels
        (levelDifferential c Flavour.infinity.levels v) := by
  have hD : ∀ w, levelDifferential c Flavour.infinity.levels
      (lowerLevel K G Flavour.infinity.levels w) =
        lowerLevel K G Flavour.infinity.levels
          (levelDifferential c Flavour.infinity.levels w) := by
    intro w
    have h := H.commute Flavour.infinity
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, h.eq]
  have hp : ∀ (k : ℕ) w, levelDifferential c Flavour.infinity.levels
      ((lowerLevel K G Flavour.infinity.levels ^ k) w) =
        (lowerLevel K G Flavour.infinity.levels ^ k)
          (levelDifferential c Flavour.infinity.levels w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      simp only [pow_succ', Module.End.mul_apply, hD, ih]
  have key := infinityShift_pow n (levelDifferential c Flavour.infinity.levels
    (levelShift K G n Flavour.infinity.levels Flavour.infinity.levels v))
  rw [← hp, pow_infinityShift] at key
  exact key.symm

/-- A map given by coefficients commutes with the shifts of the infinity complexes. -/
theorem levelMap_infinityShift {G : Type*} {f : G → G' → ℤ → K}
    (hf : IsSummable f Flavour.infinity.levels) (e : ℤ) (v : G × Flavour.infinity.levels →₀ K) :
    levelMap f Flavour.infinity.levels
      (levelShift K G e Flavour.infinity.levels Flavour.infinity.levels v) =
      levelShift K G' e Flavour.infinity.levels Flavour.infinity.levels
        (levelMap f Flavour.infinity.levels v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    have hs : levelShift K G e Flavour.infinity.levels Flavour.infinity.levels
        (Finsupp.single (x, i) r) =
          Finsupp.single (x, ⟨(i : ℤ) + e, trivial⟩) r := by
      simp only [levelShift, Finsupp.linearCombination_single]
      rw [dif_pos (show (i : ℤ) + e ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [hs, levelShift_apply, dif_pos (show (j : ℤ) - e ∈ Flavour.infinity.levels from trivial),
      levelMap_single_apply hf, levelMap_single_apply hf]
    dsimp only
    ring_nf

namespace IsTowerMap

variable [Finite G] {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K} {M : G → ℤ} {M' : G' → ℤ}
  {t : ℤ} {f : G → G' → ℤ → K}

/-- **A map into a single tower that is not zero is onto.** -/
theorem onto_of_ne_zero (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M') (e : (levelHomology c' Flavour.infinity.levels) ≃ₗ[K[X]] K[T;T⁻¹])
    {v₀ : G × Flavour.infinity.levels →₀ K}
    (hv₀ : levelDifferential c Flavour.infinity.levels v₀ = 0)
    (hne : levelMap f Flavour.infinity.levels v₀ ∉
      LinearMap.range (levelDifferential c' Flavour.infinity.levels))
    (v' : G' × Flavour.infinity.levels →₀ K)
    (hv' : levelDifferential c' Flavour.infinity.levels v' = 0) :
    ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
      levelMap f Flavour.infinity.levels v - v' ∈
        LinearMap.range (levelDifferential c' Flavour.infinity.levels) := by
  classical
  have hsum : ∀ w : G' × Flavour.infinity.levels →₀ K,
      ∑ m ∈ w.support.image (levelDegree M'), w.filter (fun p => levelDegree M' p = m) = w := by
    intro w
    refine Finsupp.ext fun p => ?_
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ w.support
    · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ hp) fun m _ hm =>
        Finsupp.filter_apply_neg (fun p => levelDegree M' p = m) _ (Ne.symm hm)]
      exact Finsupp.filter_apply_pos (fun q => levelDegree M' q = levelDegree M' p) _ rfl
    · rw [Finsupp.notMem_support_iff.1 hp]
      exact Finset.sum_eq_zero fun m _ => by
        simp [Finsupp.filter_apply, Finsupp.notMem_support_iff.1 hp]
  obtain ⟨m, hm⟩ : ∃ m, (levelMap f Flavour.infinity.levels v₀).filter
      (fun p => levelDegree M' p = m) ∉
        LinearMap.range (levelDifferential c' Flavour.infinity.levels) := by
    by_contra hc
    refine hne ?_
    rw [← hsum (levelMap f Flavour.infinity.levels v₀)]
    exact Submodule.sum_mem _ fun m _ => not_exists_not.1 hc m
  have hw₀ : levelDifferential c Flavour.infinity.levels
      (v₀.filter fun p => levelDegree M p = m - t) = 0 :=
    (H.lowersByOne _).filter_cycle hv₀ _
  have hfw : levelMap f Flavour.infinity.levels (v₀.filter fun p => levelDegree M p = m - t) =
      (levelMap f Flavour.infinity.levels v₀).filter fun p => levelDegree M' p = m := by
    rw [hf.map_filter, sub_add_cancel]
  set w₀ := v₀.filter fun p => levelDegree M p = m - t
  have hz₀ : levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels w₀) = 0 := by rw [hf.comm, hw₀, map_zero]
  set h₀ := cycleClass (H'.commute Flavour.infinity) (levelMap f Flavour.infinity.levels w₀) hz₀
  have hh₀ : h₀ ∈ levelInfinityPiece c' M' m :=
    cycleClass_mem_piece (H'.commute Flavour.infinity) (by rw [hfw]; exact filter_mem_supported _ _)
  have hh₀ne : h₀ ≠ 0 := fun h => hm (hfw ▸ (cycleClass_eq_zero _).1 h)
  let P : (G' × Flavour.infinity.levels →₀ K) → Prop := fun u =>
    ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
      levelMap f Flavour.infinity.levels v - u ∈
        LinearMap.range (levelDifferential c' Flavour.infinity.levels)
  suffices hP : ∀ l, P (v'.filter fun p => levelDegree M' p = l) by
    choose v hv hvr using hP
    refine ⟨∑ l ∈ v'.support.image (levelDegree M'), v l,
      by rw [map_sum]; exact Finset.sum_eq_zero fun l _ => hv l, ?_⟩
    conv => arg 2; rw [map_sum]; arg 2; rw [← hsum v']
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun l _ => hvr l
  intro l
  have hu : levelDifferential c' Flavour.infinity.levels
      (v'.filter fun p => levelDegree M' p = l) = 0 := (H'.lowersByOne _).filter_cycle hv' _
  set u := v'.filter fun p => levelDegree M' p = l
  have hul : cycleClass (H'.commute Flavour.infinity) u hu ∈ levelInfinityPiece c' M' l :=
    cycleClass_mem_piece (H'.commute Flavour.infinity) (filter_mem_supported _ _)
  obtain ⟨i, j, b, hij⟩ := exists_pow_smul_eq H' e hh₀ hul hh₀ne
  have hij' : (lowerLevel K G' Flavour.infinity.levels ^ i) u -
      b • (lowerLevel K G' Flavour.infinity.levels ^ j)
        (levelMap f Flavour.infinity.levels w₀) ∈
        LinearMap.range (levelDifferential c' Flavour.infinity.levels) := by
    refine sub_mem_range (H'.commute Flavour.infinity)
      (hv := pow_apply_cycle (H'.commute Flavour.infinity) hu i)
      (hw := by rw [map_smul, pow_apply_cycle (H'.commute Flavour.infinity) hz₀ j, smul_zero]) ?_
    rw [← pow_smul_cycleClass (H'.commute Flavour.infinity) u hu i]
    refine hij.trans ?_
    exact (congrArg (fun g => C b • g)
        (pow_smul_cycleClass (H'.commute Flavour.infinity) _ hz₀ j)).trans
      (C_smul_cycleClass (H'.commute Flavour.infinity) b _ _)
  have hcomm : ∀ (n : ℕ) v, levelMap f Flavour.infinity.levels
      ((lowerLevel K G Flavour.infinity.levels ^ n) v) =
        (lowerLevel K G' Flavour.infinity.levels ^ n) (levelMap f Flavour.infinity.levels v) := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ← lowerLevel_levelMap Flavour.infinity
        (hf.isSummable _) hf.eq_zero_of_neg, ih, pow_succ', Module.End.mul_apply]
  refine ⟨levelShift K G i Flavour.infinity.levels Flavour.infinity.levels
    (b • (lowerLevel K G Flavour.infinity.levels ^ j) w₀), ?_, ?_⟩
  · rw [levelDifferential_infinityShift H, map_smul,
      pow_apply_cycle (H.commute Flavour.infinity) hw₀ j, smul_zero, map_zero]
  · obtain ⟨z, hz⟩ := hij'
    refine ⟨-(levelShift K G' i Flavour.infinity.levels Flavour.infinity.levels z), ?_⟩
    rw [map_neg, levelDifferential_infinityShift H', hz,
      levelMap_infinityShift (hf.isSummable _), map_smul (levelMap f Flavour.infinity.levels),
      hcomm, map_sub, infinityShift_pow, neg_sub]

end IsTowerMap

end GradedTower

end FloerAnalysis

end
