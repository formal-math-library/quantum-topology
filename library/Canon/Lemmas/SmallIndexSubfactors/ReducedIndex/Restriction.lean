import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.Chain
import Canon.Lemmas.Subfactor.Gap.Lattice
import Canon.Lemmas.Subfactor.JonesRestriction

/-!
# The squared weights of a standard λ-lattice are Jones values

For a nonzero projection `p` of `A 0 k` of a standard λ-lattice of modulus `d` the number
`(d ^ k * tr p) ^ 2` is at least `4` or is `4 cos² (π / n)` for some `n ≥ 3`: it is the index of
the reduced inclusion. The reduced Jones projections on the unit of the reduced tower, inside the
commutant of that unit, feed Jones' restriction (`JonesRestriction.jones_restriction_of_lt`).

## Main results

* `SmallIndexSubfactors.four_le_or_eq_cos_sq`: the restriction for a projection of `A 0 k`.
* `SmallIndexSubfactors.four_le_wt_sq_or_eq_cos_sq`: for the weights of the principal graph.
-/

namespace SmallIndexSubfactors

open LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Jones' polynomials are nonnegative after a positive run at the parameter of a reduced tower:
the restriction applied to `m` reduced Jones projections. -/
theorem IsConjugateChain.jonesP_succ_nonneg {L : LambdaLattice 𝔄} {k : ℕ} {t : ℝ} {P : ℕ → 𝔄}
    (h : IsConjugateChain L k t P) (hst : L.IsStandard) {m : ℕ} (hm : 2 ≤ m)
    (hpos : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      0 < JonesRestriction.jonesP ((L.modulus⁻¹ ^ 2) ^ k / t ^ 2) j) :
    0 ≤ JonesRestriction.jonesP ((L.modulus⁻¹ ^ 2) ^ k / t ^ 2) (m + 1) := by
  set τ : ℝ := (L.modulus⁻¹ ^ 2) ^ k / t ^ 2 with hτ
  have hτc : ((L.modulus : ℂ)⁻¹ ^ 2) ^ k / (t : ℂ) ^ 2 = (τ : ℂ) := by
    rw [hτ]
    push_cast
    rfl
  set Q : 𝔄 := chainUnit P m with hQdef
  have hQ := h.isStarProjection_chainUnit hst m
  have hQf : ∀ j, Commute (chainJones L k t P j) Q := fun j =>
    h.commute_chainUnit (fun i => h.commute_chainJones hst i j) m
  let B : StarSubalgebra ℂ 𝔄 := StarSubalgebra.centralizer ℂ {Q}
  have hB : ∀ x : B, Commute Q (x : 𝔄) := fun x =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 x.2 Q rfl).1
  have hmemB : ∀ j, chainJones L k t P j * Q ∈ B := fun j => by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [hQ.isSelfAdjoint.star_eq]
    have hc : Commute Q (chainJones L k t P j * Q) :=
      (hQf j).symm.mul_right (Commute.refl Q)
    exact ⟨hc.eq, hc.eq⟩
  let e : ℕ → B := fun j => ⟨chainJones L k t P j * Q, hmemB j⟩
  have hT : L.tr Q = ((t ^ (m + 1) : ℝ) : ℂ) := by
    rw [hQdef, h.tr_chainUnit hst]
    push_cast
    rfl
  have hT0 : ((t ^ (m + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ h.pos.ne')
  let tr' : B →ₗ[ℂ] ℂ :=
    { toFun := fun x => ((t ^ (m + 1) : ℝ) : ℂ)⁻¹ * L.tr (Q * (x : 𝔄))
      map_add' := fun x y => by rw [AddMemClass.coe_add, mul_add, map_add, mul_add]
      map_smul' := fun c x => by
        rw [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply,
          smul_eq_mul]
        ring }
  have htr' : ∀ x, tr' x = ((t ^ (m + 1) : ℝ) : ℂ)⁻¹ * L.tr (Q * (x : 𝔄)) := fun _ => rfl
  refine JonesRestriction.jones_restriction_of_lt τ e tr' m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m hm
    (Nat.le_succ m) hpos
  · intro x y
    rw [htr', htr', MulMemClass.coe_mul, MulMemClass.coe_mul]
    congr 1
    rw [← mul_assoc, L.tr_mul_comm, ← mul_assoc, ← (hB y).eq, mul_assoc]
  · rw [htr', OneMemClass.coe_one, mul_one, hT, inv_mul_cancel₀ hT0]
  · intro q hqs hqi
    have hq : IsStarProjection (q : 𝔄) :=
      ⟨congrArg Subtype.val hqi.eq, congrArg Subtype.val hqs.star_eq⟩
    obtain ⟨r, hr, hr'⟩ := L.exists_tr_eq_of_isStarProjection (hQ.mul hq (hB q).eq)
    rw [htr', hr', ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg h.pos.le _)) hr
  · intro i _
    exact Subtype.ext
      (((h.isStarProjection_chainJones i).mul hQ (hQf i).eq).isIdempotentElem.eq)
  · intro i _
    exact Subtype.ext
      (((h.isStarProjection_chainJones i).mul hQ (hQf i).eq).isSelfAdjoint.star_eq)
  · intro i hi
    apply Subtype.ext
    change chainJones L k t P (i + 1) * Q * (chainJones L k t P i * Q) *
        (chainJones L k t P (i + 1) * Q) = (τ : ℂ) • (chainJones L k t P (i + 1) * Q)
    calc chainJones L k t P (i + 1) * Q * (chainJones L k t P i * Q) *
          (chainJones L k t P (i + 1) * Q)
        = chainJones L k t P (i + 1) * chainJones L k t P i * chainJones L k t P (i + 1) * Q := by
          rw [(hQf i).symm.mul_mul_mul_comm, hQ.isIdempotentElem.eq,
            (hQf (i + 1)).symm.mul_mul_mul_comm, hQ.isIdempotentElem.eq]
      _ = (τ : ℂ) • (P i * chainJones L k t P (i + 1) * Q) := by
          rw [h.chainJones_succ_mul_mul hst, hτc, smul_mul_assoc]
      _ = (τ : ℂ) • (chainJones L k t P (i + 1) * Q) := by
          rw [← (h.commute_chainJones hst i (i + 1)).eq, mul_assoc,
            h.mul_chainUnit hst (by omega)]
  · intro i j hij _
    apply Subtype.ext
    change chainJones L k t P i * Q * (chainJones L k t P j * Q) =
      chainJones L k t P j * Q * (chainJones L k t P i * Q)
    exact (((h.commute_chainJones_chainJones hst hij).mul_right (hQf i)).mul_left
      ((hQf j).symm.mul_right (Commute.refl Q))).eq
  · intro n hn w hw
    have key : ∃ x ∈ L.alg 0 ((n + 1) * k), Commute x (P n) ∧ Commute Q x ∧
        Q * (w : 𝔄) = Q * x := by
      induction hw using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, hi, rfl⟩ := ha
        refine ⟨chainJones L k t P i, L.alg_mono _ _ _ _ (Nat.zero_le _)
          (Nat.mul_le_mul_right k (Nat.succ_le_succ (Set.mem_Iio.1 hi))) (h.chainJones_mem i),
          h.commute_chainJones hst n i, (hQf i).symm, ?_⟩
        change Q * (chainJones L k t P i * Q) = Q * chainJones L k t P i
        rw [(hQf i).eq, ← mul_assoc, hQ.isIdempotentElem.eq]
      | algebraMap r =>
        exact ⟨algebraMap ℂ 𝔄 r, algebraMap_mem _ r, Algebra.commutes r _,
          (Algebra.commutes r _).symm, rfl⟩
      | add a b _ _ iha ihb =>
        obtain ⟨x, h1, h2, h3, h4⟩ := iha
        obtain ⟨y, h5, h6, h7, h8⟩ := ihb
        exact ⟨x + y, add_mem h1 h5, h2.add_left h6, h3.add_right h7,
          by rw [AddMemClass.coe_add, mul_add, mul_add, h4, h8]⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨x, h1, h2, h3, h4⟩ := iha
        obtain ⟨y, h5, h6, h7, h8⟩ := ihb
        refine ⟨x * y, mul_mem h1 h5, h2.mul_left h6, h3.mul_right h7, ?_⟩
        rw [MulMemClass.coe_mul, ← mul_assoc, h4, h3.eq, mul_assoc, h8, ← mul_assoc, ← h3.eq,
          mul_assoc]
    obtain ⟨x, hx, hxP, -, hwx⟩ := key
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
    have h1 : L.tr (Q * ((w * e n : B) : 𝔄)) = L.tr (Q * (x * chainJones L k t P n)) := by
      change L.tr (Q * ((w : 𝔄) * (chainJones L k t P n * Q))) = _
      rw [← mul_assoc, hwx, ← mul_assoc, L.tr_mul_comm, ← mul_assoc, ← mul_assoc,
        hQ.isIdempotentElem.eq, mul_assoc]
    rw [htr', htr', h1, hwx, h.tr_chainUnit_mul_chainJones hst r hx hxP, hτc]
    ring

/-- In a standard λ-lattice, the square of `d ^ k * tr p`, for a nonzero projection `p` of
`A 0 k`, is at least `4` or is `4 cos² (π / n)` for some `n ≥ 3`. -/
theorem four_le_or_eq_cos_sq {L : LambdaLattice 𝔄} (hst : L.IsStandard) {k : ℕ} {p : 𝔄}
    (hp : p ∈ L.alg 0 k) (hpp : IsStarProjection p) (h0 : p ≠ 0) :
    4 ≤ (L.modulus ^ k * (L.tr p).re) ^ 2 ∨
      ∃ n : ℕ, 3 ≤ n ∧ (L.modulus ^ k * (L.tr p).re) ^ 2 = 4 * Real.cos (Real.pi / n) ^ 2 := by
  obtain ⟨t, ht, htr⟩ := L.exists_tr_eq_pos hpp h0
  obtain ⟨P, hP, -⟩ := exists_isConjugateChain hst hp hpp ht htr
  rw [htr, Complex.ofReal_re]
  have hw : (((L.modulus⁻¹ ^ 2) ^ k / t ^ 2)⁻¹ : ℝ) = (L.modulus ^ k * t) ^ 2 := by
    rw [inv_div, inv_pow, inv_pow, div_inv_eq_mul]
    ring
  by_cases hv : ∃ n : ℕ, 3 ≤ n ∧ (L.modulus ^ k * t) ^ 2 = 4 * Real.cos (Real.pi / n) ^ 2
  · exact Or.inr hv
  left
  by_contra hlt
  rw [not_le, ← hw] at hlt
  have hτ0 : 0 < (L.modulus⁻¹ ^ 2) ^ k / t ^ 2 := by
    have := L.modulus_pos
    positivity
  have hτ : 1 / 4 < (L.modulus⁻¹ ^ 2) ^ k / t ^ 2 := by
    rw [inv_lt_comm₀ hτ0 (by norm_num)] at hlt
    rwa [one_div]
  obtain ⟨m, hm, hpos, hneg⟩ := JonesRestriction.exists_jonesP_neg _ hτ fun n hn heq =>
    hv ⟨n, hn, by rw [← hw, heq]⟩
  exact absurd (hP.jonesP_succ_nonneg hst hm hpos) hneg.not_ge

/-- In a standard λ-lattice the square of the weight of every vertex of the principal graph is
at least `4` or is `4 cos² (π / n)` for some `n ≥ 3`. -/
theorem four_le_wt_sq_or_eq_cos_sq {L : LambdaLattice 𝔄} (hst : L.IsStandard)
    (v : L.PrincipalVertex) :
    4 ≤ L.wgraph.wt v ^ 2 ∨
      ∃ n : ℕ, 3 ≤ n ∧ L.wgraph.wt v ^ 2 = 4 * Real.cos (Real.pi / n) ^ 2 :=
  four_le_or_eq_cos_sq hst v.2.out.2.1.1 v.2.out.2.1.2.1 v.2.out.2.1.2.2.1

end SmallIndexSubfactors
