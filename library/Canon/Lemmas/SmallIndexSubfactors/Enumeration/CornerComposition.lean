import Canon.Lemmas.Subfactor.Gap.LevelCount

/-!
# Composition of inclusion multiplicities

Let a level `A' 0 k` of a λ-lattice be mapped by a star-homomorphism `φ` into a level `A 0 m` of
a second one. For a projection `p` of `A' 0 k`, the dimension of `φ p * A 0 m * t` is the sum,
over the classes `q j` of minimal projections of `A' 0 k` below `p`, of the products
`dim (p * A' 0 k * q j) * dim (φ (q j) * A 0 m * t)`: the matrices of inclusion multiplicities
of two consecutive inclusions compose. The homomorphism is the identity, or the inclusion of the
carrier of the dual lattice.

## Main results

* `SmallIndexSubfactors.finrank_corner_map_eq_sum`: the composition.
* `SmallIndexSubfactors.finrank_corner_mul_e_mul_e`: the spaces `p * A 0 k * r` and
  `(p * e (k + 1)) * A 0 (k + 2) * (r * e (k + 1))` have the same dimension.
-/

open Module

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  (L : LambdaLattice 𝔄) (L' : LambdaLattice 𝔅)

/-- The space `0 * A 0 k * q` is zero. -/
theorem corner_zero_left (k : ℕ) (q : 𝔄) : L.corner k 0 q = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, -, rfl⟩ := (L.mem_corner k).1 hy
  rw [zero_mul, zero_mul]
  exact zero_mem _

/-- The dimension of `r * A 0 k * q` depends on the projection `r` only up to equivalence in
`A 0 k`. -/
theorem finrank_corner_eq_of_projectionEquiv_left (k : ℕ) {r r' q : 𝔄} (hr : IsStarProjection r)
    (hr' : IsStarProjection r') (hq : star q = q) (h : ProjectionEquiv (L.alg 0 k) r r') :
    finrank ℂ (L.corner k r q) = finrank ℂ (L.corner k r' q) := by
  rw [L.finrank_corner_comm k hr.isSelfAdjoint.star_eq hq,
    L.finrank_corner_comm k hr'.isSelfAdjoint.star_eq hq]
  exact L.finrank_corner_eq_of_projectionEquiv_right k q hr hr' h

/-- **Composition of inclusion multiplicities.** Let `φ` carry `A' 0 k` into `A 0 m`, let `q j`
be pairwise inequivalent minimal projections of `A' 0 k` and `p` a projection of `A' 0 k` such
that every minimal projection below `p` is equivalent to one of the `q j`. Then, for self-adjoint
`t`, the dimension of `φ p * A 0 m * t` is the sum of the products
`dim (p * A' 0 k * q j) * dim (φ (q j) * A 0 m * t)`. -/
theorem finrank_corner_map_eq_sum (φ : 𝔅 →⋆ₐ[ℂ] 𝔄) {k m : ℕ}
    (hφ : ∀ x ∈ L'.alg 0 k, φ x ∈ L.alg 0 m) {ι : Type*} (s : Finset ι) (q : ι → 𝔅)
    (hq : ∀ j ∈ s, IsMinimalProjection (L'.alg 0 k) (q j))
    (hne : ∀ i ∈ s, ∀ j ∈ s, ProjectionEquiv (L'.alg 0 k) (q i) (q j) → i = j)
    {p : 𝔅} (hp : p ∈ L'.alg 0 k) (hpp : IsStarProjection p) {t : 𝔄} (ht : star t = t)
    (hall : ∀ r, IsMinimalProjection (L'.alg 0 k) r → p * r = r →
      ∃ j ∈ s, ProjectionEquiv (L'.alg 0 k) r (q j)) :
    finrank ℂ (L.corner m (φ p) t) =
      ∑ j ∈ s, finrank ℂ (L'.corner k p (q j)) * finrank ℂ (L.corner m (φ (q j)) t) := by
  classical
  have := L'.alg_finite 0 k
  suffices H : ∀ n : ℕ, ∀ p : 𝔅, p ∈ L'.alg 0 k → IsStarProjection p →
      (∀ r, IsMinimalProjection (L'.alg 0 k) r → p * r = r →
        ∃ j ∈ s, ProjectionEquiv (L'.alg 0 k) r (q j)) →
      finrank ℂ ((L'.alg 0 k).toSubalgebra.toSubmodule.map (LinearMap.mulLeft ℂ p)) = n →
      finrank ℂ (L.corner m (φ p) t) =
        ∑ j ∈ s, finrank ℂ (L'.corner k p (q j)) * finrank ℂ (L.corner m (φ (q j)) t) from
    H _ p hp hpp hall rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hpp hall hn
    by_cases hp0 : p = 0
    · subst hp0
      rw [map_zero, corner_zero_left L, finrank_bot]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [corner_zero_left L', finrank_bot, zero_mul]
    obtain ⟨q₀, hq₀, hpq₀⟩ := L'.exists_isMinimalProjection_mul_eq (L'.alg 0 k) hp hpp hp0
    obtain ⟨hq₀B, hq₀q, hq₀0, -⟩ := id hq₀
    have hq₀p : q₀ * p = q₀ := by
      have := congrArg star hpq₀
      rwa [star_mul, hq₀q.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this
    have hp'B : p - q₀ ∈ L'.alg 0 k := sub_mem hp hq₀B
    have hp' : IsStarProjection (p - q₀) := hq₀q.sub_of_mul_eq_left hpp hq₀p
    have h₁₂ : (p - q₀) * q₀ = 0 := by rw [sub_mul, hpq₀, hq₀q.isIdempotentElem.eq, sub_self]
    have h₂₁ : q₀ * (p - q₀) = 0 := by rw [mul_sub, hq₀p, hq₀q.isIdempotentElem.eq, sub_self]
    have hpp' : p * (p - q₀) = p - q₀ := by rw [mul_sub, hpp.isIdempotentElem.eq, hpq₀]
    have hp'p : (p - q₀) * p = p - q₀ := by rw [sub_mul, hpp.isIdempotentElem.eq, hq₀p]
    have hne' : p - q₀ ≠ p := fun h => hq₀0 (by simpa using h)
    have ih' := ih _
      (hn ▸ finrank_map_mulLeft_lt (L'.alg 0 k) hp'B hp'.isIdempotentElem hpp' hp'p hne')
      (p - q₀) hp'B hp' (fun r hr hr' => hall r hr (by rw [← hr', ← mul_assoc, hpp'])) rfl
    obtain ⟨j₀, hj₀, hequiv⟩ := hall q₀ hq₀ hpq₀
    -- the equivalence of `q₀` and `q j₀`, carried into `A 0 m`
    have hφequiv : ProjectionEquiv (L.alg 0 m) (φ q₀) (φ (q j₀)) := by
      obtain ⟨v, hv, h1, h2⟩ := hequiv
      exact ⟨φ v, hφ v hv, by rw [← map_star, ← map_mul, h1], by rw [← map_star, ← map_mul, h2]⟩
    have hsplit : finrank ℂ (L.corner m (φ p) t) =
        finrank ℂ (L.corner m (φ (p - q₀)) t) + finrank ℂ (L.corner m (φ q₀) t) := by
      have h := L.finrank_corner_add m t (hφ _ hp'B) (hφ _ hq₀B)
        (hp'.map φ).isIdempotentElem (hq₀q.map φ).isIdempotentElem
        (by rw [← map_mul, h₁₂, map_zero]) (by rw [← map_mul, h₂₁, map_zero])
      rwa [← map_add, sub_add_cancel] at h
    have hsplit' : ∀ j ∈ s, finrank ℂ (L'.corner k p (q j)) =
        finrank ℂ (L'.corner k (p - q₀) (q j)) + if j = j₀ then 1 else 0 := by
      intro j hj
      have h := L'.finrank_corner_add k (q j) hp'B hq₀B hp'.isIdempotentElem
        hq₀q.isIdempotentElem h₁₂ h₂₁
      rw [sub_add_cancel] at h
      rw [h]
      split_ifs with hjj
      · rw [hjj, L'.finrank_corner_of_projectionEquiv k hq₀ (hq j₀ hj₀).2.1 hequiv]
      · rw [L'.corner_eq_bot_of_not_projectionEquiv k hq₀ (hq j hj) fun h' => hjj
          (hne j hj j₀ hj₀ (h'.symm.trans (hq j hj).2.1.isIdempotentElem
            (hq j₀ hj₀).2.1.isIdempotentElem hequiv)), finrank_bot]
    have hterm : ∀ j ∈ s, finrank ℂ (L'.corner k p (q j)) * finrank ℂ (L.corner m (φ (q j)) t) =
        finrank ℂ (L'.corner k (p - q₀) (q j)) * finrank ℂ (L.corner m (φ (q j)) t) +
          if j = j₀ then finrank ℂ (L.corner m (φ (q j)) t) else 0 := fun j hj => by
      rw [hsplit' j hj, add_mul, ite_mul, one_mul, zero_mul]
    rw [hsplit, ih', finrank_corner_eq_of_projectionEquiv_left L m (hq₀q.map φ)
        ((hq j₀ hj₀).2.1.map φ) ht hφequiv,
      Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' s j₀, if_pos hj₀]

/-- For self-adjoint `p` and `r` of `A 0 k`, the dimension of
`(p * e (k + 1)) * A 0 (k + 2) * (r * e (k + 1))` is that of `p * A 0 k * r`. -/
theorem finrank_corner_mul_e_mul_e (k : ℕ) {p r : 𝔄} (hp : p ∈ L.alg 0 k) (hr : r ∈ L.alg 0 k) :
    finrank ℂ (L.corner (k + 2) (p * L.e (k + 1)) (r * L.e (k + 1))) =
      finrank ℂ (L.corner k p r) := by
  have he := L.e_isStarProjection (k + 1) (by omega)
  have hcr := L.e_succ_mul_comm k hr
  have hmap : L.corner (k + 2) (p * L.e (k + 1)) (r * L.e (k + 1)) =
      (L.corner k p r).map (LinearMap.mulRight ℂ (L.e (k + 1))) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := (L.mem_corner (k + 2)).1 hz
      obtain ⟨y, hy, hye⟩ := L.exists_mem_e_mul_mul_e k hx
      refine ⟨p * y * r, (L.mem_corner k).2 ⟨y, hy, rfl⟩, ?_⟩
      calc p * y * r * L.e (k + 1) = p * (y * L.e (k + 1)) * r := by
            rw [mul_assoc _ r, ← hcr]
            simp only [mul_assoc]
        _ = p * (L.e (k + 1) * x * L.e (k + 1)) * r := by rw [hye]
        _ = p * L.e (k + 1) * x * (r * L.e (k + 1)) := by
            rw [← hcr]
            simp only [mul_assoc]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (L.mem_corner k).1 hz
      refine (L.mem_corner (k + 2)).2 ⟨a, L.mem_alg_zero_of_le (by omega) ha, ?_⟩
      change p * a * r * L.e (k + 1) = p * L.e (k + 1) * a * (r * L.e (k + 1))
      rw [mul_assoc p (L.e (k + 1)) a, L.e_succ_mul_comm k ha]
      simp only [mul_assoc]
      rw [← mul_assoc (L.e (k + 1)) r, hcr, mul_assoc r, he.isIdempotentElem.eq]
  have hinj : Function.Injective ((LinearMap.mulRight ℂ (L.e (k + 1))).comp
      (L.corner k p r).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun a h => Subtype.ext ?_
    obtain ⟨x, hx, hax⟩ := (L.mem_corner k).1 a.2
    refine L.eq_zero_of_mul_e_eq_zero (i := 0) (j := k + 1) (by omega) ?_ h
    rw [hax]
    exact L.mem_alg_zero_of_le (by omega) (mul_mem (mul_mem hp hx) hr)
  have hrange : LinearMap.range ((LinearMap.mulRight ℂ (L.e (k + 1))).comp
      (L.corner k p r).subtype) =
        (L.corner k p r).map (LinearMap.mulRight ℂ (L.e (k + 1))) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hmap, ← hrange, LinearMap.finrank_range_of_inj hinj]

end SmallIndexSubfactors
