import Canon.Lemmas.Subfactor.OuterFixedPoints

/-!
# Galois bases of outer actions on factors of type II₁

For an outer action `α` of a finite group `G` on a factor `R` of type II₁ the tuples
`(α g a * b)_g` span all of `G → R`: the ring `R` is simple and no element intertwines two of
the automorphisms. Averaging over a subgroup `S` gives the same inside the points fixed by `S`.

## Main results

* `Subfactor.IsOuterAction.exists_galoisBasis`: finitely many `a i`, `b i` in `R` with
  `∑ i, α g (a i) * b i = if g = 1 then 1 else 0`.
* `Subfactor.IsOuterAction.eq_zero_of_forall_sum_apply_mul`: the automorphisms are linearly
  independent with coefficients on the right.
* `Subfactor.IsOuterAction.exists_galoisBasis_subgroup`: the same basis inside the points fixed
  by a subgroup.
-/

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- The automorphism of the unit of the group is the identity. -/
theorem action_one_apply (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra))
    (x : R.toStarSubalgebra) : α 1 x = x := by
  rw [map_one]; rfl

/-- The automorphism of a product is the composite. -/
theorem action_mul_apply (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) (g h : G)
    (x : R.toStarSubalgebra) : α (g * h) x = α g (α h x) := by
  rw [map_mul]; rfl

/-- The additive span of the tuples `(α g a * b)_g`. -/
private noncomputable def tupleSpan (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)) :
    AddSubgroup (G → R.toStarSubalgebra) :=
  AddSubgroup.closure (Set.range fun p : R.toStarSubalgebra × R.toStarSubalgebra =>
    fun g => α g p.1 * p.2)

/-- The span of the tuples is closed under twisted multiplication on the left. -/
private theorem twist_mul_mem (r : R.toStarSubalgebra) {f : G → R.toStarSubalgebra}
    (hf : f ∈ tupleSpan α) : (fun g => α g r * f g) ∈ tupleSpan α := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨(r * p.1, p.2), funext fun g => by
      simp [map_mul, mul_assoc]⟩
  | zero => simpa [Pi.zero_def] using AddSubgroup.zero_mem (tupleSpan α)
  | add x y _ _ hx hy => simpa [mul_add, Pi.add_def] using AddSubgroup.add_mem _ hx hy
  | neg x _ hx => simpa [Pi.neg_def] using AddSubgroup.neg_mem _ hx

/-- The span of the tuples is closed under multiplication on the right. -/
private theorem mul_right_mem (r : R.toStarSubalgebra) {f : G → R.toStarSubalgebra}
    (hf : f ∈ tupleSpan α) : (fun g => f g * r) ∈ tupleSpan α := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨(p.1, p.2 * r), funext fun g => by simp [mul_assoc]⟩
  | zero => simpa [Pi.zero_def] using AddSubgroup.zero_mem (tupleSpan α)
  | add x y _ _ hx hy => simpa [add_mul, Pi.add_def] using AddSubgroup.add_mem _ hx hy
  | neg x _ hx => simpa [Pi.neg_def] using AddSubgroup.neg_mem _ hx

/-- A member of the span of the tuples is a finite sum of them. -/
private theorem exists_sum_of_mem {f : G → R.toStarSubalgebra} (hf : f ∈ tupleSpan α) :
    ∃ (n : ℕ) (a b : Fin n → R.toStarSubalgebra), ∀ g, ∑ i, α g (a i) * b i = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨1, fun _ => p.1, fun _ => p.2, fun g => by simp⟩
  | zero => exact ⟨0, ![], ![], fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, a, b, hab⟩ := hx
    obtain ⟨n, c, d, hcd⟩ := hy
    exact ⟨m + n, Fin.append a c, Fin.append b d, fun g => by
      simp [Fin.sum_univ_add, hab, hcd]⟩
  | neg x _ hx =>
    obtain ⟨m, a, b, hab⟩ := hx
    exact ⟨m, a, fun i => -b i, fun g => by simp [hab]⟩

/-- **Galois basis of an outer action.** For an outer action of a finite group on a factor of
type II₁ there are finitely many elements with `∑ i, α g (a i) * b i` equal to one at the unit
and to zero elsewhere. -/
theorem IsOuterAction.exists_galoisBasis [Fintype G] [DecidableEq G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) :
    ∃ (n : ℕ) (a b : Fin n → R.toStarSubalgebra),
      ∀ g, ∑ i, α g (a i) * b i = if g = 1 then 1 else 0 := by
  have : IsSimpleRing R.toStarSubalgebra := hR.isSimpleRing
  suffices h : ∀ T : Finset G, 1 ∉ T →
      ∃ f ∈ tupleSpan α, f 1 = 1 ∧ ∀ g ∈ T, f g = 0 by
    obtain ⟨f, hf, h1, h0⟩ := h (Finset.univ.erase 1) (Finset.notMem_erase _ _)
    obtain ⟨n, a, b, hab⟩ := exists_sum_of_mem hf
    refine ⟨n, a, b, fun g => ?_⟩
    rw [hab]
    split_ifs with hg
    · rw [hg, h1]
    · exact h0 g (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun g => α g 1 * 1, AddSubgroup.subset_closure ⟨(1, 1), rfl⟩,
      by simp, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert h T hhT ih =>
    intro h1
    rw [Finset.mem_insert, not_or] at h1
    obtain ⟨f, hf, hf1, hf0⟩ := ih h1.2
    -- the values at `h` of the members vanishing at the unit and on `T` form a two-sided ideal
    let J : TwoSidedIdeal R.toStarSubalgebra := TwoSidedIdeal.mk'
      {c | ∃ u ∈ tupleSpan α, u h = c ∧ u 1 = 0 ∧ ∀ g ∈ T, u g = 0}
      ⟨0, AddSubgroup.zero_mem _, rfl, rfl, fun _ _ => rfl⟩
      (fun {c d} ⟨u, hu, hu1, hu2, hu0⟩ ⟨v, hv, hv1, hv2, hv0⟩ => ⟨u + v,
        AddSubgroup.add_mem _ hu hv, by simp [hu1, hv1], by simp [hu2, hv2],
        fun g hg => by simp [hu0 g hg, hv0 g hg]⟩)
      (fun {c} ⟨u, hu, hu1, hu2, hu0⟩ => ⟨-u, AddSubgroup.neg_mem _ hu, by simp [hu1],
        by simp [hu2], fun g hg => by simp [hu0 g hg]⟩)
      (fun {r c} ⟨u, hu, hu1, hu2, hu0⟩ => ⟨fun g => α g (α h⁻¹ r) * u g, twist_mul_mem _ hu,
        by show α h (α h⁻¹ r) * u h = r * c
           rw [hu1, ← action_mul_apply, mul_inv_cancel, action_one_apply],
        by simp [hu2], fun g hg => by simp [hu0 g hg]⟩)
      (fun {c r} ⟨u, hu, hu1, hu2, hu0⟩ => ⟨fun g => u g * r, mul_right_mem _ hu,
        by simp [hu1], by simp [hu2], fun g hg => by simp [hu0 g hg]⟩)
    refine ((IsSimpleRing.simple (R := R.toStarSubalgebra)).eq_bot_or_eq_top J).elim
      (fun hJ => ?_) fun hJ => ?_
    · refine ⟨f, hf, hf1, fun g hg => (Finset.mem_insert.1 hg).elim (fun e => ?_) (hf0 g)⟩
      subst e
      refine hα.eq_zero_of_intertwines hR.1 h1.1 _ fun r => (sub_eq_zero.1 ?_).symm
      have hm : α g r * f g - f g * α 1 r ∈ J :=
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨(fun k => α k r * f k) - fun k => f k * α 1 r,
          AddSubgroup.sub_mem _ (twist_mul_mem _ hf) (mul_right_mem _ hf), rfl,
          by simp [hf1], fun k hk => by simp [hf0 k hk]⟩
      rwa [hJ, TwoSidedIdeal.mem_bot] at hm
    · obtain ⟨u, hu, hu1, hu2, hu0⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1
        (show (1 : R.toStarSubalgebra) ∈ J by rw [hJ]; trivial)
      refine ⟨f - fun g => u g * f h, AddSubgroup.sub_mem _ hf (mul_right_mem _ hu),
        by simp [hf1, hu2], fun g hg => (Finset.mem_insert.1 hg).elim (fun e => ?_)
        fun hgT => by simp [hf0 g hgT, hu0 g hgT]⟩
      subst e
      simp [hu1]

/-- **Linear independence with coefficients on the right.** -/
theorem IsOuterAction.eq_zero_of_forall_sum_apply_mul [Fintype G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (c : G → R.toStarSubalgebra)
    (hc : ∀ x, ∑ g, α g x * c g = 0) (g : G) : c g = 0 := by
  classical
  have : IsSimpleRing R.toStarSubalgebra := hR.isSimpleRing
  have key := eq_zero_of_forall_sum_mul_eq_zero
    (fun h => (α h : R.toStarSubalgebra ≃+* _)) Finset.univ
    (fun h _ k _ hhk a ha => hα.eq_zero_of_intertwines hR.1 hhk a ha) (fun h => star (c h))
    (fun x => ?_) g (Finset.mem_univ g)
  · exact star_eq_zero.1 key
  · have h := congrArg star (hc (star x))
    simp only [star_sum, star_mul, map_star, star_star, star_zero] at h
    exact h

/-- **Galois basis inside the fixed points of a subgroup.** -/
theorem IsOuterAction.exists_galoisBasis_subgroup [Fintype G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (S : Subgroup G) [DecidablePred (· ∈ S)] :
    ∃ (n : ℕ) (a b : Fin n → R.toStarSubalgebra), (∀ s ∈ S, ∀ i, α s (a i) = a i) ∧
      (∀ s ∈ S, ∀ i, α s (b i) = b i) ∧
      ∀ g, ∑ i, α g (a i) * b i = if g ∈ S then 1 else 0 := by
  classical
  obtain ⟨n, a, b, hab⟩ := hα.exists_galoisBasis hR
  have hfix : ∀ (x : R.toStarSubalgebra), ∀ s ∈ S,
      α s (∑ t : S, α (t : G) x) = ∑ t : S, α (t : G) x := by
    intro x s hs
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨s, hs⟩ : S)) _ _ fun t => ?_
    exact (action_mul_apply α s t x).symm
  refine ⟨n, fun i => ∑ t : S, α (t : G) (a i),
    fun i => (Fintype.card S : ℂ)⁻¹ • ∑ t : S, α (t : G) (b i),
    fun s hs i => hfix _ s hs, fun s hs i => by rw [map_smul, hfix _ s hs], fun g => ?_⟩
  have hne : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ t' t : S, ∑ i, α g (α (t : G) (a i)) * α (t' : G) (b i) =
      if g * t = t' then 1 else 0 := by
    intro t' t
    have h1 : ∀ i, α g (α (t : G) (a i)) * α (t' : G) (b i) =
        α (t' : G) (α ((t' : G)⁻¹ * (g * t)) (a i) * b i) := fun i => by
      rw [map_mul, ← action_mul_apply, ← action_mul_apply, mul_inv_cancel_left]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum, hab]
    by_cases h : g * t = (t' : G)
    · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel]), map_one]
    · rw [if_neg h, if_neg (fun e => h (inv_mul_eq_one.1 e).symm), map_zero]
  calc ∑ i, α g (∑ t : S, α (t : G) (a i)) *
        ((Fintype.card S : ℂ)⁻¹ • ∑ t : S, α (t : G) (b i))
      = (Fintype.card S : ℂ)⁻¹ •
          ∑ i, ∑ t : S, ∑ t' : S, α g (α (t : G) (a i)) * α (t' : G) (b i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm, map_sum, Finset.sum_mul]
        simp only [Finset.mul_sum]
    _ = (Fintype.card S : ℂ)⁻¹ • ∑ t : S, ∑ t' : S,
          (if g * t = t' then (1 : R.toStarSubalgebra) else 0) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t' _ => key t' t
    _ = if g ∈ S then 1 else 0 := by
        by_cases hg : g ∈ S
        · have hin : ∀ t : S, (∑ t' : S, if g * t = t' then (1 : R.toStarSubalgebra) else 0) = 1 :=
            fun t => by
              rw [Finset.sum_eq_single (⟨g * t, S.mul_mem hg t.2⟩ : S)]
              · simp
              · exact fun t' _ ht' => if_neg fun e => ht' (Subtype.ext e.symm)
              · simp
          rw [Finset.sum_congr rfl fun t _ => hin t, Finset.sum_const, Finset.card_univ,
            ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul, if_pos hg]
        · have hout : ∀ t t' : S, (if g * t = t' then (1 : R.toStarSubalgebra) else 0) = 0 :=
            fun t t' => if_neg fun e => hg (by
              have : g = t' * (t : G)⁻¹ := eq_mul_inv_of_mul_eq e
              rw [this]
              exact S.mul_mem t'.2 (S.inv_mem t.2))
          simp [hout, if_neg hg]

end Subfactor
