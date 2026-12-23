import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.DeepProducts
import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.ClosureValue

/-!
# Deep products close to zero

The class of the closure of a braid followed by the cycle, extended linearly, kills every product
of factors of weight more than `k`. The first factor is moved, one place at a time and modulo
shorter products and products of larger weight, to a further block of strands, where the class is
additive and so kills it.

## Main definitions

* `Canon.CommutatorClass.cycleValue`

## Main results

* `Canon.CommutatorClass.cycleValue_eq_zero`
-/

noncomputable section

namespace Canon.CommutatorClass

open BraidGroup
open MonoidAlgebra (single mapDomainAlgHom)

variable {k n m : ℕ}

/-- The class of the closure with the cycle, extended to combinations of braids. -/
def cycleValue (k n : ℕ) : MonoidAlgebra ℤ (BraidGroup n) →ₗ[ℤ] CommutatorClass k :=
  closureExtend (ofType k) ∘ₗ LinearMap.mulRight ℤ (single (cycleBraid n) 1)

theorem cycleValue_single (g : BraidGroup n) :
    cycleValue k n (single g 1) = closureValue (ofType k) (g * cycleBraid n) := by
  simp [cycleValue, closureExtend, MonoidAlgebra.single_mul_single]

theorem cycleValue_eq_mk {g : BraidGroup n} {K : Knot} (h : IsClosure (g * cycleBraid n) K.1) :
    cycleValue k n (single g 1) = mk k K := by
  rw [cycleValue_single, closureValue_eq _ h]
  rfl

/-- A braid at the bottom goes to the top, moved by the cycle. -/
theorem cycleValue_mul_single {t t' : BraidGroup n} (h : t * cycleBraid n = cycleBraid n * t')
    (y : MonoidAlgebra ℤ (BraidGroup n)) :
    cycleValue k n (y * single t 1) = cycleValue k n (single t' 1 * y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
  | single g r =>
    have e : closureValue (ofType k) (g * t * cycleBraid n) =
        closureValue (ofType k) (t' * g * cycleBraid n) := by
      rw [mul_assoc g, h, ← mul_assoc, ← closureValue_conj _ t' (g * cycleBraid n * t')]
      group
    have := congrArg (r • ·) e
    simpa [cycleValue, closureExtend, MonoidAlgebra.single_mul_single] using this

/-- Straight strands on the right keep the class. -/
theorem cycleValue_inclusion {N : ℕ} (h : n + 1 ≤ N) (y : MonoidAlgebra ℤ (BraidGroup (n + 1))) :
    cycleValue k N (mapDomainAlgHom ℤ ℤ (inclusion h) y) = cycleValue k (n + 1) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g r =>
    suffices e : closureValue (ofType k) (inclusion h g * cycleBraid N) =
        closureValue (ofType k) (g * cycleBraid (n + 1)) by
      simpa [cycleValue, closureExtend, MonoidAlgebra.single_mul_single] using congrArg (r • ·) e
    induction N, h using Nat.le_induction with
    | base => rw [BraidGroup.inclusion_le_refl]
    | succ N h ih =>
      obtain ⟨N, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      rw [← ih, closureValue_markov _ (markovEquivalent_cycleBraid_succ (inclusion h g)),
        inclusion_inclusion]

/-- Braids on separate blocks have the sum of the classes. -/
theorem cycleValue_sum {g : BraidGroup (n + 1)} (hg : g ∈ pureBraidGroup (n + 1))
    {h : BraidGroup (m + 1)} (hh : h ∈ pureBraidGroup (m + 1)) :
    cycleValue k (n + m + 2) (single (inclusion (show n + 1 ≤ n + m + 2 by omega) g *
        shift (n + 1) (show n + 1 + (m + 1) ≤ n + m + 2 by omega) h) 1) =
      cycleValue k (n + 1) (single g 1) + cycleValue k (m + 1) (single h 1) := by
  obtain ⟨K₁, h₁⟩ := exists_knot_cycleBraid hg
  obtain ⟨K₂, h₂⟩ := exists_knot_cycleBraid hh
  obtain ⟨K, hK⟩ := Knot.exists_isConnectedSum K₁ K₂
  rw [cycleValue_eq_mk h₁, cycleValue_eq_mk h₂, mk_sum hK,
    cycleValue_eq_mk (isClosure_cycleBraid_sum h₁ h₂ hK)]

theorem mapDomain_deltaProd (f : BraidGroup n →* BraidGroup m) (l : List (BraidGroup n × ℕ)) :
    mapDomainAlgHom ℤ ℤ f (deltaProd l) = deltaProd (l.map fun q => (f q.1, q.2)) := by
  induction l with
  | nil => simp [deltaProd]
  | cons q l ih =>
    rw [deltaProd_cons, map_mul, ih, List.map_cons, deltaProd_cons, mapDomain_groupDelta]

/-- A factor on a further block kills a product with factors. -/
theorem cycleValue_block {x : BraidGroup (m + 1)} (hx : x ∈ pureBraidGroup (m + 1)) :
    ∀ {l : List (BraidGroup (n + 1) × ℕ)}, IsDeepList l → ∀ {b : BraidGroup (n + 1)},
      b ∈ pureBraidGroup (n + 1) →
      cycleValue k (n + m + 2) (mapDomainAlgHom ℤ ℤ
          (inclusion (show n + 1 ≤ n + m + 2 by omega)) (single b 1 * deltaProd l) *
        groupDelta (shift (n + 1) (show n + 1 + (m + 1) ≤ n + m + 2 by omega) x)) =
      if l = [] then cycleValue k (m + 1) (single x 1) else 0
  | [], _, b, hb => by
    rw [if_pos rfl, deltaProd, List.map_nil, List.prod_nil, mul_one, groupDelta, mul_sub, mul_one,
      map_sub, cycleValue_inclusion]
    have e : mapDomainAlgHom ℤ ℤ (inclusion (show n + 1 ≤ n + m + 2 by omega))
        (single b (1 : ℤ)) * single (shift (n + 1)
          (show n + 1 + (m + 1) ≤ n + m + 2 by omega) x) 1 =
        single (inclusion (show n + 1 ≤ n + m + 2 by omega) b * shift (n + 1)
          (show n + 1 + (m + 1) ≤ n + m + 2 by omega) x) 1 := by
      simp [MonoidAlgebra.single_mul_single]
    rw [e, cycleValue_sum hb hx, add_sub_cancel_left]
  | q :: l, hl, b, hb => by
    obtain ⟨hq, hl'⟩ := List.forall_mem_cons.1 hl
    have hbq := mul_mem hb (lowerCentralSeries_le_pure _ _ hq)
    rw [if_neg (List.cons_ne_nil _ _), deltaProd_cons, groupDelta, sub_mul, one_mul, mul_sub,
      ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, map_sub, sub_mul, map_sub,
      cycleValue_block hx hl' hbq, cycleValue_block hx hl' hb, sub_self]

/-- The class kills single factors of depth at least `k`. -/
theorem cycleValue_eq_zero_one {D : ℕ} (hD : k < D)
    {y : MonoidAlgebra ℤ (BraidGroup (n + 1))} (hy : y ∈ deepProducts (n + 1) 1 D) :
    cycleValue k (n + 1) y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, l, hl, hs, hw, rfl⟩ := hy
    obtain ⟨⟨x, i⟩, rfl⟩ := List.length_eq_one_iff.1 hs
    have hx : x ∈ (pureBraidGroup (n + 1)).lowerCentralSeries i := hl (x, i) (by simp)
    obtain ⟨K, hK⟩ := exists_knot_cycleBraid hb
    obtain ⟨K', hK'⟩ := exists_knot_cycleBraid (mul_mem hb (lowerCentralSeries_le_pure _ _ hx))
    have h₁ : IsClosure (cycleBraid (n + 1) * b) K.1 := by simpa [mul_assoc] using hK.conj b
    have h₂ : IsClosure (cycleBraid (n + 1) * b * x) K'.1 := by
      simpa [mul_assoc] using hK'.conj (b * x)
    have hk := Subgroup.lowerCentralSeries_antitone _
      (show k ≤ i by simp [weight] at hw; omega) hx
    simp [deltaProd, groupDelta, mul_sub, MonoidAlgebra.single_mul_single,
      cycleValue_eq_mk hK, cycleValue_eq_mk hK', mk_eq_of_commutator hk h₁ h₂]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The class kills products of weight more than `k`. -/
theorem cycleValue_eq_zero : ∀ (s : ℕ) {D : ℕ}, k < D →
    ∀ {y : MonoidAlgebra ℤ (BraidGroup (n + 1))}, y ∈ deepProducts (n + 1) (s + 1) D →
      cycleValue k (n + 1) y = 0 := by
  intro s
  induction s generalizing n with
  | zero => exact fun hD y hy => cycleValue_eq_zero_one hD hy
  | succ s ih =>
    suffices h : ∀ (r : ℕ) (n D : ℕ), k < D → (s + 2) * (k + 1) ≤ D + r →
        ∀ {y : MonoidAlgebra ℤ (BraidGroup (n + 1))}, y ∈ deepProducts (n + 1) (s + 2) D →
          cycleValue k (n + 1) y = 0 by
      intro D hD y hy
      exact h _ n D hD (Nat.le_add_left _ D) hy
    intro r
    induction r with
    | zero =>
      intro n D hD hr y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, l, hl, hs, hw, rfl⟩ := hy
        have hex : ∃ q ∈ l, k ≤ q.2 := by
          by_contra hne
          push Not at hne
          have : weight l ≤ l.length * k := by
            have h' := List.sum_le_card_nsmul (l.map fun q => q.2 + 1) k fun a ha => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
              exact hne q hq
            simpa [weight] using h'
          rw [hs] at this
          nlinarith
        have h₁ := single_mul_mem_deepProducts hb (deltaProd_mem_of_depth hl hex)
        exact cycleValue_eq_zero_one k.lt_succ_self h₁
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]
    | succ r ihr =>
      intro n D hD hr y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, l, hl, hs, hw, rfl⟩ := hy
        obtain ⟨⟨x, i⟩, R, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
        obtain ⟨hx, hR⟩ := List.forall_mem_cons.1 hl
        rw [weight_cons] at hw
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hs
        -- the first factor is brought before the pure braid
        have h₁ : cycleValue k (n + 1) (single b 1 * deltaProd ((x, i) :: R)) =
            cycleValue k (n + 1) (groupDelta x * (single b 1 * deltaProd R)) := by
          refine (sub_eq_zero.1 ?_).symm
          rw [← map_sub, deltaProd_cons, ← mul_assoc, ← mul_assoc, ← sub_mul]
          refine ihr n (i + 2 + weight R) (by omega) (by omega) ?_
          simpa [hs] using groupDelta_comm_single_mem hx hb hR
        -- there it moves from place to place
        let f := inclusion (show n + 1 ≤ n + n + 2 by omega)
        let R' := R.map fun q => (f q.1, q.2)
        let Y : MonoidAlgebra ℤ (BraidGroup (n + n + 2)) := single (f b) 1 * deltaProd R'
        have hR' : IsDeepList R' := fun q hq => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          exact inclusion_mem_lowerCentralSeries _ (hR p hp)
        have hRl : R'.length = s + 1 := by simp [R', hs]
        have hRw : weight R' = weight R := by simp [R', weight, Function.comp_def]
        have hY : mapDomainAlgHom ℤ ℤ f (single b 1 * deltaProd R) = Y := by
          rw [map_mul, mapDomain_deltaProd]
          simp [Y, R', f]
        have h₂ : ∀ (j : ℕ) (hj : j + (n + 1) ≤ n + n + 2),
            cycleValue k (n + n + 2) (groupDelta (shift j hj x) * Y) =
              cycleValue k (n + 1) (groupDelta x * (single b 1 * deltaProd R)) := by
          intro j
          induction j with
          | zero =>
            intro hj
            rw [← hY, shift_zero, ← mapDomain_groupDelta (R := ℤ) f, ← map_mul,
              cycleValue_inclusion]
          | succ j ihj =>
            intro hj
            have hd := shift_mem_lowerCentralSeries (show j + (n + 1) ≤ n + n + 2 by omega) hx
            rw [← ihj (by omega)]
            have hv : cycleValue k (n + n + 2) (groupDelta (shift j (by omega) x) * Y) =
                cycleValue k (n + n + 2) (Y * groupDelta (shift j (by omega) x)) := by
              refine sub_eq_zero.1 ?_
              rw [← map_sub, show groupDelta (shift j (by omega) x) * Y -
                Y * groupDelta (shift j (by omega) x) =
                  (groupDelta (shift j (by omega) x) * single (f b) 1 -
                    single (f b) 1 * groupDelta (shift j (by omega) x)) * deltaProd R' +
                  single (f b) 1 * (groupDelta (shift j (by omega) x) * deltaProd R' -
                    deltaProd R' * groupDelta (shift j (by omega) x)) by
                simp only [Y]; noncomm_ring, map_add]
              have hfb := inclusion_mem_pure (show n + 1 ≤ n + n + 2 by omega) hb
              have a₁ := groupDelta_comm_single_mem hd hfb hR'
              have a₂ := single_mul_mem_deepProducts hfb (groupDelta_comm_deltaProd_mem hd hR')
              rw [hRl, hRw] at a₁ a₂
              rw [ihr (n + n + 1) (i + 2 + weight R) (by omega) (by omega) a₁,
                ih (n := n + n + 1) (D := i + 1 + weight R) (by omega) a₂, add_zero]
            rw [hv, groupDelta, groupDelta, mul_sub, sub_mul, map_sub, map_sub, mul_one, one_mul,
              cycleValue_mul_single (shift_mul_cycleBraid hj x)]
        rw [h₁, ← h₂ (n + 1) (by omega)]
        have hc : Commute Y (groupDelta (shift (n + 1)
            (show n + 1 + (n + 1) ≤ n + n + 2 by omega) x)) := by
          rw [← hY, groupDelta]
          refine Commute.sub_right ?_ (Commute.one_right _)
          generalize single b (1 : ℤ) * deltaProd R = Y₀
          induction Y₀ using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => rw [map_add]; exact ha.add_left hb
          | single g r =>
            simp [Commute, SemiconjBy, MonoidAlgebra.single_mul_single,
              (commute_inclusion_shift le_rfl (show n + 1 ≤ n + n + 2 by omega)
                (show n + 1 + (n + 1) ≤ n + n + 2 by omega) g x).eq, f]
        rw [← hc.eq, ← hY, cycleValue_block (lowerCentralSeries_le_pure _ _ hx) hR hb,
          if_neg (by rintro rfl; simp at hs)]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]

end Canon.CommutatorClass

end
