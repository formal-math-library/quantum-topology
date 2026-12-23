import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BarSymmetrisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.LeadingTerm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Orthonormal
import Canon.Other.Proofs.QuantumGroup.CanonicalBasis
import Mathlib.Data.Finsupp.Weight

/-!
# The canonical basis is a family with prescribed leading terms

A family of bar-invariant elements of the integral form that spans it over `ℤ[q, q⁻¹]`, is
orthonormal modulo `q` and has leading terms `θ_i^(n) G t` with `ẽ i (G t) ≡ 0` is the canonical
basis: the signed basis is the family and its negatives, and the leading term fixes the sign.

## Main statements

* `Canon.NegativeHalf.exists_eq_or_eq_neg_of_mem_signedBasis`
* `Canon.NegativeHalf.canonicalBasis_eq_range`
-/

noncomputable section

open Finsupp (linearCombination)

namespace Canon.NegativeHalf

open CrystalLattice

variable {I : Type*} {D : CartanDatum I}

/-- An integral, bar-invariant element of norm one modulo `q` is in the signed basis. -/
lemma mem_signedBasis_of_isSmall {x : NegativeHalf D} (hU : x ∈ integralForm D)
    (hbar : bar x = x) (hn : IsSmall (form D x x - 1)) : x ∈ signedBasis D :=
  ⟨hU, hbar, isCongrModQ_iff.2 ⟨form_mem_integralExpansion hU hU, by simpa using hn⟩⟩

/-- A bar-invariant element of `ℤ[q, q⁻¹]` regular at zero is an integer. -/
lemma exists_eq_intCast {c : RatFunc ℚ} (hc : c ∈ integralLaurent) (hbar : barQ c = c)
    (h : c ∈ regularAtZero) : ∃ z : ℤ, c = z := by
  obtain ⟨r, rfl⟩ := exists_eq_algebraMap_of_mem_regularAtZero
    (mem_rationalLaurent_of_mem_integralLaurent hc) h (hbar.symm ▸ h)
  obtain ⟨z, hz⟩ := mem_integralExpansion.1 (integralLaurent_le_integralExpansion hc) 0
  refine ⟨z, ?_⟩
  rw [eq_ratCast (algebraMap ℚ (RatFunc ℚ)), map_ratCast,
    ← map_ratCast (HahnSeries.C (Γ := ℤ) (R := ℚ)), Rat.cast_id, HahnSeries.C_apply,
    HahnSeries.coeff_single_same] at hz
  rw [← hz, map_intCast]

variable {σ : Type*} {G : σ → NegativeHalf D}

/-- An element of the signed basis is plus or minus a member of a bar-invariant, nearly
orthonormal family in whose `ℤ[q, q⁻¹]`-span it lies. -/
theorem exists_eq_or_eq_neg_of_mem_signedBasis (hG : IsNearlyOrthonormal (form D) G)
    (hbar : ∀ s, bar (G s) = G s) {x : NegativeHalf D} (hx : x ∈ signedBasis D)
    {c : σ →₀ RatFunc ℚ} (hc : ∀ s, c s ∈ integralLaurent)
    (hxc : linearCombination (RatFunc ℚ) G c = x) : ∃ s, x = G s ∨ x = -G s := by
  classical
  obtain ⟨-, hxbar, hn⟩ := hx
  obtain ⟨-, hn⟩ := isCongrModQ_iff.1 hn
  rw [Int.cast_one, ← hxc] at hn
  have hb : ∀ s, barQ (c s) = c s := by
    have e : linearCombination (RatFunc ℚ) G (c.mapRange barQ (map_zero _)) =
        linearCombination (RatFunc ℚ) G c := by
      conv_rhs => rw [hxc, ← hxbar, ← hxc]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
        Finsupp.sum_mapRange_index (by simp)]
      exact Finset.sum_congr rfl fun s _ => by simp [bar_smul, hbar s]
    exact fun s => by simpa using DFunLike.congr_fun (hG.linearIndependent e) s
  have hreg := hG.regular_coeff (mem_of_sub_one hn)
  choose z hz using fun s => exists_eq_intCast (hc s) (hb s) (hreg s)
  have hsum : ∑ t ∈ c.support, z t ^ 2 = 1 := by
    have h := (hG.isSmall_norm_sub_sum_sq hreg).sub hn
    rw [sub_sub_sub_cancel_left, Finset.sum_congr rfl fun t _ => by rw [hz t]] at h
    have h' : IsSmall (algebraMap ℚ (RatFunc ℚ) (((1 - ∑ t ∈ c.support, z t ^ 2 : ℤ) : ℚ))) := by
      simpa using h
    rw [isSmall_algebraMap_iff, Int.cast_eq_zero, sub_eq_zero] at h'
    exact h'.symm
  obtain ⟨s, hs, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hrest : ∀ t ∈ c.support, t ≠ s → z t ^ 2 = 0 := fun t ht hts => by
    have h1 : z s ^ 2 + z t ^ 2 ≤ 1 := hsum ▸ by
      rw [← Finset.sum_pair (f := fun u => z u ^ 2) hts.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hs
        (Finset.singleton_subset_iff.2 ht)) fun _ _ _ => sq_nonneg _
    have := sq_nonneg (z t)
    have := sq_pos_of_ne_zero (fun e => hs0 (by rw [e]; simp) : z s ≠ 0)
    omega
  have hzs : z s ^ 2 = 1 := by rw [← hsum, Finset.sum_eq_single_of_mem s hs hrest]
  have hx' : x = c s • G s := by
    rw [← hxc, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_eq_single_of_mem s hs fun t ht hts => by
        simp [hz t, (pow_eq_zero_iff two_ne_zero).1 (hrest t ht hts)]]
  refine ⟨s, ?_⟩
  rcases sq_eq_one_iff.1 hzs with e | e <;> simp [hx', hz s, e]

/-- A family with these properties is the canonical basis. Here `deg s` is the degree of `G s`;
for `s` of non-zero degree some `i` has the bottom component of `G s` in `qL(∞)`. -/
theorem canonicalBasis_eq_range (deg : σ → I →₀ ℕ) (hU : ∀ s, G s ∈ integralForm D)
    (hbar : ∀ s, bar (G s) = G s) (hL : ∀ s, G s ∈ crystalLattice D)
    (hG : IsNearlyOrthonormal (form D) G)
    (hspan : ∀ x ∈ integralForm D, ∃ c : σ →₀ RatFunc ℚ,
      (∀ s, c s ∈ integralLaurent) ∧ linearCombination (RatFunc ℚ) G c = x)
    (hnull : ∀ s, G s ∉ qMul (crystalLattice D))
    (hsmall : ∀ x ∈ qMul (crystalLattice D), ∀ y ∈ crystalLattice D, IsSmall (form D x y))
    (hone : ∃ s, G s = 1) (hdeg : ∀ s, deg s = 0 → G s = 1)
    (hlead : ∀ s i, ∃ (n : ℕ) (t : σ), Finsupp.single i n + deg t = deg s ∧
      kashiwaraE D i (G t) ∈ qMul (crystalLattice D) ∧
      ∃ z, G s - dividedPower i n * G t = theta i ^ (n + 1) * z)
    (hbottom : ∀ s, deg s ≠ 0 → ∃ i, kerComponent D i 0 (G s) ∈ qMul (crystalLattice D)) :
    canonicalBasis D = Set.range G := by
  have hne : ∀ {t i}, kashiwaraE D i (G t) ∈ qMul (crystalLattice D) →
      kerComponent D i 0 (G t) ≠ 0 := fun ht h0 =>
    hnull _ (mem_qMul_of_kerComponent_zero_eq_zero h0 ht)
  have hnot : ∀ {t i}, kashiwaraE D i (G t) ∈ qMul (crystalLattice D) →
      ∀ z, G t ≠ theta i * z := fun ht z hz => hne ht (kerComponent_zero_eq_zero_iff.2 ⟨z, hz⟩)
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · induction hx with
    | one => exact hone
    | leading i n x y hn hx hy hyi hlead' ih =>
      obtain ⟨r, rfl⟩ := ih
      obtain ⟨m', t', -, ht', z', hz'⟩ := hlead r i
      obtain rfl : m' = 0 := by
        by_contra hm
        refine hne (t := t') (i := i) ht' ?_
        have h := kerComponent_of_leading (a := m') le_rfl ⟨z', hz'⟩
        rw [if_pos rfl] at h
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
        have h' := kerComponent_of_leading (a := 0) (Nat.zero_le _) ⟨z', hz'⟩
        rw [if_neg (by omega), kerComponent_zero_eq_zero_iff] at h'
        obtain ⟨w, hw⟩ := h'
        exact absurd hw (hyi w)
      have hyt : kerComponent D i 0 (G r) = kerComponent D i 0 (G t') := by
        simpa using kerComponent_of_leading (a := 0) le_rfl ⟨z', hz'⟩
      obtain ⟨c, hc, hxc⟩ := hspan x hx.1
      obtain ⟨s, hs⟩ := exists_eq_or_eq_neg_of_mem_signedBasis hG hbar hx hc hxc
      obtain ⟨m, t, -, ht, z, hz⟩ := hlead s i
      have hxn : ∀ a ≤ n, kerComponent D i a x =
          if a = n then kerComponent D i 0 (G r) else 0 := fun a ha =>
        kerComponent_of_leading ha hlead'
      have hsm : ∀ a ≤ m, kerComponent D i a (G s) =
          if a = m then kerComponent D i 0 (G t) else 0 := fun a ha =>
        kerComponent_of_leading ha ⟨z, hz⟩
      have hr0 : kerComponent D i 0 (G r) ≠ 0 := hyt ▸ hne ht'
      obtain rfl : m = n := by
        rcases lt_trichotomy m n with h | h | h
        · refine absurd ((hxn m h.le).trans (if_neg h.ne)) ?_
          rcases hs with rfl | rfl <;> simp [hsm m le_rfl, hne ht]
        · exact h
        · refine absurd ((hxn n le_rfl).trans (if_pos rfl)) ?_
          rcases hs with rfl | rfl <;> simp [hsm n h.le, h.ne, Ne.symm hr0]
      have key : ∀ ε : RatFunc ℚ, x = ε • G s → ε = 1 ∨ ε = -1 → x = G s := by
        intro ε hε hε'
        have h0 : kerComponent D i 0 (G t' - ε • G t) = 0 := by
          rw [map_sub, map_smul, ← hyt, sub_eq_zero]
          have := hxn m le_rfl
          rw [hε, map_smul, hsm m le_rfl, if_pos rfl, if_pos rfl] at this
          exact this.symm
        have hεr : ε ∈ regularAtZero := by rcases hε' with rfl | rfl <;> simp [one_mem]
        have hq : G t' - ε • G t ∈ qMul (crystalLattice D) :=
          mem_qMul_of_kerComponent_zero_eq_zero h0 (by
            rw [map_sub, map_smul]
            exact sub_mem ht' (smul_mem_of_mem hεr ht))
        have h1 := (hsmall _ hq _ (hL t')).sub (hG.diag t')
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          show form D (G t') (G t') - ε * form D (G t) (G t') - (form D (G t') (G t') - 1) =
            1 - ε * form D (G t) (G t') by ring] at h1
        rcases hε' with rfl | rfl
        · rw [hε, one_smul]
        · rcases eq_or_ne t t' with rfl | htt
          · have h2 := h1.sub (hG.diag t)
            rw [show (1 : RatFunc ℚ) - -1 * form D (G t) (G t) - (form D (G t) (G t) - 1) =
              algebraMap ℚ _ 2 by rw [map_ofNat]; ring, isSmall_algebraMap_iff] at h2
            exact absurd h2 two_ne_zero
          · refine absurd ?_ not_isSmall_one
            simpa using h1.sub (hG.offDiag t t' htt)
      rcases hs with hs | hs
      · exact ⟨s, (key 1 (by rw [one_smul]; exact hs) (.inl rfl)).symm⟩
      · exact ⟨s, (key (-1) (by rw [neg_one_smul]; exact hs) (.inr rfl)).symm⟩
  · rintro ⟨s, rfl⟩
    induction hk : (deg s).degree using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      rcases eq_or_ne (deg s) 0 with h0 | h0
      · exact (hdeg s h0).symm ▸ IsCanonical.one
      obtain ⟨i, hi⟩ := hbottom s h0
      obtain ⟨n, t, hnt, ht, hz⟩ := hlead s i
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
        subst h
        have e : kerComponent D i 0 (G s) = kerComponent D i 0 (G t) := by
          simpa using kerComponent_of_leading (a := 0) le_rfl hz
        refine hnull t ?_
        have h1 := map_mem_qMul (kashiwaraF D i) (map_mem_wordLattice i) ht
        rw [kashiwaraF_kashiwaraE, ← e] at h1
        exact sub_add_cancel (G t) (kerComponent D i 0 (G s)) ▸ add_mem h1 hi
      refine IsCanonical.leading i n _ (G t) hn
        (mem_signedBasis_of_isSmall (hU s) (hbar s) (hG.diag s))
        (ih _ ?_ t rfl) (hnot ht) hz
      rw [← hk, ← hnt, map_add, Finsupp.degree_single]
      omega

end Canon.NegativeHalf

end
