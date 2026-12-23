import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.DeadCrossing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SkeinAlternatingSum

/-!
# The second coefficient of the Conway skein under a switch

For a skein function with `v = 1`, a parameter `z` without constant term and the values of the
Conway polynomial on trivial links, the linear coefficient on two components is the linking
number times that of `z`. So a switch in one component changes the quadratic coefficient by the
linking number of the two parts of the smoothing.

## Main results

* `Canon.SkeinState.IsSkeinFunction.map`
* `Canon.SkeinState.IsSkeinFunction.two_mul_coeff_one`
* `Canon.SkeinState.IsSkeinFunction.two_mul_coeff_two_sub_switchAt`
-/

noncomputable section

open Finset PowerSeries

namespace Canon.SkeinState

variable {α : Type*} [DecidableEq α]

/-- A ring homomorphism takes skein functions to skein functions. -/
theorem IsSkeinFunction.map {R R' : Type*} [CommRing R] [CommRing R'] {v : Rˣ} {z : R} {g : ℕ → R}
    {n : ℕ} {F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → R}
    (hF : IsSkeinFunction v z g n F) (φ : R →+* R') :
    IsSkeinFunction (Units.map φ.toMonoidHom v) (φ z) (fun c => φ (g c)) n
      fun σ S o => φ (F σ S o) where
  skein σ S hS hn x hx o ho := by
    have h := congrArg φ (hF.skein σ S hS hn x hx o ho)
    simpa [smoothTerm] using h
  dependsOn σ S hS hn p q hpq := congrArg φ (hF.dependsOn σ S hS hn hpq)
  value σ S ts o hS hn hts ho := congrArg φ (hF.value σ S ts o hS hn hts ho)

variable [Fintype α] {R : Type*} [CommRing R] {z : R⟦X⟧} {g : ℕ → R⟦X⟧} {n : ℕ}
  {F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → R⟦X⟧}
  {σ : Equiv.Perm (α × Bool)} {S : Finset α} {ι : Type*} [DecidableEq ι] {cl : α × Bool → ι}

section

omit [Fintype α]

variable [Finite α]

/-- With `v = 1` and `z` without constant term the constant term only depends on the number of
components. -/
theorem IsSkeinFunction.constantCoeff_eq_value (hF : IsSkeinFunction 1 z g n F)
    (hz : constantCoeff z = 0) (hflat : IsFlat σ S) (hn : S.card ≤ n) (o : α → Bool) :
    constantCoeff (F σ S o) = constantCoeff (g (numCycles σ)) := by
  obtain ⟨ts, hts⟩ := exists_isTraversal σ
  refine eq_of_solvesSkein (p := 1) (q := -1) (M := S) (T := S) (U := S) (d := fun _ _ => (0 : R))
    (d' := fun _ _ => (0 : R)) (f := fun r => constantCoeff (F σ S r))
    (f' := fun _ => constantCoeff (g (numCycles σ))) (o := ascendingPattern ts.flatten)
    (Subset.refl S) (fun x hx r hr => ?_) (fun x _ r _ => by simp)
    (fun p q hpq => congrArg constantCoeff (hF.dependsOn σ S hflat hn hpq))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_ fun y hy hy' => absurd hy hy'
  · simpa [smoothTerm, hz] using congrArg constantCoeff (hF.skein σ S hflat hn x hx r hr)
  · show constantCoeff (F σ S _) = _
    rw [hF.value σ S ts _ hflat hn hts (isAscending_ascendingPattern S hts.nodup)]

end

/-- On two components the linear coefficient is the linking number times that of `z`. -/
theorem IsSkeinFunction.two_mul_coeff_one (hF : IsSkeinFunction 1 z g n F)
    (hz : constantCoeff z = 0) (hg₁ : g 1 = 1) (hg : ∀ c, 2 ≤ c → g c = 0) (hflat : IsFlat σ S)
    (hn : S.card ≤ n) (h2 : numCycles σ = 2) (hcl : ∀ v w, cl v = cl w ↔ σ.SameCycle v w)
    {a b : α × Bool} (hab : cl a ≠ cl b) (o : α → Bool) :
    2 * coeff 1 (F σ S o) = coeff 1 z * (pairWrithe cl S o (cl a) (cl b) : R) := by
  obtain ⟨P, Q, hts, ha, hb⟩ : ∃ P Q, IsTraversal σ [P, Q] ∧ a ∈ P ∧ b ∈ Q := by
    obtain ⟨ts, hts⟩ := exists_isTraversal σ
    obtain ⟨P, Q, rfl⟩ := List.length_eq_two.1 (hts.length_eq.trans h2)
    have hmem : ∀ v, v ∈ P ∨ v ∈ Q := fun v => by simpa using hts.complete v
    have hblk : ∀ {B}, B ∈ [P, Q] → a ∈ B → b ∉ B := fun hB h h' =>
      hab ((hcl a b).2 ((hts.isBlock _ hB).sameCycle h h'))
    rcases hmem a with h | h
    · exact ⟨P, Q, hts, h, (hmem b).resolve_left (hblk (by simp) h)⟩
    · exact ⟨Q, P, hts.perm (List.Perm.swap _ _ _), h,
        (hmem b).resolve_right (hblk (by simp) h)⟩
  have hmem : ∀ v, v ∈ P ∧ cl v = cl a ∨ v ∈ Q ∧ cl v = cl b := fun v => by
    rcases (by simpa using hts.complete v : v ∈ P ∨ v ∈ Q) with h | h
    · exact Or.inl ⟨h, (hcl v a).2 ((hts.isBlock P (by simp)).sameCycle h ha)⟩
    · exact Or.inr ⟨h, (hcl v b).2 ((hts.isBlock Q (by simp)).sameCycle h hb)⟩
  have hclσ : ∀ w, cl (σ w) = cl w := fun w =>
    (hcl _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  -- at the ascending pattern the second component lies above the first
  set r₀ := ascendingPattern [P, Q].flatten
  have hpair : pairWrithe cl S r₀ (cl a) (cl b) = 0 := by
    have hasc : IsAscending S r₀ (P ++ Q) := by
      simpa [r₀] using isAscending_ascendingPattern S hts.nodup
    obtain ⟨-, -, hPQ⟩ := isAscending_append.1 hasc
    have h := hflat.intersection_eq_zero (A := univ.filter fun w => cl w = cl a)
      (B := univ.filter fun w => cl w = cl b) (fun w => by simp [hclσ]) (fun w => by simp [hclσ])
      (disjoint_filter.2 fun w _ h h' => hab (h.symm.trans h'))
    rw [← neg_eq_zero, ← h, pairWrithe, ← sum_neg_distrib, sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [← sum_subset (subset_univ S) fun y _ hy => by simp [hy]]
    refine sum_congr rfl fun y hy => ?_
    rcases hmem (y, false) with ⟨hfP, hf⟩ | ⟨hfQ, hf⟩ <;>
      rcases hmem (y, true) with ⟨htP, ht⟩ | ⟨htQ, ht⟩
    · simp [hf, ht, hab]
    · simp [hf, ht, hab, hy, crossingSign, hPQ _ hfP _ htQ rfl hy]
    · simp [hf, ht, hab.symm, hy, crossingSign, hPQ _ htP _ hfQ rfl hy, Sym2.eq_swap]
    · simp [hf, ht, hab.symm]
  refine eq_of_solvesSkein (p := 1) (q := -1) (M := S) (T := S) (U := S)
    (d := fun x r => 2 * coeff 1 z * constantCoeff (F (smoothPerm σ x) (S.erase x) r))
    (d' := fun x r => coeff 1 z * (pairWrithe cl S r (cl a) (cl b) : R) -
      coeff 1 z * (pairWrithe cl S (switchAt r x) (cl a) (cl b) : R))
    (f := fun r => 2 * coeff 1 (F σ S r))
    (f' := fun r => coeff 1 z * (pairWrithe cl S r (cl a) (cl b) : R)) (o := r₀)
    (Subset.refl S) (fun x hx r hr => ?_) (fun x _ r _ => by simp; ring)
    (fun p q hpq => congrArg (fun t => 2 * coeff 1 t) (hF.dependsOn σ S hflat hn hpq))
    (fun p q hpq => congrArg (fun t : ℤ => coeff 1 z * (t : R)) (sum_congr rfl fun y hy => by
      rw [crossingSign, crossingSign, hpq y hy]))
    (fun x hx r _ hr => ?_) ?_ fun y hy hy' => absurd hy hy'
  · have h := congrArg (coeff 1) (hF.skein σ S hflat hn x hx r hr)
    simp [smoothTerm, coeff_mul, Nat.antidiagonal_succ, hz] at h
    simp
    linear_combination 2 * h
  · rw [hF.constantCoeff_eq_value hz (hflat.smooth hx) (card_erase_le.trans hn), ← mul_sub]
    have hsum : pairWrithe cl S r (cl a) (cl b) - pairWrithe cl S (switchAt r x) (cl a) (cl b) =
        if s(cl (x, false), cl (x, true)) = s(cl a, cl b) then 2 else 0 := by
      rw [pairWrithe, pairWrithe, ← sum_sub_distrib, sum_eq_single_of_mem x hx fun y _ hy => by
        simp [crossingSign, switchAt_apply_of_ne hy]]
      split_ifs with h <;> simp [crossingSign, hr]
    rw [← Int.cast_sub, hsum]
    by_cases hc : σ.SameCycle (x, false) (x, true)
    · rw [(smoothPerm_of_sameCycle hc).1, h2, hg _ (by norm_num), map_zero, if_neg fun h => ?_]
      · simp
      rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hab (h₁.symm.trans (((hcl _ _).2 hc).trans h₂))
      · exact hab (h₂.symm.trans (((hcl _ _).2 hc).symm.trans h₁))
    · have h₁ := (smoothPerm_of_not_sameCycle hc).1
      rw [h2] at h₁
      rw [show numCycles (smoothPerm σ x) = 1 by omega, hg₁, map_one, if_pos ?_]
      · push_cast; ring
      have hne : cl (x, false) ≠ cl (x, true) := fun h => hc ((hcl _ _).1 h)
      rcases hmem (x, false) with ⟨-, h⟩ | ⟨-, h⟩ <;>
        rcases hmem (x, true) with ⟨-, h'⟩ | ⟨-, h'⟩ <;> simp_all [Sym2.eq_swap]
  · show 2 * coeff 1 (F σ S r₀) = coeff 1 z * (pairWrithe cl S r₀ (cl a) (cl b) : R)
    rw [hF.value σ S [P, Q] r₀ hflat hn hts (isAscending_ascendingPattern S hts.nodup), h2,
      hg 2 le_rfl, hpair]
    simp

/-- A switch in a single component changes twice the quadratic coefficient by the sign of the
crossing and the linking of the two parts of the smoothing. -/
theorem IsSkeinFunction.two_mul_coeff_two_sub_switchAt (hF : IsSkeinFunction 1 z g n F)
    (hz : constantCoeff z = 0) (hg₁ : g 1 = 1) (hg : ∀ c, 2 ≤ c → g c = 0) (hflat : IsFlat σ S)
    (hn : S.card ≤ n) (h1 : numCycles σ = 1) {x : α} (hx : x ∈ S)
    (hcl : ∀ v w, cl v = cl w ↔ (smoothPerm σ x).SameCycle v w) (o : α → Bool) :
    2 * coeff 2 (F σ S o - F σ S (switchAt o x)) =
      (crossingSign o x : R) * coeff 1 z ^ 2 *
        (pairWrithe cl (S.erase x) o (cl (x, false)) (cl (x, true)) : R) := by
  have hxs : σ.SameCycle (x, false) (x, true) := by
    by_contra h
    have := (smoothPerm_of_not_sameCycle h).1
    have : 0 < numCycles (smoothPerm σ x) :=
      have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid (smoothPerm σ x))) :=
        ⟨Quotient.mk _ (x, false)⟩
      Nat.card_pos
    omega
  obtain ⟨hcyc, hns, -⟩ := smoothPerm_of_sameCycle hxs
  have hne : cl (x, false) ≠ cl (x, true) := fun h => hns ((hcl _ _).1 h)
  have hn' : (S.erase x).card ≤ n := card_erase_le.trans hn
  have key : ∀ r : α → Bool, r x = false → 2 * coeff 2 (F σ S r - F σ S (switchAt r x)) =
      coeff 1 z ^ 2 * (pairWrithe cl (S.erase x) r (cl (x, false)) (cl (x, true)) : R) := by
    intro r hr
    have h := congrArg (coeff 2) (hF.skein σ S hflat hn x hx r hr)
    simp [smoothTerm, coeff_mul, Nat.antidiagonal_succ, hz,
      hF.constantCoeff_eq_value hz (hflat.smooth hx) hn' r, hcyc, h1, hg 2 le_rfl] at h
    have h' := hF.two_mul_coeff_one hz hg₁ hg (hflat.smooth hx) hn' (by rw [hcyc, h1]) hcl hne r
    rw [map_sub]
    linear_combination 2 * h + coeff 1 z * h'
  cases ho : o x
  · rw [key o ho]; simp [crossingSign, ho]
  · have hsw := key (switchAt o x) (by simp [ho])
    rw [switchAt_switchAt, map_sub] at hsw
    have e : pairWrithe cl (S.erase x) (switchAt o x) (cl (x, false)) (cl (x, true)) =
        pairWrithe cl (S.erase x) o (cl (x, false)) (cl (x, true)) := sum_congr rfl fun y hy => by
      simp [crossingSign, switchAt_apply_of_ne (mem_erase.1 hy).1]
    rw [e] at hsw
    simp [crossingSign, ho]
    linear_combination -hsw

end Canon.SkeinState

end
