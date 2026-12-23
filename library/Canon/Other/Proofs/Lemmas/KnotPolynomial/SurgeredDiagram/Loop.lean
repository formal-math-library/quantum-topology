import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.AlexanderFactor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.DeadCrossing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Solutions
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SelfSwitch

/-!
# The level of the loop at a self crossing is its linking number with the knot

At a crossing of a component with itself the smoothing splits the component in two. The signs of
the crossings of either part with `K` add up, up to sign, to twice the level of the loop that
runs from one visit of the crossing to the other, so to twice a linking number.

## Main results

* `Canon.LinkDiagram.pairWrithe_splitLabel_nextVisit`
* `Canon.LinkDiagram.sq_pairWrithe_splitLabel_visitPerm`
-/

noncomputable section

open Function Finset
open Canon.SkeinState (smoothPerm splitLabel pairWrithe crossingSign)

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {K : D.Component} {x : Fin D.numCrossings}

theorem crossingSign_upperVisit_eq_sign (c : Fin D.numCrossings) :
    crossingSign D.upperVisit c = D.sign c := by
  cases h : D.isPositive c <;> simp [crossingSign, upperVisit, sign, h]

/-- A weight that is constant along a smoothing pairs symmetrically with the degree. -/
theorem sum_sign_mul_knotDegree_comm (hD : D.IsPlanar)
    (hx : D.componentAt (x, false) = D.componentAt (x, true)) (hxK : D.componentAt (x, true) ≠ K)
    {y : Fin D.numCrossings × Bool → ℤ} (hy : ∀ v, y (smoothPerm D.nextVisit x v) = y v) :
    ∑ c, D.sign c * (y (c, false) * D.knotDegree K (c, true)) =
      ∑ c, D.sign c * (D.knotDegree K (c, false) * y (c, true)) := by
  classical
  obtain ⟨left, hleft⟩ := exists_leftPotential hD (z := D.knotDegree K) fun v => by
    rw [knotDegree, knotDegree, componentAt_nextVisit]
  have h0 : ∀ b, D.knotDegree K (x, b) = 0 := fun b => if_neg (by cases b <;> simp [hx, hxK])
  have hnext : ∀ v, left (D.nextVisit v) = left (smoothPerm D.nextVisit x v) := fun v => by
    by_cases hv : v.1 = x
    · obtain ⟨c, b⟩ := v
      obtain rfl : c = x := hv
      obtain ⟨e₁, e₂, e₃⟩ := hleft c
      rw [SkeinState.smoothPerm_apply_visit]
      cases b <;> simp [e₁, e₂, e₃ (h0 _) (h0 _), h0]
    · rw [SkeinState.smoothPerm_apply_of_ne hv]
  have htot : ∑ v, (y v : ℝ) * (left (D.nextVisit v) - left v) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hnext]
    rw [sub_eq_zero]
    refine Eq.trans ?_
      (Equiv.sum_comp (smoothPerm D.nextVisit x) fun v => (y v : ℝ) * left v)
    exact sum_congr rfl fun v _ => by rw [hy]
  have hterm : ∀ c, (y (c, true) : ℝ) * (left (D.nextVisit (c, true)) - left (c, true)) +
      (y (c, false) : ℝ) * (left (D.nextVisit (c, false)) - left (c, false)) =
      ((D.sign c * (y (c, false) * D.knotDegree K (c, true)) -
        D.sign c * (D.knotDegree K (c, false) * y (c, true)) : ℤ) : ℝ) := fun c => by
    obtain ⟨e₁, e₂, -⟩ := hleft c
    rw [e₁, e₂]
    push_cast
    ring
  rw [Fintype.sum_prod_type] at htot
  simp only [Fintype.sum_bool, hterm] at htot
  rw [← Int.cast_sum, Int.cast_eq_zero, sum_sub_distrib, sub_eq_zero] at htot
  exact htot

/-- The visits of the part of the component that does not contain the loop from the upper visit
to the lower one gather minus the level of the loop. -/
theorem sum_levelStep_smoothPerm (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (hx : D.componentAt (x, false) = D.componentAt (x, true)) (hxK : D.componentAt (x, true) ≠ K)
    {n : ℕ} (hn : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < minimalPeriod D.nextVisit (x, true)) :
    ∑ w, (open scoped Classical in
      if (smoothPerm D.nextVisit x).SameCycle w (x, true) then D.levelStep K w else 0) =
      -D.knotLevel K (x, true) n := by
  classical
  set v : Fin D.numCrossings × Bool := (x, true) with hv
  set τ := smoothPerm D.nextVisit x with hτ
  set N := minimalPeriod D.nextVisit v with hN
  set S := (range n).image fun i => D.nextVisit^[i + 1] v with hS
  have hn0 : n ≠ 0 := fun e => by subst e; simp [hv] at hn
  have hstep : ∀ m, m + 1 < N → m + 1 ≠ n →
      τ (D.nextVisit^[m + 1] v) = D.nextVisit^[m + 1 + 1] v := fun m hm hmn => by
    rw [hτ, SkeinState.smoothPerm_apply_of_ne, iterate_succ_apply' _ (m + 1)]
    intro e
    rcases hb : D.nextVisit^[m + 1] v with ⟨d, b⟩
    rw [hb] at e
    obtain rfl : d = x := e
    cases b
    · exact hmn (iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hm) (Set.mem_Iio.2 hnN)
        (hb.trans hn.symm))
    · exact D.iterate_nextVisit_ne m.succ_ne_zero hm hb
  have hclosed : ∀ w ∈ S, τ w ∈ S := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
    rw [mem_range] at hi
    by_cases hin : i + 1 = n
    · refine mem_image.2 ⟨0, mem_range.2 (by omega), ?_⟩
      rw [hin, hn, hτ, SkeinState.smoothPerm_apply_false]
      rfl
    · exact mem_image.2 ⟨i + 1, mem_range.2 (by omega), (hstep i (by omega) hin).symm⟩
  have hxS : v ∉ S := fun h => by
    obtain ⟨i, hi, e⟩ := mem_image.1 h
    exact D.iterate_nextVisit_ne i.succ_ne_zero (by have := mem_range.1 hi; omega) e
  have hmem : ∀ w, τ.SameCycle w v ↔
      w ∈ (univ.filter fun w => D.componentAt w = D.componentAt v) \ S := by
    intro w
    rw [mem_sdiff, mem_filter, and_iff_right (mem_univ w)]
    refine ⟨fun h => ⟨?_, fun hw => ?_⟩, fun h => ?_⟩
    · obtain ⟨k, rfl⟩ := h.symm.exists_nat_pow_eq
      clear h
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
        set u := (τ ^ k) v
        by_cases hu : u.1 = x
        · obtain ⟨d, b⟩ := u
          obtain rfl : d = x := hu
          rw [hτ, SkeinState.smoothPerm_apply_visit, componentAt_nextVisit]
          cases b <;> simp [hx, hv]
        · rw [hτ, SkeinState.smoothPerm_apply_of_ne hu, componentAt_nextVisit]
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      refine hxS (hk ▸ ?_)
      clear hk
      induction k with
      | zero => exact hw
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
    · obtain ⟨hc, hw⟩ := h
      have hw' : w ∈ (range N).image fun i => D.nextVisit^[i + 1] v := by
        rw [D.image_iterate_nextVisit v]; exact mem_filter.2 ⟨mem_univ _, hc⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hw'
      rw [mem_range] at hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun h =>
        hw (mem_image.2 ⟨i, mem_range.2 h, rfl⟩))
      clear hw hw' hc
      induction m with
      | zero =>
        rw [add_zero, iterate_succ_apply', hn, ← SkeinState.smoothPerm_apply_true, ← hτ, ← hv,
          Equiv.Perm.sameCycle_apply_left]
      | succ m ih =>
        rw [← add_assoc, ← hstep (n + m) (by omega) (by omega), Equiv.Perm.sameCycle_apply_left]
        exact ih (by omega)
  rw [← sum_filter, show univ.filter (fun w => τ.SameCycle w v) =
      (univ.filter fun w => D.componentAt w = D.componentAt v) \ S from
    Finset.ext fun w => by rw [mem_filter, and_iff_right (mem_univ w), hmem],
    ← D.image_iterate_nextVisit v]
  have hsub : S ⊆ (range N).image fun i => D.nextVisit^[i + 1] v :=
    image_subset_image (range_subset_range.2 hnN.le)
  have hinj := D.injOn_iterate_nextVisit v
  have htot : ∑ w ∈ (range N).image (fun i => D.nextVisit^[i + 1] v), D.levelStep K w = 0 := by
    rw [sum_image hinj]; exact knotLevel_minimalPeriod hlk hxK
  have hS' : ∑ w ∈ S, D.levelStep K w = D.knotLevel K v n := by
    rw [hS, sum_image (hinj.mono fun i hi => by simp at hi ⊢; omega)]
    rfl
  rw [sum_sdiff_eq_sub hsub, htot, hS', zero_sub]

/-- At a self crossing of a component other than `K`, the signs of the crossings of the part
through the upper visit with `K` add up to minus twice the level of the loop. -/
theorem pairWrithe_splitLabel_nextVisit (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (hx : D.componentAt (x, false) = D.componentAt (x, true)) (hxK : D.componentAt (x, true) ≠ K)
    {n : ℕ} (hn : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < minimalPeriod D.nextVisit (x, true)) :
    pairWrithe (splitLabel D.nextVisit x D.componentAt) (univ.erase x) D.upperVisit none (some K) =
      -2 * D.knotLevel K (x, true) n := by
  classical
  set y : Fin D.numCrossings × Bool → ℤ := fun w =>
    if (smoothPerm D.nextVisit x).SameCycle w (x, true) then 1 else 0 with hy
  have hcomp : ∀ w, splitLabel D.nextVisit x D.componentAt w = none ↔
      (smoothPerm D.nextVisit x).SameCycle w (x, true) := fun w => by simp [splitLabel]
  have hKy : ∀ w, D.componentAt w = K → ¬ (smoothPerm D.nextVisit x).SameCycle w (x, true) :=
    fun w hw h => hxK (hw ▸ (SkeinState.eq_of_splitLabel_eq_none D.componentAt_nextVisit hx rfl
      ((hcomp w).2 h)).symm)
  have hlab : ∀ w, splitLabel D.nextVisit x D.componentAt w = some K ↔ D.componentAt w = K :=
    fun w => SkeinState.splitLabel_eq_some_iff D.componentAt_nextVisit hx rfl hxK.symm
  have hsum := sum_sign_mul_knotDegree_comm hD hx hxK (K := K) (y := y) fun w => by
    simp only [hy, Equiv.Perm.sameCycle_apply_left]
  have hlev : ∑ c, D.sign c * (y (c, false) * D.knotDegree K (c, true)) =
      -D.knotLevel K (x, true) n := by
    rw [← sum_levelStep_smoothPerm hlk hx hxK hn hnN, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    by_cases hf : (smoothPerm D.nextVisit x).SameCycle (c, false) (x, true) <;>
      simp [hy, levelStep, longitudeExponent, hf]
  have hcases : ∀ w, ((smoothPerm D.nextVisit x).SameCycle w (x, true) ∧ D.componentAt w ≠ K) ∨
      (¬ (smoothPerm D.nextVisit x).SameCycle w (x, true) ∧ D.componentAt w = K) ∨
      (¬ (smoothPerm D.nextVisit x).SameCycle w (x, true) ∧ D.componentAt w ≠ K) := fun w => by
    by_cases h : D.componentAt w = K
    · exact .inr (.inl ⟨hKy w h, h⟩)
    · by_cases h' : (smoothPerm D.nextVisit x).SameCycle w (x, true)
      · exact .inl ⟨h', h⟩
      · exact .inr (.inr ⟨h', h⟩)
  have hall : pairWrithe (splitLabel D.nextVisit x D.componentAt) (univ.erase x) D.upperVisit none
      (some K) = ∑ c, D.sign c * (y (c, false) * D.knotDegree K (c, true) +
        D.knotDegree K (c, false) * y (c, true)) := by
    rw [pairWrithe, ← add_sum_erase univ _ (mem_univ x)]
    have hzero : ∀ b, D.knotDegree K (x, b) = 0 :=
      fun b => if_neg (by cases b <;> simp [hx, hxK])
    rw [hzero, hzero, mul_zero, zero_mul, add_zero, mul_zero, zero_add]
    refine sum_congr rfl fun c _ => ?_
    rw [crossingSign_upperVisit_eq_sign]
    simp only [Sym2.eq_iff, hcomp, hlab, hy, knotDegree]
    rcases hcases (c, false) with ⟨hf, hf'⟩ | ⟨hf, hf'⟩ | ⟨hf, hf'⟩ <;>
      rcases hcases (c, true) with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;>
      simp [hf, hf', ht, ht']
  rw [hall]
  simp only [mul_add, sum_add_distrib, ← hsum, hlev]
  ring

theorem sameCycle_nextVisit {v w : Fin D.numCrossings × Bool}
    (h : D.componentAt v = D.componentAt w) : D.nextVisit.SameCycle v w := by
  classical
  have hw : w ∈ (range (minimalPeriod D.nextVisit v)).image fun i => D.nextVisit^[i + 1] v := by
    rw [D.image_iterate_nextVisit v]
    exact mem_filter.2 ⟨mem_univ _, h.symm⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hw
  exact ⟨(i + 1 : ℕ), by rw [zpow_natCast, ← Equiv.Perm.coe_pow]⟩

/-- The two successor maps give the same smoothed components. -/
theorem sameCycle_smoothPerm_visitPerm (u v : Fin D.numCrossings × Bool) :
    (smoothPerm D.visitPerm x).SameCycle (MelvinMorton.visitFlip D u)
        (MelvinMorton.visitFlip D v) ↔ (smoothPerm D.nextVisit x).SameCycle u v := by
  set e := MelvinMorton.visitFlip D
  have h : smoothPerm D.visitPerm x = e * smoothPerm D.nextVisit x * e⁻¹ := by
    refine Equiv.ext fun w => ?_
    obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective w
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    by_cases hc : c = x
    · subst hc
      rw [show e (c, b) = (c, xor b (D.isPositive c)) from MelvinMorton.visitFlip_apply D c b,
        SkeinState.smoothPerm_apply_visit, SkeinState.smoothPerm_apply_visit,
        ← MelvinMorton.visitPerm_visitFlip, MelvinMorton.visitFlip_apply]
      cases b <;> simp
    · rw [SkeinState.smoothPerm_apply_of_ne, SkeinState.smoothPerm_apply_of_ne,
        MelvinMorton.visitPerm_visitFlip] <;> simpa [e, MelvinMorton.visitFlip_apply] using hc
  rw [h, Equiv.Perm.sameCycle_conj]
  simp

/-- The same in the indexing of the skein theory, squared. -/
theorem sq_pairWrithe_splitLabel_visitPerm (hD : D.IsPlanar)
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0)
    (hx : D.componentAt (x, false) = D.componentAt (x, true)) (hxK : D.componentAt (x, true) ≠ K)
    {n : ℕ} (hn : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < minimalPeriod D.nextVisit (x, true)) :
    pairWrithe (splitLabel D.visitPerm x fun w => D.componentAt (MelvinMorton.visitFlip D w))
        (univ.erase x) D.upperVisit none (some K) ^ 2 =
      4 * D.knotLevel K (x, true) n ^ 2 := by
  classical
  set e := MelvinMorton.visitFlip D with he
  set cl := D.componentAt
  set L : Fin D.numCrossings × Bool → Option D.Component := fun u =>
    if (smoothPerm D.nextVisit x).SameCycle u (e (x, true)) then none else some (cl u) with hL
  have hee : ∀ v, e (e v) = v := fun ⟨c, b⟩ => by simp [e, MelvinMorton.visitFlip_apply]
  have hlabel : ∀ u, splitLabel D.visitPerm x (fun w => cl (e w)) (e u) = L u := fun u => by
    have h := sameCycle_smoothPerm_visitPerm (x := x) u (e (x, true))
    rw [← he, hee] at h
    by_cases hu : (smoothPerm D.nextVisit x).SameCycle u (e (x, true)) <;>
      simp [splitLabel, hL, h, hu, hee]
  have heq : pairWrithe (splitLabel D.visitPerm x fun w => cl (e w)) (univ.erase x) D.upperVisit
      none (some K) = pairWrithe L (univ.erase x) D.upperVisit none (some K) := by
    refine sum_congr rfl fun c _ => ?_
    rw [← hlabel, ← hlabel, he, MelvinMorton.visitFlip_apply, MelvinMorton.visitFlip_apply]
    cases D.isPositive c <;> simp [Sym2.eq_swap]
  have hmain := pairWrithe_splitLabel_nextVisit hD hlk hx hxK hn hnN
  rw [heq]
  cases hp : D.isPositive x
  · have : L = splitLabel D.nextVisit x cl := by
      funext u
      simp [hL, splitLabel, e, MelvinMorton.visitFlip_apply, hp]
    rw [this, hmain]
    ring
  · have hsame : ∀ u, L u = none ↔ splitLabel D.nextVisit x cl u = some (cl (x, true)) := by
      intro u
      have hns := (SkeinState.smoothPerm_of_sameCycle (sameCycle_nextVisit hx)).2.1
      have hxf : splitLabel D.nextVisit x cl (x, false) = some (cl (x, true)) := by
        simp [splitLabel, hns, cl, hx]
      simp only [hL, e, MelvinMorton.visitFlip_apply, hp, Bool.xor_self, ite_eq_left_iff,
        reduceCtorEq, imp_false, not_not]
      refine ⟨fun h => ?_, fun h => SkeinState.sameCycle_splitLabel D.componentAt_nextVisit hx rfl
        (mem_univ _) (fun v w h _ => sameCycle_nextVisit h) (h.trans hxf.symm)
        fun i _ => mem_univ i⟩
      obtain ⟨k, rfl⟩ := h.symm.exists_nat_pow_eq
      clear h
      induction k with
      | zero => exact hxf
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply,
          SkeinState.splitLabel_smoothPerm D.componentAt_nextVisit hx, ih]
    have hother : ∀ u, L u = some K ↔ splitLabel D.nextVisit x cl u = some K := by
      intro u
      rw [SkeinState.splitLabel_eq_some_iff D.componentAt_nextVisit hx rfl hxK.symm]
      by_cases hu : (smoothPerm D.nextVisit x).SameCycle u (e (x, true))
      · have := (hsame u).1 (if_pos hu)
        simp only [hL, hu, if_true, reduceCtorEq, false_iff]
        intro h
        rw [(SkeinState.splitLabel_eq_some_iff D.componentAt_nextVisit hx rfl hxK.symm).2 h] at this
        exact hxK (Option.some.inj this).symm
      · simp only [hL, hu, if_false, Option.some.injEq]; rfl
    have hsplit : pairWrithe L (univ.erase x) D.upperVisit none (some K) =
        pairWrithe (splitLabel D.nextVisit x cl) (univ.erase x) D.upperVisit
          (some (cl (x, true))) (some K) :=
      sum_congr rfl fun c _ => by simp only [Sym2.eq_iff, hsame, hother]
    have htotal : pairWrithe cl univ D.upperVisit (cl (x, true)) K = 0 := by
      have h : pairWrithe cl univ D.upperVisit (cl (x, true)) K =
          D.underMatrix (cl (x, true)) K + D.underMatrix K (cl (x, true)) := by
        simp only [pairWrithe, underMatrix, ← sum_add_distrib, crossingSign_upperVisit_eq_sign,
          Sym2.eq_iff]
        refine sum_congr rfl fun c _ => ?_
        by_cases h : cl (c, false) = cl (x, true) ∧ cl (c, true) = K
        · rw [if_pos (Or.inl h), if_pos h, if_neg fun h' => hxK (h.1.symm.trans h'.1), add_zero]
        · simp only [h, false_or]
          rw [if_neg (show ¬(D.componentAt (c, false) = cl (x, true) ∧ D.componentAt (c, true) = K)
            from h), zero_add]
      rw [h, hlk _ _ hxK, hlk _ _ hxK.symm, add_zero]
    have hadd := SkeinState.pairWrithe_splitLabel_add (o := D.upperVisit) (cl := cl)
      D.componentAt_nextVisit (mem_univ x) hx rfl hxK.symm
    rw [hsplit, show pairWrithe (splitLabel D.nextVisit x cl) (univ.erase x) D.upperVisit
      (some (cl (x, true))) (some K) = 2 * D.knotLevel K (x, true) n by linarith]
    ring

end Canon.LinkDiagram
