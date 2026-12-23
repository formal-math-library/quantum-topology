import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.OutsideLinear
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The degree of a map linear over the outside is that on the chains free of the outside

Such a map carries a row outside to the row matched with it, and a crossing outside that is wide
or smoothed to one alike. These change the parity, the height and the quantum degree of a chain
by the same amounts on both sides.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (n : ℕ) {p : ZMod 2} {i j : ℤ}

lemma zero_mem_part : (0 : μ.Chain) ∈ μ.part n p i j := fun _ _ _ _ h => absurd (by simp) h

lemma add_mem_part {v w : μ.Chain} (hv : v ∈ μ.part n p i j) (hw : w ∈ μ.part n p i j) :
    v + w ∈ μ.part n p i j := by
  intro s S a b h
  simp only [Pi.add_apply, coeff_add] at h
  by_cases h' : ((v s S).coeff a).coeff b = 0
  · exact hw s S a b (by simpa [h'] using h)
  · exact hv s S a b h'

lemma smul_mem_part (q : ℚ) {v : μ.Chain} (hv : v ∈ μ.part n p i j) : q • v ∈ μ.part n p i j := by
  intro s S a b h
  refine hv s S a b fun h' => h ?_
  simp [h']

lemma sum_mem_part {ι : Type*} (t : Finset ι) (g : ι → μ.Chain)
    (hg : ∀ x ∈ t, g x ∈ μ.part n p i j) : ∑ x ∈ t, g x ∈ μ.part n p i j :=
  Finset.sum_induction g (· ∈ μ.part n p i j) (fun _ _ => μ.add_mem_part n) (μ.zero_mem_part n) hg

/-- The chain with the value `P` at `(s, S)` and zero elsewhere. -/
def cell (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) (P : μ.Ring) : μ.Chain :=
  Pi.single s (Pi.single S P)

/-- A chain is the sum of its values at the places of the cube. -/
lemma sum_cell (v : μ.Chain) : ∑ s, ∑ S, μ.cell s S (v s S) = v := by
  funext s S
  simp only [Finset.sum_apply, cell]
  rw [Finset.sum_eq_single s (fun t _ ht => ?_) (by simp), Finset.sum_eq_single S
    (fun T _ hT => ?_) (by simp)]
  · simp
  · simp [Pi.single_eq_of_ne hT.symm]
  · simp [Pi.single_eq_of_ne ht.symm]

/-- The value at a place of a chain of a part is in that part. -/
lemma cell_mem_part {v : μ.Chain} (hv : v ∈ μ.part n p i j) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) : μ.cell s S (v s S) ∈ μ.part n p i j := by
  intro t T a b h
  by_cases ht : t = s
  · subst ht
    by_cases hT : T = S
    · subst hT
      exact hv t T a b (by simpa [cell] using h)
    · simp [cell, hT] at h
  · simp [cell, ht] at h

lemma coeff_koszulSign_mul {R : Finset (Fin μ.numRows)} {r : Fin μ.numRows} {P : μ.Ring}
    {a : μ.InternalMark →₀ ℕ} {b : Fin 0 →₀ ℕ}
    (h : ((koszulSign R r * P).coeff a).coeff b ≠ 0) : ((P).coeff a).coeff b ≠ 0 := by
  intro h'
  apply h
  rcases neg_one_pow_eq_or μ.Ring (R.filter fun x => r < x).card with e | e
  · simp [koszulSign, e, h']
  · rw [koszulSign, e, neg_one_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, h', neg_zero]

/-- Multiplication by a row adds one to the parity and the degree of the row to the degree. -/
lemma rowUp_mem_part {r : Fin μ.numRows} {δ : ℤ} {v : μ.Chain} (hv : v ∈ μ.part n p i j)
    (hδ : ∀ s, v s ≠ 0 → μ.rowDegree n s r = δ) :
    μ.rowUp r v ∈ μ.part n (p + 1) i (j + δ) := by
  intro s S a b h
  rw [rowUp_apply_apply] at h
  by_cases hr : r ∈ S
  · rw [if_pos hr] at h
    have h' := μ.coeff_koszulSign_mul h
    obtain ⟨h₁, h₂, h₃⟩ := hv s _ a b h'
    have hd := hδ s fun e => h' (by simp [e])
    have e : symmDiff S {r} = S.erase r := by
      ext x
      by_cases hx : x = r <;> simp [Finset.mem_symmDiff, hx, hr]
    rw [e] at h₁ h₃
    refine ⟨?_, h₂, ?_⟩
    · rw [← Finset.card_erase_add_one hr, Nat.cast_succ, h₁]
    · rw [← Finset.sum_erase_add _ _ hr, hd, ← h₃]
      ring
  · simp [hr] at h

/-- The degree of a row of a crossing. -/
lemma rowDegree_crossingRow (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (t : Fin 2) :
    μ.rowDegree n s (Fin.castAdd _ (finProdFinEquiv (c, t))) =
      if c ∈ s then (if t = 1 then 3 - (n : ℤ) else 1 - n) else 1 - n := by
  have e : finProdFinEquiv.symm (finProdFinEquiv (c, t)) = (c, t) := Equiv.symm_apply_apply _ _
  refine (Fin.append_left _ _ _).trans ?_
  erw [e]
  by_cases hc : c ∈ s
  · rw [if_pos hc]
    by_cases ht : t = 1
    · rw [if_pos ht]; exact if_pos ⟨hc, ht⟩
    · rw [if_neg ht]; exact if_neg fun h => ht h.2
  · rw [if_neg hc]; exact if_neg fun h => hc h.1

/-- The degree of a row of an arc. -/
lemma rowDegree_arcRow (s : Finset (Fin D.numCrossings)) (l : Fin μ.arcs.length) :
    μ.rowDegree n s (Fin.natAdd _ l) = 1 - (n : ℤ) :=
  Fin.append_right _ _ l

/-- Making a crossing wide, where none of its rows occurs, changes the height and the degree by
amounts that only depend on its sign. -/
lemma wideUp_mem_part {c : Fin D.numCrossings} {v : μ.Chain} (hv : v ∈ μ.part n p i j)
    (hrow : ∀ s S, v s S ≠ 0 → ∀ r ∈ S, ∀ t, r ≠ Fin.castAdd _ (finProdFinEquiv (c, t))) :
    μ.wideUp c v ∈ μ.part n p (i + if D.isPositive c then -1 else 1)
      (j + ((if D.isPositive c then 1 else -1) - 1)) := by
  intro s S a b h
  rw [wideUp_apply] at h
  by_cases hc : c ∈ s
  · rw [if_pos hc] at h
    have h' : ((v (symmDiff s {c}) S).coeff a).coeff b ≠ 0 := fun h' => h (by simp [h'])
    obtain ⟨h₁, h₂, h₃⟩ := hv _ S a b h'
    have e : symmDiff s {c} = s.erase c := by
      ext x
      by_cases hx : x = c <;> simp [Finset.mem_symmDiff, hx, hc]
    rw [e] at h₂ h₃ h'
    have hheight : resolutionHeight D s =
        resolutionHeight D (s.erase c) + if D.isPositive c then -1 else 1 :=
      (Finset.sum_erase_add s (fun x => if D.isPositive x then (-1 : ℤ) else 1) hc).symm
    have hshift : resolutionShift n D s = resolutionShift n D (s.erase c) +
        if D.isPositive c then 1 else -1 := by
      rw [resolutionShift, resolutionShift, ← Finset.sum_erase_add _ _ (Finset.mem_univ c),
        ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ c)]
      rw [Finset.sum_congr rfl fun x hx => show
        (if D.isPositive x then (if x ∈ s.erase c then (n : ℤ) else n - 1)
          else (if x ∈ s.erase c then -(n : ℤ) else 1 - n)) =
        (if D.isPositive x then (if x ∈ s then (n : ℤ) else n - 1)
          else (if x ∈ s then -(n : ℤ) else 1 - n)) by
        by_cases hxs : x ∈ s
        · have hxe : x ∈ s.erase c := Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hx, hxs⟩
          rw [if_pos hxs, if_pos hxs, if_pos hxe, if_pos hxe]
        · have hxe : x ∉ s.erase c := fun h => hxs (Finset.mem_of_mem_erase h)
          rw [if_neg hxs, if_neg hxs, if_neg hxe, if_neg hxe]]
      by_cases hp : D.isPositive c = true <;> simp [hp, hc]
    have hsum : ∑ r ∈ S, μ.rowDegree n s r = ∑ r ∈ S, μ.rowDegree n (s.erase c) r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne := hrow (s.erase c) S (fun e' => h' (by simp [e'])) r hr
      induction r using Fin.addCases with
      | left x =>
        obtain ⟨⟨d, t⟩, rfl⟩ := finProdFinEquiv.surjective x
        have hd : d ≠ c := by rintro rfl; exact hne t rfl
        refine (μ.rowDegree_crossingRow n s d t).trans (Eq.trans ?_
          (μ.rowDegree_crossingRow n (s.erase c) d t).symm)
        by_cases hs : d ∈ s
        · exact (if_pos hs).trans (if_pos (Finset.mem_erase.2 ⟨hd, hs⟩)).symm
        · exact (if_neg hs).trans (if_neg fun h => hs (Finset.mem_of_mem_erase h)).symm
      | right x => exact (μ.rowDegree_arcRow n s x).trans (μ.rowDegree_arcRow n (s.erase c) x).symm
    refine ⟨h₁, by rw [hheight, h₂], ?_⟩
    have hcard : ((s.erase c).card : ℤ) + 1 = s.card := by
      exact_mod_cast Finset.card_erase_add_one hc
    rw [hsum, hshift, ← h₃, ← hcard]
    ring
  · simp [hc] at h

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ} {a b : ZMod 2}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A map linear over the outside keeps which crossings outside are wide. -/
lemma IsOutsideLinear.mem_iff_of_ne_zero (hf : L.IsOutsideLinear a b f) {v : L.marking.Chain}
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} (hc : c' ∈ L.crossings c) (P : Prop)
    (hv : ∀ s, v s ≠ 0 → (c ∈ s ↔ P)) (s : Finset (Fin D'.numCrossings)) (hs : f v s ≠ 0) :
    c' ∈ s ↔ P := by
  obtain ⟨hu, hd⟩ := hf.2.2 c c' hc
  have e2 : ∀ x : ZMod 2, (-1 : ℚ) ^ x.val * (-1) ^ x.val = 1 := fun x => by
    rw [← mul_pow]; simp
  by_cases hP : P
  · have hw : L.marking.wideUp c (L.marking.wideDown c v) = v := by
      funext t
      rw [LinkMarking.wideUp_apply, LinkMarking.wideDown_apply]
      by_cases ht : c ∈ t
      · simp [ht, Finset.mem_symmDiff, koszulSign_symmDiff, smul_smul,
          koszulSign_mul_self]
      · simp only [ht, if_false]
        exact (by_contra fun h0 => ht ((hv t (Ne.symm h0)).2 hP))
    have e : f v = L.marking'.wideUp c' (L.marking'.wideDown c' (f v)) := by
      conv_lhs => rw [← hw]
      have e₁ := LinearMap.congr_fun hu (L.marking.wideDown c v)
      have e₂ := LinearMap.congr_fun hd v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e₁ e₂
      rw [e₁, e₂, map_smul, smul_smul, e2, one_smul]
    refine iff_of_true (by_contra fun h0 => hs ?_) hP
    rw [e, LinkMarking.wideUp_apply, if_neg h0]
  · have hw : L.marking.wideDown c (L.marking.wideUp c v) = v := by
      funext t
      rw [LinkMarking.wideDown_apply, LinkMarking.wideUp_apply]
      by_cases ht : c ∈ t
      · simp only [ht, if_true]
        exact (by_contra fun h0 => hP ((hv t (Ne.symm h0)).1 ht))
      · simp [ht, Finset.mem_symmDiff, koszulSign_symmDiff, smul_smul,
          koszulSign_mul_self]
    have e : f v = L.marking'.wideDown c' (L.marking'.wideUp c' (f v)) := by
      conv_lhs => rw [← hw]
      have e₁ := LinearMap.congr_fun hd (L.marking.wideUp c v)
      have e₂ := LinearMap.congr_fun hu v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e₁ e₂
      rw [e₁, e₂, map_smul, smul_smul, e2, one_smul]
    refine iff_of_false (fun h0 => hs ?_) hP
    rw [e, LinkMarking.wideDown_apply, if_pos h0]

open scoped Classical in
/-- A map linear over the outside has a degree if it has it on the chains free of the outside. -/
theorem IsOutsideLinear.isHomogeneous_of_outerFree (hf : L.IsOutsideLinear a b f) {p : ZMod 2}
    {h q : ℤ} (H : ∀ q₀ i j, ∀ v ∈ L.marking.part n q₀ i j, v ∈ L.outerFree →
      f v ∈ L.marking'.part n (q₀ + p) (i + h) (j + q)) :
    L.IsHomogeneous n p h q f := by
  suffices key : ∀ (k : ℕ) (s : Finset (Fin D.numCrossings))
      (S : Finset (Fin L.marking.numRows)),
      (s.filter fun c => L.crossings c ≠ none).card +
        (S.filter fun r => ∃ r', L.RowsMatch r r').card = k →
      ∀ (P : L.marking.Ring) q₀ i j, L.marking.cell s S P ∈ L.marking.part n q₀ i j →
        f (L.marking.cell s S P) ∈ L.marking'.part n (q₀ + p) (i + h) (j + q) by
    intro q₀ i j v hv
    rw [← L.marking.sum_cell v, map_sum]
    refine L.marking'.sum_mem_part n _ _ fun s _ => ?_
    rw [map_sum]
    exact L.marking'.sum_mem_part n _ _ fun S _ =>
      key _ s S rfl _ _ _ _ (L.marking.cell_mem_part n hv s S)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s S hk P q₀ i j hP
  by_cases hrow : ∃ r ∈ S, ∃ r', L.RowsMatch r r'
  · -- a row outside
    obtain ⟨r, hr, r', hm⟩ := hrow
    set P' : L.marking.Ring := koszulSign S r * P with hP'
    set w := L.marking.cell s (S.erase r) P' with hw
    have he : symmDiff S {r} = S.erase r := by
      ext x
      by_cases hx : x = r <;> simp [Finset.mem_symmDiff, hx, hr]
    have hup : L.marking.cell s S P = L.marking.rowUp r w := by
      funext t T
      rw [LinkMarking.rowUp_apply_apply]
      by_cases ht : t = s
      · subst ht
        by_cases hT : T = S
        · subst hT
          simp [hw, hP', LinkMarking.cell, hr, he, ← mul_assoc,
            koszulSign_mul_self]
        · by_cases hrT : r ∈ T
          · have hne : symmDiff T {r} ≠ S.erase r := fun e => hT <| by
              rw [← he] at e
              exact symmDiff_left_injective _ e
            simp [hw, LinkMarking.cell, hT, hrT, hne]
          · simp [LinkMarking.cell, hT, hrT]
      · simp [hw, LinkMarking.cell, ht]
    have hwpart : w ∈ L.marking.part n (q₀ + 1) i (j - L.marking.rowDegree n s r) := by
      intro t T x y hne
      obtain rfl : t = s := by_contra fun ht => hne (by simp [hw, LinkMarking.cell, ht])
      obtain rfl : T = S.erase r := by_contra fun hT => hne (by simp [hw, LinkMarking.cell, hT])
      have hne' : ((P).coeff x).coeff y ≠ 0 :=
        L.marking.coeff_koszulSign_mul (R := S) (r := r)
          (by simpa [hw, hP', LinkMarking.cell] using hne)
      obtain ⟨h₁, h₂, h₃⟩ := hP t S x y (by simpa [LinkMarking.cell] using hne')
      refine ⟨?_, h₂, ?_⟩
      · rw [← h₁, ← Finset.card_erase_add_one hr, Nat.cast_succ, add_assoc,
          show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]
      · rw [← h₃, ← Finset.sum_erase_add _ _ hr]
        ring
    have hlt : (s.filter fun c => L.crossings c ≠ none).card +
        ((S.erase r).filter fun r => ∃ r', L.RowsMatch r r').card < k := by
      rw [Finset.filter_erase]
      have := Finset.card_erase_lt_of_mem
        (Finset.mem_filter.2 ⟨hr, r', hm⟩ : r ∈ S.filter fun r => ∃ r', L.RowsMatch r r')
      omega
    have hz := ih _ hlt s (S.erase r) rfl P' _ _ _ hwpart
    have hdeg : ∀ t, f w t ≠ 0 → L.marking'.rowDegree n t r' = L.marking.rowDegree n s r := by
      intro t ht
      rcases hm with ⟨c, c', u, hc, rfl, rfl⟩ | ⟨l, l', hl, rfl, rfl⟩
      · have hmem := hf.mem_iff_of_ne_zero hc (c ∈ s) (v := w) (fun t' h' => by
          obtain rfl : t' = s := by_contra fun e => h' (by simp [hw, LinkMarking.cell, e])
          rfl) t ht
        refine (L.marking'.rowDegree_crossingRow n t c' u).trans
          (Eq.trans ?_ (L.marking.rowDegree_crossingRow n s c u).symm)
        by_cases hs : c ∈ s <;> simp [hs, hmem]
      · exact (L.marking'.rowDegree_arcRow n t l').trans (L.marking.rowDegree_arcRow n s l).symm
    have hout := L.marking'.smul_mem_part n ((-1 : ℚ) ^ a.val)
      (L.marking'.rowUp_mem_part n hz hdeg)
    have e := LinearMap.congr_fun (hf.2.1 r r' hm).1 w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e
    rw [hup, e]
    rw [show q₀ + 1 + p + 1 = q₀ + p by
        rw [add_right_comm, add_assoc q₀ 1, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero],
      show j - L.marking.rowDegree n s r + q + L.marking.rowDegree n s r = j + q by ring] at hout
    exact hout
  · by_cases hcr : ∃ c ∈ s, L.crossings c ≠ none
    · -- a crossing outside
      obtain ⟨c, hc, hne⟩ := hcr
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hne
      set P' : L.marking.Ring := (koszulSign s c : ℚ) • P with hP'
      set w := L.marking.cell (s.erase c) S P' with hw
      have he : symmDiff s {c} = s.erase c := by
        ext x
        by_cases hx : x = c <;> simp [Finset.mem_symmDiff, hx, hc]
      have hup : L.marking.cell s S P = L.marking.wideUp c w := by
        funext t T
        rw [LinkMarking.wideUp_apply]
        by_cases ht : t = s
        · subst ht
          by_cases hT : T = S
          · subst hT
            simp [hw, hP', LinkMarking.cell, hc, he, smul_smul, koszulSign_mul_self]
          · simp [hw, LinkMarking.cell, hc, he, hT]
        · by_cases hct : c ∈ t
          · have hne' : symmDiff t {c} ≠ s.erase c := fun e => ht <| by
              rw [← he] at e
              exact symmDiff_left_injective _ e
            simp [hw, LinkMarking.cell, ht, hct, hne']
          · simp [LinkMarking.cell, ht, hct]
      have hfree : ∀ t T, w t T ≠ 0 → ∀ r ∈ T, ∀ r', ¬ L.RowsMatch r r' := by
        intro t T hne r hr r' hm
        obtain rfl : t = s.erase c := by_contra fun ht => hne (by simp [hw, LinkMarking.cell, ht])
        obtain rfl : T = S := by_contra fun hT => hne (by simp [hw, LinkMarking.cell, hT])
        exact hrow ⟨r, hr, r', hm⟩
      set di : ℤ := if D.isPositive c then -1 else 1 with hdi
      set dj : ℤ := (if D.isPositive c then 1 else -1) - 1 with hdj
      have hwpart : w ∈ L.marking.part n q₀ (i - di) (j - dj) := by
        intro t T x y hne
        obtain rfl : t = s.erase c := by_contra fun ht => hne (by simp [hw, LinkMarking.cell, ht])
        obtain rfl : T = S := by_contra fun hT => hne (by simp [hw, LinkMarking.cell, hT])
        have hne' : ((P).coeff x).coeff y ≠ 0 := fun e => hne (by
          simp [hw, hP', LinkMarking.cell, e])
        -- the same monomial in the middle chain and in the given one
        let m : L.marking.Chain := L.marking.cell (s.erase c) T (monomial x (monomial y 1))
        have hm' : L.marking.wideUp c m s T =
            (koszulSign s c : ℚ) • monomial x (monomial y 1) := by
          simp [m, LinkMarking.wideUp_apply, LinkMarking.cell, hc, he]
        obtain ⟨h₁, h₂, h₃⟩ := hP s T x y (by simpa [LinkMarking.cell] using hne')
        have hmid : m ∈ L.marking.part n (T.card : ZMod 2) (resolutionHeight D (s.erase c))
            (2 * (x.degree : ℤ) + (∑ r ∈ T, L.marking.rowDegree n (s.erase c) r) -
              (s.erase c).card + resolutionShift n D (s.erase c)) := by
          intro t' T' x' y' hne''
          obtain rfl : t' = s.erase c :=
            by_contra fun ht => hne'' (by simp [m, LinkMarking.cell, ht])
          obtain rfl : T' = T := by_contra fun hT => hne'' (by simp [m, LinkMarking.cell, hT])
          obtain rfl : x' = x := by_contra fun hx => hne'' (by
            simp [m, LinkMarking.cell, coeff_monomial, Ne.symm hx])
          exact ⟨rfl, rfl, rfl⟩
        have hup' := L.marking.wideUp_mem_part n (c := c) hmid (fun t' T' hne'' r hr u e => by
          obtain rfl : t' = s.erase c :=
            by_contra fun ht => hne'' (by simp [m, LinkMarking.cell, ht])
          obtain rfl : T' = T := by_contra fun hT => hne'' (by simp [m, LinkMarking.cell, hT])
          exact hrow ⟨r, hr, _, .inl ⟨c, c', u, hc', e, rfl⟩⟩) s T x y
          (by rw [hm']; simp [coeff_monomial, koszulSign])
        obtain ⟨u₁, u₂, u₃⟩ := hup'
        refine ⟨h₁, ?_, ?_⟩
        · rw [← h₂, u₂]; ring
        · rw [← h₃, u₃]; ring
      have hlt : ((s.erase c).filter fun c => L.crossings c ≠ none).card +
          (S.filter fun r => ∃ r', L.RowsMatch r r').card < k := by
        rw [Finset.filter_erase]
        have := Finset.card_erase_lt_of_mem
          (Finset.mem_filter.2 ⟨hc, hne⟩ : c ∈ s.filter fun c => L.crossings c ≠ none)
        omega
      have hz := ih _ hlt (s.erase c) S rfl P' _ _ _ hwpart
      have hzero : ∀ u, f w ∈ LinearMap.ker
          (L.marking'.rowDown (Fin.castAdd _ (finProdFinEquiv (c', u)))) := by
        intro u
        have hm : L.RowsMatch (Fin.castAdd _ (finProdFinEquiv (c, u)))
            (Fin.castAdd _ (finProdFinEquiv (c', u))) := .inl ⟨c, c', u, hc', rfl, rfl⟩
        have h0 : L.marking.rowDown (Fin.castAdd _ (finProdFinEquiv (c, u))) w = 0 :=
          (L.marking.rowDown_eq_zero_iff _ w).2 fun t T hT =>
            by_contra fun hne => hfree t T hne _ hT _ hm
        have e := LinearMap.congr_fun (hf.2.1 _ _ hm).2 w
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, h0, map_zero] at e
        exact (smul_eq_zero.1 e.symm).resolve_left (by simp)
      have hout := L.marking'.smul_mem_part n ((-1 : ℚ) ^ b.val)
        (L.marking'.wideUp_mem_part n (c := c') hz fun t T hne' r hr u e => hne'
          ((L.marking'.rowDown_eq_zero_iff _ _).1 (hzero u) t T (e ▸ hr)))
      have e := LinearMap.congr_fun (hf.2.2 c c' hc').1 w
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e
      rw [hup, e]
      rw [L.isPositive_eq c c' hc', ← hdi, ← hdj, show i - di + h + di = i + h by ring,
        show j - dj + q + dj = j + q by ring] at hout
      exact hout
    · -- free of the outside
      refine H _ _ _ _ hP fun t T hout => by_contra fun hne => ?_
      obtain rfl : t = s := by_contra fun ht => hne (by simp [LinkMarking.cell, ht])
      obtain rfl : T = S := by_contra fun hT => hne (by simp [LinkMarking.cell, hT])
      exact hout.elim hcr hrow

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
