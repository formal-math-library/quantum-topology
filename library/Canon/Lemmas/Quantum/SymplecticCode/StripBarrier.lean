import Canon.Lemmas.Quantum.SymplecticCode.Walk
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# A logical vector in a strip and the energy of building it row by row

For a symplectic code with local generators on the plane or on a torus, one of the strips of width
at most `3 r` carries a vector orthogonal to the stabilizers and outside them, whenever any such
vector exists. Building it row by row never excites more than `6 r² m` generators, if each site
meets at most `m` of them.
-/

namespace Quantum.SymplecticCode

variable {ι : Type*} [Fintype ι] {α : Type*}

/-- When generators connect two qubits of equal strip parity only within a single strip, and some
vector orthogonal to the stabilizers lies outside them, a single strip carries such a vector. -/
theorem exists_logical_in_strip (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) (strip : ι → ℤ)
    (hsep : ∀ a i j, g a i ≠ 0 → g a j ≠ 0 → (Even (strip i) ↔ Even (strip j)) →
      strip i = strip j)
    {v : ι → ZMod 2 × ZMod 2}
    (hv : v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)))
    (hvW : v ∉ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ j : ℤ, ∃ w ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)),
      w ∉ Submodule.span (ZMod 2) (Set.range g) ∧ ∀ i, w i ≠ 0 → strip i = j := by
  by_contra hc
  have hpart : ∀ j, Correctable (Submodule.span (ZMod 2) (Set.range g)) {i | strip i = j} :=
    fun j w hw hwj => by_contra fun hwW =>
      hc ⟨j, w, hw, hwW, fun i hi => by_contra fun hij => hi (hwj i hij)⟩
  have hA : Correctable (Submodule.span (ZMod 2) (Set.range g)) {i | Even (strip i)} :=
    correctable_of_separated g strip
      (fun a i hi j hj hai haj => hsep a i j hai haj (iff_of_true hi hj))
      fun x => (hpart x).mono fun i hi => hi.2
  have hB : Correctable (Submodule.span (ZMod 2) (Set.range g)) {i | ¬Even (strip i)} :=
    correctable_of_separated g strip
      (fun a i hi j hj hai haj => hsep a i j hai haj (iff_of_false hi hj))
      fun x => (hpart x).mono fun i hi => hi.2
  exact hvW (not_correctable_of_cover g hg hA hB (fun i => em (Even (strip i))) hv)

/-- Two integers less than `r` apart whose quotients by `r` have equal parity have equal
quotients. -/
theorem ediv_eq_of_abs_sub_lt_of_even_iff {r a b : ℤ} (hr : 0 < r) (hab : |a - b| < r)
    (hp : Even (a / r) ↔ Even (b / r)) : a / r = b / r := by
  have e1 := Int.mul_ediv_add_emod a r
  have e2 := Int.mul_ediv_add_emod b r
  have := Int.emod_nonneg a hr.ne'
  have := Int.emod_nonneg b hr.ne'
  have := Int.emod_lt_of_pos a hr
  have := Int.emod_lt_of_pos b hr
  rw [abs_lt] at hab
  rw [Int.even_iff, Int.even_iff] at hp
  rcases lt_trichotomy (a / r) (b / r) with h | h | h
  · have : r * (a / r + 2) ≤ r * (b / r) := mul_le_mul_of_nonneg_left (by lia) hr.le
    linarith
  · exact h
  · have : r * (b / r + 2) ≤ r * (a / r) := mul_le_mul_of_nonneg_left (by lia) hr.le
    linarith

/-- On the plane, a symplectic code with generators in boxes of side `r`, at most `m` of which
meet any site, has a nontrivial logical vector reached by single-qubit steps that excite at most
`6 r² m` generators. -/
theorem exists_walk_plane [Finite α] (pos : ι → ℤ × ℤ) (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {r m : ℕ} (hr : 1 ≤ r)
    (hloc : ∀ a i j, g a i ≠ 0 → g a j ≠ 0 →
      |(pos i).1 - (pos j).1| < r ∧ |(pos i).2 - (pos j).2| < r)
    (hm : ∀ s, {a | ∃ i, pos i = s ∧ g a i ≠ 0}.ncard ≤ m)
    {v : ι → ZMod 2 × ZMod 2}
    (hv : v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)))
    (hvW : v ∉ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ w ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)),
      w ∉ Submodule.span (ZMod 2) (Set.range g) ∧
      ∃ p : ℕ → ι → ZMod 2 × ZMod 2, p 0 = 0 ∧ p (Fintype.card ι) = w ∧
        (∀ t, {i | p (t + 1) i ≠ p t i}.ncard ≤ 1) ∧
        ∀ t, {a | pairing ι (g a) (p t) ≠ 0}.ncard ≤ 6 * r ^ 2 * m := by
  classical
  obtain ⟨J, w, hw, hwW, hsupp⟩ := exists_logical_in_strip g hg (fun i => (pos i).1 / (r : ℤ))
    (fun a i j hi hj => ediv_eq_of_abs_sub_lt_of_even_iff (by lia) (hloc a i j hi hj).1) hv hvW
  refine ⟨w, hw, hwW, exists_walk_of_height g w (fun i => (pos i).2) fun T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine (Nat.le_zero.mpr ?_).trans (Nat.zero_le _)
    rw [Set.ncard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun a ha => ha ?_
    exact pairing_eq_zero_of_disjoint fun i => Or.inr (restrict_of_notMem (Set.notMem_empty i) w)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image T.toFinset (fun i => (pos i).2)
    (Set.toFinset_nonempty.mpr hne)
  set S : Finset (ℤ × ℤ) :=
    Finset.Ico (J * r) (J * r + r) ×ˢ Finset.Ioc ((pos i₀).2 - r) (pos i₀).2
  refine (ncard_le_card_mul pos g hm S fun a ha => ?_).trans ?_
  · obtain ⟨i, hiT, j, hjT, ⟨hai, hwi⟩, haj, -⟩ :=
      exists_mem_notMem_of_pairing_ne_zero (hw _ (Submodule.subset_span (Set.mem_range_self a))) ha
    have h1 : (pos i).2 ≤ (pos i₀).2 := hmax i (Set.mem_toFinset.mpr hiT)
    have h2 : (pos i₀).2 ≤ (pos j).2 := hT i₀ (Set.mem_toFinset.mp hi₀) j hjT
    have h3 := abs_lt.mp (hloc a i j hai haj).2
    have hJ : (pos i).1 / (r : ℤ) = J := hsupp i hwi
    have e1 := Int.mul_ediv_add_emod (pos i).1 r
    rw [hJ] at e1
    have := Int.emod_nonneg (pos i).1 (show (r : ℤ) ≠ 0 by lia)
    have := Int.emod_lt_of_pos (pos i).1 (show (0 : ℤ) < r by lia)
    refine ⟨i, ?_, hai⟩
    simp only [S, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_, h1⟩ <;> linarith
  · refine Nat.mul_le_mul_right m ?_
    simp only [S, Finset.card_product, Int.card_Ico, Int.card_Ioc, add_sub_cancel_left,
      sub_sub_cancel, Int.toNat_natCast]
    nlinarith

/-- The representatives in `[0, L)` of two residues modulo `L` that differ by less than `r` differ
either by less than `r` or by more than `L - r`. -/
theorem abs_sub_val_lt_or {L r : ℕ} [NeZero L] (hL : r ≤ L) (a b : ZMod L) {δ : ℤ}
    (hδ : |δ| < r) (h : b = a + (δ : ZMod L)) :
    |(b.val : ℤ) - a.val| < r ∨ (L : ℤ) - r < |(b.val : ℤ) - a.val| := by
  have hdvd : (L : ℤ) ∣ ((b.val : ℤ) - a.val - δ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
    ring
  obtain ⟨c, hc⟩ := hdvd
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rw [abs_lt] at hδ
  have hc1 : c < 2 := by
    by_contra hh
    have : (L : ℤ) * 2 ≤ L * c := mul_le_mul_of_nonneg_left (by lia) (by lia)
    lia
  have hc2 : -2 < c := by
    by_contra hh
    have : (L : ℤ) * c ≤ L * (-2) := mul_le_mul_of_nonneg_left (by lia) (by lia)
    lia
  obtain rfl | rfl | rfl : c = -1 ∨ c = 0 ∨ c = 1 := by lia
  · right
    rw [abs_of_neg (by lia)]
    lia
  · left
    rw [abs_lt]
    lia
  · right
    rw [abs_of_nonneg (by lia)]
    lia

/-- The cut `[0, L)` into an even number `K` of strips, the last one of width below `3 r` and
the others of width `r`, keeps strips of equal parity at least `r + 1` apart around the circle. -/
theorem min_ediv_eq_of_even_iff {L r : ℕ} (hr : 1 ≤ r) (hL : 2 * r ≤ L) {a b : ℤ}
    (ha : 0 ≤ a ∧ a < L) (hb : 0 ≤ b ∧ b < L)
    (hab : |b - a| < r ∨ (L : ℤ) - r < |b - a|)
    (hp : Even (min (a / r) (2 * (L / (2 * r) : ℕ) - 1)) ↔
      Even (min (b / r) (2 * (L / (2 * r) : ℕ) - 1))) :
    min (a / r) (2 * (L / (2 * r) : ℕ) - 1) = min (b / r) (2 * (L / (2 * r) : ℕ) - 1) := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha (by rwa [abs_sub_comm]) hp.symm (le_of_not_ge hle)).symm
  set K : ℤ := ((L / (2 * r) : ℕ) : ℤ) with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ L / (2 * r) := (Nat.one_le_div_iff (by lia)).mpr hL
    lia
  have hKL : (2 : ℤ) * (r : ℤ) * K ≤ (L : ℤ) := by
    simp only [hK]
    exact_mod_cast Nat.mul_div_le L (2 * r)
  have hr0 : (0 : ℤ) < r := by lia
  have e1 := Int.mul_ediv_add_emod a r
  have e2 := Int.mul_ediv_add_emod b r
  have := Int.emod_nonneg a hr0.ne'
  have := Int.emod_nonneg b hr0.ne'
  have := Int.emod_lt_of_pos a hr0
  have := Int.emod_lt_of_pos b hr0
  have hp0 : 0 ≤ a / (r : ℤ) := Int.ediv_nonneg ha.1 hr0.le
  rw [abs_of_nonneg (by lia)] at hab
  rw [Int.even_iff, Int.even_iff] at hp
  generalize a / (r : ℤ) = pa at *
  generalize b / (r : ℤ) = pb at *
  have hpab : pa ≤ pb := by
    by_contra hh
    have : (r : ℤ) * (pb + 1) ≤ r * pa := mul_le_mul_of_nonneg_left (by lia) hr0.le
    linarith
  by_contra hne
  have hgap : min pa (2 * K - 1) + 2 ≤ min pb (2 * K - 1) := by lia
  have hfar : (r : ℤ) * (pa + 2) ≤ r * pb := mul_le_mul_of_nonneg_left (by lia) hr0.le
  rcases hab with h | h
  · linarith
  · rcases hp0.eq_or_lt with h0 | h0
    · have hpb : pb ≤ 2 * K - 2 := by lia
      have : (r : ℤ) * pb ≤ r * (2 * K - 2) := mul_le_mul_of_nonneg_left hpb hr0.le
      linarith
    · have : (r : ℤ) * 1 ≤ r * pa := mul_le_mul_of_nonneg_left h0 hr0.le
      linarith

/-- On a torus, a symplectic code with generators in boxes of side `r`, at most `m` of which
meet any site, has a nontrivial logical vector reached by single-qubit steps that excite at most
`6 r² m` generators. -/
theorem exists_walk_torus [Finite α] {L : ℕ} [NeZero L] (pos : ι → ZMod L × ZMod L)
    (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {r m : ℕ} (hr : 1 ≤ r)
    (hloc : ∀ a i j, g a i ≠ 0 → g a j ≠ 0 → ∃ δ δ' : ℤ, |δ| < r ∧ |δ'| < r ∧
      pos j = ((pos i).1 + (δ : ZMod L), (pos i).2 + (δ' : ZMod L)))
    (hm : ∀ s, {a | ∃ i, pos i = s ∧ g a i ≠ 0}.ncard ≤ m)
    {v : ι → ZMod 2 × ZMod 2}
    (hv : v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)))
    (hvW : v ∉ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ w ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)),
      w ∉ Submodule.span (ZMod 2) (Set.range g) ∧
      ∃ p : ℕ → ι → ZMod 2 × ZMod 2, p 0 = 0 ∧ p (Fintype.card ι) = w ∧
        (∀ t, {i | p (t + 1) i ≠ p t i}.ncard ≤ 1) ∧
        ∀ t, {a | pairing ι (g a) (p t) ≠ 0}.ncard ≤ 6 * r ^ 2 * m := by
  classical
  by_cases hL : L < 2 * r
  · refine ⟨v, hv, hvW, exists_walk_of_height g v (fun _ => 0) fun T _ => ?_⟩
    refine (ncard_le_card_mul pos g hm Finset.univ fun a ha => ?_).trans
      (Nat.mul_le_mul_right m ?_)
    · obtain ⟨i, -, -, -, ⟨hai, -⟩, -⟩ :=
        exists_mem_notMem_of_pairing_ne_zero (hv _ (Submodule.subset_span (Set.mem_range_self a))) ha
      exact ⟨i, Finset.mem_univ _, hai⟩
    · rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
      nlinarith
  rw [not_lt] at hL
  set K : ℤ := ((L / (2 * r) : ℕ) : ℤ)
  let strip : ι → ℤ := fun i => min (((pos i).1.val : ℤ) / r) (2 * K - 1)
  obtain ⟨J, w, hw, hwW, hsupp⟩ := exists_logical_in_strip g hg strip (fun a i j hi hj hp => by
    obtain ⟨δ, δ', hδ, -, hpos⟩ := hloc a i j hi hj
    exact min_ediv_eq_of_even_iff hr hL ⟨by lia, by exact_mod_cast ZMod.val_lt _⟩
      ⟨by lia, by exact_mod_cast ZMod.val_lt _⟩
      (abs_sub_val_lt_or (by lia) _ _ hδ (congrArg Prod.fst hpos)) hp) hv hvW
  refine ⟨w, hw, hwW, exists_walk_of_height g w (fun i => ((pos i).2.val : ℤ)) fun T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine (Nat.le_zero.mpr ?_).trans (Nat.zero_le _)
    rw [Set.ncard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun a ha => ha ?_
    exact pairing_eq_zero_of_disjoint fun i => Or.inr (restrict_of_notMem (Set.notMem_empty i) w)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image T.toFinset
    (fun i => ((pos i).2.val : ℤ)) (Set.toFinset_nonempty.mpr hne)
  set y₀ : ℤ := ((pos i₀).2.val : ℤ)
  set S : Finset (ZMod L × ZMod L) :=
    (Finset.Ico (J * r) (J * r + 3 * r) ×ˢ (Finset.Ioc (y₀ - r) y₀ ∪ Finset.Ico 0 (r : ℤ))).image
      fun p => ((p.1 : ZMod L), (p.2 : ZMod L))
  refine (ncard_le_card_mul pos g hm S fun a ha => ?_).trans ?_
  · obtain ⟨i, hiT, j, hjT, ⟨hai, hwi⟩, haj, -⟩ :=
      exists_mem_notMem_of_pairing_ne_zero (hw _ (Submodule.subset_span (Set.mem_range_self a))) ha
    have h1 : ((pos i).2.val : ℤ) ≤ y₀ := hmax i (Set.mem_toFinset.mpr hiT)
    have h2 : y₀ ≤ ((pos j).2.val : ℤ) := hT i₀ (Set.mem_toFinset.mp hi₀) j hjT
    obtain ⟨δ, δ', -, hδ', hpos⟩ := hloc a i j hai haj
    have h3 := abs_sub_val_lt_or (by lia) _ _ hδ' (congrArg Prod.snd hpos)
    rw [abs_of_nonneg (by lia)] at h3
    refine ⟨i, Finset.mem_image.mpr ⟨(((pos i).1.val : ℤ), ((pos i).2.val : ℤ)), ?_, ?_⟩, hai⟩
    · have hJ : min (((pos i).1.val : ℤ) / r) (2 * K - 1) = J := hsupp i hwi
      have hx := ZMod.val_lt (pos i).1
      have hy := ZMod.val_lt (pos j).2
      have hKhi : (L : ℤ) < 2 * r * (K + 1) := by
        simp only [K]
        exact_mod_cast Nat.lt_mul_div_succ L (show 0 < 2 * r by lia)
      have e1 := Int.mul_ediv_add_emod ((pos i).1.val : ℤ) r
      have := Int.emod_nonneg ((pos i).1.val : ℤ) (show (r : ℤ) ≠ 0 by lia)
      have := Int.emod_lt_of_pos ((pos i).1.val : ℤ) (show (0 : ℤ) < r by lia)
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      refine ⟨?_, by lia⟩
      rcases le_total (((pos i).1.val : ℤ) / r) (2 * K - 1) with hc | hc
      · rw [min_eq_left hc] at hJ
        rw [hJ] at e1
        constructor <;> linarith
      · rw [min_eq_right hc] at hJ
        have : (r : ℤ) * (2 * K - 1) ≤ r * (((pos i).1.val : ℤ) / r) :=
          mul_le_mul_of_nonneg_left hc (by lia)
        subst hJ
        constructor <;> linarith
    · ext <;> simp
  · refine Nat.mul_le_mul_right m (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Int.card_Ico, show (J * r + 3 * (r : ℤ) - J * r).toNat = 3 * r by lia]
    refine le_of_le_of_eq (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)) ?_
    rw [Int.card_Ioc, Int.card_Ico, sub_sub_cancel, sub_zero, Int.toNat_natCast]
    ring

/-- On `ZMod L × ZMod L`, which is the plane for `L = 0` and a torus otherwise, a symplectic code
with generators in boxes of `r × r` sites, at most `m` of which meet any site, has a nontrivial
logical vector reached by single-qubit steps that excite at most `6 r² m` generators. -/
theorem exists_walk_zmod [Finite α] (L : ℕ) (pos : ι → ZMod L × ZMod L)
    (g : α → ι → ZMod 2 × ZMod 2)
    (hg : Submodule.span (ZMod 2) (Set.range g) ≤
      (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g))) {r m : ℕ} (hr : 1 ≤ r)
    (hbox : ∀ a, ∃ c c' : ZMod L, ∀ i, g a i ≠ 0 →
      ∃ s t : ℕ, s < r ∧ t < r ∧ pos i = (c + s, c' + t))
    (hm : ∀ x, {a | ∃ i, pos i = x ∧ g a i ≠ 0}.ncard ≤ m)
    {v : ι → ZMod 2 × ZMod 2}
    (hv : v ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)))
    (hvW : v ∉ Submodule.span (ZMod 2) (Set.range g)) :
    ∃ w ∈ (pairing ι).orthogonal (Submodule.span (ZMod 2) (Set.range g)),
      w ∉ Submodule.span (ZMod 2) (Set.range g) ∧
      ∃ p : ℕ → ι → ZMod 2 × ZMod 2, p 0 = 0 ∧ p (Fintype.card ι) = w ∧
        (∀ t, {i | p (t + 1) i ≠ p t i}.ncard ≤ 1) ∧
        ∀ t, {a | pairing ι (g a) (p t) ≠ 0}.ncard ≤ 6 * r ^ 2 * m := by
  rcases L with - | n
  · refine exists_walk_plane (fun i => ((pos i).1, (pos i).2)) g hg hr (fun a i j hi hj => ?_) hm hv
      hvW
    obtain ⟨c, c', hc⟩ := hbox a
    obtain ⟨s, t, hs, ht, hst⟩ := hc i hi
    obtain ⟨s', t', hs', ht', hst'⟩ := hc j hj
    have key : ∀ (c : ℤ) (s s' : ℕ), s < r → s' < r → |(c + s) - (c + s')| < r :=
      fun c s s' h h' => by rw [abs_lt]; lia
    rw [hst, hst']
    exact ⟨key c s s' hs hs', key c' t t' ht ht'⟩
  · refine exists_walk_torus pos g hg hr (fun a i j hi hj => ?_) hm hv hvW
    obtain ⟨c, c', hc⟩ := hbox a
    obtain ⟨s, t, hs, ht, hst⟩ := hc i hi
    obtain ⟨s', t', hs', ht', hst'⟩ := hc j hj
    refine ⟨(s' : ℤ) - s, (t' : ℤ) - t, by rw [abs_lt]; lia, by rw [abs_lt]; lia, ?_⟩
    rw [hst, hst']
    push_cast
    ext <;> simp

end Quantum.SymplecticCode
