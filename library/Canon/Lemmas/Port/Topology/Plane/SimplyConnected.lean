import Canon.Lemmas.Port.Topology.Plane.Separation
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Data.Prod.Lex
/-!
# Logarithms on plane domains without holes

A union of finitely many squares of the unit grid whose complement is connected has a continuous
logarithm of every continuous function without zeros, by removing the top right square and using
Janiszewski's second theorem. It follows that every such function on a bounded open set with
connected complement has a continuous logarithm.
-/

noncomputable section

open Complex Set Filter Metric Bornology
open scoped Topology Real

namespace Port

variable {q s : ℤ × ℤ} {z : ℂ}

/-- The closed unit square of the integer grid with lower left corner `q`. -/
def gridSquare (q : ℤ × ℤ) : Set ℂ :=
  Icc (q.1 : ℝ) (q.1 + 1) ×ℂ Icc (q.2 : ℝ) (q.2 + 1)

/-- The union of finitely many squares of the grid. -/
def gridUnion (S : Finset (ℤ × ℤ)) : Set ℂ := ⋃ q ∈ S, gridSquare q

/-- A grid square is convex. -/
lemma convex_gridSquare (q : ℤ × ℤ) : Convex ℝ (gridSquare q) :=
  ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)

/-- A grid square is compact. -/
lemma isCompact_gridSquare (q : ℤ × ℤ) : IsCompact (gridSquare q) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- A finite union of grid squares is compact. -/
lemma isCompact_gridUnion (S : Finset (ℤ × ℤ)) : IsCompact (gridUnion S) :=
  S.isCompact_biUnion fun q _ ↦ isCompact_gridSquare q

/-- Membership in a union of grid squares. -/
lemma mem_gridUnion {S : Finset (ℤ × ℤ)} : z ∈ gridUnion S ↔ ∃ q ∈ S, z ∈ gridSquare q := by
  simp [gridUnion]

/-- A point lies in the square of its integer parts. -/
lemma floor_mem_gridSquare (z : ℂ) : z ∈ gridSquare (⌊z.re⌋, ⌊z.im⌋) :=
  ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

/-- An inner point of a unit interval lies in no other one. -/
lemma eq_of_lt_of_le {i j : ℤ} {x : ℝ} (h : x ∈ Ioo (i : ℝ) (i + 1))
    (h' : x ∈ Icc (j : ℝ) (j + 1)) : j = i := by
  have h1 : i < j + 1 := by exact_mod_cast h.1.trans_le h'.2
  have h2 : j < i + 1 := by exact_mod_cast h'.1.trans_lt h.2
  omega

/-- Removing the last square keeps the complement preconnected. -/
lemma isPreconnected_compl_gridUnion_erase {S : Finset (ℤ × ℤ)} {q : ℤ × ℤ}
    (hmax : ∀ s ∈ S, toLex (s.2, s.1) ≤ toLex (q.2, q.1))
    (hc : IsPreconnected (gridUnion S)ᶜ) : IsPreconnected (gridUnion (S.erase q))ᶜ := by
  have hsub : (gridUnion S)ᶜ ⊆ (gridUnion (S.erase q))ᶜ := compl_subset_compl.2 fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_gridUnion.1 hx
    exact mem_gridUnion.2 ⟨s, Finset.mem_of_mem_erase hs, hxs⟩
  have htop : ∀ z : ℂ, (q.2 : ℝ) + 1 < z.im → z ∈ (gridUnion S)ᶜ := fun z hz hzS ↦ by
    obtain ⟨s, hs, -, hzs⟩ := mem_gridUnion.1 hzS
    have : s.2 ≤ q.2 := by
      rcases (Prod.Lex.toLex_le_toLex).1 (hmax s hs) with h | h
      exacts [h.le, h.1.le]
    have : (s.2 : ℝ) ≤ q.2 := Int.cast_le.2 this
    linarith [hzs.2]
  refine isPreconnected_of_forall ⟨0, q.2 + 2⟩ fun x hx ↦ ?_
  have hy₀ : (⟨0, q.2 + 2⟩ : ℂ) ∈ (gridUnion S)ᶜ := htop _ (by simp)
  by_cases hxS : x ∈ (gridUnion S)ᶜ
  · exact ⟨_, hsub, hy₀, hxS, hc⟩
  obtain ⟨s, hs, hxs⟩ := mem_gridUnion.1 (not_notMem.1 hxS)
  obtain rfl : s = q := by_contra fun h ↦ hx (mem_gridUnion.2 ⟨s, Finset.mem_erase.2 ⟨h, hs⟩, hxs⟩)
  set y : ℂ := ⟨x.re, s.2 + 2⟩
  refine ⟨(gridUnion S)ᶜ ∪ segment ℝ x y, union_subset hsub ?_, Or.inl hy₀,
    Or.inr (left_mem_segment ℝ x y),
    hc.union y (htop _ (by simp [y])) (right_mem_segment ℝ x y)
      (convex_segment x y).isPreconnected⟩
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ hz
  obtain ⟨t, ht, htre, htim⟩ := mem_gridUnion.1 hz
  obtain ⟨htne, htS⟩ := Finset.mem_erase.1 ht
  have hre : (a • x + b • y).re = x.re := by
    simp [y, ← add_mul, hab]
  have him : x.im ≤ (a • x + b • y).im := by
    simp [y]
    rw [show a = 1 - b by linarith]
    nlinarith [mul_nonneg hb (by linarith [hxs.2.2] : (0 : ℝ) ≤ s.2 + 2 - x.im)]
  change (a • x + b • y).re ∈ Icc (t.1 : ℝ) (t.1 + 1) at htre
  rw [hre] at htre
  apply hx
  refine mem_gridUnion.2 ⟨t, ht, htre, ?_⟩
  rcases (Prod.Lex.toLex_le_toLex).1 (hmax t htS) with h | ⟨h, -⟩
  · have : (t.2 : ℝ) + 1 ≤ s.2 := by exact_mod_cast h
    exact ⟨by linarith [hxs.2.1], by linarith [htim.2]⟩
  · exact (show t.2 = s.2 from h) ▸ hxs.2

/-- A function without zeros on grid squares with connected complement has a logarithm. -/
lemma hasLogOn_gridUnion {f : ℂ → ℂ} : ∀ S : Finset (ℤ × ℤ), IsPreconnected (gridUnion S)ᶜ →
    ContinuousOn f (gridUnion S) → (∀ z ∈ gridUnion S, f z ≠ 0) → HasLogOn f (gridUnion S) := by
  classical
  intro S
  induction S using Finset.strongInduction with | _ S ih => ?_
  intro hc hf h0
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, continuousOn_const, by simp [gridUnion]⟩
  obtain ⟨q, hq, hmax⟩ := S.exists_max_image (fun q ↦ toLex (q.2, q.1)) hne
  set S' := S.erase q
  have hU : gridUnion S = gridUnion S' ∪ gridSquare q := by
    ext z
    simp only [mem_union, mem_gridUnion, S', Finset.mem_erase]
    constructor
    · rintro ⟨s, hs, hz⟩
      by_cases h : s = q
      exacts [Or.inr (h ▸ hz), Or.inl ⟨s, ⟨h, hs⟩, hz⟩]
    · rintro (⟨s, ⟨-, hs⟩, hz⟩ | hz)
      exacts [⟨s, hs, hz⟩, ⟨q, hq, hz⟩]
  rw [hU] at hf h0 hc ⊢
  obtain ⟨θ, hθ, eθ⟩ := ih S' (Finset.erase_ssubset hq)
    (isPreconnected_compl_gridUnion_erase hmax (hU ▸ hc)) (hf.mono subset_union_left)
    fun z hz ↦ h0 z (Or.inl hz)
  obtain ⟨η, hη, eη⟩ := hasLogOn_of_convex (convex_gridSquare q) (hf.mono subset_union_right)
    fun z hz ↦ h0 z (Or.inr hz)
  obtain ⟨n, hn, en⟩ := exists_int_sub_eq (hθ.mono inter_subset_left) (hη.mono inter_subset_right)
    (fun z (hz : z ∈ gridUnion S' ∩ gridSquare q) ↦ (eθ z hz.1).trans (eη z hz.2).symm)
  set W := gridUnion S' ∩ gridSquare q
  have hI : IsClosed W := (isCompact_gridUnion S').isClosed.inter (isCompact_gridSquare q).isClosed
  -- the shift is the same at intersection points in one component
  have hsame : ∀ x ∈ W, ∀ y ∈ W, y ∈ connectedComponentIn (gridUnion S') x → n x = n y := by
    intro x hx y hy hxy
    by_contra hne
    exact not_isPreconnected_compl_union (isCompact_gridUnion S') (isCompact_gridSquare q)
      (P := W ∩ n ⁻¹' {n x}) (M := W ∩ n ⁻¹' {n x}ᶜ)
      (hn.preimage_isClosed_of_isClosed hI (isClosed_discrete _))
      (hn.preimage_isClosed_of_isClosed hI (isClosed_discrete _))
      (by rw [← inter_union_distrib_left, ← preimage_union, union_compl_self, preimage_univ,
        inter_univ])
      (disjoint_compl_right.preimage n |>.inter_right' _ |>.inter_left' _)
      ⟨hx, rfl⟩ ⟨hy, Ne.symm hne⟩ isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx.1) hxy
      (convex_gridSquare q).isPreconnected Subset.rfl hx.2 hy.2 hc
  let shift : ℂ → ℤ := fun z ↦
    if h : (connectedComponentIn (gridUnion S') z ∩ gridSquare q).Nonempty then n h.some else 0
  have hshift : ∀ z ∈ W, shift z = n z := fun z hz ↦ by
    have h : (connectedComponentIn (gridUnion S') z ∩ gridSquare q).Nonempty :=
      ⟨z, mem_connectedComponentIn hz.1, hz.2⟩
    simp only [shift, dif_pos h]
    exact (hsame z hz _ ⟨connectedComponentIn_subset _ _ h.some_mem.1, h.some_mem.2⟩
      h.some_mem.1).symm
  have hloc : ContinuousOn shift (gridUnion S') := fun z hz ↦ by
    refine (continuousWithinAt_const (b := shift z)).congr_of_eventuallyEq ?_ rfl
    have : ∀ᶠ w in 𝓝 z, ∀ s ∈ S', z ∉ gridSquare s → w ∉ gridSquare s :=
      (eventually_all_finset S').2 fun s _ ↦ by
        by_cases h : z ∈ gridSquare s
        · exact Eventually.of_forall fun w h' ↦ absurd h h'
        · exact ((isCompact_gridSquare s).isClosed.isOpen_compl.eventually_mem h).mono
            fun w hw _ ↦ hw
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwS
    obtain ⟨s, hs, hws⟩ := mem_gridUnion.1 hwS
    have hzs : z ∈ gridSquare s := not_not.1 fun h ↦ hw s hs h hws
    have : connectedComponentIn (gridUnion S') w = connectedComponentIn (gridUnion S') z :=
      connectedComponentIn_eq ((convex_gridSquare s).isPreconnected.subset_connectedComponentIn hws
        (fun x hx ↦ mem_gridUnion.2 ⟨s, hs, hx⟩) hzs)
    simp only [shift, this]
  refine ⟨(gridSquare q).piecewise η fun z ↦ θ z - shift z * (2 * π * I), ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ (hη.congr fun z hz ↦ piecewise_eq_of_mem _ _ _ hz)
      (isCompact_gridUnion S').isClosed (isCompact_gridSquare q).isClosed
    refine (hθ.sub ((continuous_of_discreteTopology (f := fun k : ℤ ↦ (k : ℂ))).comp_continuousOn
      hloc |>.mul (continuousOn_const (c := (2 * π * I : ℂ))))).congr fun z hz ↦ ?_
    by_cases h : z ∈ gridSquare q
    · rw [piecewise_eq_of_mem _ _ _ h, Pi.sub_apply, en z ⟨hz, h⟩]
      simp [hshift z ⟨hz, h⟩]
    · rw [piecewise_eq_of_notMem _ _ _ h]
      simp
  · intro z hz
    by_cases h : z ∈ gridSquare q
    · rw [piecewise_eq_of_mem _ _ _ h, eη z h]
    · rw [piecewise_eq_of_notMem _ _ _ h, exp_sub, eθ z (hz.resolve_right h),
        exp_int_mul_two_pi_mul_I, div_one]

/-- The unit grid version of the logarithm on domains without holes. -/
lemma hasLogOn_of_closedBall_subset {Ω K : Set ℂ} (hΩb : IsBounded Ω) (hΩc : IsPreconnected Ωᶜ)
    (hKΩ : ∀ x ∈ K, closedBall x 2 ⊆ Ω) {f : ℂ → ℂ} (hf : ContinuousOn f Ω)
    (h0 : ∀ z ∈ Ω, f z ≠ 0) : HasLogOn f K := by
  classical
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  have hfin : ∀ A : Set ℂ, A ⊆ closedBall 0 R → {q | gridSquare q ⊆ A}.Finite := fun A hA ↦ by
    refine ((finite_Icc (-⌈R⌉) ⌈R⌉).prod (finite_Icc (-⌈R⌉) ⌈R⌉)).subset fun q hq ↦ ?_
    have h : (⟨q.1, q.2⟩ : ℂ) ∈ closedBall (0 : ℂ) R :=
      hA (hq ⟨⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩⟩)
    rw [mem_closedBall_zero_iff] at h
    have hb : ∀ i : ℤ, |(i : ℝ)| ≤ R → i ∈ Icc (-⌈R⌉) ⌈R⌉ := fun i hi ↦ by
      have := abs_le.1 (hi.trans (Int.le_ceil R))
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    exact ⟨hb _ ((abs_re_le_norm ⟨(q.1 : ℝ), q.2⟩).trans h),
      hb _ ((abs_im_le_norm ⟨(q.1 : ℝ), q.2⟩).trans h)⟩
  have hsmall : ∀ q, (gridSquare q ∩ K).Nonempty → gridSquare q ⊆ Ω := by
    rintro q ⟨x, hxq, hxK⟩ y hy
    refine hKΩ x hxK (mem_closedBall.2 ?_)
    have h := norm_le_abs_re_add_abs_im (y - x)
    have h1 := abs_sub_le_of_le_of_le hy.1.1 hy.1.2 hxq.1.1 hxq.1.2
    have h2 := abs_sub_le_of_le_of_le hy.2.1 hy.2.2 hxq.2.1 hxq.2.2
    simp only [sub_re, sub_im] at h
    rw [dist_eq_norm]
    linarith
  have hS₀fin : {q | (gridSquare q ∩ K).Nonempty}.Finite := (hfin Ω hR).subset hsmall
  let S₀ := hS₀fin.toFinset
  have hS₀Ω : gridUnion S₀ ⊆ Ω := fun z hz ↦ by
    obtain ⟨q, hq, hzq⟩ := mem_gridUnion.1 hz
    exact hsmall q (hS₀fin.mem_toFinset.1 hq) hzq
  set O := {z | ¬ IsBounded (connectedComponentIn (gridUnion S₀)ᶜ z)} with hOdef
  have hopen : IsOpen (gridUnion S₀)ᶜ := (isCompact_gridUnion S₀).isClosed.isOpen_compl
  have hOmem : ∀ z ∈ O, z ∈ (gridUnion S₀)ᶜ := fun z hz ↦
    connectedComponentIn_nonempty_iff.1 (nonempty_iff_ne_empty.2 fun h ↦
      hz (h ▸ isBounded_empty))
  have hOcomp : ∀ z ∈ O, O = connectedComponentIn (gridUnion S₀)ᶜ z := fun z hz ↦ by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rw [connectedComponentIn_eq_of_not_isBounded (isCompact_gridUnion S₀).isBounded hz hw]
      exact mem_connectedComponentIn (hOmem w hw)
    · simpa [hOdef, ← connectedComponentIn_eq hw] using hz
  have hOΩ : Ωᶜ ⊆ O := fun z hz hb ↦ by
    have := hb.subset (hΩc.subset_connectedComponentIn hz (compl_subset_compl.2 hS₀Ω))
    exact NormedSpace.unbounded_univ ℝ ℂ (union_compl_self Ω ▸ hΩb.union this)
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun z hz ↦ by
    rw [hOcomp z hz]
    exact hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hOmem z hz))
  let T := (hfin Oᶜ fun z hz ↦ hR (not_notMem.1 fun h ↦ hz (hOΩ h))).toFinset
  have hT : gridUnion T = Oᶜ := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨q, hq, hzq⟩ := mem_gridUnion.1 hz
      exact (Set.Finite.mem_toFinset _).1 hq hzq
    by_cases hzS : z ∈ gridUnion S₀
    · obtain ⟨q, hq, hzq⟩ := mem_gridUnion.1 hzS
      exact mem_gridUnion.2 ⟨q, (Set.Finite.mem_toFinset _).2 fun w hw hwO ↦
        hOmem w hwO (mem_gridUnion.2 ⟨q, hq, hw⟩), hzq⟩
    refine mem_gridUnion.2
      ⟨(⌊z.re⌋, ⌊z.im⌋), (Set.Finite.mem_toFinset _).2 ?_, floor_mem_gridSquare z⟩
    set J := Ioo (⌊z.re⌋ : ℝ) (⌊z.re⌋ + 1) ×ℂ Ioo (⌊z.im⌋ : ℝ) (⌊z.im⌋ + 1) with hJ
    have hJc : gridSquare (⌊z.re⌋, ⌊z.im⌋) = closure J := by
      rw [hJ, closure_reProdIm, closure_Ioo (by simp), closure_Ioo (by simp)]
      rfl
    have hzJ : z ∈ closure J := hJc ▸ floor_mem_gridSquare z
    have hJp : IsPreconnected J := Convex.isPreconnected
      (((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm))
    obtain ⟨w, hwC, hwJ⟩ := mem_closure_iff.1 hzJ _ hopen.connectedComponentIn
      (mem_connectedComponentIn hzS)
    have hJS : J ⊆ (gridUnion S₀)ᶜ := fun x hx hxS ↦ by
      obtain ⟨s, hs, hxs⟩ := mem_gridUnion.1 hxS
      have hsq : s = (⌊z.re⌋, ⌊z.im⌋) :=
        Prod.ext (eq_of_lt_of_le hx.1 hxs.1) (eq_of_lt_of_le hx.2 hxs.2)
      exact hzS (mem_gridUnion.2 ⟨s, hs, hsq ▸ floor_mem_gridSquare z⟩)
    rw [mem_ofPred_eq, hJc]
    refine closure_minimal (fun x hx hxO ↦ hz ?_) hOo.isClosed_compl
    have hsub := hJp.subset_connectedComponentIn hwJ hJS hx
    rw [← connectedComponentIn_eq hwC] at hsub
    rw [hOcomp x hxO, ← connectedComponentIn_eq hsub]
    exact mem_connectedComponentIn hzS
  have hTΩ : gridUnion T ⊆ Ω := hT ▸ compl_subset_comm.1 hOΩ
  refine (hasLogOn_gridUnion T ?_ (hf.mono hTΩ) fun z hz ↦ h0 z (hTΩ hz)).mono fun x hx ↦ ?_
  · rw [hT, compl_compl]
    rcases O.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact h ▸ isPreconnected_empty
    · exact hOcomp z hz ▸ isPreconnected_connectedComponentIn
  · rw [hT]
    exact fun hxO ↦ hOmem x hxO (mem_gridUnion.2 ⟨_, hS₀fin.mem_toFinset.2
      ⟨x, floor_mem_gridSquare x, hx⟩, floor_mem_gridSquare x⟩)

/-- **Domains without holes have logarithms**: on a bounded open set with connected complement,
every continuous function without zeros has a continuous logarithm. -/
theorem hasLogOn_of_isPreconnected_compl {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩb : IsBounded Ω)
    (hΩc : IsPreconnected Ωᶜ) {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (h0 : ∀ z ∈ Ω, f z ≠ 0) :
    HasLogOn f Ω := by
  refine hasLogOn_of_forall_isCompact hΩ fun K hK hKΩ ↦ ?_
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set c : ℂ := ((δ / 2 : ℝ) : ℂ) with hc
  have hcpos : (0 : ℝ) < δ / 2 := by linarith
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 hcpos.ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ c hc0
  have hcb : IsBounded ((fun z ↦ c * z) ⁻¹' Ω) := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := R / (δ / 2))).subset fun z hz ↦ ?_
    have := mem_closedBall_zero_iff.1 (hR hz)
    rw [hc, norm_mul, norm_real, Real.norm_of_nonneg hcpos.le] at this
    rw [mem_closedBall_zero_iff, le_div_iff₀ hcpos]
    linarith
  have hlog := hasLogOn_of_closedBall_subset (K := e ⁻¹' K) hcb
    (by rw [← preimage_compl]; exact e.isPreconnected_preimage.2 hΩc)
    (fun x hx y hy ↦ hδΩ (mem_cthickening_of_dist_le (e y) (e x) δ K hx (by
      have hy := mem_closedBall.1 hy
      simp only [e, Homeomorph.coe_mulLeft₀, dist_eq_norm, ← mul_sub] at hy ⊢
      rw [norm_mul, hc, norm_real, Real.norm_of_nonneg hcpos.le]
      nlinarith)))
    (f := f ∘ fun z ↦ c * z) (hf.comp (by fun_prop) fun _ h ↦ h) fun z hz ↦ h0 _ hz
  exact (hlog.comp (u := fun z ↦ c⁻¹ * z) (by fun_prop) (s := K)
    fun z hz ↦ by simpa [e, hc0] using hz).congr fun z _ ↦ by simp [hc0]

end Port

end
