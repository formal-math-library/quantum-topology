import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.BandWalls
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Disjoint
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# A curve with a potential returns to the system on the same side

Along a transverse curve with a potential in the free group on the curves of a system, the
potential changes by one letter at each crossing. Where its word is longest the letter of the
last crossing is undone by the next one, which therefore is on the same curve from the same side.

## Main results

* `CutVertex.exists_return_of_hasPotential`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- At most one letter does not lengthen a reduced word. -/
theorem _root_.FreeGroup.eq_of_norm_mul_mk_le {α : Type*} [DecidableEq α] {g : FreeGroup α}
    {p q : α × Bool}
    (hp : (g * FreeGroup.mk [p]).norm ≤ g.norm) (hq : (g * FreeGroup.mk [q]).norm ≤ g.norm) :
    p = q := by
  have key : ∀ r : α × Bool, (g * FreeGroup.mk [r]).norm ≤ g.norm →
      ∃ l, g.toWord.getLast? = some l ∧ l.1 = r.1 ∧ l.2 ≠ r.2 := fun r hr => by
    by_contra hn
    push Not at hn
    have hred : FreeGroup.IsReduced (g.toWord ++ [r]) := by
      refine List.isChain_append.2 ⟨FreeGroup.isReduced_toWord, FreeGroup.IsReduced.singleton,
        fun a ha b hb => ?_⟩
      obtain rfl : r = b := by simpa using hb
      exact fun h1 => hn a ha h1
    have e : (g * FreeGroup.mk [r]).toWord = g.toWord ++ [r] := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq,
        hred.reduce_eq]
    simp only [FreeGroup.norm, e, List.length_append, List.length_singleton] at hr
    omega
  obtain ⟨l, hl, hl1, hl2⟩ := key p hp
  obtain ⟨m, hm, hm1, hm2⟩ := key q hq
  obtain rfl : l = m := Option.some.inj (hl.symm.trans hm)
  refine Prod.ext (hl1.symm.trans hm1) ?_
  revert hl2 hm2
  cases p.2 <;> cases q.2 <;> cases l.2 <;> simp

/-- The half line of the given sign. -/
def signSide (b : Bool) : Set ℝ := if b then Ioi 0 else Iio 0

theorem zero_notMem_signSide (b : Bool) : (0 : ℝ) ∉ signSide b := by
  cases b <;> simp [signSide]

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A transverse curve passes from one side of a band to the other. -/
theorem IsAnnularBand.exists_sides_of_isTransverse {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {g : SimpleClosedCurve (𝓡 2) F}
    (ht : (he.parallel 0).IsTransverse g) {t : ℝ} (hgt : g t ∈ (he.parallel 0).range) :
    ∃ b : Bool, (∀ᶠ s in 𝓝[>] t, g s ∈ e '' (univ ×ˢ signSide b)) ∧
      ∀ᶠ s in 𝓝[<] t, g s ∈ e '' (univ ×ˢ signSide !b) := by
  obtain ⟨hte, ht0⟩ := he.mem_range_parallel_iff.1 hgt
  set y := fun s => bandHeight e (g s)
  have hd : deriv y t ≠ 0 := (he.isTransverse_parallel_iff g 0).1 ht t hte ht0
  have hsep : ∀ᶠ s in 𝓝[≠] t, 0 < deriv y t * (s - t) * y s ∧ g s ∈ range e := by
    have hD := ((he.contDiffAt_height_comp g hte).differentiableAt (by simp)).hasDerivAt
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hD).const_mul (deriv y t)).eventually
        (lt_mem_nhds (mul_self_pos.2 hd)), self_mem_nhdsWithin,
      (g.contMDiff_toFun.continuous.continuousAt.eventually
        (he.isOpen_range.mem_nhds hte)).filter_mono nhdsWithin_le_nhds] with s hs hst hse
    rw [slope_def_field] at hs
    simp only [ht0, sub_zero] at hs
    refine ⟨?_, hse⟩
    calc (0 : ℝ) < deriv y t * (y s / (s - t)) * (s - t) ^ 2 :=
          mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.2 hst))
      _ = deriv y t * (s - t) * y s := by field_simp [sub_ne_zero.2 hst]
  have hmem : ∀ s, g s ∈ range e → ∀ b, y s ∈ signSide b → g s ∈ e '' (univ ×ˢ signSide b) := by
    rintro s ⟨q, hq⟩ b hb
    have : y s = q.2 := by simp [y, ← hq, he.bandHeight_apply]
    exact ⟨q, ⟨trivial, this ▸ hb⟩, hq⟩
  refine ⟨decide (0 < deriv y t), ?_, ?_⟩
  · filter_upwards [hsep.filter_mono (nhdsWithin_mono t fun s hs => ne_of_gt hs),
      self_mem_nhdsWithin] with s ⟨hs, hse⟩ hlt
    refine hmem s hse _ ?_
    rcases hd.lt_or_gt with h | h
    · simp only [signSide, decide_eq_false h.not_gt, Bool.false_eq_true, ↓reduceIte, mem_Iio]
      by_contra hy
      nlinarith [mul_neg_of_neg_of_pos h (sub_pos.2 (mem_Ioi.1 hlt))]
    · simp only [signSide, decide_eq_true h, ↓reduceIte, mem_Ioi]
      by_contra hy
      nlinarith [mul_pos h (sub_pos.2 (mem_Ioi.1 hlt))]
  · filter_upwards [hsep.filter_mono (nhdsWithin_mono t fun s hs => ne_of_lt hs),
      self_mem_nhdsWithin] with s ⟨hs, hse⟩ hlt
    refine hmem s hse _ ?_
    rcases hd.lt_or_gt with h | h
    · simp only [signSide, decide_eq_false h.not_gt, Bool.not_false, ↓reduceIte, mem_Ioi]
      by_contra hy
      nlinarith [mul_pos_of_neg_of_neg h (sub_neg.2 (mem_Iio.1 hlt))]
    · simp only [signSide, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_Iio]
      by_contra hy
      nlinarith [mul_neg_of_pos_of_neg h (sub_neg.2 (mem_Iio.1 hlt))]

/-- An arc off a curve between its ends, where it is on one side of a band of the curve, misses a
copy of the curve pushed to the other side. -/
theorem IsAnnularBand.exists_push_off_arc (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {g : SimpleClosedCurve (𝓡 2) F} {φ₀ φ₁ : ℝ}
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, g t ∉ (he.parallel 0).range) (b : Bool)
    (h₀ : ∀ᶠ s in 𝓝[>] φ₀, g s ∈ e '' (univ ×ˢ signSide b))
    (h₁ : ∀ᶠ s in 𝓝[<] φ₁, g s ∈ e '' (univ ×ˢ signSide b)) {U : Set F}
    (hU : IsOpen U) (hcore : (he.parallel 0).range ⊆ U) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧
      Disjoint (h '' (he.parallel 0).range) (he.parallel 0).range ∧
      ∀ t ∈ Icc φ₀ φ₁, g t ∉ h '' (he.parallel 0).range := by
  obtain ⟨f, hf, hfe, hfU⟩ := exists_annularBand_subset o hU hcore
  have hfr : (hf.parallel 0).range = (he.parallel 0).range := by rw [hfe]
  -- the side of the other band on which the ends of the arc are
  obtain ⟨b', hb'⟩ : ∃ b' : Bool, ∀ x ∈ (he.parallel 0).range, ∀ᶠ x' in 𝓝 x,
      x' ∈ e '' (univ ×ˢ signSide b) → x' ∉ f '' (univ ×ˢ signSide b') := by
    have hcompl : ∀ {k : ℝ × ℝ → F}, IsAnnularBand (𝓡 2) k → ∀ {x'},
        x' ∈ k '' (univ ×ˢ Iio 0) → x' ∉ k '' (univ ×ˢ Ioi 0) := by
      rintro k hk _ ⟨q, ⟨-, hq'⟩, rfl⟩ h
      rw [hk.apply_mem_image_prod_iff] at h
      exact lt_asymm (mem_Iio.1 hq') h
    have hoff : ∀ {x'}, x' ∈ e '' (univ ×ˢ signSide b) → x' ∉ (he.parallel 0).range := fun hx =>
      he.image_prod_subset_compl (γ := he.parallel 0) (fun _ => rfl) (zero_notMem_signSide b) hx
    rcases he.pos_iff_or_flip hf hfr with hflip | hflip
    · refine ⟨!b, fun x hx => (hflip x hx).mono fun x' hiff hxe hxf => ?_⟩
      cases b <;> simp only [signSide, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hxe hxf
      · exact hcompl he hxe (hiff.1 hxf)
      · exact hcompl hf hxf (hiff.2 hxe)
    · refine ⟨b, fun x hx => (hflip x hx).mono fun x' hiff hxe hxf => ?_⟩
      have hiff' := hiff (hoff hxe)
      cases b <;> simp only [signSide, Bool.false_eq_true, ↓reduceIte] at hxe hxf
      · exact hcompl hf hxf (hiff'.2 (hcompl he hxe))
      · exact (hiff'.1 hxf) hxe
  set O := f '' (univ ×ˢ signSide b')
  have hO : ∀ x ∈ O, x ∉ (he.parallel 0).range := fun x hx => hfr ▸
    hf.image_prod_subset_compl (γ := hf.parallel 0) (fun _ => rfl) (zero_notMem_signSide b') hx
  set C := closure (Icc φ₀ φ₁ ∩ g.toFun ⁻¹' O)
  have hC : C ⊆ Icc φ₀ φ₁ := closure_minimal inter_subset_left isClosed_Icc
  have hgC : ∀ t ∈ C, g t ∉ (he.parallel 0).range := fun t ht hgt => by
    rcases eq_or_lt_of_le (hC ht).1 with rfl | h0
    · have hev : ∀ᶠ s in 𝓝 φ₀, ¬(s ∈ Icc φ₀ φ₁ ∧ g s ∈ O) := by
        have := (eventually_nhdsWithin_iff.1 h₀).and
          (g.contMDiff_toFun.continuous.continuousAt.eventually (hb' _ hgt))
        filter_upwards [this] with s ⟨hs, hs'⟩ ⟨hI, hgO⟩
        rcases eq_or_lt_of_le hI.1 with rfl | h
        · exact hO _ hgO hgt
        · exact hs' (hs h) hgO
      obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 ht _ hev
      exact hs hs'
    rcases eq_or_lt_of_le (hC ht).2 with h1 | h1
    · subst h1
      have hev : ∀ᶠ s in 𝓝 t, ¬(s ∈ Icc φ₀ t ∧ g s ∈ O) := by
        have := (eventually_nhdsWithin_iff.1 h₁).and
          (g.contMDiff_toFun.continuous.continuousAt.eventually (hb' _ hgt))
        filter_upwards [this] with s ⟨hs, hs'⟩ ⟨hI, hgO⟩
        rcases eq_or_lt_of_le hI.2 with rfl | h
        · exact hO _ hgO hgt
        · exact hs' (hs h) hgO
      obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 ht _ hev
      exact hs hs'
    exact hfree t ⟨h0, h1⟩ hgt
  obtain ⟨δ, hδ, hsub⟩ := hf.exists_image_prod_subset
    ((isCompact_Icc.of_isClosed_subset isClosed_closure hC).image
      g.contMDiff_toFun.continuous).isClosed.isOpen_compl
    (fun t hm => by
      obtain ⟨s, hs, hse⟩ := hm
      exact hgC s hs (hse ▸ hfr ▸ ⟨t, rfl⟩))
  set r : ℝ := if b' then δ / 2 else -(δ / 2) with hr
  have hrb : r ∈ signSide b' ∧ r ∈ Ioo (-δ) δ := by
    cases b' <;> simp only [hr, signSide, Bool.false_eq_true, ↓reduceIte, mem_Iio, mem_Ioi,
      mem_Ioo] <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hr0 : r ≠ 0 := fun e0 => zero_notMem_signSide b' (e0 ▸ hrb.1)
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU hf hfU 0 r
  have himg : h '' (he.parallel 0).range = (hf.parallel r).range := by
    rw [← hfr, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hmove)
  refine ⟨h, hh, ?_, fun t ht hm => ?_⟩
  · rw [himg, ← hfr]
    exact hf.disjoint_parallel hr0
  · rw [himg] at hm
    obtain ⟨u, hu⟩ := hm
    exact hsub ⟨(u, r), ⟨trivial, hrb.2⟩, hu⟩
      ⟨t, subset_closure ⟨ht, ⟨(u, r), ⟨trivial, hrb.1⟩, hu⟩⟩, rfl⟩

namespace CutVertex

variable {n : ℕ}

/-- A curve transverse to a system, meeting it and with a potential for bands about it returns to
one of its curves on the same side. -/
theorem exists_return_of_hasPotential (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    {e : Fin n → ℝ × ℝ → F} {he : ∀ l, IsAnnularBand (𝓡 2) (e l)}
    {hd : Pairwise fun j l => Disjoint ((he j).parallel 0).range ((he l).parallel 0).range}
    (hex : ∀ l, ((he l).parallel 0).range = (x.curve l).range)
    {γ : SimpleClosedCurve (𝓡 2) F}
    (hP : (bandWalls he hd).HasPotential FreeGroup.of (Subtype.val : γ.range → F))
    (ht : ∀ l, (x.curve l).IsTransverse γ)
    (hmeet : ∃ l, ((x.curve l).range ∩ γ.range).Nonempty) :
    ∃ i φ₀ φ₁, φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ γ φ₀ ∈ (x.curve i).range ∧ γ φ₁ ∈ (x.curve i).range ∧
      (∀ t ∈ Ioo φ₀ φ₁, ∀ l, γ t ∉ (x.curve l).range) ∧
      ∀ U : Set F, IsOpen U → (x.curve i).range ⊆ U →
        ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ Disjoint (h '' (x.curve i).range) (x.curve i).range ∧
          ∀ t ∈ Icc φ₀ φ₁, γ t ∉ h '' (x.curve i).range := by
  obtain ⟨s₀, hs₀⟩ := hP
  set p : ℝ → γ.range := fun t => ⟨γ t, t, rfl⟩
  have hp : Continuous p := γ.contMDiff_toFun.continuous.subtype_mk _
  set σ := s₀ ∘ p
  have hσ : (bandWalls he hd).IsPotential FreeGroup.of γ.toFun σ := hs₀.comp hp
  have hper : Periodic σ 1 := fun t => congrArg s₀ (Subtype.ext (γ.periodic t))
  have htr : ∀ l, ((he l).parallel 0).IsTransverse γ := fun l => (ht l).of_range_eq (hex l) rfl
  set Z := {t | ∃ l, γ t ∈ ((he l).parallel 0).range} with hZ
  have hZper : ∀ (t : ℝ) (m : ℤ), t ∈ Z → t + m ∈ Z := fun t m ⟨l, hl⟩ =>
    ⟨l, by rwa [show γ (t + m) = γ t by simpa using γ.periodic.int_mul m t]⟩
  have hfin : ∀ c d, (Z ∩ Icc c d).Finite := fun c d =>
    (finite_iUnion fun l => finite_crossings o (htr l) c d).subset
      fun t ⟨⟨l, hl⟩, hI⟩ => mem_iUnion.2 ⟨l, hI, hl⟩
  -- at a crossing the potential changes by a letter
  have hcross : ∀ t l, γ t ∈ ((he l).parallel 0).range → ∃ (b : Bool) (L : FreeGroup (Fin n)),
      (∀ᶠ u in 𝓝[<] t, σ u = L) ∧ (∀ᶠ u in 𝓝[>] t, σ u = L * FreeGroup.mk [(l, !b)]) ∧
      (∀ᶠ u in 𝓝[>] t, γ u ∈ e l '' (univ ×ˢ signSide b)) ∧
      ∀ᶠ u in 𝓝[<] t, γ u ∈ e l '' (univ ×ˢ signSide !b) := by
    intro t l htl
    obtain ⟨b, hb, hb'⟩ := (he l).exists_sides_of_isTransverse (htr l) htl
    have hstep := hσ.2 l t htl
    have hout : ∀ {u}, γ u ∈ e l '' (univ ×ˢ signSide false) →
        σ u * (bandWalls he hd).jump FreeGroup.of l (γ u) = σ t → σ u = σ t := fun hu hj => by
      rwa [WallSystem.jump_of_notMem _ _ (fun hm : γ _ ∈ e l '' (univ ×ˢ Ioi 0) => by
        obtain ⟨q, ⟨-, hq⟩, hqe⟩ := hu
        rw [← hqe, (he l).apply_mem_image_prod_iff] at hm
        simp only [signSide, Bool.false_eq_true, ↓reduceIte, mem_Iio] at hq
        exact lt_asymm hq hm), mul_one] at hj
    have hin : ∀ {u}, γ u ∈ e l '' (univ ×ˢ signSide true) →
        σ u * (bandWalls he hd).jump FreeGroup.of l (γ u) = σ t →
          σ u = σ t * (FreeGroup.of l)⁻¹ := fun hu hj => by
      rw [WallSystem.jump_of_mem _ _ (show γ _ ∈ (bandWalls he hd).pos l from hu)] at hj
      rw [← hj, mul_inv_cancel_right]
    have hofinv : FreeGroup.mk [(l, false)] = (FreeGroup.of l)⁻¹ := rfl
    have hof : FreeGroup.mk [(l, true)] = FreeGroup.of l := rfl
    cases b
    · refine ⟨false, σ t * (FreeGroup.of l)⁻¹, ?_, ?_, hb, hb'⟩
      · filter_upwards [hb', hstep.filter_mono nhdsWithin_le_nhds] with u hu hj
        exact hin hu hj
      · filter_upwards [hb, hstep.filter_mono nhdsWithin_le_nhds] with u hu hj
        rw [hout hu hj, Bool.not_false, hof, inv_mul_cancel_right]
    · refine ⟨true, σ t, ?_, ?_, hb, hb'⟩
      · filter_upwards [hb', hstep.filter_mono nhdsWithin_le_nhds] with u hu hj
        exact hout hu hj
      · filter_upwards [hb, hstep.filter_mono nhdsWithin_le_nhds] with u hu hj
        rw [hin hu hj, Bool.not_true, hofinv]
  have hconst : ∀ {S : Set ℝ}, IsPreconnected S → (∀ t ∈ S, t ∉ Z) → ∀ a ∈ S, ∀ c ∈ S,
      σ a = σ c := by
    intro S hS hSZ a ha c hc
    let _ : TopologicalSpace (FreeGroup (Fin n)) := ⊥
    have : DiscreteTopology (FreeGroup (Fin n)) := ⟨rfl⟩
    refine hS.constant (fun t htS => ?_) ha hc
    exact ((continuousAt_const (y := σ t)).congr
      ((hσ.1 t fun l hl => hSZ t htS ⟨l, hl⟩).mono fun _ e => e.symm)).continuousWithinAt
  -- the first crossing and the values just after crossings
  have hright : ∀ t ∈ Z, ∃ R, ∀ᶠ u in 𝓝[>] t, σ u = R := fun t ⟨l, hl⟩ => by
    obtain ⟨b, L, -, hR, -⟩ := hcross t l hl
    exact ⟨_, hR⟩
  choose! R hR using hright
  obtain ⟨l₀, w, hw₀, t₀, rfl⟩ := hmeet
  have hne : ∀ c, (Z ∩ Ioc c (c + 1)).Nonempty := fun c => by
    refine ⟨t₀ + ((⌊c - t₀⌋ + 1 : ℤ) : ℝ), hZper t₀ _ ⟨l₀, by rwa [hex]⟩, ?_, ?_⟩ <;>
      push_cast <;> linarith [Int.floor_le (c - t₀), Int.lt_floor_add_one (c - t₀)]
  have hZne : (Z ∩ Icc (-1 : ℝ) 1).Nonempty := (hne 0).mono
    (inter_subset_inter_right _ fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨φ₀, hφ₀, hmax⟩ := exists_max_image (Z ∩ Icc (-1 : ℝ) 1) (fun t => (R t).norm)
    (hfin _ _) hZne
  have hbound : ∀ v, v ∉ Z → (σ v).norm ≤ (R φ₀).norm := by
    intro v hv
    set v' := v + ((-⌊v⌋ : ℤ) : ℝ) with hv'
    have hv'I : 0 ≤ v' ∧ v' < 1 := by
      rw [hv']
      push_cast
      constructor <;> linarith [Int.floor_le v, Int.lt_floor_add_one v]
    have hv'Z : v' ∉ Z := fun h => hv (by simpa [hv'] using hZper v' ⌊v⌋ h)
    have hσv : σ v' = σ v := by
      simpa [hv', sub_eq_add_neg] using hper.sub_int_mul_eq (x := v) ⌊v⌋
    obtain ⟨q, ⟨hqZ, hqI⟩, hqmax⟩ := exists_max_image (Z ∩ Icc (v' - 1) v') id (hfin _ _)
      ((hne (v' - 1)).mono (inter_subset_inter_right _ (by
        rw [sub_add_cancel]; exact Ioc_subset_Icc_self)))
    have hqlt : q < v' := lt_of_le_of_ne hqI.2 fun h => hv'Z (h ▸ hqZ)
    have hno : ∀ u ∈ Ioc q v', u ∉ Z := fun u hu huZ =>
      hu.1.not_ge (hqmax u ⟨huZ, by linarith [hu.1, hqI.1], hu.2⟩)
    obtain ⟨u, hu, huI⟩ := ((hR q hqZ).and (Ioc_mem_nhdsGT hqlt)).exists
    rw [← hσv, ← hconst isPreconnected_Ioc hno u huI v' ⟨hqlt, le_rfl⟩, hu]
    exact hmax q ⟨hqZ, by linarith [hqI.1, hv'I.1], by linarith⟩
  -- the next crossing
  obtain ⟨i, hi⟩ := hφ₀.1
  obtain ⟨φ₁, ⟨hφ₁Z, hφ₁I⟩, hmin⟩ := exists_min_image (Z ∩ Ioc φ₀ (φ₀ + 1)) id
    ((hfin φ₀ (φ₀ + 1)).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)) (hne φ₀)
  obtain ⟨j, hj⟩ := hφ₁Z
  have hfree : ∀ u ∈ Ioo φ₀ φ₁, u ∉ Z := fun u hu huZ =>
    hu.2.not_ge (hmin u ⟨huZ, hu.1, hu.2.le.trans hφ₁I.2⟩)
  obtain ⟨b, L, hL, hR₀, hb, -⟩ := hcross φ₀ i hi
  obtain ⟨b₁, L₁, hL₁, hR₁, -, hb₁⟩ := hcross φ₁ j hj
  have hR₀' : R φ₀ = L * FreeGroup.mk [(i, !b)] :=
    let ⟨_, h, h'⟩ := ((hR φ₀ hφ₀.1).and hR₀).exists
    h.symm.trans h'
  have hL₁' : L₁ = R φ₀ := by
    obtain ⟨u, hu, huI⟩ := (hL₁.and (Ioo_mem_nhdsLT hφ₁I.1)).exists
    obtain ⟨v, hv, hvI⟩ := ((hR φ₀ hφ₀.1).and (Ioo_mem_nhdsGT hφ₁I.1)).exists
    exact hu.symm.trans ((hconst isPreconnected_Ioo hfree u huI v hvI).trans hv)
  have hLnorm : L.norm ≤ (R φ₀).norm := by
    obtain ⟨q, hq, hqmax⟩ := exists_max_image (Z ∩ Ico (φ₀ - 1) φ₀) id
      ((hfin (φ₀ - 1) φ₀).subset (inter_subset_inter_right _ Ico_subset_Icc_self))
      ⟨φ₀ - 1, by simpa [sub_eq_add_neg] using hZper φ₀ (-1) hφ₀.1, le_rfl, by linarith⟩
    obtain ⟨u, hu, huI⟩ := (hL.and (Ioo_mem_nhdsLT hq.2.2)).exists
    exact hu ▸ hbound u fun huZ =>
      huI.1.not_ge (hqmax u ⟨huZ, by linarith [huI.1, hq.2.1], huI.2⟩)
  have hRnorm : (L₁ * FreeGroup.mk [(j, !b₁)]).norm ≤ (R φ₀).norm := by
    obtain ⟨q, hq, hqmin⟩ := exists_min_image (Z ∩ Ioc φ₁ (φ₁ + 1)) id
      ((hfin φ₁ (φ₁ + 1)).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)) (hne φ₁)
    obtain ⟨u, hu, huI⟩ := (hR₁.and (Ioo_mem_nhdsGT hq.2.1)).exists
    exact hu ▸ hbound u fun huZ =>
      huI.2.not_ge (hqmin u ⟨huZ, huI.1, huI.2.le.trans hq.2.2⟩)
  have hinv : L = R φ₀ * FreeGroup.mk [(i, b)] := by
    have hcancel : FreeGroup.mk [(i, !b)] * FreeGroup.mk [(i, b)] = 1 := by
      cases b
      · exact mul_inv_cancel (FreeGroup.of i)
      · exact inv_mul_cancel (FreeGroup.of i)
    rw [hR₀', mul_assoc, hcancel, mul_one]
  obtain ⟨rfl, rfl⟩ : i = j ∧ b = !b₁ := Prod.ext_iff.1
    (FreeGroup.eq_of_norm_mul_mk_le (hinv ▸ hLnorm) (hL₁' ▸ hRnorm))
  simp only [Bool.not_not] at hb hR₀' hinv hR₀ hL hLnorm
  have hlt : φ₁ < φ₀ + 1 := lt_of_le_of_ne hφ₁I.2 fun heq => by
    subst heq
    have hshift : Tendsto (fun u => u + 1) (𝓝[<] φ₀) (𝓝[<] (φ₀ + 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_add_const 1).tendsto φ₀).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u (hu : u < φ₀) => by
          show u + 1 < φ₀ + 1
          linarith)
    obtain ⟨u, hu, hu'⟩ := (hL.and (hshift.eventually hL₁)).exists
    rw [hper u] at hu'
    have h1 : FreeGroup.mk [(i, b₁)] = 1 :=
      left_eq_mul.1 (((hu.symm.trans hu').trans hL₁').trans hR₀')
    have h2 := congrArg FreeGroup.toWord h1
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq, FreeGroup.toWord_one] at h2
    exact List.cons_ne_nil _ _ h2
  refine ⟨i, φ₀, φ₁, hφ₁I.1, hlt, hex i ▸ hi, hex i ▸ hj,
    fun t htI l hl => hfree t htI ⟨l, by rwa [hex]⟩, fun U hU hsub => ?_⟩
  rw [← hex] at hsub ⊢
  exact (he i).exists_push_off_arc o (fun t htI hl => hfree t htI ⟨i, hl⟩) (!b₁) hb hb₁ hU
    hsub

end CutVertex

end Canon
