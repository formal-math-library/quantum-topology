import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Angle
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The sheets of a braided link and the rank of a strand

The ray at an angle meets the shadow of a braided link once on each sheet. The rank of a point of
a component is the number of sheets strictly further out on its ray. It is constant between double
points, and next to a double point it is fixed by the sign of the crossing.
-/

noncomputable section

open Filter Topology Set
open scoped Real

namespace Canon.Link.IsBraided

variable {L : Link} (hb : L.IsBraided)

/-- A sheet over the circle of angles: a component and a turn below its winding number. -/
abbrev Sheet : Type := Σ i : Fin L.numComponents, Fin (hb.winding i)

/-- The point of a sheet on the ray at an angle. -/
def pointAt (a : hb.Sheet) (φ : ℝ) : Fin L.numComponents × ℝ :=
  (a.1, hb.paramAt a.1 (φ + (a.2 : ℕ)))

/-- The distance from the origin of a sheet on the ray at an angle. -/
def sheetRadius (a : hb.Sheet) (φ : ℝ) : ℝ := L.radius a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ)))

/-- The sheet on which a component passes through the ray of its own angle. -/
def selfSheet (i : Fin L.numComponents) : hb.Sheet := ⟨i, ⟨0, hb.winding_pos i⟩⟩

lemma sheetRadius_selfSheet (i : Fin L.numComponents) (s : ℝ) :
    hb.sheetRadius (hb.selfSheet i) (L.turns i s) = L.radius i s := by
  simp [sheetRadius, selfSheet, hb.paramAt_turns]

lemma pointAt_selfSheet (i : Fin L.numComponents) (s : ℝ) :
    hb.pointAt (hb.selfSheet i) (L.turns i s) = (i, s) := by
  simp [pointAt, selfSheet, hb.paramAt_turns]

include hb in
lemma continuous_turns (i : Fin L.numComponents) : Continuous (L.turns i) :=
  continuous_iff_continuousAt.2 fun t => (hb.hasDerivAt_turns i t).continuousAt

lemma continuous_sheetRadius (a : hb.Sheet) : Continuous (hb.sheetRadius a) :=
  (hb.continuous_radius a.1).comp
    ((hb.continuous_paramAt a.1).comp (continuous_id.add continuous_const))

lemma eq_of_sameParam {a b : hb.Sheet} {φ : ℝ}
    (h : SameParam (hb.pointAt a φ) (hb.pointAt b φ)) : a = b := by
  obtain ⟨h₁, k, hk⟩ := h
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain rfl : i = j := h₁
  have e := congrArg (L.turns i) hk
  simp only [pointAt, hb.turns_add_int, hb.turns_paramAt] at e
  have e' : ((y : ℕ) : ℤ) = (x : ℕ) + k * hb.winding i := by
    have : ((y : ℕ) : ℝ) = ((x : ℕ) : ℝ) + k * hb.winding i := by linarith
    exact_mod_cast this
  have hx : ((x : ℕ) : ℤ) < hb.winding i := by exact_mod_cast x.isLt
  have hy : ((y : ℕ) : ℤ) < hb.winding i := by exact_mod_cast y.isLt
  have hd : ((hb.winding i : ℕ) : ℤ) ∣ (y : ℕ) - (x : ℕ) := ⟨k, by rw [e']; ring⟩
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  exact congrArg (Sigma.mk i) (Fin.ext (by omega))

lemma exists_sheet {j : Fin L.numComponents} {t φ : ℝ} {k : ℤ} (h : L.turns j t = φ + k) :
    ∃ a : hb.Sheet, SameParam (hb.pointAt a φ) (j, t) := by
  have hm : (0 : ℤ) < hb.winding j := by exact_mod_cast hb.winding_pos j
  refine ⟨⟨j, ⟨(k % hb.winding j).toNat, ?_⟩⟩, rfl, k / hb.winding j, ?_⟩
  · have := Int.emod_lt_of_pos k hm
    have := Int.emod_nonneg k hm.ne'
    omega
  refine (hb.turns_strictMono j).injective ?_
  simp only [pointAt, hb.turns_add_int, hb.turns_paramAt]
  have hc : (((k % hb.winding j).toNat : ℕ) : ℤ) = k % hb.winding j :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hm.ne')
  have he : ((k % hb.winding j).toNat : ℤ) + k / hb.winding j * hb.winding j = k := by
    rw [hc, Int.emod_add_ediv_mul]
  have he' : (((k % hb.winding j).toNat : ℕ) : ℝ) + ((k / (hb.winding j : ℤ) : ℤ) : ℝ) *
      (hb.winding j : ℕ) = k := by exact_mod_cast he
  linarith

lemma sheetRadius_eq_of_sameParam {a : hb.Sheet} {φ : ℝ} {q : Fin L.numComponents × ℝ}
    (h : SameParam (hb.pointAt a φ) q) : hb.sheetRadius a φ = L.radius q.1 q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk]
  exact (hb.radius_add_int a.1 _ k).symm

/-- A sheet as far out as a point on the ray of the point passes through its shadow. -/
lemma shadow_pointAt {a : hb.Sheet} {φ : ℝ} {i : Fin L.numComponents} {s : ℝ} {k : ℤ}
    (hφ : L.turns i s = φ + k) (h : hb.sheetRadius a φ = L.radius i s) :
    L.shadow a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) = L.shadow i s := by
  refine (hb.shadow_eq_iff _ _ _ _).2 ⟨h, (a.2 : ℕ) - k, ?_⟩
  rw [hb.turns_paramAt, hφ]
  push_cast
  ring

/-- The number of sheets further out than a radius on the ray at an angle. -/
def numOuter (r φ : ℝ) : ℕ := (Finset.univ.filter fun a => r < hb.sheetRadius a φ).card

/-- The number of sheets strictly further out than a point of a component on its ray. -/
def rank (i : Fin L.numComponents) (s : ℝ) : ℕ := hb.numOuter (L.radius i s) (L.turns i s)

lemma numOuter_add_one (r φ : ℝ) : hb.numOuter r (φ + 1) = hb.numOuter r φ := by
  let e : hb.Sheet ≃ hb.Sheet := Equiv.sigmaCongrRight fun i => finRotate (hb.winding i)
  have he : ∀ a, hb.sheetRadius (e a) φ = hb.sheetRadius a (φ + 1) := fun a => by
    obtain ⟨i, x⟩ := a
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hb.winding_pos i).ne'
    show L.radius i (hb.paramAt i (φ + (finRotate (hb.winding i) x : ℕ))) =
      L.radius i (hb.paramAt i (φ + 1 + (x : ℕ)))
    rcases Nat.lt_or_ge ((x : ℕ) + 1) (hb.winding i) with hx | hx
    · rw [show ((finRotate (hb.winding i) x : Fin _) : ℕ) = x + 1 by
        revert x hx; rw [hm]; intro x hx; rw [coe_finRotate_of_ne_last]
        intro h; simp [Fin.ext_iff] at h; omega]
      push_cast; ring_nf
    · have hx' : (x : ℕ) + 1 = hb.winding i := by omega
      rw [show ((finRotate (hb.winding i) x : Fin _) : ℕ) = 0 by
        revert x hx'; rw [hm]; intro x hx hx'
        rw [show x = Fin.last m from Fin.ext (by simp; omega)]
        simp]
      have h1 : φ + 1 + ((x : ℕ) : ℝ) = φ + (hb.winding i : ℕ) := by
        have : ((hb.winding i : ℕ) : ℝ) = (x : ℕ) + 1 := by exact_mod_cast hx'.symm
        rw [this]; ring
      rw [h1, hb.paramAt_add_winding, hb.radius_periodic i]
      simp
  exact Finset.card_equiv e fun a => by simp [he]

lemma numOuter_add_int (r φ : ℝ) (k : ℤ) : hb.numOuter r (φ + k) = hb.numOuter r φ := by
  have h : Function.Periodic (hb.numOuter r) 1 := hb.numOuter_add_one r
  simpa using h.int_mul k φ

lemma numOuter_eq_of_turns {i : Fin L.numComponents} {s φ : ℝ} {k : ℤ}
    (h : L.turns i s = φ + k) : hb.numOuter (L.radius i s) φ = hb.rank i s := by
  rw [rank, h, numOuter_add_int]

lemma numOuter_add_card_le {r r' φ : ℝ} (h : r ≤ r') (S : Finset hb.Sheet)
    (hS : ∀ a ∈ S, r < hb.sheetRadius a φ ∧ hb.sheetRadius a φ ≤ r') :
    hb.numOuter r' φ + S.card ≤ hb.numOuter r φ := by
  unfold numOuter
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.elim h.trans_lt fun ha => (hS a ha).1
  · refine Finset.disjoint_left.2 fun a ha hS' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.not_ge (hS a hS').2

lemma numOuter_add_card_le_card {r φ : ℝ} (S : Finset hb.Sheet)
    (hS : ∀ a ∈ S, hb.sheetRadius a φ ≤ r) :
    hb.numOuter r φ + S.card ≤ Fintype.card hb.Sheet := by
  unfold numOuter
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · refine Finset.disjoint_left.2 fun a ha hS' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.not_ge (hS a hS')

lemma rank_lt_card (i : Fin L.numComponents) (s : ℝ) : hb.rank i s < Fintype.card hb.Sheet := by
  have := hb.numOuter_add_card_le_card (r := L.radius i s) (φ := L.turns i s) {hb.selfSheet i}
    (by simp [hb.sheetRadius_selfSheet])
  rw [Finset.card_singleton] at this
  exact this

/-- The two branches at a double point lie on two sheets at the same distance. -/
lemma exists_two_sheets {p q : Fin L.numComponents × ℝ}
    (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hne : ¬ SameParam p q) {φ : ℝ} {k : ℤ}
    (hφ : L.turns p.1 p.2 = φ + k) :
    ∃ S : Finset hb.Sheet, S.card = 2 ∧ ∀ a ∈ S, hb.sheetRadius a φ = L.radius p.1 p.2 := by
  obtain ⟨hr, l, hl⟩ := (hb.shadow_eq_iff _ _ _ _).1 h
  obtain ⟨a, ha⟩ := hb.exists_sheet hφ
  obtain ⟨b, hb'⟩ := hb.exists_sheet (j := q.1) (t := q.2) (φ := φ) (k := k - l)
    (by push_cast; linarith)
  classical
  refine ⟨{a, b}, Finset.card_pair fun e => hne (ha.symm.trans (e ▸ hb')), ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨hb.sheetRadius_eq_of_sameParam ha, (hb.sheetRadius_eq_of_sameParam hb').trans hr.symm⟩

/-- Away from double points the ray of a point meets no other sheet at the point. -/
lemma eq_selfSheet_of_sheetRadius_eq {i : Fin L.numComponents} {u : ℝ}
    (hd : ¬ L.IsDoublePoint (i, u)) {a : hb.Sheet}
    (h : hb.sheetRadius a (L.turns i u) = L.radius i u) : a = hb.selfSheet i := by
  by_contra hne
  refine hd (L.isDoublePoint_of_eq (p := (i, u)) (q := hb.pointAt a (L.turns i u))
    (hb.shadow_pointAt (k := 0) (by simp) h)
    fun hs => hne (hb.eq_of_sameParam (φ := L.turns i u) ?_))
  rw [hb.pointAt_selfSheet]
  exact hs

/-- The rank is constant on an interval of parameters without double points. -/
lemma rank_eq_of_no_doublePoint {i : Fin L.numComponents} {S : Set ℝ} (hS : IsPreconnected S)
    (hd : ∀ u ∈ S, ¬ L.IsDoublePoint (i, u)) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    hb.rank i u = hb.rank i v := by
  unfold rank numOuter
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  suffices ∀ u ∈ S, ∀ v ∈ S, L.radius i u < hb.sheetRadius a (L.turns i u) →
      L.radius i v < hb.sheetRadius a (L.turns i v) from ⟨this u hu v hv, this v hv u hu⟩
  intro u hu v hv hlt
  by_contra hle
  obtain ⟨x, hx, he⟩ := hS.intermediate_value₂ hu hv (hb.continuous_radius i).continuousOn
    ((hb.continuous_sheetRadius a).comp (hb.continuous_turns i)).continuousOn hlt.le (not_lt.1 hle)
  obtain rfl := hb.eq_selfSheet_of_sheetRadius_eq (hd x hx) he.symm
  exact hlt.ne (hb.sheetRadius_selfSheet i u).symm

variable {i j : Fin L.numComponents} {s t : ℝ}

/-- At a double point the other sheet moves outwards relative to a strand exactly when the
strand crosses it from left to right. -/
lemma exists_other_sheet (hL : L.IsGeneric) (h : L.shadow i s = L.shadow j t)
    (hne : ¬ SameParam (i, s) (j, t)) :
    ∃ b : hb.Sheet, ∃ d : ℝ, b ≠ hb.selfSheet i ∧
      hb.sheetRadius b (L.turns i s) = L.radius i s ∧
      HasDerivAt (fun u => hb.sheetRadius b (L.turns i u) - L.radius i u) d s ∧
      (0 < d ↔ planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) < 0) ∧ d ≠ 0 ∧
      ∀ a, hb.sheetRadius a (L.turns i s) = L.radius i s → a = hb.selfSheet i ∨ a = b := by
  obtain ⟨hr, l, hl⟩ := (hb.shadow_eq_iff _ _ _ _).1 h
  obtain ⟨b, hb'⟩ := hb.exists_sheet (j := j) (t := t) (φ := L.turns i s) (k := -l)
    (by push_cast; linarith)
  have hself := hb.pointAt_selfSheet i s
  have hne' : b ≠ hb.selfSheet i := fun e => hne (by rw [e, hself] at hb'; exact hb')
  have hrad : hb.sheetRadius b (L.turns i s) = L.radius i s :=
    (hb.sheetRadius_eq_of_sameParam hb').trans hr.symm
  have hsb := (hb.shadow_pointAt (k := 0) (by simp) hrad).symm
  have hder : HasDerivAt (fun u => hb.sheetRadius b (L.turns i u) - L.radius i u) _ s :=
    ((hb.hasDerivAt_radius b.1 _).comp s ((hb.hasDerivAt_paramAt b.1 _).comp s
      ((hb.hasDerivAt_turns i s).add_const ((b.2 : ℕ) : ℝ)))).sub (hb.hasDerivAt_radius i s)
  set tb := hb.paramAt b.1 (L.turns i s + (b.2 : ℕ))
  have hcross := hb.planeCross_deriv hsb
  rw [show deriv (L.shadow b.1) tb = deriv (L.shadow j) t from
    (L.deriv_shadow_eq_of_sameParam hb').symm] at hcross
  have hn := Complex.normSq_pos.2 (hb.planePoint_ne_zero i s)
  have hq := hb.logVelocity_im_pos b.1 tb
  have key : L.radius b.1 tb * (L.logVelocity b.1 tb).re * (2 * π / (L.logVelocity b.1 tb).im *
      ((L.logVelocity i s).im / (2 * π))) - L.radius i s * (L.logVelocity i s).re =
      -(L.radius i s * planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t)) /
        (Complex.normSq (L.planePoint i s) * (L.logVelocity b.1 tb).im) := by
    rw [hcross, show L.radius b.1 tb = L.radius i s from hrad]
    field_simp
    ring
  have hden := mul_pos hn hq
  have hrpos := L.radius_pos i s
  refine ⟨b, _, hne', hrad, hder, ?_, ?_, fun a ha => ?_⟩
  · simp only [Function.comp_apply]
    rw [key, div_pos_iff_of_pos_right hden, neg_pos, mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hrpos.not_gt
    · exact fun h => Or.inl ⟨hrpos, h⟩
  · simp only [Function.comp_apply]
    rw [key]
    have hc : planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) ≠ 0 := by
      have hm : ∀ x : ℝ, Int.fract x ∈ Set.Ico (0 : ℝ) 1 := fun x =>
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hp := L.sameParam_fract' (i, s)
      have hq := L.sameParam_fract' (j, t)
      have := hL.transverse (i, Int.fract s) (j, Int.fract t) (hm _) (hm _)
        (fun e => hne (hp.symm.trans (e ▸ hq)))
        (by simp only [← L.shadow_eq_of_sameParam hp, ← L.shadow_eq_of_sameParam hq]; exact h)
      simpa only [← L.deriv_shadow_eq_of_sameParam hp, ← L.deriv_shadow_eq_of_sameParam hq]
        using this
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hrpos.ne' hc)) hden.ne'
  · have hsa := hb.shadow_pointAt (k := 0) (by simp) ha
    rcases hL.sameParam_or (p := (i, s)) (q := hb.pointAt b (L.turns i s))
      (r := hb.pointAt a (L.turns i s)) hsb hsa.symm with e | e | e
    · rw [← hself] at e
      exact absurd (hb.eq_of_sameParam e).symm hne'
    · rw [← hself] at e
      exact Or.inl (hb.eq_of_sameParam e).symm
    · exact Or.inr (hb.eq_of_sameParam e).symm

/-- Next to a double point the rank is the number of sheets further out at the double point,
and one more on the side on which the other sheet is further out. -/
lemma eventually_rank_eq (hL : L.IsGeneric) (h : L.shadow i s = L.shadow j t)
    (hne : ¬ SameParam (i, s) (j, t)) :
    (∀ᶠ u in 𝓝[>] s, hb.rank i u = hb.rank i s +
      if planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) < 0 then 1 else 0) ∧
    ∀ᶠ u in 𝓝[<] s, hb.rank i u = hb.rank i s +
      if planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) < 0 then 0 else 1 := by
  classical
  obtain ⟨b, d, hne', hrad, hder, hsign, hd, hall⟩ := hb.exists_other_sheet hL h hne
  have hothers : ∀ᶠ u in 𝓝 s, ∀ a, a ≠ b →
      (L.radius i u < hb.sheetRadius a (L.turns i u) ↔
        L.radius i s < hb.sheetRadius a (L.turns i s)) := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = hb.selfSheet i
    · refine Eventually.of_forall fun u _ => ?_
      simp [ha, hb.sheetRadius_selfSheet]
    by_cases hab : a = b
    · exact Eventually.of_forall fun u hu => absurd hab hu
    have hca : ContinuousAt (fun u => hb.sheetRadius a (L.turns i u)) s :=
      ((hb.continuous_sheetRadius a).comp (hb.continuous_turns i)).continuousAt
    have hcr := (hb.continuous_radius i).continuousAt (x := s)
    rcases lt_trichotomy (L.radius i s) (hb.sheetRadius a (L.turns i s)) with hlt | heq | hgt
    · filter_upwards [hcr.eventually_lt hca hlt] with u hu _ using iff_of_true hu hlt
    · exact absurd (hall a heq.symm) (by simp [ha, hab])
    · filter_upwards [hca.eventually_lt hcr hgt] with u hu _
        using iff_of_false hu.le.not_gt hgt.le.not_gt
  have count : ∀ᶠ u in 𝓝 s, hb.rank i u = hb.rank i s +
      if L.radius i u < hb.sheetRadius b (L.turns i u) then 1 else 0 := by
    filter_upwards [hothers] with u hu
    have hb0 : b ∉ Finset.univ.filter
        fun a => L.radius i s < hb.sheetRadius a (L.turns i s) := by
      simp [hrad]
    unfold rank numOuter
    split_ifs with hbu
    · rw [← Finset.card_insert_of_notMem hb0]
      congr 1
      ext a
      by_cases hab : a = b
      · simp [hab, hbu]
      · simp [hab, hu a hab]
    · rw [add_zero]
      congr 1
      ext a
      by_cases hab : a = b
      · simp [hab, hbu, hrad]
      · simp [hu a hab]
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hder)
  have key : ∀ u, slope (fun u => hb.sheetRadius b (L.turns i u) - L.radius i u) s u =
      (hb.sheetRadius b (L.turns i u) - L.radius i u) / (u - s) := fun u => by
    simp [slope_def_field, hrad]
  constructor
  · rcases hd.lt_or_gt with hneg | hpos
    · rw [if_neg (fun hc => (hsign.2 hc).not_gt hneg)]
      filter_upwards [nhdsWithin_le_nhds count, self_mem_nhdsWithin,
        (hslope.mono_left (nhdsWithin_mono _ fun u (hu : s < u) => hu.ne')).eventually
          (eventually_lt_nhds hneg)] with u hc (hu : s < u) hs
      rw [key, div_lt_iff₀ (sub_pos.2 hu), zero_mul] at hs
      rw [hc, if_neg (by linarith)]
    · rw [if_pos (hsign.1 hpos)]
      filter_upwards [nhdsWithin_le_nhds count, self_mem_nhdsWithin,
        (hslope.mono_left (nhdsWithin_mono _ fun u (hu : s < u) => hu.ne')).eventually
          (eventually_gt_nhds hpos)] with u hc (hu : s < u) hs
      rw [key, lt_div_iff₀ (sub_pos.2 hu), zero_mul] at hs
      rw [hc, if_pos (by linarith)]
  · rcases hd.lt_or_gt with hneg | hpos
    · rw [if_neg (fun hc => (hsign.2 hc).not_gt hneg)]
      filter_upwards [nhdsWithin_le_nhds count, self_mem_nhdsWithin,
        (hslope.mono_left (nhdsWithin_mono _ fun u (hu : u < s) => hu.ne)).eventually
          (eventually_lt_nhds hneg)] with u hc (hu : u < s) hs
      rw [key, div_lt_iff_of_neg (sub_neg.2 hu), zero_mul] at hs
      rw [hc, if_pos (by linarith)]
    · rw [if_pos (hsign.1 hpos)]
      filter_upwards [nhdsWithin_le_nhds count, self_mem_nhdsWithin,
        (hslope.mono_left (nhdsWithin_mono _ fun u (hu : u < s) => hu.ne)).eventually
          (eventually_gt_nhds hpos)] with u hc (hu : u < s) hs
      rw [key, lt_div_iff_of_neg (sub_neg.2 hu), zero_mul] at hs
      rw [hc, if_neg (by linarith)]

/-- The rank of a strand just after a double point persists up to the next one. -/
lemma rank_eq_right (hL : L.IsGeneric) {δ : ℝ} (hδ : 0 < δ)
    (h : L.shadow i s = L.shadow j t) (hne : ¬ SameParam (i, s) (j, t))
    (hd : ∀ u ∈ Ioo s (s + δ), ¬ L.IsDoublePoint (i, u)) :
    ∀ u ∈ Ioo s (s + δ), hb.rank i u = hb.rank i s +
      if planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) < 0 then 1 else 0 := by
  intro u hu
  obtain ⟨v, hv, hve⟩ := (((hb.eventually_rank_eq hL h hne).1).and
    (Ioo_mem_nhdsGT (show s < s + δ by linarith))).exists
  exact (hb.rank_eq_of_no_doublePoint isPreconnected_Ioo hd hu hve).trans hv

/-- The rank of a strand just before a double point persists down to the previous one. -/
lemma rank_eq_left (hL : L.IsGeneric) {δ : ℝ} (hδ : 0 < δ)
    (h : L.shadow i s = L.shadow j t) (hne : ¬ SameParam (i, s) (j, t))
    (hd : ∀ u ∈ Ioo (s - δ) s, ¬ L.IsDoublePoint (i, u)) :
    ∀ u ∈ Ioo (s - δ) s, hb.rank i u = hb.rank i s +
      if planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) < 0 then 0 else 1 := by
  intro u hu
  obtain ⟨v, hv, hve⟩ := (((hb.eventually_rank_eq hL h hne).2).and
    (Ioo_mem_nhdsLT (show s - δ < s by linarith))).exists
  exact (hb.rank_eq_of_no_doublePoint isPreconnected_Ioo hd hu hve).trans hv

/-- A component without double points winds once. -/
lemma winding_eq_one (h : ∀ u, ¬ L.IsDoublePoint (i, u)) :
    hb.winding i = 1 := by
  by_contra hne
  have h2 : 2 ≤ hb.winding i := by have := hb.winding_pos i; omega
  let a : hb.Sheet := ⟨i, ⟨1, h2⟩⟩
  have ha : a ≠ hb.selfSheet i := by simp [a, selfSheet, Fin.ext_iff]
  let f : ℝ → ℝ := fun u => hb.sheetRadius a (L.turns i u)
  have hf : Continuous f := (hb.continuous_sheetRadius a).comp (hb.continuous_turns i)
  have hsub : ∀ u, f u = L.radius i (Int.fract (hb.paramAt i (L.turns i u + 1))) := fun u => by
    have : Int.fract (hb.paramAt i (L.turns i u + 1)) = hb.paramAt i (L.turns i u + 1) +
        ((-⌊hb.paramAt i (L.turns i u + 1)⌋ : ℤ) : ℝ) := by
      push_cast; rw [← sub_eq_add_neg]; rfl
    rw [this, hb.radius_add_int]
    simp [f, a, sheetRadius]
  obtain ⟨x₁, -, hx₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hb.continuous_radius i).continuousOn
  obtain ⟨x₂, -, hx₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hb.continuous_radius i).continuousOn
  have hIcc : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 :=
    fun x => ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h₁ : f x₁ ≤ L.radius i x₁ := by rw [hsub]; exact hx₁ (hIcc _)
  have h₂ : L.radius i x₂ ≤ f x₂ := by rw [hsub]; exact hx₂ (hIcc _)
  obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ x₁) (mem_univ x₂)
    hf.continuousOn (hb.continuous_radius i).continuousOn h₁ h₂
  exact ha (hb.eq_selfSheet_of_sheetRadius_eq (h x) hx)

end Canon.Link.IsBraided
