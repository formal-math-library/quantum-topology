/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallBox
import Canon.Lemmas.Skein.Wall.WallParams
import Canon.Lemmas.Skein.Wall.WallRun
import Canon.Lemmas.Analysis.NormalBand

/-!
# Thin straightened bands have windows at the wall

Let the bands of a parametrisation `(c, a)` of a boundary tangle be straightened at the wall by
a map `Θ` of the thickened surface: at every wall parameter of the cores there is a straightened
box (`Skein.KRel.IsWallBox`).  The bands are then thinned, by a factor which is a small number
`w` where a cut-off function `f` of the core point is `1`, and `f` is `1` at the core point of
every transversal which meets the wall.  This file shows that for all small `w` the thinned
straightened bands have windows at the wall (`Skein.KRel.IsWallWindows`): the parameters of
their points over the wall are the curves `s₁ = τ (w t)` in the boxes, along which the bands are
vertical.

The width `w` has to satisfy four conditions: it is at most the half-heights of the boxes; every
parameter of a point over the wall whose transverse variable is at most `w` lies in a box, up to
the period, which is a compactness argument; the traces `τ (w t)` stay close to the centres of
the boxes; and the heights along the straightened traces of two boxes over one component of the
wall stay apart.

## Main results

* `Skein.IsTangleParam.continuousOn_elim`: the bands of a parametrisation are continuous on
  their strips.
* `Skein.KRel.exists_pos_forall_mem_window`: the parameters of the points over the wall near the
  cores lie in given windows about the wall parameters.
* `Skein.KRel.exists_isWallWindows_of_isWallBox`: thin straightened bands have windows at the
  wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A band of a parametrisation of a boundary tangle is continuous on its strip: the whole strip
`ℝ × [-1, 1]` for a closed band, the rectangle `[0, 1] × [-1, 1]` for a band with ends. -/
theorem IsTangleParam.continuousOn_elim (hp : IsTangleParam I X c a) (y : Fin n ⊕ Fin m) :
    ContinuousOn (Sum.elim c a y) (KRel.coreDom (n := n) (m := m) y ×ˢ Icc (-1 : ℝ) 1) := by
  rcases y with i | j
  · exact (hp.1.1.1 i).continuous.continuousOn
  · exact (hp.1.2.1 j).continuousOn

namespace KRel

/-- The distance of a real number `D` to an integer is at least the smaller of `|D|` and
`1 - |D|`; this is a positive bound when `0 < |D| < 1`. -/
theorem min_abs_le_abs_sub_intCast {D : ℝ} (z : ℤ) : min |D| (1 - |D|) ≤ |D - z| := by
  rcases le_or_gt z 0 with h | h
  · rcases h.eq_or_lt with rfl | h'
    · simp
    · have hz : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
      calc min |D| (1 - |D|) ≤ 1 - |D| := min_le_right _ _
        _ ≤ D - z := by linarith [neg_abs_le D]
        _ ≤ |D - z| := le_abs_self _
  · have hz : (1 : ℝ) ≤ z := by exact_mod_cast h
    calc min |D| (1 - |D|) ≤ 1 - |D| := min_le_right _ _
      _ ≤ -(D - z) := by linarith [le_abs_self D]
      _ ≤ |D - z| := neg_le_abs _

/-- **The points over the wall near the cores lie in the windows.**  Let windows
`|s₁ - s ν| < δ ν` be given about all parameters in `[0, 1]` of the wall points of the cores of
a parametrisation of a boundary tangle, up to the period of the closed bands.  Then for some
`w₁ > 0` every parameter `(s₁, t)` with `|t| ≤ w₁` of a point over the closed wall has `s₁` in a
window, up to the period. -/
theorem exists_pos_forall_mem_window (hW : IsClosed W) (hp : IsTangleParam I X c a)
    {Ω : Type*} (x : Ω → Fin n ⊕ Fin m) (s δ : Ω → ℝ) (hδ : ∀ ν, 0 < δ ν)
    (hcover : ∀ y, ∀ s₁ ∈ Icc (0 : ℝ) 1, (Sum.elim c a y (s₁, 0)).1 ∈ W →
      ∃ ν, x ν = y ∧ ∃ z : ℤ, (y.isLeft ∨ z = 0) ∧ s₁ = s ν + z) :
    ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ y, ∀ s₁ ∈ coreDom (n := n) (m := m) y, ∀ t : ℝ, |t| ≤ w₁ →
      (Sum.elim c a y (s₁, t)).1 ∈ W →
      ∃ ν, x ν = y ∧ ∃ z : ℤ, (y.isLeft ∨ z = 0) ∧ |s₁ - z - s ν| < δ ν := by
  -- one band, parameters in `[0, 1]`
  have key : ∀ y : Fin n ⊕ Fin m, ∃ w : ℝ, 0 < w ∧ ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| < w →
      (Sum.elim c a y (s₁, t)).1 ∈ W →
      ∃ ν, x ν = y ∧ ∃ z : ℤ, (y.isLeft ∨ z = 0) ∧ |s₁ - z - s ν| < δ ν := by
    intro y
    have hRc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn (fun p => (Sum.elim c a y p).1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      continuous_fst.comp_continuousOn
        ((hp.continuousOn_elim y).mono (prod_mono (Icc_subset_coreDom y) Subset.rfl))
    -- the parameters of the points over the wall outside the windows
    set K : Set (ℝ × ℝ) := ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
      (fun p => (Sum.elim c a y p).1) ⁻¹' W) ∩
        ⋂ ν, ⋂ z : ℤ, {p : ℝ × ℝ | x ν = y → (y.isLeft ∨ z = 0) → δ ν ≤ |p.1 - z - s ν|}
      with hK
    have hKc : IsCompact K := by
      refine hRc.of_isClosed_subset ?_ (inter_subset_left.trans inter_subset_left)
      refine (hcont.preimage_isClosed_of_isClosed hRc.isClosed hW).inter ?_
      refine isClosed_iInter fun ν => isClosed_iInter fun z => ?_
      by_cases h1 : x ν = y ∧ (y.isLeft ∨ z = 0)
      · have h2 : {p : ℝ × ℝ | x ν = y → (y.isLeft ∨ z = 0) → δ ν ≤ |p.1 - z - s ν|} =
            {p : ℝ × ℝ | δ ν ≤ |p.1 - z - s ν|} := by
          ext p
          exact ⟨fun h => h h1.1 h1.2, fun h _ _ => h⟩
        rw [h2]
        exact isClosed_le continuous_const (by fun_prop)
      · have h2 : {p : ℝ × ℝ | x ν = y → (y.isLeft ∨ z = 0) → δ ν ≤ |p.1 - z - s ν|} = univ := by
          ext p
          exact ⟨fun _ => mem_univ p, fun _ h3 h4 => absurd ⟨h3, h4⟩ h1⟩
        rw [h2]
        exact isClosed_univ
    have hmemK : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (Sum.elim c a y (s₁, t)).1 ∈ W →
        (¬∃ ν, x ν = y ∧ ∃ z : ℤ, (y.isLeft ∨ z = 0) ∧ |s₁ - z - s ν| < δ ν) →
        ((s₁, t) : ℝ × ℝ) ∈ K := by
      intro s₁ hs₁ t ht hWt hcon
      refine ⟨⟨⟨hs₁, ht⟩, hWt⟩, mem_iInter.2 fun ν => mem_iInter.2 fun z hν hz => ?_⟩
      by_contra hlt
      exact hcon ⟨ν, hν, z, hz, not_le.1 hlt⟩
    -- it does not meet the cores
    have hpos : ∀ p ∈ K, 0 < |p.2| := by
      rintro ⟨s₁, t⟩ ⟨⟨hR', hW'⟩, hwin⟩
      rw [abs_pos]
      intro ht0
      have ht0' : t = 0 := ht0
      subst ht0'
      obtain ⟨ν, hν, z, hz, hs⟩ := hcover y s₁ hR'.1 hW'
      have h3 : δ ν ≤ |s₁ - z - s ν| := mem_iInter.1 (mem_iInter.1 hwin ν) z hν hz
      have h4 : s₁ - z - s ν = 0 := by rw [hs]; ring
      rw [h4, abs_zero] at h3
      exact absurd (hδ ν) (not_lt.2 h3)
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun s₁ hs₁ t ht hWt => ?_⟩
      by_contra hcon
      have h5 := hmemK s₁ hs₁ t (abs_le.1 ht.le) hWt hcon
      rw [hKe] at h5
      exact h5
    · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hKne
        (continuous_snd.abs.continuousOn (s := K))
      refine ⟨min 1 |p₀.2|, lt_min one_pos (hpos p₀ hp₀), fun s₁ hs₁ t ht hWt => ?_⟩
      by_contra hcon
      have h5 := hmemK s₁ hs₁ t (abs_le.1 (ht.le.trans (min_le_left _ _))) hWt hcon
      have h6 : |p₀.2| ≤ |t| := hmin h5
      exact absurd (ht.trans_le (min_le_right _ _)) (not_lt.2 h6)
  choose wy hwy hkey using key
  obtain ⟨w₁, hw₁, hw₁le⟩ := NormalBand.exists_pos_forall_le (fun y => wy y / 2)
    fun y => half_pos (hwy y)
  refine ⟨w₁, hw₁, fun y s₁ hs₁ t ht hWt => ?_⟩
  have htlt : |t| < wy y := by
    have h1 : w₁ ≤ wy y / 2 := hw₁le y
    have h2 := hwy y
    linarith
  rcases y with i | j
  · -- a closed band: reduce the parameter modulo the period
    have hper : Sum.elim c a (Sum.inl i) (Int.fract s₁, t) = Sum.elim c a (Sum.inl i) (s₁, t) := by
      have h1 := apply_add_int_of_periodic (hp.1.1.2.1 i) (-⌊s₁⌋) s₁ t
      rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at h1
      exact h1
    obtain ⟨ν, hν, z, hz, hlt⟩ := hkey (Sum.inl i) (Int.fract s₁)
      ⟨Int.fract_nonneg s₁, (Int.fract_lt_one s₁).le⟩ t htlt (hper ▸ hWt)
    refine ⟨ν, hν, ⌊s₁⌋ + z, Or.inl rfl, ?_⟩
    have h2 : s₁ - ((⌊s₁⌋ + z : ℤ) : ℝ) - s ν = Int.fract s₁ - z - s ν := by
      rw [Int.cast_add, ← Int.self_sub_floor]
      ring
    rw [h2]
    exact hlt
  · exact hkey (Sum.inr j) s₁ hs₁ t htlt hWt

/-- **Thin straightened bands have windows at the wall.**  Let `(c, a)` parametrise a boundary
tangle whose cores have finitely many wall parameters, with distinct heights over each component
of the wall curve `W`.  Let `Θ` be a continuous map of the thickened surface which preserves the
set of the points over `W`, and `f` a function with values in `[0, 1]` which is `1` at the core
point of every transversal which meets the wall.  Let every wall parameter have a box which `Θ`
straightens, of interior parameters, on the core points of which `f` is `1`.  Then for every
`κ > 0` there is `w₀ > 0` such that for `0 < w ≤ w₀` the bands
`(s, t) ↦ Θ (b (s, (1 - (1 - w) f (core point at s)) t))`, the straightened bands thinned by
the factor `w` where `f = 1`, have windows at the wall for the constant `κ`; and `f` is `1` at
the core points of the windows. -/
theorem exists_isWallWindows_of_isWallBox (hW : IsWallCurve I W)
    (hp : IsTangleParam I (I.boundary S) c a) (hht : HasDistinctWallHeights W c a)
    (hfin : (wallParams W c a).Finite) {Θ : S × ℝ → S × ℝ} (hΘ : Continuous Θ)
    (hΘW : ∀ y, (Θ y).1 ∈ W ↔ y.1 ∈ W) {f : S × ℝ → ℝ} (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1)
    (hfW : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      (Sum.elim c a x (s, t)).1 ∈ W → f (core c a x s) = 1)
    (hbox : ∀ q ∈ wallParams W c a, ∃ (τ : ℝ → ℝ) (δ t₀ : ℝ),
      IsWallBox I W Θ (Sum.elim c a q.1) q.2 τ δ t₀ ∧
      Icc (q.2 - δ) (q.2 + δ) ⊆ interior (coreDom (n := n) (m := m) q.1) ∧
      ∀ s₁ ∈ Icc (q.2 - δ) (q.2 + δ), f (core c a q.1 s₁) = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ w ∈ Ioc (0 : ℝ) w₀,
      ∀ {c' : Fin n → ℝ × ℝ → S × ℝ} {a' : Fin m → ℝ × ℝ → S × ℝ},
      (∀ y, ∀ s ∈ coreDom (n := n) (m := m) y, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c' a' y (s, t) =
          Θ (Sum.elim c a y (s, (1 - (1 - w) * f (core c a y s)) * t))) →
      ∃ (Ω : Type) (_ : Finite Ω) (x : Ω → Fin n ⊕ Fin m) (s δ : Ω → ℝ) (g : Ω → ℝ → ℝ),
        IsWallWindows I W c' a' κ x s δ g ∧
        ∀ ν s₁, |s₁ - s ν| < δ ν → f (core c a (x ν) s₁) = 1 := by
  classical
  have : Finite ↥(wallParams W c a) := hfin.to_subtype
  choose τ δ₀ t₀ hbox₀ hsub₀ hf₀ using fun ν : ↥(wallParams W c a) => hbox ν.1 ν.2
  have hcore : ∀ (y : Fin n ⊕ Fin m) (s₁ : ℝ), core c a y s₁ = Sum.elim c a y (s₁, 0) :=
    fun y s₁ => by cases y <;> rfl
  -- the wall parameters are interior parameters in `[0, 1)`
  have hsint : ∀ ν : ↥(wallParams W c a),
      ν.1.2 ∈ interior (coreDom (n := n) (m := m) ν.1.1) := fun ν =>
    hsub₀ ν ⟨by linarith [(hbox₀ ν).pos_width], by linarith [(hbox₀ ν).pos_width]⟩
  have hs01 : ∀ ν : ↥(wallParams W c a), 0 ≤ ν.1.2 ∧ ν.1.2 < 1 := by
    rintro ⟨⟨y, s₁⟩, hν⟩
    refine ⟨hν.1.1, ?_⟩
    rcases y with i | j
    · exact hν.2.1 rfl
    · have h1 := hsint ⟨⟨Sum.inr j, s₁⟩, hν⟩
      rw [coreDom_inr, interior_Icc] at h1
      exact h1.2
  -- two wall parameters of one band are apart modulo the period
  have hne : ∀ ν ν' : ↥(wallParams W c a), ν ≠ ν' → ν.1.1 = ν'.1.1 → ν.1.2 - ν'.1.2 ≠ 0 :=
    fun ν ν' hνν' hx h0 => hνν' (Subtype.ext (Prod.ext hx (sub_eq_zero.1 h0)))
  obtain ⟨ε₁, hε₁, hε₁le⟩ := NormalBand.exists_pos_forall_le
    (fun q : ↥(wallParams W c a) × ↥(wallParams W c a) =>
      if q.1 ≠ q.2 ∧ q.1.1.1 = q.2.1.1 then
        min |q.1.1.2 - q.2.1.2| (1 - |q.1.1.2 - q.2.1.2|) else 1) (by
    intro q
    split_ifs with h1
    · have h2 := abs_pos.2 (hne q.1 q.2 h1.1 h1.2)
      have h3 : |q.1.1.2 - q.2.1.2| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [(hs01 q.1).1, (hs01 q.1).2, (hs01 q.2).1, (hs01 q.2).2]
      exact lt_min h2 (by linarith)
    · exact one_pos)
  -- the windows
  set δ : ↥(wallParams W c a) → ℝ := fun ν => min (δ₀ ν) (min (ε₁ / 4) (1 / 4)) with hδdef
  have hδpos : ∀ ν, 0 < δ ν := fun ν =>
    lt_min (hbox₀ ν).pos_width (lt_min (by positivity) (by norm_num))
  have hδ₀ : ∀ ν, δ ν ≤ δ₀ ν := fun ν => min_le_left _ _
  have hδε : ∀ ν, δ ν ≤ ε₁ / 4 := fun ν => (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : ∀ ν, δ ν ≤ 1 / 4 := fun ν => (min_le_right _ _).trans (min_le_right _ _)
  have hIcc : ∀ ν, Icc (ν.1.2 - δ ν) (ν.1.2 + δ ν) ⊆ Icc (ν.1.2 - δ₀ ν) (ν.1.2 + δ₀ ν) :=
    fun ν => Icc_subset_Icc (by linarith [hδ₀ ν]) (by linarith [hδ₀ ν])
  have hsub : ∀ ν, Icc (ν.1.2 - δ ν) (ν.1.2 + δ ν) ⊆
      interior (coreDom (n := n) (m := m) ν.1.1) := fun ν => (hIcc ν).trans (hsub₀ ν)
  have hfδ : ∀ ν, ∀ s₁ ∈ Icc (ν.1.2 - δ ν) (ν.1.2 + δ ν), f (core c a ν.1.1 s₁) = 1 :=
    fun ν s₁ hs₁ => hf₀ ν s₁ (hIcc ν hs₁)
  have hdisj : ∀ ν ν' : ↥(wallParams W c a), ν ≠ ν' → ν.1.1 = ν'.1.1 → ∀ z : ℤ,
      δ ν + δ ν' < |ν.1.2 - ν'.1.2 - z| := by
    intro ν ν' hνν' hx z
    have h1 := hε₁le (ν, ν')
    rw [if_pos ⟨hνν', hx⟩] at h1
    have h2 := min_abs_le_abs_sub_intCast (D := ν.1.2 - ν'.1.2) z
    linarith [hδε ν, hδε ν']
  choose t₁ ht₁pos ht₁le hbox₁ using fun ν => (hbox₀ ν).shrink (hδpos ν) (hδ₀ ν)
  -- (b) the parameters of the points over the wall near the cores lie in the windows
  have hcover : ∀ y, ∀ s₁ ∈ Icc (0 : ℝ) 1, (Sum.elim c a y (s₁, 0)).1 ∈ W →
      ∃ ν : ↥(wallParams W c a), ν.1.1 = y ∧ ∃ z : ℤ, (y.isLeft ∨ z = 0) ∧ s₁ = ν.1.2 + z := by
    intro y s₁ hs₁ hWs
    rw [← hcore] at hWs
    rcases y with i | j
    · rcases hs₁.2.eq_or_lt with h1 | h1
      · subst h1
        have h2 : core c a (Sum.inl i) 0 = core c a (Sum.inl i) 1 := by
          have h3 := hp.1.1.2.1 i 0 0
          rw [zero_add] at h3
          exact h3.symm
        exact ⟨⟨(Sum.inl i, 0), ⟨le_rfl, zero_le_one⟩, fun _ => zero_lt_one, h2 ▸ hWs⟩, rfl,
          1, Or.inl rfl, by simp⟩
      · exact ⟨⟨(Sum.inl i, s₁), hs₁, fun _ => h1, hWs⟩, rfl, 0, Or.inl rfl, by simp⟩
    · exact ⟨⟨(Sum.inr j, s₁), hs₁, fun h => absurd h (by simp), hWs⟩, rfl, 0, Or.inr rfl,
        by simp⟩
  obtain ⟨w₁, hw₁, hwin⟩ := exists_pos_forall_mem_window hW.isClosed hp
    (fun ν : ↥(wallParams W c a) => ν.1.1) (fun ν => ν.1.2) δ hδpos hcover
  -- (a) the half-heights of the boxes
  obtain ⟨m₁, hm₁, hm₁le⟩ := NormalBand.exists_pos_forall_le t₁ ht₁pos
  -- (c) the traces stay close to the centres
  have hc : ∀ ν : ↥(wallParams W c a), ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, |u| ≤ η →
      |τ ν u - ν.1.2| < κ * δ ν := by
    intro ν
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1
      (hbox₁ ν).contDiff.continuous.continuousAt (κ * δ ν) (mul_pos hκ (hδpos ν))
    refine ⟨η / 2, half_pos hη, fun u hu => ?_⟩
    have h1 : dist u 0 < η := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have h2 := hcont h1
    rwa [(hbox₁ ν).apply_zero, Real.dist_eq] at h2
  choose ηc hηc hcsmall using hc
  obtain ⟨m₂, hm₂, hm₂le⟩ := NormalBand.exists_pos_forall_le ηc hηc
  -- (d) the heights along two straightened traces over one component stay apart
  have hgap : ∀ ν ν' : ↥(wallParams W c a), ν ≠ ν' →
      connectedComponentIn W (core c a ν.1.1 ν.1.2).1 =
        connectedComponentIn W (core c a ν'.1.1 ν'.1.2).1 →
      (core c a ν.1.1 ν.1.2).2 ≠ (core c a ν'.1.1 ν'.1.2).2 := by
    intro ν ν' hνν' hcomp hheight
    exact hνν' (Subtype.ext (eq_of_sameParam_of_mem_wallParams ν.2 ν'.2
      (hht ν.1.1 ν'.1.1 ν.1.2 (mem_coreDom_of_mem_wallParams ν.2) ν'.1.2
        (mem_coreDom_of_mem_wallParams ν'.2) ν.2.2.2 ν'.2.2.2 hcomp hheight)))
  obtain ⟨G, hG, hGle⟩ := NormalBand.exists_pos_forall_le
    (fun q : ↥(wallParams W c a) × ↥(wallParams W c a) =>
      if q.1 ≠ q.2 ∧ connectedComponentIn W (core c a q.1.1.1 q.1.1.2).1 =
        connectedComponentIn W (core c a q.2.1.1 q.2.1.2).1 then
        |(core c a q.1.1.1 q.1.1.2).2 - (core c a q.2.1.1 q.2.1.2).2| else 1) (by
    intro q
    split_ifs with h1
    · exact abs_pos.2 (sub_ne_zero.2 (hgap q.1 q.2 h1.1 h1.2))
    · exact one_pos)
  have hd : ∀ ν : ↥(wallParams W c a), ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, |u| ≤ η →
      |(Θ (Sum.elim c a ν.1.1 (τ ν u, u))).2 - (core c a ν.1.1 ν.1.2).2| < G / 2 := by
    intro ν
    have hnhds : coreDom (n := n) (m := m) ν.1.1 ×ˢ Icc (-1 : ℝ) 1 ∈
        𝓝 ((τ ν 0, 0) : ℝ × ℝ) := by
      rw [(hbox₁ ν).apply_zero]
      exact prod_mem_nhds (mem_interior_iff_mem_nhds.1 (hsint ν))
        (Icc_mem_nhds (by norm_num) (by norm_num))
    have hb : ContinuousAt (Sum.elim c a ν.1.1) (τ ν 0, 0) :=
      (hp.continuousOn_elim ν.1.1).continuousAt hnhds
    have hτc : ContinuousAt (fun u : ℝ => ((τ ν u, u) : ℝ × ℝ)) 0 :=
      ((hbox₁ ν).contDiff.continuous.prodMk continuous_id).continuousAt
    have hH : ContinuousAt (fun u : ℝ => (Θ (Sum.elim c a ν.1.1 (τ ν u, u))).2) 0 :=
      continuous_snd.continuousAt.comp (hΘ.continuousAt.comp (hb.comp_of_eq hτc rfl))
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 hH (G / 2) (half_pos hG)
    refine ⟨η / 2, half_pos hη, fun u hu => ?_⟩
    have h1 : dist u 0 < η := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have h2 := hcont h1
    rwa [(hbox₁ ν).apply_zero, (hbox₁ ν).apply_core, ← hcore, Real.dist_eq] at h2
  choose ηd hηd hdsmall using hd
  obtain ⟨m₃, hm₃, hm₃le⟩ := NormalBand.exists_pos_forall_le ηd hηd
  -- the width
  refine ⟨min 1 (min w₁ (min m₁ (min m₂ m₃))),
    lt_min one_pos (lt_min hw₁ (lt_min hm₁ (lt_min hm₂ hm₃))), min_le_left _ _, ?_⟩
  intro w hw c' a' hform
  have hw0 : 0 < w := hw.1
  have hw1 : w ≤ 1 := hw.2.trans (min_le_left _ _)
  have hww₁ : w ≤ w₁ := hw.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwm₁ : w ≤ m₁ := hw.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hwm₂ : w ≤ m₂ := hw.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hwm₃ : w ≤ m₃ := hw.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw0]
    exact mul_le_of_le_one_right hw0.le (abs_le.2 ht)
  -- the thinned transversals of a box lie in the box
  have hK2 : ∀ ν, ∀ t ∈ Icc (-1 : ℝ) 1, w * t ∈ Icc (-t₁ ν) (t₁ ν) := fun ν t ht =>
    abs_le.1 ((habs t ht).trans (hwm₁.trans (hm₁le ν)))
  -- in a box the new bands are the images of the old ones, thinned by the factor `w`
  have hK1 : ∀ ν : ↥(wallParams W c a), ∀ s₁ ∈ Icc (ν.1.2 - δ ν) (ν.1.2 + δ ν),
      ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' ν.1.1 (s₁, t) = Θ (Sum.elim c a ν.1.1 (s₁, w * t)) := by
    intro ν s₁ hs₁ t ht
    rw [hform ν.1.1 s₁ (interior_subset (hsub ν hs₁)) t ht, hfδ ν s₁ hs₁]
    have h1 : 1 - (1 - w) * 1 = w := by ring
    rw [h1]
  have htrace : ∀ ν, ∀ t ∈ Icc (-1 : ℝ) 1,
      τ ν (w * t) ∈ Ioo (ν.1.2 - δ ν) (ν.1.2 + δ ν) := fun ν t ht =>
    (hbox₁ ν).mem_Ioo (w * t) (hK2 ν t ht)
  -- the new bands on the traces
  have hPt : ∀ ν, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' ν.1.1 (τ ν (w * t), t) = Θ (Sum.elim c a ν.1.1 (τ ν (w * t), w * t)) :=
    fun ν t ht => hK1 ν _ (Ioo_subset_Icc_self (htrace ν t ht)) t ht
  have hPfst : ∀ ν, ∀ t ∈ Icc (-1 : ℝ) 1,
      (Θ (Sum.elim c a ν.1.1 (τ ν (w * t), w * t))).1 = (core c a ν.1.1 ν.1.2).1 := by
    intro ν t ht
    rw [(hbox₁ ν).fst_trace (w * t) (hK2 ν t ht), hcore]
  -- every point of the new bands over the wall is a point of the image of a trace
  have hwallpt : ∀ y, ∀ s₁ ∈ coreDom (n := n) (m := m) y, ∀ t ∈ Icc (-1 : ℝ) 1,
      (Sum.elim c' a' y (s₁, t)).1 ∈ W → ∃ ν : ↥(wallParams W c a), ν.1.1 = y ∧
        (∃ z : ℤ, |s₁ - ν.1.2 - z| < δ ν) ∧
        Sum.elim c' a' y (s₁, t) = Θ (Sum.elim c a ν.1.1 (τ ν (w * t), w * t)) := by
    intro y s₁ hs₁ t ht hWp
    have hnew := hform y s₁ hs₁ t ht
    rw [hnew, hΘW] at hWp
    have hf01 := hf (core c a y s₁)
    have hρ1 : 1 - (1 - w) * f (core c a y s₁) ≤ 1 := by
      nlinarith [hf01.1, mul_nonneg (sub_nonneg.2 hw1) hf01.1]
    have hρ0 : 0 ≤ 1 - (1 - w) * f (core c a y s₁) := by
      nlinarith [hf01.2, mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 hf01.2)]
    have hρt : (1 - (1 - w) * f (core c a y s₁)) * t ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, abs_of_nonneg hρ0]
      exact mul_le_one₀ hρ1 (abs_nonneg t) (abs_le.2 ht)
    have hf1 : f (core c a y s₁) = 1 := hfW y s₁ hs₁ _ hρt hWp
    have h1 : 1 - (1 - w) * 1 = w := by ring
    rw [hf1, h1] at hWp hnew
    obtain ⟨ν, hν, z, hz, hlt⟩ := hwin y s₁ hs₁ (w * t) ((habs t ht).trans hww₁) hWp
    have hmem : s₁ - z ∈ Icc (ν.1.2 - δ ν) (ν.1.2 + δ ν) := by
      rw [abs_lt] at hlt
      exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    have hper : Sum.elim c a y (s₁ - z, w * t) = Sum.elim c a y (s₁, w * t) := by
      rcases hz with hl | rfl
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
        have h2 := apply_add_int_of_periodic (hp.1.1.2.1 i) (-z) s₁ (w * t)
        rw [Int.cast_neg, ← sub_eq_add_neg] at h2
        exact h2
      · simp
    have hWb : (Sum.elim c a ν.1.1 (s₁ - z, w * t)).1 ∈ W := by
      rw [hν, hper]
      exact hWp
    have h3 : s₁ - z = τ ν (w * t) :=
      ((hbox₁ ν).mem_wall_iff (s₁ - z) hmem (w * t) (hK2 ν t ht)).1 hWb
    refine ⟨ν, hν, ⟨z, ?_⟩, ?_⟩
    · have h4 : s₁ - ν.1.2 - z = s₁ - z - ν.1.2 := by ring
      rw [h4]
      exact hlt
    · rw [hnew, ← h3, hν, hper]
  -- the points of the new bands
  have hpts : ∀ p ∈ bandSystemSet c' a', ∃ y, ∃ s₁ ∈ coreDom (n := n) (m := m) y,
      ∃ t ∈ Icc (-1 : ℝ) 1, p = Sum.elim c' a' y (s₁, t) := by
    rintro p (⟨i, s₁, t, ht, rfl⟩ | hp')
    · exact ⟨Sum.inl i, s₁, mem_univ _, t, abs_le.1 ht, rfl⟩
    · obtain ⟨j, ⟨s₁, t⟩, hq, rfl⟩ := mem_iUnion.1 hp'
      exact ⟨Sum.inr j, s₁, hq.1, t, hq.2, rfl⟩
  refine ⟨↥(wallParams W c a), inferInstance, fun ν => ν.1.1, fun ν => ν.1.2, δ,
    fun ν t => τ ν (w * t), ⟨hδpos, fun ν => by linarith [hδ4 ν], hsub, hdisj, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the traces are smooth
    intro ν
    exact (hbox₁ ν).contDiff.comp (contDiff_const.mul contDiff_id)
  · -- the traces are close to the centres
    intro ν t ht
    exact hcsmall ν (w * t) ((habs t ht).trans (hwm₂.trans (hm₂le ν)))
  · -- the parameters of a window over the wall
    intro ν s₁ hs₁ t ht
    rw [hK1 ν s₁ hs₁ t ht, hΘW]
    exact (hbox₁ ν).mem_wall_iff s₁ hs₁ (w * t) (hK2 ν t ht)
  · -- a trace lies over one point
    intro ν t ht t' ht'
    rw [hPt ν t ht, hPt ν t' ht', hPfst ν t ht, hPfst ν t' ht']
  · -- the heights increase along a trace
    intro ν t ht t' ht' hlt
    change (Sum.elim c' a' ν.1.1 (τ ν (w * t), t)).2 < (Sum.elim c' a' ν.1.1 (τ ν (w * t'), t')).2
    rw [hPt ν t ht, hPt ν t' ht']
    exact (hbox₁ ν).strictMonoOn (hK2 ν t ht) (hK2 ν t' ht') (mul_lt_mul_of_pos_left hlt hw0)
  · -- the lengthwise curves cross the wall transversally
    intro ν t ht
    refine IsTransverseAtB.comp_of_hasDerivAt (g := id)
      ((hbox₁ ν).transverse (w * t) (hK2 ν t ht)) (hasDerivAt_id _) one_ne_zero ?_
    filter_upwards [Ioo_mem_nhds (htrace ν t ht).1 (htrace ν t ht).2] with s₁ hs₁
    change (Sum.elim c' a' ν.1.1 (s₁, t)).1 = (Θ (Sum.elim c a ν.1.1 (s₁, w * t))).1
    rw [hK1 ν s₁ (Ioo_subset_Icc_self hs₁) t ht]
  · -- every parameter over the wall is in a window
    intro y s₁ hs₁ t ht hWp
    obtain ⟨ν, hν, hz, -⟩ := hwallpt y s₁ hs₁ t ht hWp
    exact ⟨ν, hν, hz⟩
  · -- points over one component of the wall have distinct heights
    intro p hp' q hq' hpW hqW hcomp hheight
    obtain ⟨y, s₁, hs₁, t, ht, rfl⟩ := hpts p hp'
    obtain ⟨y', s₁', hs₁', t', ht', rfl⟩ := hpts q hq'
    obtain ⟨ν, -, -, hpν⟩ := hwallpt y s₁ hs₁ t ht hpW
    obtain ⟨ν', -, -, hqν⟩ := hwallpt y' s₁' hs₁' t' ht' hqW
    rw [hpν, hqν] at hcomp hheight ⊢
    rw [hPfst ν t ht, hPfst ν' t' ht'] at hcomp
    by_cases hνν' : ν = ν'
    · subst hνν'
      have h1 : w * t = w * t' :=
        (hbox₁ ν).strictMonoOn.injOn (hK2 ν t ht) (hK2 ν t' ht') hheight
      rw [h1]
    · exfalso
      have h1 := hGle (ν, ν')
      rw [if_pos ⟨hνν', hcomp⟩] at h1
      have h2 := hdsmall ν (w * t) ((habs t ht).trans (hwm₃.trans (hm₃le ν)))
      have h3 := hdsmall ν' (w * t') ((habs t' ht').trans (hwm₃.trans (hm₃le ν')))
      rw [hheight] at h2
      rw [abs_lt] at h2 h3
      have h4 : |(core c a ν.1.1 ν.1.2).2 - (core c a ν'.1.1 ν'.1.2).2| < G := by
        rw [abs_lt]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      exact absurd h4 (not_lt.2 h1)
  · -- the cut-off is `1` on the windows
    intro ν s₁ hs₁
    rw [abs_lt] at hs₁
    exact hfδ ν s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩

end KRel

end Skein
