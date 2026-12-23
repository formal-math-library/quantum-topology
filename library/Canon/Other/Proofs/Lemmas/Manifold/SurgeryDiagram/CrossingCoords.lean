import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Coordinates about two curves crossing once

Of two curves of an oriented surface which cross once, each has band coordinates on a circle times
an interval, the two agreeing with the factors exchanged in a square about the crossing. The side
of the square is read round a circle of any period.

## Main definitions

* `Canon.SurgeryDiagram.CrossingCoords`: the coordinates.

## Main results

* `Canon.SurgeryDiagram.exists_crossingCoords`;
* `Canon.SurgeryDiagram.exists_rimLoop`: a loop which follows a given arc on an interval;
* `Canon.SurgeryDiagram.eventually_image_subset`: narrow bands;
* `Canon.SurgeryDiagram.isPreconnected_compl_shift`: circles pushed along bands leave the same
  connectedness.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

/-- The point of the circle at the time `x`, with period one. -/
def circlePoint (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

theorem continuous_circlePoint : Continuous circlePoint :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem circlePoint_eq_iff {x y : ℝ} : circlePoint x = circlePoint y ↔ ∃ k : ℤ, y = x + k := by
  rw [circlePoint, circlePoint, Circle.exp_eq_exp]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-k, ?_⟩ <;> push_cast
  · nlinarith [Real.pi_pos]
  · rw [hk]; ring

theorem circlePoint_zero : circlePoint 0 = 1 := by simp [circlePoint]

theorem circlePoint_surjective : Surjective circlePoint := fun z => by
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  exact ⟨u / (2 * Real.pi), by rw [circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

theorem isOpen_image_circlePoint {s : Set ℝ} (hs : IsOpen s) : IsOpen (circlePoint '' s) :=
  ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
    (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap) s hs :)

/-- A loop of period four on the whole circle which follows an increasing arc shorter than a turn
on the interval `[-1, 1]` and does not meet itself. -/
theorem exists_rimLoop {ψ : ℝ → ℝ} (hc : Continuous ψ) (hm : StrictMono ψ)
    (hlt : ψ 1 < ψ (-1) + 1) :
    ∃ ρ : ℝ → Circle, Continuous ρ ∧ Periodic ρ 4 ∧
      (∀ s t, ρ s = ρ t → ∃ k : ℤ, t = s + 4 * k) ∧ Surjective ρ ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ρ s = circlePoint (ψ s) := by
  set d := (ψ (-1) + 1 - ψ 1) / 2
  have hd : 0 < d := by simp only [d]; linarith
  set φ : ℝ → ℝ := fun s => ψ (min s 1) + max (s - 1) 0 * d
  have hφc : Continuous φ := by simp only [φ]; fun_prop
  have hφm : StrictMono φ := fun s t hst => by
    simp only [φ]
    rcases le_or_gt t 1 with ht | ht
    · rw [min_eq_left (hst.le.trans ht), min_eq_left ht, max_eq_right (by linarith),
        max_eq_right (by linarith)]
      linarith [hm hst]
    · rcases le_or_gt s 1 with hs | hs
      · rw [min_eq_left hs, min_eq_right ht.le, max_eq_right (by linarith),
          max_eq_left (by linarith)]
        nlinarith [hm.monotone hs]
      · rw [min_eq_right hs.le, min_eq_right ht.le, max_eq_left (by linarith),
          max_eq_left (by linarith)]
        nlinarith
  have h1 : φ (-1) = ψ (-1) := by
    simp only [φ]; norm_num
  have h3 : φ (-1 + 4) = ψ (-1) + 1 := by
    simp only [φ, d]; norm_num; ring
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  set g : AddCircle (4 : ℝ) → Circle := AddCircle.liftIco 4 (-1) (circlePoint ∘ φ) with hg
  have hgc : Continuous g := AddCircle.liftIco_continuous
    (by simp only [comp_apply, h1, h3, circlePoint_eq_iff]; exact ⟨1, by simp⟩)
    (continuous_circlePoint.comp hφc).continuousOn
  have happ : ∀ s : ℝ, g (s : AddCircle (4 : ℝ)) =
      circlePoint (φ (toIcoMod (show (0 : ℝ) < 4 by norm_num) (-1) s)) :=
    fun s => by
      have hmem := toIcoMod_mem_Ico (show (0 : ℝ) < 4 by norm_num) (-1) s
      have hco : (s : AddCircle (4 : ℝ)) = (toIcoMod (show (0 : ℝ) < 4 by norm_num) (-1) s : ℝ) := by
        conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul (show (0 : ℝ) < 4 by norm_num) (-1) s]
        rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
      rw [hco, hg, AddCircle.liftIco_coe_apply hmem, comp_apply]
  refine ⟨fun s => g s, hgc.comp (AddCircle.continuous_mk' 4), fun s => ?_, fun s t h => ?_,
    fun z => ?_, fun s hs => ?_⟩
  · show g ((s + 4 : ℝ) : AddCircle (4 : ℝ)) = g s
    rw [AddCircle.coe_add_period]
  · simp only [happ, circlePoint_eq_iff] at h
    obtain ⟨k, hk⟩ := h
    set a := toIcoMod (show (0 : ℝ) < 4 by norm_num) (-1) s with ha
    set b := toIcoMod (show (0 : ℝ) < 4 by norm_num) (-1) t with hb
    have hs' := toIcoMod_mem_Ico (show (0 : ℝ) < 4 by norm_num) (-1) s
    have ht' := toIcoMod_mem_Ico (show (0 : ℝ) < 4 by norm_num) (-1) t
    have hk0 : k = 0 := by
      have la := hφm.monotone hs'.1
      have lb := hφm.monotone ht'.1
      have ua := hφm hs'.2
      have ub := hφm ht'.2
      have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact int_eq_zero_of_abs_lt this
    have hab : a = b := hφm.injective (by simpa [hk0] using hk.symm)
    refine ⟨toIcoDiv (show (0 : ℝ) < 4 by norm_num) (-1) t -
      toIcoDiv (show (0 : ℝ) < 4 by norm_num) (-1) s, ?_⟩
    have es := toIcoMod_add_toIcoDiv_zsmul (show (0 : ℝ) < 4 by norm_num) (-1) s
    have et := toIcoMod_add_toIcoDiv_zsmul (show (0 : ℝ) < 4 by norm_num) (-1) t
    rw [zsmul_eq_mul, ← ha] at es
    rw [zsmul_eq_mul, ← hb, ← hab] at et
    push_cast
    linarith
  · obtain ⟨x, rfl⟩ := circlePoint_surjective z
    set x' := toIcoMod (show (0 : ℝ) < 1 by norm_num) (ψ (-1)) x with hx'
    have hmem := toIcoMod_mem_Ico (show (0 : ℝ) < 1 by norm_num) (ψ (-1)) x
    obtain ⟨s, hs, hsx⟩ : x' ∈ φ '' Ico (-1) (-1 + 4) :=
      intermediate_value_Ico (by norm_num) hφc.continuousOn (by rw [h1, h3]; exact hmem)
    refine ⟨s, ?_⟩
    show g (s : AddCircle (4 : ℝ)) = _
    rw [happ, (toIcoMod_eq_self _).2 hs, hsx, circlePoint_eq_iff]
    have ex := toIcoMod_add_toIcoDiv_zsmul (show (0 : ℝ) < 1 by norm_num) (ψ (-1)) x
    exact ⟨toIcoDiv (show (0 : ℝ) < 1 by norm_num) (ψ (-1)) x, by simpa [← hx'] using ex.symm⟩
  · show g (s : AddCircle (4 : ℝ)) = _
    rw [happ, (toIcoMod_eq_self _).2 ⟨hs.1, by linarith [hs.2]⟩]
    simp only [φ, min_eq_left hs.2, max_eq_right (show s - 1 ≤ 0 by linarith [hs.2]), zero_mul,
      add_zero]

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- A narrow band about part of the core lies in an open set about that part. -/
theorem eventually_image_subset {g : Circle × ℝ → F} {w : ℝ} (hw : 0 < w)
    (hg : ContinuousOn g (univ ×ˢ Ioo (-w) w)) {Z : Set Circle} (hZ : IsCompact Z) {O : Set F}
    (hO : IsOpen O) (h : ∀ z ∈ Z, g (z, 0) ∈ O) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), MapsTo g (Z ×ˢ Icc (-κ) κ) O := by
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ z ∈ Z, g (z, y) ∈ O := by
    refine hZ.eventually_forall_of_forall_eventually fun z hz => ?_
    have hmem : (univ ×ˢ Ioo (-w) w : Set (Circle × ℝ)) ∈ 𝓝 (z, (0 : ℝ)) :=
      prod_mem_nhds univ_mem (Ioo_mem_nhds (by linarith) hw)
    exact ((hg.continuousAt hmem).comp (x := ((0 : ℝ), z))
      (f := fun p : ℝ × Circle => (p.2, p.1))
      (continuous_snd.prodMk continuous_fst).continuousAt).eventually (hO.mem_nhds (h z hz))
  obtain ⟨ε, hε, hεO⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hε] with κ hκ
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  exact hεO (show dist y 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hy.1, hy.2, hκ.2]) z hz

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- If the cores of disjoint bands and a set off them leave the rest of the space connected, so
do the circles of height `d` in these bands and that set. -/
theorem isPreconnected_compl_shift {ι : Type*} [Finite ι] {φ : ι → Circle × ℝ → F} {w : ℝ}
    (hφc : ∀ i, ContinuousOn (φ i) (univ ×ˢ Icc (-w) w))
    (hφi : ∀ i, InjOn (φ i) (univ ×ˢ Icc (-w) w))
    (hφo : ∀ i a b, -w ≤ a → b ≤ w → IsOpen (φ i '' (univ ×ˢ Ioo a b)))
    (hdisj : Pairwise (Disjoint on fun i => φ i '' (univ ×ˢ Icc (-w) w)))
    {R : Set F} (hR : ∀ i, Disjoint R (φ i '' (univ ×ˢ Icc (-w) w))) {d : ℝ} (hd : 0 < d)
    (hdw : d < w) (h : IsPreconnected (R ∪ ⋃ i, φ i '' (univ ×ˢ {0}))ᶜ) :
    IsPreconnected (R ∪ ⋃ i, φ i '' (univ ×ˢ {d}))ᶜ := by
  set Y := (R ∪ ⋃ i, φ i '' (univ ×ˢ {0}))ᶜ with hY
  set X := (R ∪ ⋃ i, φ i '' (univ ×ˢ {d}))ᶜ with hX
  have : PreconnectedSpace Circle := ⟨by
    rw [← circlePoint_surjective.range_eq]
    exact isPreconnected_range continuous_circlePoint⟩
  -- the halves of the bands off the two circles
  set Q : ι × Bool → Set ℝ := fun p => if p.2 then Ioo 0 w else Ioo (-w) 0 with hQ
  set P : ι × Bool → Set ℝ := fun p => if p.2 then Ioo d w else Ioo (-w) d with hP
  have hQI : ∀ p, Q p ⊆ Icc (-w) w := fun p x hx => by
    obtain ⟨i, b⟩ := p
    cases b <;> simp [hQ] at hx <;> constructor <;> linarith [hx.1, hx.2]
  have hPI : ∀ p, P p ⊆ Icc (-w) w := fun p x hx => by
    obtain ⟨i, b⟩ := p
    cases b <;> simp [hP] at hx <;> constructor <;> linarith [hx.1, hx.2]
  have hPd : ∀ p, d ∉ P p := by rintro ⟨i, b⟩; cases b <;> simp [hP]
  have hQ0 : ∀ p, (0 : ℝ) ∉ Q p := by rintro ⟨i, b⟩; cases b <;> simp [hQ]
  have hoff : ∀ {i : ι} {z : Circle} {t a : ℝ}, t ∈ Icc (-w) w → a ∈ Icc (-w) w → t ≠ a →
      φ i (z, t) ∉ R ∪ ⋃ j, φ j '' (univ ×ˢ {a}) := by
    rintro i z t a ht ha hne (hm | hm)
    · exact disjoint_left.1 (hR i) hm ⟨_, ⟨trivial, ht⟩, rfl⟩
    · obtain ⟨j, ⟨z', y⟩, ⟨-, rfl : y = a⟩, he⟩ := mem_iUnion.1 hm
      obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hdisj hji)
        ⟨_, ⟨trivial, ha⟩, rfl⟩ ⟨_, ⟨trivial, ht⟩, he.symm⟩
      exact hne (congrArg Prod.snd (hφi j ⟨trivial, ha⟩ ⟨trivial, ht⟩ he)).symm
  have hd' : d ∈ Icc (-w) w := ⟨by linarith, hdw.le⟩
  have h0' : (0 : ℝ) ∈ Icc (-w) w := ⟨by linarith, by linarith⟩
  have hPX : ∀ p : ι × Bool, φ p.1 '' (univ ×ˢ P p) ⊆ X := by
    rintro p _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact hoff (hPI p ht) hd' fun e => hPd p (e ▸ ht)
  have hQY : ∀ p : ι × Bool, φ p.1 '' (univ ×ˢ Q p) ⊆ Y := by
    rintro p _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact hoff (hQI p ht) h0' fun e => hQ0 p (e ▸ ht)
  have hPpre : ∀ p : ι × Bool, IsPreconnected (φ p.1 '' (univ ×ˢ P p)) := fun p => by
    refine (isPreconnected_univ.prod ?_).image _ ((hφc p.1).mono (prod_mono Subset.rfl (hPI p)))
    obtain ⟨i, b⟩ := p
    cases b <;> simp [hP, isPreconnected_Ioo]
  have hQo : ∀ p : ι × Bool, IsOpen (φ p.1 '' (univ ×ˢ Q p)) := by
    rintro ⟨i, b⟩
    cases b
    · exact hφo i (-w) 0 le_rfl (by linarith)
    · exact hφo i 0 w (by linarith) le_rfl
  have hne : ∀ p : ι × Bool,
      (φ p.1 '' (univ ×ˢ Q p)).Nonempty ∧ (φ p.1 '' (univ ×ˢ P p)).Nonempty := by
    rintro ⟨i, b⟩
    cases b <;> refine ⟨(Set.Nonempty.prod univ_nonempty ?_).image _,
      (Set.Nonempty.prod univ_nonempty ?_).image _⟩ <;> simp [hQ, hP] <;> linarith
  set K := ⋃ i, φ i '' (univ ×ˢ Icc (-d) d)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn ((hφc i).mono
      (prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hdw.le)))).isClosed
  -- off the middle parts of the bands the two complements agree
  have hXY : ∀ y, y ∉ K → (y ∈ X ↔ y ∈ Y) := fun y hy => by
    have : ∀ a ∈ Icc (-d) d, y ∉ ⋃ i, φ i '' (univ ×ˢ {a}) := fun a ha hm => hy <| by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, image_mono (prod_mono Subset.rfl (singleton_subset_iff.2 ha)) hi⟩
    simp only [hX, hY, mem_compl_iff, Set.mem_union, this d ⟨by linarith, le_rfl⟩,
      this 0 ⟨by linarith, hd.le⟩]
  have hQP : ∀ p : ι × Bool, φ p.1 '' (univ ×ˢ Q p) \ K ⊆ φ p.1 '' (univ ×ˢ P p) := by
    rintro ⟨i, b⟩ _ ⟨⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, hn⟩
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    have : t ∉ Icc (-d) d := fun h' => hn (mem_iUnion.2 ⟨i, _, ⟨trivial, h'⟩, rfl⟩)
    rw [mem_Icc, not_and_or, not_le, not_le] at this
    cases b <;> simp [hQ, hP] at ht ⊢ <;> rcases this with h' | h' <;> constructor <;> linarith
  intro u v hu hv huv hnu hnv
  by_contra hemp
  have hno : ∀ x ∈ X, x ∈ u → x ∈ v → False := fun x hx h₁ h₂ => hemp ⟨x, hx, h₁, h₂⟩
  set T : Set F → Set F := fun s =>
    s \ K ∪ ⋃ p ∈ {p : ι × Bool | φ p.1 '' (univ ×ˢ P p) ⊆ s}, φ p.1 '' (univ ×ˢ Q p)
  have hT : ∀ s, IsOpen s → IsOpen (T s) := fun s hs =>
    (hs.sdiff hK).union (isOpen_biUnion fun p _ => hQo p)
  have hside : ∀ p : ι × Bool,
      φ p.1 '' (univ ×ˢ P p) ⊆ u ∨ φ p.1 '' (univ ×ˢ P p) ⊆ v := fun p =>
    isPreconnected_iff_subset_of_disjoint.1 (hPpre p) u v hu hv ((hPX p).trans huv)
      (eq_empty_of_forall_notMem fun x hx => hno x (hPX p hx.1) hx.2.1 hx.2.2)
  have hcov : Y ⊆ T u ∪ T v := fun y hy => by
    by_cases hyQ : ∃ p : ι × Bool, y ∈ φ p.1 '' (univ ×ˢ Q p)
    · obtain ⟨p, hp⟩ := hyQ
      exact (hside p).imp (fun h' => .inr (mem_biUnion h' hp))
        fun h' => .inr (mem_biUnion h' hp)
    · have hyK : y ∉ K := fun hm => by
        obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hm
        rcases lt_trichotomy t 0 with h' | rfl | h'
        · exact hyQ ⟨(i, false), _, ⟨trivial, by simp [hQ]; constructor <;> linarith [ht.1]⟩, rfl⟩
        · exact hy (.inr (mem_iUnion.2 ⟨i, (z, 0), ⟨trivial, rfl⟩, rfl⟩))
        · exact hyQ ⟨(i, true), _, ⟨trivial, by simp [hQ]; constructor <;> linarith [ht.2]⟩, rfl⟩
      exact (huv ((hXY y hyK).2 hy)).imp (fun h' => .inl ⟨h', hyK⟩) fun h' => .inl ⟨h', hyK⟩
  have hmeet : ∀ s s', (∀ x ∈ X, x ∈ s → x ∈ s' → False) → (X ∩ s).Nonempty →
      (∀ p : ι × Bool, φ p.1 '' (univ ×ˢ P p) ⊆ s ∨ φ p.1 '' (univ ×ˢ P p) ⊆ s') →
      (Y ∩ T s).Nonempty := by
    rintro s s' hns ⟨x, hx, hxs⟩ hside'
    by_cases hxP : ∃ p : ι × Bool, x ∈ φ p.1 '' (univ ×ˢ P p)
    · obtain ⟨p, hp⟩ := hxP
      obtain ⟨q, hq⟩ := (hne p).1
      exact ⟨q, hQY p hq, .inr (mem_biUnion
        ((hside' p).resolve_right fun h' => hns x hx hxs (h' hp)) hq)⟩
    · have hxK : x ∉ K := fun hm => by
        obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hm
        rcases ht.2.lt_or_eq with h' | rfl
        · exact hxP ⟨(i, false), _, ⟨trivial, by simp [hP]; constructor <;> linarith [ht.1]⟩, rfl⟩
        · exact hx (.inr (mem_iUnion.2 ⟨i, (z, _), ⟨trivial, rfl⟩, rfl⟩))
      exact ⟨x, (hXY x hxK).1 hx, .inl ⟨hxs, hxK⟩⟩
  obtain ⟨y, hy, hyu, hyv⟩ := h (T u) (T v) (hT u hu) (hT v hv) hcov
    (hmeet u v hno hnu hside)
    (hmeet v u (fun x hx h₁ h₂ => hno x hx h₂ h₁) hnv fun p => (hside p).symm)
  rcases hyu with ⟨h₁, hK₁⟩ | h₁ <;> rcases hyv with ⟨h₂, hK₂⟩ | h₂
  · exact hno y ((hXY y hK₁).2 hy) h₁ h₂
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 h₂
    exact hno y ((hXY y hK₁).2 hy) h₁ (hp (hQP p ⟨hyp, hK₁⟩))
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 h₁
    exact hno y ((hXY y hK₂).2 hy) (hp (hQP p ⟨hyp, hK₂⟩)) h₂
  · obtain ⟨⟨i, b⟩, hp, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion₂.1 h₁
    obtain ⟨⟨j, b'⟩, hp', ⟨z', t'⟩, ⟨-, ht'⟩, he⟩ := mem_iUnion₂.1 h₂
    obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hdisj hji)
      ⟨_, ⟨trivial, hQI (j, b') ht'⟩, rfl⟩ ⟨_, ⟨trivial, hQI (i, b) ht⟩, he.symm⟩
    obtain rfl : t' = t := congrArg Prod.snd
      (hφi j ⟨trivial, hQI (j, b') ht'⟩ ⟨trivial, hQI (j, b) ht⟩ he)
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> simp [hQ] at ht ht' ⊢ <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    obtain ⟨x, hx⟩ := (hne (j, b)).2
    exact hno x (hPX (j, b) hx) (hp hx) (hp' hx)

/-- Band coordinates about two curves crossing once at their time zero: `band` about the first,
`side` about the second. -/
structure CrossingCoords (γ ρ : SimpleClosedCurve (𝓡 2) F) where
  /-- The width. -/
  width : ℝ
  /-- The side of the square on which they agree. -/
  window : ℝ
  /-- The band about the first curve. -/
  band : ℝ × ℝ → F
  /-- The band about the first curve on the circle. -/
  along : Circle × ℝ → F
  /-- The band about the second curve on the circle. -/
  side : Circle × ℝ → F
  /-- The time of the crossing on the first curve. -/
  time : ℝ
  window_pos : 0 < window
  window_le : window ≤ width ∧ window ≤ 1 / 4
  isBandOn : IsBandOn (EuclideanSpace ℝ (Fin 2)) band width
  band_core : ∀ x, band (x, 0) = γ (x + time)
  along_apply : ∀ x y, |y| < width → along (circlePoint x, y) = band (x, y)
  continuousOn_along : ContinuousOn along (univ ×ˢ Ioo (-width) width)
  continuousOn_side : ContinuousOn side (univ ×ˢ Ioo (-width) width)
  injOn_along : InjOn along (univ ×ˢ Ioo (-width) width)
  injOn_side : InjOn side (univ ×ˢ Ioo (-width) width)
  isOpen_side : ∀ a b, -width ≤ a → b ≤ width → IsOpen (side '' (univ ×ˢ Ioo a b))
  range_along : range (fun z => along (z, 0)) = γ.range
  range_side : range (fun z => side (z, 0)) = ρ.range
  meet : ∀ z z', side (z, 0) = along (z', 0) → z = 1 ∧ z' = 1
  agree : ∀ x y, |x| < window → |y| < window →
    side (circlePoint x, y) = along (circlePoint y, x)

variable [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band on a strip as an embedding of a circle times an interval. -/
theorem exists_circleBand {e : ℝ × ℝ → F} {w : ℝ}
    (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w) :
    ∃ g : Circle × ℝ → F, (∀ x y, |y| < w → g (circlePoint x, y) = e (x, y)) ∧
      ContinuousOn g (univ ×ˢ Ioo (-w) w) ∧ InjOn g (univ ×ˢ Ioo (-w) w) ∧
      ∀ a b, -w ≤ a → b ≤ w → IsOpen (g '' (univ ×ˢ Ioo a b)) := by
  obtain ⟨b, hb, hbe⟩ := he.isBand_squeezeLine.1.exists_isOpenEmbedding_circle
  set T : ℝ → ℝ := fun y => Real.tan (y * Real.pi / (2 * w))
  have hw := he.pos
  have harg : ∀ y ∈ Ioo (-w) w, y * Real.pi / (2 * w) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun y hy => by
    constructor
    · rw [lt_div_iff₀ (by linarith)]; nlinarith [Real.pi_pos, hy.1]
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos, hy.2]
  have hsq : ∀ y ∈ Ioo (-w) w, squeezeLine w (T y) = y := fun y hy =>
    squeezeLine_tan hw (abs_lt.2 hy)
  refine ⟨fun q => b (q.1, T q.2), fun x y hy => ?_, ?_, ?_, fun a a' ha ha' => ?_⟩
  · show b (circlePoint x, T y) = _
    rw [circlePoint, hbe, hsq y (abs_lt.1 hy)]
  · refine hb.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk ?_)
    exact (Real.continuousOn_tan_Ioo.comp (by fun_prop) harg).comp continuous_snd.continuousOn
      fun q hq => hq.2
  · intro p hp q hq h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hb.injective h)
    exact Prod.ext h1 (by rw [← hsq _ hp.2, ← hsq _ hq.2, h2])
  · have himg : (fun q : Circle × ℝ => b (q.1, T q.2)) '' (univ ×ˢ Ioo a a') =
        b '' {q | squeezeLine w q.2 ∈ Ioo a a'} := by
      ext p
      constructor
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        exact ⟨_, by rw [mem_ofPred_eq, hsq _ ⟨by linarith [hq.1], by linarith [hq.2]⟩]; exact hq,
          rfl⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(q.1, squeezeLine w q.2), ⟨trivial, hq⟩, congrArg b (Prod.ext rfl ?_)⟩
        exact (strictMono_squeezeLine hw).injective
          (hsq _ (abs_lt.1 (abs_squeezeLine_lt hw q.2)))
    rw [himg]
    exact hb.isOpenMap _ (isOpen_Ioo.preimage ((contDiff_squeezeLine w).continuous.comp
      continuous_snd))

/-- Two curves of an oriented surface crossing once transversely have coordinates. -/
theorem exists_crossingCoords (o : ManifoldOrientation (𝓡 2) F)
    {γ ρ : SimpleClosedCurve (𝓡 2) F} (ht : γ.IsTransverse ρ)
    (h1 : (γ.range ∩ ρ.range).ncard = 1) : Nonempty (CrossingCoords γ ρ) := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 h1
  obtain ⟨⟨t₀, ht₀⟩, s₀, hs₀⟩ : p ∈ γ.range ∩ ρ.range := by rw [hp]; exact mem_singleton p
  obtain ⟨γ', hγ', hγr, hγv⟩ := γ.exists_shift t₀
  obtain ⟨ρ', hρ', hρr, hρv⟩ := ρ.exists_shift s₀
  have h0 : ρ' 0 = γ' 0 := by rw [hρ', hγ', zero_add, zero_add, hs₀, ht₀]
  have htr : ρ'.IsTransverse γ' := fun s t h => by
    rw [hρv, hγv]
    exact ht.symm _ _ (by rw [← hρ', ← hγ']; exact h)
  have hone : ∀ s t, ρ' s = γ' t → (∃ k : ℤ, s = k) ∧ ∃ k : ℤ, t = k := fun s t h => by
    have hm : ρ' s ∈ γ.range ∩ ρ.range := ⟨hγr ▸ ⟨t, h.symm⟩, hρr ▸ ⟨s, rfl⟩⟩
    rw [hp, mem_singleton_iff] at hm
    obtain ⟨k, hk⟩ := ρ'.injective_mod 0 s (by rw [h0, hγ', zero_add, ht₀, hm])
    obtain ⟨l, hl⟩ := γ'.injective_mod 0 t (by rw [← h, hm, hγ', zero_add, ht₀])
    exact ⟨⟨k, by linarith⟩, l, by linarith⟩
  obtain ⟨e, w, hes, hfb, hcore, -⟩ :=
    exists_isFibredBand o h0 htr (fun s t h => (hone s t h).1) isOpen_univ (subset_univ _)
  obtain ⟨e', w', δ, hδ, hfb', hcore', -, hsw⟩ := exists_isFibredBand_swap o hes hfb hcore
    (fun s t h => (hone t s h.symm).2) isOpen_univ (subset_univ _)
  set W := min w w'
  have hW : 0 < W := lt_min hfb.band.pos hfb'.band.pos
  obtain ⟨g, hg, hgc, hgi, -⟩ := exists_circleBand (hfb.band.mono hW (min_le_left _ _))
  obtain ⟨G, hG, hGc, hGi, hGo⟩ := exists_circleBand (hfb'.band.mono hW (min_le_right _ _))
  have hz : |(0 : ℝ)| < W := by simpa using hW
  have hmin : 0 < min (min δ W) (1 / 4 : ℝ) := lt_min (lt_min hδ hW) (by norm_num)
  refine ⟨⟨W, min (min δ W) (1 / 4), e, g, G, t₀, hmin,
    ⟨(min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩,
    hfb.band.mono hW (min_le_left _ _), fun x => (hcore x).trans (hγ' x), hg, hgc, hGc, hgi, hGi,
    hGo, ?_, ?_, fun z z' h => ?_, fun x y hx hy => ?_⟩⟩
  · rw [← hγr, ← circlePoint_surjective.range_comp]
    exact congrArg range (funext fun x => (hg x 0 hz).trans (hcore x))
  · rw [← hρr, ← circlePoint_surjective.range_comp]
    exact congrArg range (funext fun x => (hG x 0 hz).trans (hcore' x))
  · obtain ⟨x, rfl⟩ := circlePoint_surjective z
    obtain ⟨x', rfl⟩ := circlePoint_surjective z'
    rw [hG x 0 hz, hg x' 0 hz, hcore', hcore] at h
    obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hone x x' h
    rw [← circlePoint_zero, circlePoint_eq_iff, circlePoint_eq_iff]
    exact ⟨⟨-k, by simp⟩, -l, by simp⟩
  · have hle : min (min δ W) (1 / 4 : ℝ) ≤ W := (min_le_left _ _).trans (min_le_right _ _)
    have hle' : min (min δ W) (1 / 4 : ℝ) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    rw [hG x y (hy.trans_le hle), hg y x (hx.trans_le hle)]
    exact hsw x y (hx.trans_le hle') (hy.trans_le hle')

end Canon.SurgeryDiagram
