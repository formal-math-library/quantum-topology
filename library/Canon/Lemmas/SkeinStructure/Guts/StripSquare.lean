/-
A strip of a cell as a square with vertical chords.
-/
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.SkeinStructure.Guts.ChordStrip
import Canon.Lemmas.Topology.ChordRescaling

/-!
# Strips with the chords inside them vertical

Some chords of a family cut a cell out of the disc, and every chord that meets the cell runs from
one arc of the rim to a second one.  The cell is then a square in which each of these chords is
vertical: those cutting the cell out are sides and the others are straightened inside.

## Main results

* `SkeinStructure.Guts.exists_square_verticals`: disjoint arcs across the square made vertical.
* `SkeinStructure.Guts.exists_strip_square`: the strip with all its chords vertical.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Numbers inside the unit interval in the order of others are their values under an increasing
function of the interval onto itself. -/
theorem exists_strictMono_interpolation {ι : Type*} (s : Finset ι) (β τ : ι → ℝ)
    (hβ : ∀ j ∈ s, β j ∈ Ioo (0 : ℝ) 1) (hτ : ∀ j ∈ s, τ j ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, β i = β j → i = j)
    (hord : ∀ i ∈ s, ∀ j ∈ s, β i < β j → τ i < τ j) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ f 1 = 1 ∧ StrictMonoOn f (Icc 0 1) ∧
      ∀ j ∈ s, f (β j) = τ j := by
  classical
  set S : Finset ℝ := insert 0 (insert 1 (s.image β)) with hS
  let v : ℝ → ℝ := fun t => if h : ∃ j ∈ s, β j = t then τ h.choose else t
  have hv : ∀ j ∈ s, v (β j) = τ j := fun j hj => by
    have h : ∃ i ∈ s, β i = β j := ⟨j, hj, rfl⟩
    simp only [v, dif_pos h, hinj _ h.choose_spec.1 j hj h.choose_spec.2]
  have hv0 : v 0 = 0 := dif_neg fun ⟨j, hj, h⟩ => (hβ j hj).1.ne' h
  have hv1 : v 1 = 1 := dif_neg fun ⟨j, hj, h⟩ => (hβ j hj).2.ne h
  have hcases : ∀ t ∈ S, t = 0 ∨ t = 1 ∨ ∃ i ∈ s, β i = t := fun t ht => by
    simpa [hS] using ht
  have hmono : StrictMonoOn v (S : Set ℝ) := by
    intro a ha b hb hab
    rcases hcases a ha with rfl | rfl | ⟨i, hi, rfl⟩
    · rw [hv0]
      rcases hcases b hb with rfl | rfl | ⟨j, hj, rfl⟩
      exacts [absurd hab (lt_irrefl _), hv1.symm ▸ zero_lt_one, (hv j hj).symm ▸ (hτ j hj).1]
    · rcases hcases b hb with rfl | rfl | ⟨j, hj, rfl⟩
      exacts [absurd hab zero_le_one.not_gt, absurd hab (lt_irrefl _),
        absurd hab (hβ j hj).2.le.not_gt]
    · rw [hv i hi]
      rcases hcases b hb with rfl | rfl | ⟨j, hj, rfl⟩
      exacts [absurd hab (hβ i hi).1.le.not_gt, hv1.symm ▸ (hτ i hi).2,
        (hv j hj).symm ▸ hord i hi j hj hab]
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
    ⟨S.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨0, by simp [hS]⟩)).symm⟩
  let P := S.orderEmbOfFin hm
  have hPS : ∀ k, P k ∈ S := fun k => Finset.orderEmbOfFin_mem _ _ _
  have hQ : StrictMono (v ∘ P) := fun a b hab => hmono (hPS a) (hPS b) (P.strictMono hab)
  have hex : ∀ t ∈ S, ∃ k, P k = t := fun t ht => by
    have : t ∈ range P := by rw [Finset.range_orderEmbOfFin]; exact ht
    exact this
  have hval : ∀ t ∈ S, Knots.interpolate P (v ∘ P) t = v t := fun t ht => by
    obtain ⟨k, rfl⟩ := hex t ht
    exact Knots.interpolate_apply P.strictMono k
  refine ⟨Knots.interpolate P (v ∘ P), Knots.continuous_interpolate _ _, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hval 0 (by simp [hS]), hv0]
  · rw [hval 1 (by simp [hS]), hv1]
  · refine (Knots.strictMonoOn_interpolate P.strictMono hQ).mono ?_
    obtain ⟨k, hk⟩ := hex 0 (by simp [hS])
    obtain ⟨l, hl⟩ := hex 1 (by simp [hS])
    exact Icc_subset_Icc ((P.strictMono.monotone (Fin.zero_le k)).trans hk.le)
      (hl.ge.trans (P.strictMono.monotone (Fin.le_last l)))
  · have hS' : β j ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem β hj))
    rw [hval _ hS', hv j hj]

/-- A homeomorphism that fixes all points off the interior of a set carries the set onto
itself. -/
theorem image_eq_of_fix_compl_interior {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) {A : Set X}
    (hg : ∀ z, z ∉ interior A → g z = z) : g '' A = A := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    by_cases h : z ∈ interior A
    · exact interior_subset (Jordan.mapsTo_of_fix_compl g hg h)
    · rwa [hg z h]
  · by_cases h : g.symm w ∈ interior A
    · exact ⟨_, interior_subset h, g.apply_symm_apply w⟩
    · exact ⟨w, hw, by rw [← (hg _ h).symm.trans (g.apply_symm_apply w)]; exact hg _ h⟩

/-- The open chord between points of the bottom and the top of the square is inside. -/
theorem openSegment_subset_interior_unitSquare {a c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    openSegment ℝ (⟨a, 0⟩ : ℂ) ⟨c, 1⟩ ⊆ interior Jordan.unitSquare := by
  rintro _ ⟨u, v, hu, hv, huv, rfl⟩
  rw [Jordan.interior_unitSquare]
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [ha.1, ha.2, hc.1, hc.2]

/-- **Disjoint arcs across the square are verticals.**  A parametrisation of the square fixes the
bottom and the two sides, keeps the top and the inside, and carries verticals onto the arcs. -/
theorem exists_square_verticals {ι : Type*} (s : Finset ι) (L : ι → Set ℂ) (β τ : ι → ℝ)
    (hβ : ∀ j ∈ s, β j ∈ Ioo (0 : ℝ) 1) (hτ : ∀ j ∈ s, τ j ∈ Ioo (0 : ℝ) 1)
    (hL : ∀ j ∈ s, Jordan.IsChordArc Jordan.unitSquare (L j) ⟨β j, 0⟩ ⟨τ j, 1⟩)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j)) :
    ∃ H : C(I × I, ℂ), Function.Injective H ∧ range H = Jordan.unitSquare ∧
      (∀ t : I, H (t, 0) = ⟨t, 0⟩) ∧ (∀ t, (H (t, 1)).im = 1) ∧
      (∀ t u : I, t = 0 ∨ t = 1 → H (t, u) = ⟨t, u⟩) ∧
      (∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → H (t, u) ∈ interior Jordan.unitSquare) ∧
      ∀ j ∈ s, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ L j = range fun u => H (t, u) := by
  classical
  have hinj : ∀ i ∈ s, ∀ j ∈ s, β i = β j → i = j := fun i hi j hj h => by
    by_contra hne
    exact disjoint_left.1 (hd i hi j hj hne) (hL i hi).isArc.left_mem
      (h ▸ (hL j hj).isArc.left_mem)
  obtain ⟨g, hg, hgL⟩ := Jordan.exists_homeomorph_straighten_chords s
    (fun j => (⟨β j, 0⟩ : ℂ)) (fun j => (⟨τ j, 1⟩ : ℂ)) L Jordan.convex_unitSquare
    (Jordan.isBounded_unitSquare.isCompact_closure.of_isClosed_subset Jordan.isClosed_unitSquare
      subset_closure) hL (fun i hi j hj hij z _ hz => disjoint_left.1 (hd i hi j hj hij) hz)
    (fun i hi j hj hij h => hij (hinj i hi j hj (by
      have : (⟨β i, 0⟩ : ℂ) ∈ ({⟨β j, 0⟩, ⟨τ j, 1⟩} : Set ℂ) := h.subset (Or.inl rfl)
      rcases this with he | he
      · exact congrArg Complex.re he
      · exact absurd (congrArg Complex.im he) zero_ne_one)))
  have hord : ∀ i ∈ s, ∀ j ∈ s, β i < β j → τ i < τ j := by
    intro i hi j hj hlt
    by_contra! hle
    have hne : i ≠ j := fun h => hlt.ne (h ▸ rfl)
    have hden : 0 < β j - β i + (τ i - τ j) := by linarith
    set u := (β j - β i) / (β j - β i + (τ i - τ j))
    have hu : u * (β j - β i + (τ i - τ j)) = β j - β i := div_mul_cancel₀ _ hden.ne'
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hden.le
    have hu1 : u ≤ 1 := (div_le_one hden).2 (by linarith)
    refine disjoint_left.1 (hd i hi j hj hne)
      ((hgL i hi).subset (mem_image_of_mem g
        (show (1 - u) • (⟨β i, 0⟩ : ℂ) + u • ⟨τ i, 1⟩ ∈ segment ℝ _ _ from
          ⟨1 - u, u, sub_nonneg.2 hu1, hu0, sub_add_cancel 1 u, rfl⟩))) ?_
    refine (hgL j hj).subset (mem_image_of_mem g
      ⟨1 - u, u, sub_nonneg.2 hu1, hu0, sub_add_cancel 1 u, ?_⟩)
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    linear_combination -hu
  obtain ⟨f, hf, hf0, hf1, hfm, hfβ⟩ := exists_strictMono_interpolation s β τ hβ hτ hinj hord
  have hfI : ∀ t : I, f t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨hf0 ▸ hfm.monotoneOn (left_mem_Icc.2 zero_le_one) t.2 t.2.1,
      hf1 ▸ hfm.monotoneOn t.2 (right_mem_Icc.2 zero_le_one) t.2.2⟩
  have hfIoo : ∀ t : I, t ≠ 0 → t ≠ 1 → f t ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 =>
    ⟨hf0 ▸ hfm (left_mem_Icc.2 zero_le_one) t.2 (unitInterval.pos_iff_ne_zero.2 h0),
      hf1 ▸ hfm t.2 (right_mem_Icc.2 zero_le_one) (unitInterval.lt_one_iff_ne_one.2 h1)⟩
  obtain ⟨V, hV⟩ : ∃ V : C(I × I, ℂ), ∀ t u : I,
      V (t, u) = ⟨(1 - (u : ℝ)) * t + u * f t, u⟩ :=
    ⟨⟨fun p => ⟨(1 - (p.2 : ℝ)) * p.1 + p.2 * f p.1, p.2⟩,
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun p : I × I => ((1 - (p.2 : ℝ)) * p.1 + p.2 * f p.1, (p.2 : ℝ))) (by fun_prop)⟩,
      fun _ _ => rfl⟩
  have hside : ∀ t u : I, t = 0 ∨ t = 1 → V (t, u) = ⟨t, u⟩ := by
    rintro t u (rfl | rfl) <;> simp [hV, hf0, hf1]
  have hVinj : Function.Injective V := by
    rintro ⟨t, u⟩ ⟨t', u'⟩ h
    rw [hV, hV] at h
    obtain rfl : u = u' := Subtype.ext (congrArg Complex.im h)
    refine Prod.ext ?_ rfl
    have h1 : (1 - (u : ℝ)) * t + u * f t = (1 - (u : ℝ)) * t' + u * f t' :=
      congrArg Complex.re h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
    · have hlt' := hfm (Subtype.prop _) (Subtype.prop _) hlt
      have hlt'' := Subtype.coe_lt_coe.2 hlt
      rcases (u.2.1).eq_or_lt with h0 | h0
      · rw [← h0] at h1; linarith
      · nlinarith [mul_pos h0 (sub_pos.2 hlt'), mul_nonneg (sub_nonneg.2 u.2.2)
          (sub_nonneg.2 hlt''.le)]
  have hVrange : range V = Jordan.unitSquare := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨t, u⟩, rfl⟩
      rw [hV]
      refine ⟨?_, ?_, u.2.1, u.2.2⟩ <;> simp only <;>
        nlinarith [t.2.1, t.2.2, u.2.1, u.2.2, (hfI t).1, (hfI t).2]
    · obtain ⟨h1, h2, h3, h4⟩ := hw
      obtain ⟨t, ht, hte⟩ : w.re ∈ (fun t : ℝ => (1 - w.im) * t + w.im * f t) '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one (by fun_prop) ⟨by simpa [hf0] using h1,
          by simpa [hf1] using h2⟩
      exact ⟨(⟨t, ht⟩, ⟨w.im, h3, h4⟩), (hV _ _).trans (Complex.ext hte rfl)⟩
  have hbot : ∀ t : I, V (t, 0) = ⟨t, 0⟩ := fun t => by simp [hV]
  have hfix : ∀ p : I × I, (V p).im = 0 ∨ (V p).im = 1 ∨ (V p).re = 0 ∨ (V p).re = 1 →
      g (V p) = V p := fun p h => hg _ fun hi => by
    rw [Jordan.interior_unitSquare] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hi
    rcases h with h | h | h | h <;> linarith
  refine ⟨(⟨g, g.continuous⟩ : C(ℂ, ℂ)).comp V, g.injective.comp hVinj, ?_, fun t => ?_,
    fun t => ?_, fun t u h => ?_, fun t u ht0 ht1 hu0 hu1 => ?_, fun j hj => ?_⟩
  · rw [ContinuousMap.coe_comp, range_comp, hVrange]
    exact image_eq_of_fix_compl_interior g hg
  · show g (V (t, 0)) = _
    rw [hfix _ (Or.inl (by simp [hV])), hbot]
  · show (g (V (t, 1))).im = 1
    rw [hfix _ (Or.inr (Or.inl (by simp [hV]))), hV]
    simp
  · show g (V (t, u)) = _
    rw [hfix _ ?_, hside t u h]
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp [hV, hf0])))
    · exact Or.inr (Or.inr (Or.inr (by simp [hV, hf1])))
  · show g (V (t, u)) ∈ _
    refine Jordan.mapsTo_of_fix_compl g hg ?_
    rw [Jordan.interior_unitSquare, hV]
    obtain ⟨hlo, hhi⟩ := hfIoo t ht0 ht1
    have h0t : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht0
    have ht1' : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 ht1
    refine ⟨?_, ?_, unitInterval.pos_iff_ne_zero.2 hu0, unitInterval.lt_one_iff_ne_one.2 hu1⟩ <;>
      simp only <;>
      nlinarith [mul_pos (show (0 : ℝ) < u from unitInterval.pos_iff_ne_zero.2 hu0) hlo,
        mul_pos (show (0 : ℝ) < u from unitInterval.pos_iff_ne_zero.2 hu0) (sub_pos.2 hhi),
        mul_pos (sub_pos.2 (show (u : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 hu1)) h0t,
        mul_pos (sub_pos.2 (show (u : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 hu1))
          (sub_pos.2 ht1')]
  · refine ⟨⟨β j, Ioo_subset_Icc_self (hβ j hj)⟩, fun h => (hβ j hj).1.ne' (congrArg Subtype.val h),
      fun h => (hβ j hj).2.ne (congrArg Subtype.val h), ?_⟩
    rw [← hgL j hj, segment_eq_image]
    ext z
    simp only [mem_image, mem_range, exists_exists_and_eq_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, hu⟩, ?_⟩
      show g (V _) = g _
      congr 1
      refine Complex.ext ?_ ?_ <;> simp [hV, hfβ j hj]
    · rintro ⟨u, rfl⟩
      refine ⟨u, u.2, ?_⟩
      show g _ = g (V _)
      congr 1
      refine Complex.ext ?_ ?_ <;> simp [hV, hfβ j hj]

variable {ι : Type*} {p q : ι → ℂ} {x : ℂ}

/-- A chord missing the chords of a cell that meets the cell lies in it. -/
theorem segment_subset_chordCell {p' q' : ι → ℂ} (hp : ∀ l, ‖p' l‖ = 1) (hq : ∀ l, ‖q' l‖ = 1)
    (hpq : ∀ l, p' l ≠ q' l) (hx0 : ∀ l, chordMap (p' l) (q' l) x ≠ 0) {a c : ℂ} (ha : ‖a‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ∀ l, Disjoint (segment ℝ (p' l) (q' l)) (segment ℝ a c)) {z : ℂ}
    (hz : z ∈ segment ℝ a c) (hzK : z ∈ chordCell p' q' x) :
    segment ℝ a c ⊆ chordCell p' q' x := by
  have hball : segment ℝ a c ⊆ closedBall (0 : ℂ) 1 := (convex_closedBall 0 1).segment_subset
    (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hc)
  refine fun w hw => ⟨hball hw, fun l => ?_⟩
  by_contra! h
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ segment ℝ a c,
      chordMap (p' l) (q' l) x * chordMap (p' l) (q' l) v = 0 :=
    (convex_segment a c).isPreconnected.intermediate_value₂ hw hz
      (continuous_const.mul (continuous_chordMap _ _)).continuousOn continuousOn_const h.le
      (hzK.2 l)
  exact disjoint_left.1 (hd l) ((setOf_chordMap_eq_zero (hp l) (hq l) (hpq l)).subset
    ⟨hball hv, (mul_eq_zero.1 hv0).resolve_left (hx0 l)⟩) hv

/-- **A strip as a square with vertical chords.**  The chords of `J` cut a cell out of the disc,
and each chord that meets it runs between the arcs over `[A0, A1]` and `[B0, B1]`.  The cell is a
square whose bottom and top lie in the two arcs, each such chord being a vertical, a side exactly
when it is in `J`. -/
theorem exists_strip_square [Finite ι] (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, ‖q j‖ = 1)
    (hpq : ∀ j, p j ≠ q j)
    (hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))
    (J : Set ι) (hx : ‖x‖ < 1) (hx0 : ∀ j ∈ J, chordMap (p j) (q j) x ≠ 0)
    {A0 A1 B0 B1 : ℝ} (h0 : A0 < A1) (h1 : A1 < B0) (h2 : B0 < B1) (h3 : B1 < A0 + 2 * π)
    (hend : ∀ j, (∃ w ∈ chordCell (fun i : J => p i) (fun i : J => q i) x,
        chordMap (p j) (q j) w = 0 ∧ ‖w‖ ≤ 1) →
      ∃ a ∈ Ioo A0 A1, ∃ b ∈ Ioo B0 B1,
        (p j = Circle.exp a ∧ q j = Circle.exp b) ∨ (q j = Circle.exp a ∧ p j = Circle.exp b)) :
    ∃ G : C(I × I, ℂ), Function.Injective G ∧
      range G = chordCell (fun i : J => p i) (fun i : J => q i) x ∧
      (∀ s, (∃ c ∈ Icc A0 A1, G (s, 0) = Circle.exp c) ∧
        ∃ c ∈ Icc B0 B1, G (s, 1) = Circle.exp c) ∧
      (∀ s u, u ≠ 0 → u ≠ 1 → ∀ c ∈ Icc A0 A1 ∪ Icc B0 B1, G (s, u) ≠ Circle.exp c) ∧
      (∀ s u, s ≠ 0 → s ≠ 1 → (∀ j ∈ J, chordMap (p j) (q j) (G (s, u)) ≠ 0) ∧
        (u ≠ 0 → u ≠ 1 → ‖G (s, u)‖ < 1)) ∧
      (∀ j, (∃ s u, G (s, u) ∈ segment ℝ (p j) (q j)) →
        ∃ s : I, (j ∈ J ↔ s = 0 ∨ s = 1) ∧ segment ℝ (p j) (q j) = range fun u => G (s, u)) ∧
      ((∃ j ∈ J, ∀ u : I, G (0, u) = AffineMap.lineMap (p j) (q j) (u : ℝ)) ∨
        (∃ j ∈ J, ∀ u : I, G (0, u) = AffineMap.lineMap (q j) (p j) (u : ℝ)) ∨
        ∀ u : I, G (0, u) = Circle.exp (AffineMap.lineMap A0 (B1 - 2 * π) (u : ℝ))) ∧
      ((∃ j ∈ J, ∀ u : I, G (1, u) = AffineMap.lineMap (p j) (q j) (u : ℝ)) ∨
        (∃ j ∈ J, ∀ u : I, G (1, u) = AffineMap.lineMap (q j) (p j) (u : ℝ)) ∨
        ∀ u : I, G (1, u) = Circle.exp (AffineMap.lineMap A1 B0 (u : ℝ))) := by
  classical
  have := Fintype.ofFinite ι
  -- the chords of the cell directed from the first arc
  let fwd : J → Prop := fun i => ∃ a ∈ Ioo A0 A1, p i = Circle.exp a
  let P : J → ℂ := fun i => if fwd i then p i else q i
  let Q : J → ℂ := fun i => if fwd i then q i else p i
  have hPQ : ∀ i, P i = p i ∧ Q i = q i ∨ P i = q i ∧ Q i = p i := fun i => by
    by_cases h : fwd i
    · exact Or.inl ⟨if_pos h, if_pos h⟩
    · exact Or.inr ⟨if_neg h, if_neg h⟩
  have hseg : ∀ i, segment ℝ (P i) (Q i) = segment ℝ (p i) (q i) := fun i => by
    rcases hPQ i with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact segment_symm ℝ _ _
  have hzero : ∀ i z, chordMap (P i) (Q i) z = 0 ↔ chordMap (p i) (q i) z = 0 := fun i z => by
    rcases hPQ i with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    rw [chordMap_swap (p i) (q i), neg_eq_zero]
  have hK : chordCell (fun i : J => p i) (fun i : J => q i) x = chordCell P Q x :=
    (chordCell_congr hPQ).symm
  rw [hK] at hend ⊢
  have hPn : ∀ i, ‖P i‖ = 1 := fun i => by
    rcases hPQ i with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> first | exact hp _ | exact hq _
  have hQn : ∀ i, ‖Q i‖ = 1 := fun i => by
    rcases hPQ i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> first | exact hp _ | exact hq _
  have hPQne : ∀ i, P i ≠ Q i := fun i => by
    rcases hPQ i with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;>
      first | exact hpq _ | exact (hpq _).symm
  have hx0' : ∀ i : J, chordMap (P i) (Q i) x ≠ 0 := fun i h => hx0 i i.2 ((hzero i x).1 h)
  have hends : ∀ i : J, (∃ w ∈ chordCell P Q x, chordMap (P i) (Q i) w = 0) →
      ∃ a ∈ Ioo A0 A1, ∃ b ∈ Ioo B0 B1, P i = Circle.exp a ∧ Q i = Circle.exp b := by
    rintro i ⟨w, hw, hw0⟩
    obtain ⟨a, ha, b, hb, h⟩ :=
      hend i ⟨w, hw, (hzero i w).1 hw0, mem_closedBall_zero_iff.1 hw.1⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hf : fwd i := ⟨a, ha, h⟩
      exact ⟨(if_pos hf).trans h, (if_pos hf).trans h'⟩
    · have hf : ¬ fwd i := fun ⟨c, hc, hc'⟩ => by
        have := eq_of_coe_exp_eq (h'.symm.trans hc') (by linarith [hb.2, hc.1])
          (by linarith [hb.1, hc.2])
        linarith [hb.1, hc.2]
      exact ⟨(if_neg hf).trans h, (if_neg hf).trans h'⟩
  obtain ⟨G, a0, a1, b0, b1, hG, ⟨oA0, oa, oA1⟩, ⟨oB0, ob, oB1⟩, hbt, hmid, hin, hl, hr, hside⟩ :=
    exists_homeomorph_strip hPn hQn hPQne
      (fun i i' h => by simpa only [hseg] using hd fun e => h (Subtype.ext e))
      hx hx0' h0 h1 h2 h3 hends
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbotc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc A0 A1, G ⟨s, 0⟩ = Circle.exp c := fun s hs =>
    ⟨_, Icc_subset_Icc oA0 oA1 (lineMap_mem_Icc oa.le hs), (hbt s hs).1⟩
  have htopc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc B0 B1, G ⟨s, 1⟩ = Circle.exp c := fun s hs => by
    refine ⟨_, Icc_subset_Icc oB0 oB1 ?_, (hbt s hs).2⟩
    rw [← AffineMap.lineMap_apply_one_sub]
    exact lineMap_mem_Icc ob.le ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcell : ∀ w ∈ Jordan.unitSquare, G w ∈ chordCell P Q x := fun w hw =>
    hG.subset (mem_image_of_mem G hw)
  -- the chords through the cell
  let M : Finset ι := Finset.univ.filter fun j =>
    j ∉ J ∧ (segment ℝ (p j) (q j) ∩ chordCell P Q x).Nonempty
  have hM : ∀ j, j ∈ M ↔ j ∉ J ∧ (segment ℝ (p j) (q j) ∩ chordCell P Q x).Nonempty :=
    fun j => by simp [M]
  have hdir : ∀ j ∈ M, ∃ a ∈ Ioo A0 A1, ∃ b ∈ Ioo B0 B1,
      segment ℝ (p j) (q j) = segment ℝ (Circle.exp a : ℂ) (Circle.exp b) := by
    intro j hj
    obtain ⟨w, hw, hwK⟩ := ((hM j).1 hj).2
    obtain ⟨a, ha, b, hb, h⟩ := hend j ⟨w, hwK,
      ((setOf_chordMap_eq_zero (hp j) (hq j) (hpq j)).symm.subset hw).2,
      mem_closedBall_zero_iff.1 hwK.1⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    exact segment_symm ℝ _ _
  choose! α hα γ hγ hαγ using hdir
  have hαγne : ∀ j ∈ M, (Circle.exp (α j) : ℂ) ≠ Circle.exp (γ j) := fun j hj h => by
    have := eq_of_coe_exp_eq h (by linarith [(hα j hj).2, (hγ j hj).1])
      (by linarith [(hα j hj).1, (hγ j hj).2])
    linarith [(hα j hj).2, (hγ j hj).1]
  have hrim : ∀ j ∈ M, ∀ z ∈ segment ℝ (Circle.exp (α j) : ℂ) (Circle.exp (γ j)), ‖z‖ = 1 →
      z = Circle.exp (α j) ∨ z = Circle.exp (γ j) := by
    intro j hj z hz hn
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp
    rcases hu.2.eq_or_lt with rfl | hu1
    · simp
    · exact absurd hn (norm_lineMap_lt (Circle.norm_coe _) (Circle.norm_coe _) (hαγne j hj)
        ⟨hu0, hu1⟩).ne
  let L : ι → Set ℂ := fun j => G.symm '' segment ℝ (Circle.exp (α j) : ℂ) (Circle.exp (γ j))
  have hLsq : ∀ j ∈ M, L j ⊆ Jordan.unitSquare := by
    rintro j hj _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwK⟩ := ((hM j).1 hj).2
    have : z ∈ chordCell P Q x := segment_subset_chordCell hPn hQn hPQne hx0' (hp j).le (hq j).le
      (fun i => hseg i ▸ hd fun e : (i : ι) = j => ((hM j).1 hj).1 (e ▸ i.2)) hw hwK
      (hαγ j hj ▸ hz)
    obtain ⟨v, hv, rfl⟩ := hG.symm.subset this
    rwa [G.symm_apply_apply]
  -- they miss the sides
  have hre : ∀ j ∈ M, ∀ w ∈ L j, 0 < w.re ∧ w.re < 1 := by
    intro j hj w hw
    have hsq := hLsq j hj hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hJ : ∀ i : J, z ∉ segment ℝ (P i) (Q i) := fun i h =>
      disjoint_left.1 (hd fun e : (i : ι) = j => ((hM j).1 hj).1 (e ▸ i.2)) (hseg i ▸ h)
        (hαγ j hj ▸ hz)
    have hgap : ∀ c : ℝ, (c ∈ Icc (B1 - 2 * π) A0 ∨ c ∈ Icc A1 B0) → z ≠ Circle.exp c := by
      rintro c hc rfl
      have ha := hα j hj
      have hb := hγ j hj
      rcases hrim j hj _ hz (Circle.norm_coe _) with h | h
      · have := eq_of_coe_exp_eq h (by rcases hc with hc | hc <;> linarith [hc.2, ha.1])
          (by rcases hc with hc | hc <;> linarith [hc.1, ha.2])
        rcases hc with hc | hc <;> linarith [hc.1, hc.2, ha.1, ha.2]
      · rcases hc with hc | hc
        · have := eq_of_coe_exp_eq (h.trans (by rw [Circle.exp_sub_two_pi]) :
            (Circle.exp c : ℂ) = Circle.exp (γ j - 2 * π)) (by linarith [hc.2, hb.1])
            (by linarith [hc.1, hb.2])
          linarith [hc.1, hb.2]
        · have := eq_of_coe_exp_eq h (by linarith [hc.2, hb.1]) (by linarith [hc.1, hb.2])
          linarith [hc.2, hb.1]
    have him : (G.symm z).im ∈ Icc (0 : ℝ) 1 := ⟨hsq.2.2.1, hsq.2.2.2⟩
    refine ⟨hsq.1.lt_of_ne fun h => ?_, hsq.2.1.lt_of_ne fun h => ?_⟩
    · have e : G ⟨0, (G.symm z).im⟩ = z :=
        (congrArg G (Complex.ext (z := ⟨0, (G.symm z).im⟩) (w := G.symm z) h rfl)).trans
          (G.apply_symm_apply z)
      rcases hl with ⟨i, hi⟩ | hi <;> rw [hi _ him] at e
      · exact hJ i (by rw [← e, segment_eq_image_lineMap]; exact mem_image_of_mem _ him)
      · refine hgap _ (Or.inl ?_) e.symm
        rw [← AffineMap.lineMap_apply_one_sub]
        exact lineMap_mem_Icc (by linarith) ⟨by linarith [him.2], by linarith [him.1]⟩
    · have e : G ⟨1, (G.symm z).im⟩ = z :=
        (congrArg G (Complex.ext (z := ⟨1, (G.symm z).im⟩) (w := G.symm z) h.symm rfl)).trans
          (G.apply_symm_apply z)
      rcases hr with ⟨i, hi⟩ | hi <;> rw [hi _ him] at e
      · exact hJ i (by rw [← e, segment_eq_image_lineMap]; exact mem_image_of_mem _ him)
      · exact hgap _ (Or.inr (lineMap_mem_Icc h1.le him)) e.symm
  have hint : ∀ w ∈ Jordan.unitSquare, ‖G w‖ < 1 → w.im ≠ 0 ∧ w.im ≠ 1 := by
    rintro w ⟨h1, h2, -, -⟩ hn
    constructor <;> intro h
    · obtain ⟨c, -, hc⟩ := hbotc w.re ⟨h1, h2⟩
      rw [show w = ⟨w.re, 0⟩ from Complex.ext rfl h, hc, Circle.norm_coe] at hn
      exact lt_irrefl _ hn
    · obtain ⟨c, -, hc⟩ := htopc w.re ⟨h1, h2⟩
      rw [show w = ⟨w.re, 1⟩ from Complex.ext rfl h, hc, Circle.norm_coe] at hn
      exact lt_irrefl _ hn
  have hbotend : ∀ j ∈ M, (G.symm (Circle.exp (α j))).im = 0 ∧
      (G.symm (Circle.exp (γ j))).im = 1 := by
    intro j hj
    have key : ∀ c ∈ Icc A0 A1 ∪ Icc B0 B1, ∀ w ∈ Jordan.unitSquare, G w = Circle.exp c →
        w.im = 0 ∧ (∃ d ∈ Icc A0 A1, G w = Circle.exp d) ∨
          w.im = 1 ∧ ∃ d ∈ Icc B0 B1, G w = Circle.exp d := by
      rintro c hc w ⟨h1, h2, h3, h4⟩ hw
      rcases h3.eq_or_lt with h | h
      · exact Or.inl ⟨h.symm, (congrArg G (show w = ⟨w.re, 0⟩ from Complex.ext rfl h.symm)).symm ▸
          hbotc w.re ⟨h1, h2⟩⟩
      rcases h4.eq_or_lt with h' | h'
      · exact Or.inr ⟨h', (congrArg G (show w = ⟨w.re, 1⟩ from Complex.ext rfl h')).symm ▸
          htopc w.re ⟨h1, h2⟩⟩
      · exact absurd hw (hmid w.re ⟨h1, h2⟩ w.im ⟨h, h'⟩ c hc)
    have ha := hα j hj
    have hb := hγ j hj
    constructor
    · rcases key (α j) (Or.inl (Ioo_subset_Icc_self ha)) _
        (hLsq j hj (mem_image_of_mem G.symm (left_mem_segment ℝ _ _))) (G.apply_symm_apply _) with
        h | ⟨-, d, hd', he⟩
      · exact h.1
      · rw [G.apply_symm_apply] at he
        have := eq_of_coe_exp_eq he (by linarith [ha.2, hd'.1]) (by linarith [ha.1, hd'.2])
        linarith [ha.2, hd'.1]
    · rcases key (γ j) (Or.inr (Ioo_subset_Icc_self hb)) _
        (hLsq j hj (mem_image_of_mem G.symm (right_mem_segment ℝ _ _))) (G.apply_symm_apply _) with
        ⟨-, d, hd', he⟩ | h
      · rw [G.apply_symm_apply] at he
        have := eq_of_coe_exp_eq he (by linarith [hb.2, hd'.1]) (by linarith [hb.1, hd'.2])
        linarith [hb.1, hd'.2]
      · exact h.1
  obtain ⟨H, hHi, hHrange, hHbot, hHtop, hHside, hHint, hHv⟩ := exists_square_verticals M L
    (fun j => (G.symm (Circle.exp (α j))).re) (fun j => (G.symm (Circle.exp (γ j))).re)
    (fun j hj => hre j hj _ (mem_image_of_mem G.symm (left_mem_segment ℝ _ _)))
    (fun j hj => hre j hj _ (mem_image_of_mem G.symm (right_mem_segment ℝ _ _)))
    (fun j hj => by
      have e0 : (⟨(G.symm (Circle.exp (α j))).re, 0⟩ : ℂ) = G.symm (Circle.exp (α j)) :=
        Complex.ext rfl (hbotend j hj).1.symm
      have e1 : (⟨(G.symm (Circle.exp (γ j))).re, 1⟩ : ℂ) = G.symm (Circle.exp (γ j)) :=
        Complex.ext rfl (hbotend j hj).2.symm
      refine ⟨?_, e0.symm ▸ hLsq j hj ⟨_, left_mem_segment ℝ _ _, rfl⟩,
        e1.symm ▸ hLsq j hj ⟨_, right_mem_segment ℝ _ _, rfl⟩, ?_, ?_, ?_,
        openSegment_subset_interior_unitSquare
          (hre j hj _ (mem_image_of_mem G.symm (left_mem_segment ℝ _ _)))
          (hre j hj _ (mem_image_of_mem G.symm (right_mem_segment ℝ _ _)))⟩
      · rw [e0, e1]
        exact (Jordan.isArc_segment (hαγne j hj)).image G.symm.continuous.continuousOn
          G.symm.injective.injOn
      · simp [Jordan.interior_unitSquare]
      · simp [Jordan.interior_unitSquare]
      · intro w hw
        obtain ⟨hlo, hhi⟩ := hre j hj w hw
        obtain ⟨z, hz, rfl⟩ := hw
        rw [e0, e1]
        by_cases hn : ‖z‖ = 1
        · exact Or.inr ((hrim j hj z hz hn).imp (congrArg G.symm) (congrArg G.symm))
        · have hzn : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1
            ((convex_closedBall 0 1).segment_subset (by simp) (by simp) hz)) hn
          have hsq := hLsq j hj (mem_image_of_mem _ hz)
          obtain ⟨hi0, hi1⟩ := hint _ hsq (by rwa [G.apply_symm_apply])
          rw [Jordan.interior_unitSquare]
          exact Or.inl ⟨hlo, hhi, hsq.2.2.1.lt_of_ne' hi0, hsq.2.2.2.lt_of_ne hi1⟩)
    (fun i hi j hj hij => by
      refine disjoint_image_of_injective G.symm.injective ?_
      rw [← hαγ i hi, ← hαγ j hj]
      exact hd hij)
  -- the square
  have hHimg : ∀ s u : I, u ≠ 0 → u ≠ 1 → 0 < (H (s, u)).im ∧ (H (s, u)).im < 1 := by
    intro s u hu0 hu1
    by_cases hs : s = 0 ∨ s = 1
    · rw [hHside s u hs]
      exact ⟨unitInterval.pos_iff_ne_zero.2 hu0, unitInterval.lt_one_iff_ne_one.2 hu1⟩
    · rw [not_or] at hs
      exact ((Jordan.interior_unitSquare.subset (hHint s u hs.1 hs.2 hu0 hu1)).2.2)
  have hHin : ∀ s u : I, s ≠ 0 → s ≠ 1 → 0 < (H (s, u)).re ∧ (H (s, u)).re < 1 := by
    intro s u hs0 hs1
    have hH := hHrange.subset (mem_range_self (s, u))
    refine ⟨hH.1.lt_of_ne fun h => ?_, hH.2.1.lt_of_ne fun h => ?_⟩
    · exact hs0 (congrArg Prod.fst (hHi (a₁ := (s, u)) (a₂ := (0, ⟨_, hH.2.2⟩))
        (by rw [hHside 0 _ (Or.inl rfl)]; exact Complex.ext h.symm rfl)))
    · exact hs1 (congrArg Prod.fst (hHi (a₁ := (s, u)) (a₂ := (1, ⟨_, hH.2.2⟩))
        (by rw [hHside 1 _ (Or.inr rfl)]; exact Complex.ext h rfl)))
  refine ⟨(⟨G, G.continuous⟩ : C(ℂ, ℂ)).comp H, G.injective.comp hHi, ?_, fun s => ⟨?_, ?_⟩,
    fun s u hu0 hu1 c hc => ?_, fun s u hs0 hs1 => ⟨fun j hj => ?_, fun hu0 hu1 => ?_⟩,
    fun j ⟨s, u, hj⟩ => ?_, ?_, ?_⟩
  · rw [ContinuousMap.coe_comp, range_comp, hHrange]
    exact hG
  · obtain ⟨c, hc, he⟩ := hbotc s s.2
    exact ⟨c, hc, (congrArg G (hHbot s)).trans he⟩
  · have hH := hHrange.subset (mem_range_self (s, (1 : I)))
    obtain ⟨c, hc, he⟩ := htopc (H (s, 1)).re ⟨hH.1, hH.2.1⟩
    exact ⟨c, hc, (congrArg G
      (Complex.ext (z := H (s, 1)) (w := ⟨(H (s, 1)).re, 1⟩) rfl (hHtop s))).trans he⟩
  · have hH := hHrange.subset (mem_range_self (s, u))
    exact hmid (H (s, u)).re ⟨hH.1, hH.2.1⟩ _ (hHimg s u hu0 hu1) c hc
  · have hH := hHrange.subset (mem_range_self (s, u))
    exact fun h => hin (H (s, u)).re (hHin s u hs0 hs1) _ hH.2.2 ⟨j, hj⟩ ((hzero ⟨j, hj⟩ _).2 h)
  · have h : G (H (s, u)) ∈ interior (chordCell P Q x) := by
      rw [← hG, ← G.image_interior]
      exact mem_image_of_mem _ (hHint s u hs0 hs1 hu0 hu1)
    exact mem_ball_zero_iff.1 ((interior_closedBall (0 : ℂ) one_ne_zero).subset
      (interior_mono inter_subset_left h))
  · have hcw : G (H (s, u)) ∈ chordCell P Q x := hcell _ (hHrange.subset (mem_range_self _))
    by_cases hjJ : j ∈ J
    · obtain ⟨t, ht, he⟩ := hside ⟨j, hjJ⟩ ⟨_, hcw, (hzero ⟨j, hjJ⟩ _).2
        ((setOf_chordMap_eq_zero (hp j) (hq j) (hpq j)).symm.subset hj).2⟩
      obtain ⟨t', rfl, ht'⟩ : ∃ t' : I, (t' : ℝ) = t ∧ (t' = 0 ∨ t' = 1) := by
        rcases ht with rfl | rfl
        exacts [⟨0, rfl, Or.inl rfl⟩, ⟨1, rfl, Or.inr rfl⟩]
      refine ⟨t', iff_of_true hjJ ht', ?_⟩
      rw [← hseg ⟨j, hjJ⟩, segment_eq_image_lineMap]
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, (congrArg G (hHside t' ⟨v, hv⟩ ht')).trans (he v hv)⟩
      · rintro ⟨v, rfl⟩
        exact ⟨v, v.2, ((congrArg G (hHside t' v ht')).trans (he v v.2)).symm⟩
    · have hjM : j ∈ M := (hM j).2 ⟨hjJ, _, hj, hcw⟩
      obtain ⟨t, ht0, ht1, he⟩ := hHv j hjM
      refine ⟨t, iff_of_false hjJ (not_or.2 ⟨ht0, ht1⟩), ?_⟩
      rw [hαγ j hjM, ← G.image_symm_image (segment ℝ _ _)]
      show G '' L j = _
      rw [he, ← range_comp]
      rfl
  · have e : ∀ u : I, G (H (0, u)) = G ⟨(0 : ℝ), u⟩ := fun u =>
      congrArg G (hHside 0 u (Or.inl rfl))
    rcases hl with ⟨i, hi⟩ | hi
    · rcases hPQ i with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨i, i.2, fun u => (e u).trans ((hi u u.2).trans (by rw [e1, e2]))⟩
      · exact Or.inr (Or.inl ⟨i, i.2, fun u => (e u).trans ((hi u u.2).trans (by rw [e1, e2]))⟩)
    · exact Or.inr (Or.inr fun u => (e u).trans (hi u u.2))
  · have e : ∀ u : I, G (H (1, u)) = G ⟨(1 : ℝ), u⟩ := fun u =>
      congrArg G (hHside 1 u (Or.inr rfl))
    rcases hr with ⟨i, hi⟩ | hi
    · rcases hPQ i with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨i, i.2, fun u => (e u).trans ((hi u u.2).trans (by rw [e1, e2]))⟩
      · exact Or.inr (Or.inl ⟨i, i.2, fun u => (e u).trans ((hi u u.2).trans (by rw [e1, e2]))⟩)
    · exact Or.inr (Or.inr fun u => (e u).trans (hi u u.2))

end SkeinStructure.Guts

end
