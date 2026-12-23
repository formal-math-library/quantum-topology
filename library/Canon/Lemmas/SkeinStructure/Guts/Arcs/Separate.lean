/-
Balanced blocks changed so that a block with two pairs has separating marked angles.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Step

/-!
# Making marked angles separate

A block of balanced blocks with two pairs that are not kept is cut from a marked angle to just
after an arc whose partner comes later, some arc of another pair coming earlier, and glued along
the pair of that arc.  The marked angle is then twice on the rim, and one copy has the chord on
one side and the earlier arc on the other.

## Main results

* `SkeinStructure.Guts.Blocks.exists_separates`: balanced blocks with separating marked angles.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- A share of the interior is in the interior. -/
theorem sideShare_mem_Ioo (fl o : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    sideShare fl o x ∈ Ioo (0 : ℝ) 1 := by
  unfold sideShare
  split
  · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact hx

/-- The points on the two sides of an angle go to the two sides of the image angle and of an
angle in the other half turn. -/
theorem subset_sides_of_share (fl o : Bool) {c d u y : ℝ} (hu : u ∈ Ioo c d)
    (hy : y ∈ Ioo (0 : ℝ) 1) {S T : Set (closedBall (0 : ℂ) 1)}
    (hS : S ⊆ (fun α => anglePoint ((if o then π else 0) +
      π * sideShare fl o ((α - c) / (d - c)))) '' Ioo u d)
    (hT : T ⊆ (fun α => anglePoint ((if o then π else 0) +
      π * sideShare fl o ((α - c) / (d - c)))) '' Ioo c u) :
    let φ := (if o then π else 0) + π * sideShare fl o ((u - c) / (d - c))
    let ψ := (if o then π else 0) + π + π * y
    φ < ψ ∧ ψ < φ + 2 * π ∧
      ((S ⊆ anglePoint '' Ioo φ ψ ∧ T ⊆ anglePoint '' Ioo ψ (φ + 2 * π)) ∨
        (T ⊆ anglePoint '' Ioo φ ψ ∧ S ⊆ anglePoint '' Ioo ψ (φ + 2 * π))) := by
  intro φ ψ
  have hD : 0 < d - c := by linarith [hu.1, hu.2]
  let g : ℝ → ℝ := fun α => π * sideShare fl o ((α - c) / (d - c))
  have hg : ∀ α ∈ Ioo c d, g α ∈ Ioo 0 π := fun α hα => by
    have hx := sideShare_mem_Ioo fl o (x := (α - c) / (d - c))
      ⟨div_pos (by linarith [hα.1]) hD, (div_lt_one hD).2 (by linarith [hα.2])⟩
    exact ⟨mul_pos Real.pi_pos hx.1, mul_lt_of_lt_one_right Real.pi_pos hx.2⟩
  have hy0 : 0 < π * y := mul_pos Real.pi_pos hy.1
  have hy1 : π * y < π := mul_lt_of_lt_one_right Real.pi_pos hy.2
  have hgu := hg u hu
  have hup : ∀ {α}, g u < g α → g α < π →
      anglePoint ((if o then π else 0) + g α) ∈ anglePoint '' Ioo φ ψ := fun h1 h2 =>
    ⟨_, ⟨add_lt_add_of_le_of_lt le_rfl h1, by simp only [ψ]; linarith⟩, rfl⟩
  have hdown : ∀ {α}, g α < g u → 0 < g α →
      anglePoint ((if o then π else 0) + g α) ∈ anglePoint '' Ioo ψ (φ + 2 * π) := fun h1 h2 =>
    ⟨_, ⟨by simp only [ψ]; linarith, by simp only [φ]; linarith⟩, anglePoint_add_two_pi _⟩
  refine ⟨by simp only [φ, ψ]; linarith [hgu.2], by simp only [φ, ψ]; linarith [hgu.1], ?_⟩
  have hmono : ∀ α β, α < β → if (o && fl) then g β < g α else g α < g β := by
    intro α β hαβ
    have hq : (α - c) / (d - c) < (β - c) / (d - c) :=
      (div_lt_div_iff_of_pos_right hD).2 (by linarith)
    simp only [g, sideShare]
    split_ifs <;> exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  by_cases hs : (o && fl) = true
  · refine Or.inr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨α, hα, rfl⟩ := hT hx
      have := hmono α u hα.2
      rw [if_pos hs] at this
      exact hup this (hg α ⟨hα.1, hα.2.trans hu.2⟩).2
    · obtain ⟨α, hα, rfl⟩ := hS hx
      have := hmono u α hα.1
      rw [if_pos hs] at this
      exact hdown this (hg α ⟨hu.1.trans hα.1, hα.2⟩).1
  · refine Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨α, hα, rfl⟩ := hS hx
      have := hmono u α hα.1
      rw [if_neg hs] at this
      exact hup this (hg α ⟨hu.1.trans hα.1, hα.2⟩).2
    · obtain ⟨α, hα, rfl⟩ := hT hx
      have := hmono α u hα.2
      rw [if_neg hs] at this
      exact hdown this (hg α ⟨hα.1, hα.2.trans hu.2⟩).1

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

/-- Of two arcs of two pairs one precedes the other, which precedes its partner. -/
theorem exists_ordered (lo : Fin k × Bool → ℝ) {i i' : Fin k} (h : i ≠ i')
    (hne : ∀ j j', j ≠ j' → (j.1 = i ∨ j.1 = i') → (j'.1 = i ∨ j'.1 = i') → lo j ≠ lo j') :
    ∃ a a' o o', ((a = i ∧ a' = i') ∨ (a = i' ∧ a' = i)) ∧
      lo (a, o) < lo (a', o') ∧ lo (a', o') < lo (a', !o') := by
  have hd : ∀ m, (m = i ∨ m = i') → ∃ o, lo (m, o) < lo (m, !o) := fun m hm => by
    rcases lt_or_gt_of_ne (hne (m, false) (m, true) (by simp) hm hm) with h' | h'
    exacts [⟨false, h'⟩, ⟨true, h'⟩]
  obtain ⟨o, ho⟩ := hd i (Or.inl rfl)
  obtain ⟨o', ho'⟩ := hd i' (Or.inr rfl)
  rcases lt_or_gt_of_ne (hne (i, o) (i', o') (by simp [h]) (Or.inl rfl) (Or.inr rfl)) with h' | h'
  · exact ⟨i, i', o, o', Or.inl ⟨rfl, rfl⟩, h', ho'⟩
  · exact ⟨i', i, o', o, Or.inr ⟨rfl, rfl⟩, h', ho⟩

/-- **Where to cut.**  Seen from a marked gap, an arc of one pair comes first, then an arc of
another pair, then an angle off the arcs, then the partner of the second arc. -/
theorem exists_cut {B : Blocks P W b k} {keep : Finset (Fin k)} (hB : B.Balanced keep)
    {i i' : Fin k} (hi : i ∉ keep) (hi' : i' ∉ keep) (hii : i ≠ i')
    (howner : B.owner (i, false) = B.owner (i', false)) :
    ∃ (φ δ g : ℝ) (a a' : Fin k) (o o' : Bool) (c f l : ℝ),
      0 < δ ∧ a ∉ keep ∧ a' ∉ keep ∧ a ≠ a' ∧
      (∀ q, B.owner (a, q) = B.owner (i, false)) ∧ (∀ q, B.owner (a', q) = B.owner (i, false)) ∧
      (∀ α ∈ Icc (φ - δ) (φ + δ), anglePoint α ∈ B.marked (B.owner (i, false)) ∧
        ∀ j, B.owner j = B.owner (i, false) → anglePoint α ∉ range (B.arc j)) ∧
      (∀ j, B.owner j = B.owner (i, false) → anglePoint g ∉ range (B.arc j)) ∧
      φ + δ < c ∧ c < min f l ∧ max f l < g ∧ g < φ - δ + 2 * π ∧ f ≠ l ∧
      range (B.arc (a, o)) ⊆ anglePoint '' Ioo (φ + δ) c ∧
      (∀ t, B.arc (a', o') t = rimArc f l t) ∧
      range (B.arc (a', !o')) ⊆ anglePoint '' Ioo g (φ - δ + 2 * π) := by
  classical
  let r := B.owner (i, false)
  obtain ⟨z, hz⟩ := hB.marked r
  obtain ⟨φ, δ, hδ, hgap⟩ := B.exists_gap hz
  have hlift : ∀ j, ∃ n : ℤ, B.owner j = r →
      uIcc (B.first j + n * (2 * π)) (B.last j + n * (2 * π)) ⊆
        Ioo (φ + δ) (φ - δ + 2 * π) := by
    intro j
    by_cases hj : B.owner j = r
    · obtain ⟨n, hn⟩ := exists_shift (c := φ - δ) (d := φ + δ) (a := B.first j) (b := B.last j)
        (by linarith) (by
          rw [disjoint_left]
          rintro _ hm ⟨α, hα, rfl⟩
          exact (hgap α hα).2 j hj ((range_rimArc _ _).ge hm))
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using hlift
  let lo : Fin k × Bool → ℝ := fun j =>
    min (B.first j + n j * (2 * π)) (B.last j + n j * (2 * π))
  let up : Fin k × Bool → ℝ := fun j =>
    max (B.first j + n j * (2 * π)) (B.last j + n j * (2 * π))
  have hrange : ∀ j, range (B.arc j) = anglePoint '' Icc (lo j) (up j) := fun j =>
    B.range_arc j (n j)
  have hlu : ∀ j, lo j < up j := fun j =>
    min_lt_max.2 fun h => B.first_ne_last j (add_right_cancel h)
  have hin : ∀ j, B.owner j = r → Icc (lo j) (up j) ⊆ Ioo (φ + δ) (φ - δ + 2 * π) := hn
  have hord : ∀ j j', B.owner j = r → B.owner j' = r → lo j < lo j' → up j < lo j' := by
    intro j j' hj hj' hlt
    refine uIcc_lt_of_disjoint (a := lo j) (b := up j) (c := lo j') (d := up j') ?_ hlt _
      right_mem_uIcc _ left_mem_uIcc
    rw [uIcc_of_le (hlu j).le, uIcc_of_le (hlu j').le]
    have := B.disjoint_arcs (fun h : j = j' => hlt.ne (h ▸ rfl)) (hj.trans hj'.symm)
    change Disjoint (range (B.arc j)) (range (B.arc j')) at this
    rw [hrange, hrange] at this
    exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 this ⟨x, hx, rfl⟩ ⟨x, hx', rfl⟩
  have howners : ∀ m, (m = i ∨ m = i') → ∀ q, B.owner (m, q) = r := by
    rintro m (rfl | rfl) q
    · exact hB.owner_eq hi q false
    · exact (hB.owner_eq hi' q false).trans howner.symm
  obtain ⟨a, a', o, o', haa, h1, h2⟩ := exists_ordered lo hii fun j j' hne hj hj' h => by
    refine disjoint_left.1 (B.disjoint_arcs hne ((howners _ hj j.2).trans
        (howners _ hj' j'.2).symm))
      (?_ : anglePoint (lo j) ∈ range (B.arc j)) (?_ : anglePoint (lo j) ∈ range (B.arc j'))
    · exact hrange j ▸ mem_image_of_mem _ (left_mem_Icc.2 (hlu j).le)
    · rw [h]
      exact hrange j' ▸ mem_image_of_mem _ (left_mem_Icc.2 (hlu j').le)
  obtain ⟨hak, hak', hane, hao, hao'⟩ : a ∉ keep ∧ a' ∉ keep ∧ a ≠ a' ∧
      (∀ q, B.owner (a, q) = r) ∧ ∀ q, B.owner (a', q) = r := by
    rcases haa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hi, hi', hii, howners _ (Or.inl rfl), howners _ (Or.inr rfl)⟩
    · exact ⟨hi', hi, hii.symm, howners _ (Or.inr rfl), howners _ (Or.inl rfl)⟩
  have hA := hin _ (hao o) (left_mem_Icc.2 (hlu _).le)
  have hZ := hin _ (hao' (!o')) (right_mem_Icc.2 (hlu _).le)
  have hAB := hord _ _ (hao o) (hao' o') h1
  have hBZ := hord _ _ (hao' o') (hao' (!o')) h2
  obtain ⟨g, hg, hgB, hgZ⟩ : ∃ g, (∀ j, B.owner j = r → anglePoint g ∉ range (B.arc j)) ∧
      up (a', o') < g ∧ g < lo (a', !o') := by
    have hev := B.eventually_notMem_right (hlu (a', o')).le
      (by linarith [hlu (a, o), hlu (a', !o'), hA.1, hZ.2]) (hrange _)
    have he : ∀ᶠ g in 𝓝[>] up (a', o'), g ∈ Ioo (up (a', o')) (lo (a', !o')) :=
      Ioo_mem_nhdsGT hBZ
    obtain ⟨g, hg, hg'⟩ := (hev.and he).exists
    exact ⟨g, fun j hj => hg j (hj.trans (hao' o').symm), hg'.1, hg'.2⟩
  refine ⟨φ, δ, g, a, a', o, o', (up (a, o) + lo (a', o')) / 2,
    B.first (a', o') + n (a', o') * (2 * π), B.last (a', o') + n (a', o') * (2 * π),
    hδ, hak, hak', hane, hao, hao', hgap, hg, by linarith [hA.1, hlu (a, o)],
    show _ < lo (a', o') by linarith, hgB, by linarith [hZ.2, hlu (a', !o')],
    fun h => B.first_ne_last _ (add_right_cancel h), ?_, fun t => ?_, ?_⟩
  · rw [hrange]
    exact image_mono fun x hx => ⟨by linarith [hx.1, hA.1], by linarith [hx.2]⟩
  · rw [rimArc_add_int]
    rfl
  · rw [hrange]
    exact image_mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hZ.2]⟩

/-- A point of the rim of a glued side off its arc goes into the half turn of that side. -/
theorem exists_share_eq (F : Blocks P W (b + 1) (k + 1)) (e : Fin (k + 1)) (q : Bool)
    (M : ChordModel (fun o => F.owner (e, o)) (fun o => F.first (e, o)) fun o => F.last (e, o))
    (hang : ∀ θ ∈ Icc (max (F.first (e, q)) (F.last (e, q)))
        (min (F.first (e, q)) (F.last (e, q)) + 2 * π),
      M.map (F.owner (e, q)) (anglePoint θ) = anglePoint ((if q then π else 0) + π *
        sideShare (F.flip e) q ((θ - max (F.first (e, q)) (F.last (e, q))) /
          (min (F.first (e, q)) (F.last (e, q)) + 2 * π -
            max (F.first (e, q)) (F.last (e, q))))))
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (hoff : z ∉ range (F.arc (e, q))) :
    ∃ y ∈ Ioo (0 : ℝ) 1,
      M.map (F.owner (e, q)) z = anglePoint ((if q then π else 0) + π * y) := by
  rcases mem_rimArc_or_angle (f := F.first (e, q)) (l := F.last (e, q)) z hz with
    h | ⟨α, hα, rfl⟩
  · exact absurd h hoff
  · refine ⟨_, sideShare_mem_Ioo (F.flip e) q
      (x := (α - max (F.first (e, q)) (F.last (e, q))) /
        (min (F.first (e, q)) (F.last (e, q)) + 2 * π - max (F.first (e, q)) (F.last (e, q))))
      ⟨div_pos (by linarith [hα.1]) (by linarith [hα.1, hα.2]),
        (div_lt_one (by linarith [hα.1, hα.2])).2 (by linarith [hα.2])⟩,
      hang α (Ioo_subset_Icc_self hα)⟩

/-- The affine rule of a side keeps the angles in order. -/
theorem sideRule_lt {φ g x y : ℝ} (h : φ < g) (hxy : x < y) :
    π * ((x - φ) / (g - φ)) < π * ((y - φ) / (g - φ)) :=
  mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right (sub_pos.2 h)).2 (by linarith)) Real.pi_pos

/-- **Separating marked angles.**  A block with two pairs that are not kept gives balanced blocks,
as many and with the same kept rectangles, with separating marked angles. -/
theorem exists_separates {B : Blocks P W b k} {keep : Finset (Fin k)} (hB : B.Balanced keep)
    {i i' : Fin k} (hi : i ∉ keep) (hi' : i' ∉ keep) (hii : i ≠ i')
    (howner : B.owner (i, false) = B.owner (i', false)) :
    ∃ (G : Blocks P W b k) (keep' : Finset (Fin k)) (y : Fin b) (φ ψ : ℝ), G.Balanced keep' ∧
      G.rectangle '' (keep' : Set (Fin k)) = B.rectangle '' (keep : Set (Fin k)) ∧
      keep'.card = keep.card ∧ G.Separates keep' y φ ψ := by
  classical
  obtain ⟨φ, δ, g, a, a', o, o', c, f, l, hδ, hak, hak', hane, hao, hao', hgap, hg, hc0, hc1,
    hc2, hg2, hfl, hA, hBt, hZ⟩ := exists_cut hB hi hi' hii howner
  have hfg : φ + δ < g := by linarith [min_le_max (a := f) (b := l)]
  obtain ⟨F, M, h⟩ := B.exists_isSplit (B.owner (i, false)) (φ := φ) (ψ := g) (by linarith)
    (by linarith) (hgap φ ⟨by linarith, by linarith⟩).2 hg
  let T : ℝ → ℝ := fun θ => π * ((θ - φ) / (g - φ))
  have hT : ∀ {x y}, x < y → T x < T y := fun hxy => sideRule_lt (by linarith) hxy
  have hT0 : T φ = 0 := by simp [T]
  have hTg : T g = π := by simp [T, div_self (show g - φ ≠ 0 by linarith)]
  have hownA : ∀ t : I, ∃ θ ∈ Ioo (φ + δ) c,
      F.owner (a.castSucc, o) = (B.owner (i, false)).castSucc ∧
        F.arc (a.castSucc, o) t = anglePoint (T θ) := fun t => by
    obtain ⟨θ, hθ, e⟩ := hA (mem_range_self t)
    have hθg : θ ≤ g := by linarith [hθ.2, min_le_max (a := f) (b := l)]
    exact ⟨θ, hθ, h.arc_first (hao o) ⟨by linarith [hθ.1], hθg⟩ e.symm⟩
  have hownB : ∀ t : I, F.owner (a'.castSucc, o') = (B.owner (i, false)).castSucc ∧
      F.arc (a'.castSucc, o') t = anglePoint (T (f + t * (l - f))) := fun t => by
    have hm : f + t * (l - f) ∈ uIcc f l := by
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨t, t.2, rfl⟩
    exact h.arc_first (hao' o')
      ⟨by linarith [hm.1], by linarith [hm.2]⟩ (hBt t)
  have hownZ : F.owner (a'.castSucc, !o') = Fin.last b := by
    obtain ⟨θ, hθ, e⟩ := hZ (mem_range_self 0)
    exact h.arc_last (hao' (!o')) ⟨hθ.1.le, by linarith [hθ.2]⟩ e.symm
  let keepF : Finset (Fin (k + 1)) := keep.map Fin.castSuccEmb
  have hk : ∀ m : Fin k, m.castSucc ∈ keepF ↔ m ∈ keep := fun m => by simp [keepF]
  have hlast : Fin.last k ∉ keepF := by simp [keepF, (Fin.castSucc_lt_last _).ne]
  -- the two copies of the marked angle
  have hu : T (φ + δ) ∈ Ioo 0 π := ⟨hT0 ▸ hT (by linarith), hTg ▸ hT hfg⟩
  let v := π * ((φ - δ + 2 * π - g) / (φ + 2 * π - g))
  have hv : v ∈ Ioo 0 π :=
    ⟨mul_pos Real.pi_pos (div_pos (by linarith) (by linarith)),
      mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (by linarith)).2 (by linarith))⟩
  have hgm := hgap (φ - δ) ⟨le_rfl, by linarith⟩
  have hgp := hgap (φ + δ) ⟨by linarith, le_rfl⟩
  have hIu : φ + δ ∈ Icc φ g := ⟨by linarith, hfg.le⟩
  have hIv : φ - δ + 2 * π ∈ Icc g (φ + 2 * π) := ⟨hg2.le, by linarith⟩
  have hmu := h.marked_first hIu hgp.1
  have hmv := h.marked_last hIv ((anglePoint_add_two_pi (φ - δ)).symm ▸ hgm.1)
  have hne : F.owner (a'.castSucc, false) ≠ F.owner (a'.castSucc, true) := by
    intro he
    refine (Fin.castSucc_lt_last (B.owner (i, false))).ne ?_
    rw [← (hownB 0).1, ← hownZ]
    cases o'
    · exact he
    · exact he.symm
  obtain ⟨G, M', hG, hang, hGb⟩ := h.exists_merge_balanced hB hk
    (h.admissible hk hB.toAdmissible fun h' => absurd h' hlast)
    (h.marked_nonempty hB ⟨_, hmu⟩ ⟨_, hmv⟩) hak' hne ⟨a, hak, hane, hao false⟩
  -- the glued arc, in angles
  have hTaff : ∀ t : ℝ, T (f + t * (l - f)) = T f + t * (T l - T f) := fun t => by
    simp only [T]; ring
  obtain ⟨m, hm0, hm1⟩ := exists_int_of_rimArc_eq (a := T f) (b := T l)
    (a' := F.first (a'.castSucc, o')) (b' := F.last (a'.castSucc, o')) fun t => by
      show _ = F.arc (a'.castSucc, o') t
      rw [(hownB t).2, hTaff]
      rfl
  have hTm : Monotone T := StrictMono.monotone fun _ _ => hT
  have hmap : ∀ α ∈ Icc (T (max f l)) (T (min f l) + 2 * π),
      M'.map (B.owner (i, false)).castSucc (anglePoint α) = anglePoint ((if o' then π else 0) +
        π * sideShare (F.flip a'.castSucc) o'
          ((α - T (max f l)) / (T (min f l) + 2 * π - T (max f l)))) := by
    intro α hα
    have hh := hang o' (α + m * (2 * π)) (by
      rw [hm0, hm1, max_add_add_right, min_add_add_right, ← hTm.map_max, ← hTm.map_min]
      exact ⟨by linarith [hα.1], by linarith [hα.2]⟩)
    rw [(hownB 0).1, anglePoint_add_int, hm0, hm1, max_add_add_right, min_add_add_right,
      ← hTm.map_max, ← hTm.map_min] at hh
    rw [hh]
    ring_nf
  have hside : M'.index (B.owner (i, false)).castSucc = M'.index (Fin.last b) := by
    have := M'.index_side_eq o'
    rwa [(hownB 0).1, hownZ] at this
  have hoffu := h.refines.notMem_arc_fine (x := (B.owner (i, false)).castSucc)
    (fun j hj => by
      rw [h.map_first _ hIu]
      exact hgp.2 j (hj.trans h.index_first))
    fun q _ => anglePoint_notMem_chord hu q
  have hoffv : ∀ j, F.owner j = Fin.last b → anglePoint v ∉ range (F.arc j) :=
    h.refines.notMem_arc_fine (fun j hj => by
      rw [h.map_last _ hIv, anglePoint_add_two_pi]
      exact hgm.2 j (hj.trans h.index_last))
      fun q _ => anglePoint_notMem_chord hv q
  obtain ⟨y, hy, hyv⟩ := exists_share_eq F _ (!o') M' (hang (!o')) (norm_anglePoint v)
    (hoffv _ hownZ)
  rw [hownZ] at hyv
  have hyv' : M'.map (Fin.last b) (anglePoint v) =
      anglePoint ((if o' then π else 0) + π + π * y) := by
    rw [hyv]
    cases o'
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, zero_add]
      rw [← anglePoint_add_two_pi]
      ring_nf
  let u := T (φ + δ) + 2 * π
  have hTc : T c < T (min f l) := hT hc1
  have hTf : T (max f l) < π := hTg ▸ hT hc2
  have hu' : u ∈ Ioo (T (max f l)) (T (min f l) + 2 * π) :=
    ⟨by linarith [hu.1, Real.pi_pos], by linarith [hT hc0]⟩
  have hmapu : M'.map (B.owner (i, false)).castSucc (anglePoint (T (φ + δ))) =
      anglePoint ((if o' then π else 0) + π * sideShare (F.flip a'.castSucc) o'
        ((u - T (max f l)) / (T (min f l) + 2 * π - T (max f l)))) := by
    rw [← anglePoint_add_two_pi]
    exact hmap u (Ioo_subset_Icc_self hu')
  -- the two arcs
  have hnk : a'.castSucc ∉ keepF := fun h' => hak' ((hk a').1 h')
  obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq
    (fun h' : a.castSucc = a'.castSucc => hane (Fin.castSucc_injective k h'))
  obtain ⟨ic, hic⟩ := Fin.exists_succAbove_eq (Fin.castSucc_lt_last a').ne'
  have hiak : ia ∉ Finset.univ.filter fun q => a'.castSucc.succAbove q ∈ keepF := fun h' =>
    hak ((hk a).1 (hia ▸ (Finset.mem_filter.1 h').2))
  have hick : ic ∉ Finset.univ.filter fun q => a'.castSucc.succAbove q ∈ keepF := fun h' =>
    hlast (hic ▸ (Finset.mem_filter.1 h').2)
  have hoa : G.owner (ia, o) = M'.index (B.owner (i, false)).castSucc := by
    obtain ⟨_, _, e, -⟩ := hownA 0
    rw [hG.owner_succAbove, hia, e]
  have hoc : G.owner (ic, false) = M'.index (B.owner (i, false)).castSucc := by
    rw [hG.owner_succAbove, hic, h.owner_chord_false]
  have hrA : range (G.arc (ia, o)) ⊆ (fun α => anglePoint ((if o' then π else 0) +
      π * sideShare (F.flip a'.castSucc) o'
        ((α - T (max f l)) / (T (min f l) + 2 * π - T (max f l))))) ''
      Ioo u (T (min f l) + 2 * π) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨θ, hθ, e1, e2⟩ := hownA t
    have hmem : T θ + 2 * π ∈ Ioo u (T (min f l) + 2 * π) :=
      ⟨by linarith [hT hθ.1], by linarith [hT hθ.2]⟩
    refine ⟨_, hmem, ?_⟩
    dsimp only
    rw [← hmap _ ⟨hu'.1.le.trans hmem.1.le, hmem.2.le⟩, anglePoint_add_two_pi, hG.arc_succAbove,
      hia, e1, e2]
  have hrc : range (G.arc (ic, false)) ⊆ (fun α => anglePoint ((if o' then π else 0) +
      π * sideShare (F.flip a'.castSucc) o'
        ((α - T (max f l)) / (T (min f l) + 2 * π - T (max f l))))) ''
      Ioo (T (max f l)) u := by
    rintro _ ⟨t, rfl⟩
    have hα : π + t * π ∈ Ioo (T (max f l)) u :=
      ⟨by nlinarith [t.2.1, Real.pi_pos], by nlinarith [t.2.2, Real.pi_pos, hu.1]⟩
    refine ⟨_, hα, ?_⟩
    dsimp only
    rw [← hmap _ ⟨hα.1.le, hα.2.le.trans hu'.2.le⟩, hG.arc_succAbove, hic, h.owner_chord_false,
      h.refines.arc_chord]
    simp only [rimArc, Bool.false_eq_true, if_false]
    ring_nf
  obtain ⟨h1, h2, hsides⟩ := subset_sides_of_share (F.flip a'.castSucc) o' hu' hy hrA hrc
  refine ⟨G, _, M'.index (B.owner (i, false)).castSucc, _, _, hGb, ?_,
    by rw [card_filter_succAbove hnk, Finset.card_map], ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨ia, ic, hiak, hick, fun he => (Fin.castSucc_lt_last a).ne (by rw [← hia, he, hic]),
      (hGb.owner_eq hiak false o).trans hoa, hoc⟩⟩⟩
  · rw [hG.image_rectangle hnk, Finset.coe_map, image_image]
    refine image_congr fun q _ => ?_
    rw [h.refines.rectangle_eq, Fin.succAbove_last]
    rfl
  · rw [← hmapu]
    exact (hG.marked_iff _ _).1 hmu
  · rw [← hyv', hside]
    exact (hG.marked_iff _ _).1 hmv
  · rw [← hmapu]
    exact hG.notMem_arc_coarse hoffu
  · rw [← hyv', hside]
    exact hG.notMem_arc_coarse hoffv
  · rcases hsides with ⟨s1, -⟩ | ⟨s1, -⟩
    · exact ⟨ia, hiak, o, hoa, s1⟩
    · exact ⟨ic, hick, false, hoc, s1⟩
  · rcases hsides with ⟨-, s2⟩ | ⟨-, s2⟩
    · exact ⟨ic, hick, false, hoc, s2⟩
    · exact ⟨ia, hiak, o, hoa, s2⟩

end Blocks

end SkeinStructure.Guts

end
