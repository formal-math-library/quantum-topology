import Canon.Other.Proofs.Lemmas.Knot.Polygon.Refinement
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Transversal
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.PatternUnknot
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights

/-!
# A spanning disc crosses each thin meridian once

Only one triangle of a disc spanning a refinement of a lattice polygon comes near a cut point
inside a step that is no vertex of the refinement: the one on that rim edge. It goes out from the
step to one side, so it meets the square rim about the cut point once, for all small widths and
all small moves of the vertices off the rim.

## Main results

* `Canon.IsLatticePolygon.mem_meridian_hull`: the points of a placed meridian.
* `Canon.IsLatticePolygon.exists_ncard_meridian_eq_one`
-/

noncomputable section

namespace Canon

open Finset GridExterior GridPoint LatticePolygon TriangleSurface PLDisc

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : List (ℤ × ℤ × ℤ)} {θ ε : ℝ}

namespace IsLatticePolygon

/-- A placed meridian is the rim of the square of half width `ε` about the cut point. -/
theorem mem_meridian_hull (h : IsLatticePolygon L) (hε : 0 < ε) {k : ℕ} {a : Fin 3}
    (ha : direction L k a ≠ 0) {z : E} :
    z ∈ ⋃ e ∈ meridian L k, convexHull ℝ (GridPoint.place θ ε '' (e : Set GridPoint)) ↔
      z a = stepPoint (cut L θ k) (coord (point L k))
        (coord (point L (k + 1)) - coord (point L k)) a
      ∧ (∀ l ≠ a, |z l - coord (point L k) l| ≤ ε) ∧
        ∃ l ≠ a, |z l - coord (point L k) l| = ε := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  obtain rfl : a = i := by
    by_contra hne
    exact ha (by rw [hd, if_neg hne])
  have hs' := (abs_eq zero_le_one).1 hs
  set P := coord (point L k)
  set c₀ := min (tubeCell L (3 * k + 1)) (tubeCell L (3 * k + 2))
  -- the lower middle cell
  have hc₀ : (∀ l ≠ a, coord c₀ l = 3 * P l) ∧ plane θ ε (coord c₀ a + 1) =
      stepPoint (cut L θ k) P (coord (point L (k + 1)) - P) a := by
    have cA := fun m => (coord_middle (L := L) k m).1
    have cB := fun m => (coord_middle (L := L) k m).2
    have hstep : coord (point L (k + 1)) a - P a = s := by
      have := hd a
      rwa [if_pos rfl, direction] at this
    have hcut : cut L θ k = if s = 1 then θ else 1 - θ := if_congr ⟨fun ⟨l, hl⟩ => by
      rw [hd] at hl
      split_ifs at hl
      · exact hl
      · omega, fun e => ⟨a, by rw [hd, if_pos rfl, e]⟩⟩ rfl rfl
    obtain ⟨-, -, q₂, q₃⟩ := plane_about θ ε (P a)
    simp only [stepPoint, Pi.sub_apply, hstep, hcut]
    rcases hs' with rfl | rfl
    · have e : c₀ = tubeCell L (3 * k + 1) := min_eq_left (le_of_coord_le fun m => by
        rw [cA, cB, hd]; split_ifs <;> omega)
      refine ⟨fun l hl => by rw [e, cA, hd, if_neg hl]; simp [P], ?_⟩
      rw [e, cA, hd, if_pos rfl, show 3 * P a + 1 + 1 = 3 * P a + 2 by ring, q₂]
      simp
    · have e : c₀ = tubeCell L (3 * k + 2) := min_eq_right (le_of_coord_le fun m => by
        rw [cA, cB, hd]; split_ifs <;> omega)
      refine ⟨fun l hl => by rw [e, cB, hd, if_neg hl]; simp [P], ?_⟩
      rw [e, cB, hd, if_pos rfl, show 3 * P a + 2 * -1 + 1 = 3 * P a - 1 by ring, q₃]
      norm_num
      ring
  have hplace : ∀ (S : Finset (Fin 3)), a ∈ S → ∀ l, GridPoint.place θ ε (corner c₀ S) l =
      if l = a then stepPoint (cut L θ k) P (coord (point L (k + 1)) - P) a
      else if l ∈ S then (P l : ℝ) + ε else (P l : ℝ) - ε := fun S hS l => by
    obtain ⟨q₀, q₁, -, -⟩ := plane_about θ ε (P l)
    rcases eq_or_ne l a with rfl | hl
    · simp [GridPoint.place, hS, hc₀.2]
    · simp only [GridPoint.place, coord_corner, hc₀.1 l hl, if_neg hl]
      split_ifs
      · exact q₁
      · rw [add_zero, q₀]
  have hsides : ∀ e, e ∈ meridian L k ↔ ∃ j ≠ a, ∃ S : Finset (Fin 3), a ∈ S ∧ j ∉ S ∧
      ({corner c₀ S, corner c₀ (insert j S)} : Finset GridPoint) = e := fun e => by
    have haxis : ∀ l, coord (point L (k + 1)) l ≠ coord (point L k) l ↔ l = a := fun l => by
      have := hd l
      simp only [direction] at this
      split_ifs at this with hl
      · exact iff_of_true (by omega) hl
      · exact iff_of_false (by omega) hl
    simp only [meridian, squareRim, mem_biUnion, mem_filter, mem_univ, true_and, haxis,
      exists_eq_left, mem_compl, mem_singleton, mem_image, mem_powerset, c₀]
    refine exists_congr fun j => and_congr_right fun _ => exists_congr fun S => ?_
    rw [subset_compl_singleton]
    tauto
  simp only [Set.mem_iUnion, exists_prop, hsides]
  constructor
  · rintro ⟨_, ⟨j, hja, S, haS, hjS, rfl⟩, hz⟩
    rw [coe_pair, Set.image_pair, convexHull_pair, segment_eq_image'] at hz
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hz
    have hl : ∀ l, (GridPoint.place θ ε (corner c₀ S) + u •
        (GridPoint.place θ ε (corner c₀ (insert j S)) - GridPoint.place θ ε (corner c₀ S)) : E) l =
        if l = a then stepPoint (cut L θ k) P (coord (point L (k + 1)) - P) a
        else if l = j then (P l : ℝ) - ε + u * (2 * ε)
        else if l ∈ S then (P l : ℝ) + ε else (P l : ℝ) - ε := fun l => by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hplace S haS,
        hplace _ (mem_insert_of_mem haS)]
      rcases eq_or_ne l j with rfl | hlj
      · simp only [hja, hjS, if_false, if_true, mem_insert_self]; ring
      · simp [hlj]
    obtain ⟨m, hmj, hma⟩ := exists_axis_ne j a
    refine ⟨by rw [hl, if_pos rfl], fun l hla => ?_, m, hma, ?_⟩
    · rw [hl, if_neg hla, abs_le]
      split_ifs <;> constructor <;> nlinarith
    · rw [hl, if_neg hma, if_neg hmj]
      split_ifs <;> simp [abs_of_pos hε]
  · rintro ⟨hza, hle, m, hma, hm⟩
    obtain ⟨j, hjm, hja⟩ := exists_axis_ne m a
    set S : Finset (Fin 3) := if 0 ≤ z m - P m then {a, m} else {a}
    have haS : a ∈ S := by simp only [S]; split_ifs <;> simp
    have hjS : j ∉ S := by simp only [S]; split_ifs <;> simp [hja, hjm]
    refine ⟨_, ⟨j, hja, S, haS, hjS, rfl⟩, ?_⟩
    rw [coe_pair, Set.image_pair, convexHull_pair, segment_eq_image']
    have hj' := abs_le.1 (hle j hja)
    refine ⟨(z j - P j + ε) / (2 * ε), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    ext l
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hplace S haS,
      hplace _ (mem_insert_of_mem haS)]
    rcases axis_eq a j m hja.symm hma.symm hjm l with rfl | rfl | rfl
    · simp [hza]
    · simp [hja, hjS]
      field_simp
      ring
    · have : l ≠ j := hjm.symm
      simp only [hma, this, mem_insert, false_or, if_false, sub_self, mul_zero, add_zero, S]
      rcases le_or_gt 0 (z l - P l) with h0 | h0
      · rw [abs_of_nonneg h0] at hm
        simp [h0]; linarith
      · rw [abs_of_neg h0] at hm
        simp [not_le.2 h0, hma]; linarith

/-- For small widths and small moves off the rim a disc spanning the polygon crosses the meridian
about a cut point that is no rim vertex exactly once. -/
theorem exists_ncard_meridian_eq_one (h : IsLatticePolygon L) {T : Finset (Finset E)} {n : ℕ}
    {q : ℕ → E} (hT : IsSpanningDisc T id n q)
    (hr : Polygon.IsRefinement L.length (fun k => latticePoint (coord (point L k))) n q)
    (hoff : ∀ t ∈ T, ∃ v ∈ t, v ∉ vertices (boundary T)) (k : ℕ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hcut : ∀ i < n, q i ≠ stepPoint (cut L θ k) (coord (point L k))
      (coord (point L (k + 1)) - coord (point L k))) :
    ∃ ρ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ρ, ∀ y : E → E, (∀ v ∈ vertices (boundary T), y v = v) →
      (∀ v ∈ vertices T, ‖y v - v‖ < ρ) →
      (DiscPattern.support (T.image (·.image y)) ∩
        ⋃ e ∈ meridian L k,
          convexHull ℝ (GridPoint.place θ ε '' (e : Set GridPoint))).ncard = 1 := by
  set P := coord (point L k)
  set D := coord (point L (k + 1)) - P
  set τ := cut L θ k
  set c : E := stepPoint τ P D
  obtain ⟨a, ha, hD0⟩ := h.isUnitStep_direction k
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [τ, LatticePolygon.cut]
    split_ifs <;> constructor <;> linarith [hθ.1, hθ.2]
  -- the rim edge at the cut point
  have he := h.isEmbedded_polygon
  have hn0 := h.length_pos
  set k' := k % L.length
  have hk' : k' < L.length := Nat.mod_lt _ hn0
  have hc : c = latticePoint (coord (point L k')) +
      τ • (latticePoint (coord (point L (k' + 1))) - latticePoint (coord (point L k'))) := by
    rw [point_congr L (Nat.mod_modEq k _), point_congr L ((Nat.mod_modEq k _).add_right 1)]
    ext l
    simp [c, stepPoint, latticePoint, D, P]
  have hcmem : c ∈ Polygon.pointSet L.length fun k => latticePoint (coord (point L k)) :=
    Set.mem_biUnion (Set.mem_Iio.2 hk') (by
      rw [segment_eq_image']
      exact ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, hc.symm⟩)
  rw [← hr.pointSet_eq] at hcmem
  obtain ⟨i, hi, hci⟩ := Set.mem_iUnion₂.1 hcmem
  obtain ⟨j, hj, hsub⟩ := hr.exists_edge i hi
  obtain rfl : j = k' := by
    have := hsub hci
    rw [segment_eq_image'] at this
    obtain ⟨s, hs, e⟩ := this
    rw [hc] at e
    rcases hs.2.lt_or_eq with hs1 | rfl
    · exact (he.injective j hj k' hk' s ⟨hs.1, hs1⟩ τ ⟨hτ.1.le, hτ.2⟩ e).1
    · exfalso
      simp only [one_smul, add_sub_cancel] at e
      have e' : latticePoint (coord (point L ((j + 1) % L.length))) +
          (0 : ℝ) • (latticePoint (coord (point L ((j + 1) % L.length + 1))) -
            latticePoint (coord (point L ((j + 1) % L.length)))) =
          latticePoint (coord (point L k')) +
            τ • (latticePoint (coord (point L (k' + 1))) - latticePoint (coord (point L k'))) := by
        rw [zero_smul, add_zero, point_congr L (Nat.mod_modEq (j + 1) _), ← e]
      exact hτ.1.ne (he.injective _ (Nat.mod_lt _ hn0) k' hk' 0 ⟨le_rfl, one_pos⟩ τ
        ⟨hτ.1.le, hτ.2⟩ e').2
  set u := q i
  set v := q (i + 1)
  have hline : ∀ {x : E}, x ∈ segment ℝ u v → ∀ l ≠ a, x l = P l := fun {x} hx l hl => by
    have := hsub hx
    rw [segment_eq_image', point_congr L (Nat.mod_modEq k _),
      point_congr L ((Nat.mod_modEq k _).add_right 1)] at this
    obtain ⟨s, -, rfl⟩ := this
    have h0 : coord (point L (k + 1)) l = P l := sub_eq_zero.1 (hD0 l hl)
    simp [latticePoint, h0, P]
  have hne_c : u ≠ c ∧ v ≠ c := by
    refine ⟨hcut i hi, ?_⟩
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with hlt | heq
    · exact hcut _ hlt
    · rw [show v = q n from congrArg q heq, hr.isEmbedded.closed]
      exact hcut 0 hr.isEmbedded.pos
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) 1, c = u + s • (v - u) := by
    rw [segment_eq_image'] at hci
    obtain ⟨s, hs, e⟩ := hci
    have h0 : s ≠ 0 := fun h0 => hne_c.1 (by rw [← e, h0]; simp)
    have h1 : s ≠ 1 := fun h1 => hne_c.2 (by rw [← e, h1]; simp)
    exact ⟨s, ⟨hs.1.lt_of_ne' h0, hs.2.lt_of_ne h1⟩, e.symm⟩
  -- the triangle on it
  obtain ⟨f, hf, hfe⟩ := hT.boundary_image.ge ⟨i, hi, rfl⟩
  simp only [id_eq] at hfe
  have hfuv : f = {u, v} := coe_injective (by rw [coe_pair, ← hfe, Set.image_id'])
  subst hfuv
  obtain ⟨hfedge, hdeg⟩ := TriangleSurface.mem_boundary.1 hf
  obtain ⟨t₀, ht₀⟩ := card_eq_one.1 hdeg
  obtain ⟨ht₀T, hft₀⟩ := mem_filter.1 (ht₀.ge (mem_singleton_self t₀))
  have huniq : ∀ t ∈ T, {u, v} ⊆ t → t = t₀ := fun t ht hs =>
    mem_singleton.1 (ht₀.le (mem_filter.2 ⟨ht, hs⟩))
  have huv : u ≠ v := fun e => by
    have := (TriangleSurface.mem_edges.1 hfedge).1
    simp [e] at this
  have huB : u ∈ vertices (boundary T) := mem_vertices.2 ⟨_, hf, by simp⟩
  have hvB : v ∈ vertices (boundary T) := mem_vertices.2 ⟨_, hf, by simp⟩
  obtain ⟨w, hw, hwB⟩ := hoff t₀ ht₀T
  have hwu : w ≠ u := fun e => hwB (e ▸ huB)
  have hwv : w ≠ v := fun e => hwB (e ▸ hvB)
  have ht₀eq : t₀ = {u, v, w} := (eq_of_subset_of_card_le (fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hft₀ (by simp), hft₀ (by simp), hw]) (by
      rw [hT.card_eq t₀ ht₀T, card_insert_of_notMem (by simp [huv, hwu.symm]),
        card_pair hwv.symm])).symm
  have hua : ∀ l ≠ a, u l = P l ∧ v l = P l := fun l hl =>
    ⟨hline (left_mem_segment ℝ u v) l hl, hline (right_mem_segment ℝ u v) l hl⟩
  have huva : v a - u a ≠ 0 := fun e => huv (by
    ext l
    rcases eq_or_ne l a with rfl | hl
    · linarith
    · rw [(hua l hl).1, (hua l hl).2])
  -- it leaves the line
  obtain ⟨l₀, hl₀, hω⟩ : ∃ l ≠ a, w l - P l ≠ 0 := by
    by_contra hno
    push Not at hno
    set r := (w a - u a) / (v a - u a)
    have hra : r * (v a - u a) = w a - u a := div_mul_cancel₀ _ huva
    have hwline : (1 - r) • u + r • v = w := by
      ext l
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_ne l a with rfl | hl
      · linear_combination hra
      · rw [(hua l hl).1, (hua l hl).2, sub_eq_zero.1 (hno l hl)]; ring
    have hind := affineIndependent_iff.1 (hT.affineIndependent t₀ ht₀T) univ
      (fun x => if (x : E) = u then 1 - r else if (x : E) = v then r else -1) (by
        rw [univ_eq_attach, sum_attach t₀ fun x => if x = u then 1 - r else if x = v then r else -1,
          ht₀eq, sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm]
        simp [huv.symm, hwu, hwv]
        ring) (by
        simp only [id_eq]
        rw [univ_eq_attach, sum_attach t₀ fun x => (if x = u then 1 - r else if x = v then r else
          -1) • x, ht₀eq, sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm]
        simp only [huv.symm, hwu, hwv, if_true, if_false]
        rw [← hwline]
        module) ⟨w, hw⟩ (mem_univ _)
    simp [hwu, hwv] at hind
  -- the others stay away
  obtain ⟨r, hr0, hfar⟩ : ∃ r > (0 : ℝ), ∀ t ∈ T, t ≠ t₀ →
      ∀ z ∈ convexHull ℝ (t : Set E), r ≤ ‖z - c‖ := by
    have hclosed : IsClosed (⋃ t ∈ T.erase t₀, convexHull ℝ (t : Set E)) :=
      isClosed_biUnion_finset fun t _ => t.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    have hcnot : c ∉ ⋃ t ∈ T.erase t₀, convexHull ℝ (t : Set E) := fun hmem => by
      obtain ⟨t, ht, hct⟩ := Set.mem_iUnion₂.1 hmem
      obtain ⟨hne, htT⟩ := mem_erase.1 ht
      obtain ⟨b, hb, hbc⟩ := exists_weight_of_mem_convexHull (x := id) (by rwa [Set.image_id])
      have hwt : IsWeight t₀ fun x => if x = u then 1 - s else if x = v then s else 0 := by
        refine ⟨fun x => by split_ifs <;> linarith [hs.1, hs.2], fun x hx => ?_, ?_⟩
        · rw [ht₀eq] at hx
          simp only [mem_insert, mem_singleton, not_or] at hx
          simp [hx.1, hx.2.1]
        · rw [ht₀eq, sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm]
          simp [huv.symm, hwu, hwv]
      have hsame := hT.toIsEmbedded.weight_eq htT ht₀T hb hwt (by
        rw [hbc, ht₀eq, sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm, hcs]
        simp only [huv.symm, hwu, hwv, if_true, if_false, id_eq]
        module)
      refine hne (huniq t htT fun x hx => ?_)
      by_contra hxt
      have h0 := hb.eq_zero x hxt
      rw [hsame] at h0
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [huv.symm] at h0 <;> linarith [hs.1, hs.2]
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl c hcnot
    refine ⟨r, hr0, fun t ht hne z hz => le_of_not_gt fun hlt => hball
      (show z ∈ Metric.ball c r by rwa [Metric.mem_ball, dist_eq_norm]) ?_⟩
    exact Set.mem_biUnion (mem_erase.2 ⟨hne, ht⟩) hz
  set ω := |w l₀ - P l₀|
  have hω0 : 0 < ω := abs_pos.2 hω
  set B := 1 + (|u a - w a| + 1) / |v a - u a|
  have hB : 0 < B := by positivity
  set σ := min s (1 - s)
  have hσ : 0 < σ := lt_min hs.1 (by linarith [hs.2])
  refine ⟨min (min (1 : ℝ) (r / 3)) (min (ω / 2) (σ * ω / (2 * B))),
    lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)),
    fun ε hε y hyB hy => ?_⟩
  simp only [lt_min_iff] at hy
  have hε' := hε.2
  simp only [lt_min_iff] at hε'
  have hε0 := hε.1
  set w' := y w
  have hwT : w ∈ vertices T := mem_vertices.2 ⟨t₀, ht₀T, hw⟩
  obtain ⟨⟨hy1, -⟩, hyω, -⟩ := hy w hwT
  have hdiff : ∀ l, |w' l - w l| ≤ ‖w' - w‖ := fun l => by
    simpa using PiLp.norm_apply_le (w' - w) l
  have hg₀ : ω / 2 ≤ |w' l₀ - P l₀| := by
    have := abs_sub_abs_le_abs_sub (w l₀ - P l₀) (w' l₀ - P l₀)
    rw [sub_sub_sub_cancel_right, abs_sub_comm (w l₀) (w' l₀)] at this
    simp only [w'] at this ⊢
    linarith [hdiff l₀]
  obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.erase a) (fun l => |w' l - P l|)
    ⟨l₀, mem_erase.2 ⟨hl₀, mem_univ _⟩⟩
  have hma : m ≠ a := (mem_erase.1 hm).1
  set g := |w' m - P m|
  have hg : ω / 2 ≤ g := hg₀.trans (hmax l₀ (mem_erase.2 ⟨hl₀, mem_univ _⟩))
  have hg0 : 0 < g := by linarith
  set γ := ε / g
  have hγ0 : 0 ≤ γ := by positivity
  have hγB : γ * B < σ := by
    have h1 : ε * (2 * B) < σ * ω := (lt_div_iff₀ (by positivity)).1 hε'.2.2
    rw [div_mul_eq_mul_div, div_lt_iff₀ hg0]
    nlinarith
  set β := s + γ * (u a - w' a) / (v a - u a)
  have hβ : |γ * (u a - w' a) / (v a - u a)| + γ ≤ γ * B := by
    have h1 : |u a - w' a| ≤ |u a - w a| + 1 := by
      have := abs_sub_le (u a) (w a) (w' a)
      rw [abs_sub_comm (w a)] at this
      linarith [hdiff a]
    rw [abs_div, abs_mul, abs_of_nonneg hγ0, mul_div_assoc,
      show γ * B = γ * ((|u a - w a| + 1) / |v a - u a|) + γ by simp only [B]; ring]
    gcongr
  have hβ0 : 0 ≤ β ∧ 0 ≤ 1 - γ - β := by
    have h1 := abs_le.1 (le_refl |γ * (u a - w' a) / (v a - u a)|)
    constructor <;> simp only [β] <;> linarith [min_le_left s (1 - s), min_le_right s (1 - s)]
  -- points of the moved triangle
  have hyu : y u = u := hyB u huB
  have hyv : y v = v := hyB v hvB
  have hca : c a = u a + s * (v a - u a) := by rw [hcs]; simp
  have hsum3 : ∀ {M : Type} [AddCommMonoid M] (F : E → M),
      ∑ x ∈ t₀, F x = F u + (F v + F w) := fun F => by
    rw [ht₀eq, sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm]
  set z₀ : E := (1 - γ - β) • u + (β • v + γ • w')
  have hz₀l : ∀ l ≠ a, z₀ l - P l = γ * (w' l - P l) := fun l hl => by
    simp only [z₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hua l hl).1, (hua l hl).2]
    ring
  refine Set.ncard_eq_one.2 ⟨z₀, Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, ?_⟩, ?_⟩⟩
  · refine DiscPattern.mem_support.2 ⟨_, mem_image_of_mem _ ht₀T, ?_⟩
    rw [coe_image]
    have hb : IsWeight t₀ fun x =>
        if x = u then 1 - γ - β else if x = v then β else if x = w then γ else 0 := by
      refine ⟨fun x => by split_ifs <;> linarith [hβ0.1, hβ0.2], fun x hx => ?_, ?_⟩
      · rw [ht₀eq] at hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        simp [hx.1, hx.2.1, hx.2.2]
      · rw [hsum3]; simp [huv.symm, hwu, hwv]; ring
    have := hb.sum_mem_convexHull y
    rwa [hsum3, if_pos rfl, if_neg huv.symm, if_pos rfl, if_neg hwu, if_neg hwv, if_pos rfl,
      hyu, hyv] at this
  · refine (h.mem_meridian_hull hε0 (a := a) (by rcases ha with e | e <;> simp [direction] at * <;>
      omega)).2 ⟨?_, fun l hl => ?_, m, hma, ?_⟩
    · show z₀ a = c a
      have : γ * (u a - w' a) / (v a - u a) * (v a - u a) = γ * (u a - w' a) :=
        div_mul_cancel₀ _ huva
      simp only [z₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hca, β]
      linear_combination this
    · rw [hz₀l l hl, abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left (hmax l (mem_erase.2 ⟨hl, mem_univ _⟩)) hγ0).trans
        (div_mul_cancel₀ _ hg0.ne').le
    · rw [hz₀l m hma, abs_mul, abs_of_nonneg hγ0, div_mul_cancel₀ _ hg0.ne']
  -- there is no other
  rintro z ⟨hzs, hzm⟩
  obtain ⟨hza, hzle, l₁, hl₁, hzeq⟩ := (h.mem_meridian_hull hε0 (a := a)
    (by rcases ha with e | e <;> simp [direction] at * <;> omega)).1 hzm
  obtain ⟨t', ht', hzt⟩ := DiscPattern.mem_support.1 hzs
  obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
  rw [coe_image] at hzt
  obtain ⟨b, hb, rfl⟩ := exists_weight_of_mem_convexHull hzt
  have hnear : ‖(∑ x ∈ t, b x • y x) - c‖ ≤ 2 * ε := by
    have hl : ∀ l, |((∑ x ∈ t, b x • y x) - c : E) l| ≤ ε := fun l => by
      rcases eq_or_ne l a with rfl | hl
      · rw [PiLp.sub_apply, hza, sub_self, abs_zero]; exact hε0.le
      · have : c l = P l := by
          simp [c, stepPoint, show D l = 0 from hD0 l hl]
        rw [PiLp.sub_apply, this]
        exact hzle l hl
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [hl 0, hl 1, hl 2, abs_nonneg (((∑ x ∈ t, b x • y x) - c : E) 0),
      abs_nonneg (((∑ x ∈ t, b x • y x) - c : E) 1),
      abs_nonneg (((∑ x ∈ t, b x • y x) - c : E) 2)]
  obtain rfl : t = t₀ := by
    by_contra hne
    have h1 := hfar t ht hne _ (by simpa using hb.sum_mem_convexHull id)
    have h2 : ‖(∑ x ∈ t, b x • x) - ∑ x ∈ t, b x • y x‖ ≤ r / 3 := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => ?_).trans (by
        rw [← sum_mul, hb.sum_eq, one_mul]))
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.nonneg x), norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hy x (mem_vertices.2 ⟨t, ht, hx⟩)).1.2.le (hb.nonneg x)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (∑ x ∈ t, b x • x) (∑ x ∈ t, b x • y x) c
    linarith [hε'.1.2]
  have hb1 := hb.sum_eq
  rw [hsum3] at hb1 hza hzeq
  simp only [hsum3] at hzle ⊢
  rw [hyu, hyv] at hza hzle hzeq ⊢
  have hzl : ∀ l ≠ a, (b u • u + (b v • v + b w • w') : E) l - P l = b w * (w' l - P l) := by
    intro l hl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hua l hl).1, (hua l hl).2]
    linear_combination (P l : ℝ) * hb1
  rw [hzl l₁ hl₁, abs_mul, abs_of_nonneg (hb.nonneg w)] at hzeq
  have hbw : b w = γ := by
    have h1 := hzle m hma
    rw [hzl m hma, abs_mul, abs_of_nonneg (hb.nonneg w)] at h1
    have h2 : |w' l₁ - P l₁| ≤ g := hmax l₁ (mem_erase.2 ⟨hl₁, mem_univ _⟩)
    rw [eq_div_iff hg0.ne']
    exact le_antisymm h1 (hzeq ▸ mul_le_mul_of_nonneg_left h2 (hb.nonneg w))
  have hbv : b v = β := by
    rw [show (stepPoint (cut L θ k) (coord (point L k))
      (coord (point L (k + 1)) - coord (point L k)) : E) a = c a from rfl, hca] at hza
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbw] at hza
    rw [hbw] at hb1
    simp only [β]
    rw [← sub_eq_iff_eq_add', eq_div_iff huva]
    linear_combination hza - u a * hb1
  rw [hbw, hbv, show b u = 1 - γ - β by rw [hbw, hbv] at hb1; linarith]

end IsLatticePolygon

end Canon
