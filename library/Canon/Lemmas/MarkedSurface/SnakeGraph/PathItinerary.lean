/-
A curve that runs along a path of triangles is the curve of an itinerary.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.MarkedSurface.ArcCurve.EndMoves
import Canon.Lemmas.MarkedSurface.SnakeGraph.PieceData

/-!
# The itinerary of a followed path

A representative of an arc which runs along a path of triangles is the curve of an itinerary with
the same triangles and the same crossed sides.

## Main results

* `MarkedSurface.CrossingPath.Follows.exists_itinerary`: the itinerary.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}

/-- The piece of a line between two values is an affine image of the unit interval. -/
theorem image_affine_Icc {a b : ℝ} (h : a < b) :
    (fun x => a + x * (b - a)) '' Icc (0 : ℝ) 1 = Icc a b := by
  ext s
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨hs0, hs1⟩
    have hba : 0 < b - a := by linarith
    refine ⟨(s - a) / (b - a), ⟨div_nonneg (by linarith) hba.le,
      (div_le_one hba).2 (by linarith)⟩, ?_⟩
    field_simp
    ring

/-- A point on finitely many consecutive pieces of the unit interval lies on one of them. -/
theorem exists_mem_piece {τ : ℕ → ℝ} (h0 : τ 0 = 0) {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ τ (n + 1)) : ∃ i ≤ n, s ∈ Icc (τ i) (τ (i + 1)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0.le.trans hs0, hs⟩
  | succ n ih =>
    rcases le_total s (τ (n + 1)) with h | h
    · obtain ⟨i, hi, hsi⟩ := ih h
      exact ⟨i, hi.trans (Nat.le_succ n), hsi⟩
    · exact ⟨n + 1, le_rfl, h, hs⟩

/-- **A representative running along a path is the curve of an itinerary** through the same
triangles and sides; without crossings it may also be a loop inside one face, which represents
no arc. -/
theorem CrossingPath.Follows.exists_itinerary {c : CrossingPath R.triangulation.side d}
    {γ : Arc (𝓡∂ 2) M} (hc : c.Follows γ) :
    ∃ Q : @Itinerary S _ ↑M _ _ R.triangulation, Q.n = d ∧
      γ.IsRepresentative Q.carrier ∧ (∀ (i : ℕ) (hi : i < d + 1), Q.face i = c.face ⟨i, hi⟩) ∧
      ∀ (i : ℕ) (hi : i < d), ∃ u : ℝ, 0 < u ∧ u < 1 ∧
        Q.finish i = sideArc (c.exit ⟨i, hi⟩) u ∧
        Q.start (i + 1) = sideArc (c.entry ⟨i, hi⟩) (1 - u) := by
  obtain ⟨g, t, h, hpass, hrep, hinj0, hinj1, h0, h1⟩ := hc
  obtain ⟨τ, β, hτ0, hτl, hlt, hI, hβ, hmap, hs0, he1, hlink⟩ :=
    exists_pieces_of_passesThrough hpass h0 h1
  have hM : (↑M : Set S).Finite := M.finite_toSet
  have hsphere : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ∉ range corner := by
    rintro z hz ⟨i, rfl⟩
    rw [mem_ball_zero_iff, norm_corner] at hz
    exact lt_irrefl _ hz
  have hnorm : ∀ i ≤ d, ‖β i (τ i)‖ = 1 ∧ ‖β i (τ (i + 1))‖ = 1 := by
    intro i hi
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · obtain ⟨j, hj⟩ := hs0
        rw [hτ0, ← hj, norm_corner]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
        obtain ⟨u, u0, u1, -, e⟩ := hlink j hi
        rw [e]
        exact mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere _ ⟨by linarith, by linarith⟩)
    · rcases eq_or_lt_of_le hi with rfl | hid
      · obtain ⟨j, hj⟩ := he1
        rw [hτl, ← hj, norm_corner]
      · obtain ⟨u, u0, u1, e, -⟩ := hlink i hid
        rw [e]
        exact mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere _ ⟨u0.le, u1.le⟩)
  -- inside a piece the parameter is determined by the point
  have hinner : ∀ i (hi : i ≤ d), ∀ s ∈ Ioo (τ i) (τ (i + 1)), ∀ s' ∈ Icc (τ i) (τ (i + 1)),
      β i s = β i s' → s = s' := by
    intro i hi s hs s' hs' e
    have hs'' : s' ∈ Ioo (τ i) (τ (i + 1)) := by
      have hb := (hβ i hi).2 s hs
      rw [e, mem_ball_zero_iff] at hb
      refine ⟨lt_of_le_of_ne hs'.1 fun e' => ?_, lt_of_le_of_ne hs'.2 fun e' => ?_⟩
      · rw [← e', (hnorm i hi).1] at hb
        exact lt_irrefl _ hb
      · rw [e', (hnorm i hi).2] at hb
        exact lt_irrefl _ hb
    refine hinj0 ⟨by linarith [hs.1, (hI i hi).1], by linarith [hs.2, (hI i hi).2]⟩
      ⟨by linarith [hs''.1, (hI i hi).1], by linarith [hs''.2, (hI i hi).2]⟩ ?_
    rw [← hmap i hi s (Ioo_subset_Icc_self hs), ← hmap i hi s' hs', e]
  have hγ' : g '' Icc 0 1 = ⋃ i ∈ {i | i ≤ d}, g '' Icc (τ i) (τ (i + 1)) := by
    rw [← image_iUnion₂]
    congr 1
    ext s
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun hs => exists_mem_piece hτ0 hs.1 (hτl ▸ hs.2), fun ⟨i, hi, hsi⟩ => ?_⟩
    exact ⟨(hI i hi).1.trans hsi.1, hsi.2.trans (hI i hi).2⟩
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ d + 1 → τ a ≤ τ b := fun {a b} hab hb => by
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih => exact (ih (by omega)).trans (hlt b (by omega)).le
  -- the two ends of a piece differ
  have hd : ∀ i ≤ d, β i (τ i) ≠ β i (τ (i + 1)) := by
    intro i hi e
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rcases Nat.eq_zero_or_pos d with rfl | hd0
      · -- a loop in one face
        have hT : IsFaceLoop (M := (↑M : Set S)) R.triangulation (g '' Icc 0 1) := by
          obtain ⟨j, hj⟩ := hs0
          have hm : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
          have hc0 := (hβ 0 le_rfl).1
          rw [hτ0, zero_add, hτl] at hc0
          rw [hτ0, zero_add, hτl] at e
          have hin : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, β 0 s = β 0 s' → s = s' :=
            fun s hs s' hs' => hinner 0 le_rfl s (by rwa [hτ0, zero_add, hτl]) s'
              (by rwa [hτ0, zero_add, hτl])
          have arc : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (0 < a ∨ b < 1) →
              Jordan.IsArc (β 0 '' Icc a b) (β 0 a) (β 0 b) := by
            intro a b ha hab hb hor
            refine ⟨fun x => β 0 (a + x * (b - a)), hc0.comp (by fun_prop) fun x hx => ?_,
              fun x hx y hy exy => ?_, by rw [← image_affine_Icc hab, image_image], by simp,
              by simp⟩
            · constructor <;> nlinarith [hx.1, hx.2]
            · have key : a + x * (b - a) = a + y * (b - a) := by
                have hx' : a + x * (b - a) ∈ Icc a b := by constructor <;> nlinarith [hx.1, hx.2]
                have hy' : a + y * (b - a) ∈ Icc a b := by constructor <;> nlinarith [hy.1, hy.2]
                by_cases hxi : a + x * (b - a) ∈ Ioo (0 : ℝ) 1
                · exact hin _ hxi _ ⟨ha.trans hy'.1, hy'.2.trans hb⟩ exy
                by_cases hyi : a + y * (b - a) ∈ Ioo (0 : ℝ) 1
                · exact (hin _ hyi _ ⟨ha.trans hx'.1, hx'.2.trans hb⟩ exy.symm).symm
                simp only [mem_Ioo, not_and, not_lt] at hxi hyi
                rcases hor with h | h
                · have := hxi (by linarith [hx'.1]); have := hyi (by linarith [hy'.1])
                  linarith [hx'.2, hy'.2]
                · by_contra hne
                  rcases lt_or_gt_of_ne hne with hl | hl
                  · linarith [hyi (by linarith [hx'.1]), hy'.2]
                  · linarith [hxi (by linarith [hy'.1]), hx'.2]
              have hba : b - a ≠ 0 := by linarith
              exact mul_right_cancel₀ hba (by linarith)
          have a1 := arc 0 (1 / 2) le_rfl hm.1 hm.2.le (Or.inr hm.2)
          have a2 := arc (1 / 2) 1 hm.1.le hm.2 le_rfl (Or.inl hm.1)
          rw [← e] at a2
          refine ⟨c.face ⟨0, by omega⟩, β 0 '' Icc 0 1, j, ?_, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, hj.symm⟩,
            ?_⟩
          · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
              (Icc_union_Icc_eq_Icc hm.1.le hm.2.le).symm, image_union]
            refine a1.isJordanCurve_union a2 (Subset.antisymm ?_ ?_)
            · rintro _ ⟨⟨s, hs, rfl⟩, s', hs', es⟩
              by_cases hsi : s ∈ Ioo (0 : ℝ) 1
              · have := hin s hsi s' ⟨by linarith [hs'.1], hs'.2⟩ es.symm
                exact Or.inr (congrArg (β 0) (by linarith [hs.2, hs'.1]))
              · simp only [mem_Ioo, not_and, not_lt] at hsi
                refine Or.inl (congrArg (β 0) ?_)
                by_contra hne
                linarith [hsi (lt_of_le_of_ne hs.1 (Ne.symm hne)), hs.2]
            · rintro _ (rfl | rfl)
              · exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, 1, ⟨by norm_num, le_rfl⟩, e.symm⟩
              · exact ⟨⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
          · rintro _ ⟨s, hs, rfl⟩
            rcases eq_or_lt_of_le hs.1 with rfl | hs1
            · exact Or.inr hj.symm
            rcases eq_or_lt_of_le hs.2 with rfl | hs2
            · exact Or.inr (e.symm.trans hj.symm)
            · exact Or.inl ((hβ 0 le_rfl).2 s (by rw [hτ0, zero_add, hτl]; exact ⟨hs1, hs2⟩))
          · rw [image_image]
            exact image_congr fun s hs => (hmap 0 le_rfl s (by rwa [hτ0, zero_add, hτl])).symm
        exact absurd hT.cutsOutUnpuncturedPolygon hrep.1.2
      · obtain ⟨u, u0, u1, e', -⟩ := hlink 0 hd0
        rw [e', hτ0] at e
        exact sideArc_notMem_range_corner _ u0 u1 (e ▸ hs0)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
      obtain ⟨u, u0, u1, -, ej⟩ := hlink j hi
      rw [ej] at e
      rcases eq_or_lt_of_le hi with rfl | hid
      · rw [hτl] at e
        exact sideArc_notMem_range_corner _ (by linarith) (by linarith) (e ▸ he1)
      · obtain ⟨v, v0, v1, e', -⟩ := hlink (j + 1) hid
        rw [e'] at e
        exact c.entry_ne_exit ⟨j, hi⟩ ⟨j + 1, hid⟩ rfl
          (sideArc_eq_sideArc (by linarith) (by linarith) e).1
  let Q : Itinerary (M := (↑M : Set S)) R.triangulation :=
    { n := d
      face := fun i => c.face ⟨min i d, by omega⟩
      start := fun i => β i (τ i)
      finish := fun i => β i (τ (i + 1))
      arc := fun i => β i '' Icc (τ i) (τ (i + 1))
      isArc := fun i hi => by
        refine ⟨fun x => β i (τ i + x * (τ (i + 1) - τ i)),
          (hβ i hi).1.comp (by fun_prop) fun x hx => ?_, fun x hx y hy e => ?_,
          by rw [← image_affine_Icc (hlt i hi), image_image], by simp, by simp⟩
        · rw [← image_affine_Icc (hlt i hi)]
          exact mem_image_of_mem _ hx
        · have hne : τ (i + 1) - τ i ≠ 0 := by linarith [hlt i hi]
          have mem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
              τ i + x * (τ (i + 1) - τ i) ∈ Icc (τ i) (τ (i + 1)) := fun {x} hx => by
            rw [← image_affine_Icc (hlt i hi)]
            exact mem_image_of_mem _ hx
          refine mul_right_cancel₀ hne (add_left_cancel (a := τ i) ?_)
          rcases eq_or_lt_of_le (mem hx).1 with h1 | h1
          · rcases eq_or_lt_of_le (mem hy).1 with h2 | h2
            · rw [← h1, ← h2]
            · rcases eq_or_lt_of_le (mem hy).2 with h3 | h3
              · exact absurd (((congrArg (β i) h1).trans e).trans (congrArg (β i) h3)) (hd i hi)
              · exact (hinner i hi _ ⟨h2, h3⟩ _ (mem hx) e.symm).symm
          rcases eq_or_lt_of_le (mem hx).2 with h3 | h3
          · rcases eq_or_lt_of_le (mem hy).1 with h2 | h2
            · exact absurd (((congrArg (β i) h2).trans e.symm).trans (congrArg (β i) h3)) (hd i hi)
            · rcases eq_or_lt_of_le (mem hy).2 with h4 | h4
              · rw [h3, h4]
              · exact (hinner i hi _ ⟨h2, h4⟩ _ (mem hx) e.symm).symm
          · exact hinner i hi _ ⟨h1, h3⟩ _ (mem hy) e
      subset_disc := fun i hi => by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · exact Or.inr (Or.inl rfl)
        rcases eq_or_lt_of_le hs.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ((hβ i hi).2 s ⟨h1, h2⟩)
      start_mem := by rw [hτ0]; exact hs0
      finish_mem := by rw [hτl]; exact he1
      exists_link := fun i hi => by
        obtain ⟨u, u0, u1, ea, eb⟩ := hlink i hi
        have e3 : (⟨min i d, by omega⟩ : Fin (d + 1)) = (⟨i, hi⟩ : Fin d).castSucc :=
          Fin.ext (by simp; omega)
        have e4 : (⟨min (i + 1) d, by omega⟩ : Fin (d + 1)) = (⟨i, hi⟩ : Fin d).succ :=
          Fin.ext (by simp; omega)
        refine ⟨c.exit ⟨i, hi⟩, c.entry ⟨i, hi⟩, u, u0, u1, ?_, ?_, ea, eb⟩
        · rw [e3, e4]
          exact c.exit_ne_entry ⟨i, hi⟩
        · rw [e3, e4]
          exact (c.side_exit ⟨i, hi⟩).trans (c.side_entry ⟨i, hi⟩).symm
      inter_subset := fun i hi j hj hij hf => by
        rintro z ⟨⟨s, hs, rfl⟩, s', hs', e⟩
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · exact mem_sphere_zero_iff_norm.2 (hnorm i hi).1
        rcases eq_or_lt_of_le hs.2 with rfl | h2
        · exact mem_sphere_zero_iff_norm.2 (hnorm i hi).2
        exfalso
        have hb := (hβ i hi).2 s ⟨h1, h2⟩
        have h1' : τ j < s' := lt_of_le_of_ne hs'.1 fun e' => by
          rw [← e, ← e', mem_ball_zero_iff, (hnorm j hj).1] at hb
          exact lt_irrefl _ hb
        have h2' : s' < τ (j + 1) := lt_of_le_of_ne hs'.2 fun e' => by
          rw [← e, e', mem_ball_zero_iff, (hnorm j hj).2] at hb
          exact lt_irrefl _ hb
        have e5 : g s = g s' := by
          rw [← hmap i hi s hs, ← hmap j hj s' hs', e]
          simp only [min_eq_left hi, min_eq_left hj] at hf
          rw [hf]
        obtain rfl := hinj0 ⟨by linarith [(hI i hi).1], by linarith [(hI i hi).2]⟩
          ⟨by linarith [(hI j hj).1], by linarith [(hI j hj).2]⟩ e5
        rcases Nat.lt_or_gt_of_ne hij with hl | hl
        · linarith [hmono (Nat.succ_le_of_lt hl) (by omega)]
        · linarith [hmono (Nat.succ_le_of_lt hl) (by omega)]
      crossing_injective := fun i hi j hj e => by
        have hi' := hi.le
        have hj' := hj.le
        simp only [min_eq_left hi', min_eq_left hj'] at e
        rw [hmap i hi' _ ⟨(hlt i hi').le, le_rfl⟩, hmap j hj' _ ⟨(hlt j hj').le, le_rfl⟩] at e
        have hm : ∀ k, k < d → τ (k + 1) ∈ Ico (0 : ℝ) 1 := fun k hk =>
          ⟨(hI k hk.le).1.trans (hlt k hk.le).le, (hlt (k + 1) hk).trans_le (hI (k + 1) hk).2⟩
        have e' := hinj0 (hm i hi) (hm j hj) e
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · linarith [hlt (i + 1) hi, hmono (show i + 1 + 1 ≤ j + 1 by omega) (by omega)]
        · linarith [hlt (j + 1) hj, hmono (show j + 1 + 1 ≤ i + 1 by omega) (by omega)] }
  refine ⟨Q, rfl, ?_, fun i hi => congrArg c.face (Fin.ext (min_eq_left (by omega))), hlink⟩
  have hcar : Q.carrier = g '' Icc 0 1 := by
    rw [hγ']
    refine iUnion_congr fun i => iUnion_congr fun hi => ?_
    rw [image_image]
    refine image_congr fun s hs => ?_
    rw [show Q.face i = c.face ⟨i, Nat.lt_succ_of_le hi⟩ from
      congrArg c.face (Fin.ext (min_eq_left hi))]
    exact hmap i hi s hs
  exact hcar ▸ hrep

end MarkedSurface
