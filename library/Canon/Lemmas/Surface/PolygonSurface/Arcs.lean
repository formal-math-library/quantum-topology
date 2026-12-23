/-
Polygon presentations from polygons glued along arcs.
-/
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Presentations from glued arcs

Polygons mapped into a Hausdorff space give a presentation once their open sides have equal
images in pairs, however parametrised: one side of each pair is reparametrised.

* `Surface.exists_presentation_of_arcs`.
-/

open Set Metric Topology
open scoped Real

namespace Surface

/-- A bijection of the open interval that preserves closed sets is monotone or antitone, and
extends to the closed interval. -/
theorem exists_extension_Ioo {u : ℝ → ℝ} (hm : MapsTo u (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1))
    (hi : InjOn u (Ioo (0 : ℝ) 1)) (hs : SurjOn u (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1))
    (hc : ContinuousOn u (Ioo (0 : ℝ) 1)) :
    ∃ (b : Bool) (v : ℝ → ℝ), ContinuousOn v (Icc (0 : ℝ) 1) ∧ v 0 = 0 ∧ v 1 = 1 ∧
      StrictMonoOn v (Icc (0 : ℝ) 1) ∧ MapsTo v (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      SurjOn v (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, v (turnParam b t) = u t := by
  obtain ⟨b, w, hwu, hwm, hwM, hwS⟩ : ∃ (b : Bool) (w : ℝ → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, w (turnParam b t) = u t) ∧ StrictMonoOn w (Ioo (0 : ℝ) 1) ∧
      MapsTo w (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) ∧ SurjOn w (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (zero_lt_one' ℝ) hc hi with h | h
    · exact ⟨false, u, fun t _ => by simp [turnParam], h, hm, hs⟩
    · refine ⟨true, fun t => u (1 - t), fun t _ => by simp [turnParam], ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        exact h ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
          (by linarith)
      · exact fun t ht => hm ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · intro y hy
        obtain ⟨t, ht, rfl⟩ := hs hy
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  classical
  set v : ℝ → ℝ := fun t => if t ≤ 0 then 0 else if 1 ≤ t then 1 else w t with hv
  have hv0 : v 0 = 0 := by simp [hv]
  have hv1 : v 1 = 1 := by simp [hv]
  have hvw : ∀ t ∈ Ioo (0 : ℝ) 1, v t = w t := fun t ht => by
    simp only [hv, if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]
  have hcase : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hM : MapsTo v (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht => by
    rcases hcase t ht with rfl | rfl | h
    · simp [hv0]
    · simp [hv1]
    · rw [hvw t h]; exact Ioo_subset_Icc_self (hwM h)
  have hS : SurjOn v (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun y hy => by
    rcases hcase y hy with rfl | rfl | h
    · exact ⟨0, left_mem_Icc.2 zero_le_one, hv0⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, hv1⟩
    · obtain ⟨t, ht, rfl⟩ := hwS h
      exact ⟨t, Ioo_subset_Icc_self ht, hvw t ht⟩
  have hmono : StrictMonoOn v (Icc (0 : ℝ) 1) := fun x hx y hy hxy => by
    rcases hcase x hx with rfl | rfl | h
    · rcases hcase y hy with rfl | rfl | h'
      · exact absurd hxy (lt_irrefl _)
      · rw [hv0, hv1]; exact zero_lt_one
      · rw [hv0, hvw y h']; exact (hwM h').1
    · exact absurd hxy (not_lt.2 hy.2)
    · rcases hcase y hy with rfl | rfl | h'
      · exact absurd hxy (not_lt.2 hx.1)
      · rw [hv1, hvw x h]; exact (hwM h).2
      · rw [hvw x h, hvw y h']; exact hwm h h' hxy
  refine ⟨b, v, ?_, hv0, hv1, hmono, hM, hS, fun t ht => by
    rw [hvw _ (turnParam_mem_Ioo.2 ht)]; exact hwu t ht⟩
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => ⟨v t, hM t.2⟩
  have hf : StrictMono f := fun x y h => hmono x.2 y.2 h
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨t, ht, h⟩ := hS y.2
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (StrictMono.orderIsoOfSurjective f hf hfs).continuous

/-- The time along the sides rescaled on each side. -/
theorem exists_disc_reparam {n : ℕ} (hn : n ≠ 0) (v : Fin n → ℝ → ℝ)
    (hvc : ∀ l, ContinuousOn (v l) (Icc (0 : ℝ) 1)) (hv0 : ∀ l, v l 0 = 0)
    (hv1 : ∀ l, v l 1 = 1) (hvm : ∀ l, StrictMonoOn (v l) (Icc (0 : ℝ) 1)) :
    ∃ f g : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z) ∧ (∀ w ∈ closedBall (0 : ℂ) 1, f (g w) = w) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ = 1 ↔ ‖z‖ = 1) ∧
      ∀ (l : Fin n), ∀ t ∈ Icc (0 : ℝ) 1, f (rim n ((l : ℕ) + t)) = rim n ((l : ℕ) + v l t) := by
  classical
  set Λ : ℝ → ℝ := fun T => if h : ⌊T⌋₊ < n then (⌊T⌋₊ : ℕ) + v ⟨⌊T⌋₊, h⟩ (T - ⌊T⌋₊) else n
    with hΛ
  have hpiece : ∀ l : Fin n, EqOn Λ (fun T => (l : ℕ) + v l (T - (l : ℕ)))
      (Icc ((l : ℕ) : ℝ) ((l : ℕ) + 1)) := by
    intro l T hT
    rcases eq_or_lt_of_le hT.2 with rfl | h1
    · simp only [add_sub_cancel_left, hv1]
      rw [show ((l : ℕ) : ℝ) + 1 = (((l : ℕ) + 1 : ℕ) : ℝ) by push_cast; rfl]
      simp only [hΛ, Nat.floor_natCast, sub_self]
      split_ifs with hl
      · rw [hv0, add_zero]
      · have := l.2
        exact_mod_cast (show n = (l : ℕ) + 1 by omega)
    · have hfl : ⌊T⌋₊ = l :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hT.1)).2 ⟨hT.1, h1⟩
      simp only [hΛ, hfl, dif_pos l.2]
  have hvI : ∀ l : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, v l t ∈ Icc (0 : ℝ) 1 := fun l t ht =>
    ⟨hv0 l ▸ (hvm l).monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      hv1 l ▸ (hvm l).monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hcont : ∀ m, m ≤ n → ContinuousOn Λ (Icc (0 : ℝ) m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      push_cast
      rw [← Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one)]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      refine ContinuousOn.congr ?_ (hpiece ⟨m, hm⟩)
      exact continuousOn_const.add ((hvc _).comp (by fun_prop) fun T hT =>
        ⟨by linarith [hT.1], by linarith [hT.2]⟩)
  have hrange : ∀ T ∈ Icc (0 : ℝ) n, ∀ h : ⌊T⌋₊ < n,
      Λ T ∈ Icc ((⌊T⌋₊ : ℕ) : ℝ) (⌊T⌋₊ + 1) := fun T hT h => by
    simp only [hΛ, dif_pos h]
    have := hvI ⟨⌊T⌋₊, h⟩ (T - ⌊T⌋₊)
      ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmono : StrictMonoOn Λ (Ico (0 : ℝ) n) := by
    intro T hT T' hT' hlt
    have h := (Nat.floor_lt hT.1).2 hT.2
    have h' := (Nat.floor_lt hT'.1).2 hT'.2
    have hu : T - ⌊T⌋₊ ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩
    have hu' : T' - ⌊T'⌋₊ ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le hT'.1], by linarith [Nat.lt_floor_add_one T']⟩
    rcases lt_or_eq_of_le (Nat.floor_le_floor hlt.le : ⌊T⌋₊ ≤ ⌊T'⌋₊) with hl | hl
    · have e : ((⌊T⌋₊ : ℕ) : ℝ) + 1 ≤ (⌊T'⌋₊ : ℕ) := by exact_mod_cast hl
      simp only [hΛ, dif_pos h, dif_pos h']
      have h1 := hvI ⟨_, h'⟩ _ ⟨hu'.1, hu'.2.le⟩
      have h2 : v ⟨_, h⟩ (T - ⌊T⌋₊) < 1 :=
        hv1 ⟨_, h⟩ ▸ hvm _ ⟨hu.1, hu.2.le⟩ (right_mem_Icc.2 zero_le_one) hu.2
      linarith [h1.1]
    · simp only [hΛ, dif_pos h, dif_pos h', add_lt_add_iff_left, ← hl]
      exact hvm _ ⟨hu.1, hu.2.le⟩ ⟨by rw [hl]; exact hu'.1, by rw [hl]; exact hu'.2.le⟩
        (by linarith)
  have hΛ0 : Λ 0 = 0 := by
    simp only [hΛ, Nat.floor_zero, dif_pos (Nat.pos_of_ne_zero hn), Nat.cast_zero, sub_zero, hv0,
      add_zero]
  have hΛn : Λ n = n := by simp [hΛ]
  set γ : ℝ → ℂ := fun T => rim n (Λ T) with hγ
  have hbd : ∀ T ∈ Ico (0 : ℝ) n, Λ T ∈ Ico (0 : ℝ) n := fun T hT => by
    have h := (Nat.floor_lt hT.1).2 hT.2
    have h1 := hrange T ⟨hT.1, hT.2.le⟩ h
    have e : ((⌊T⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
    refine ⟨(Nat.cast_nonneg _).trans h1.1, lt_of_lt_of_le ?_ e⟩
    simp only [hΛ, dif_pos h, add_lt_add_iff_left]
    exact hv1 ⟨_, h⟩ ▸ hvm _ ⟨by linarith [Nat.floor_le hT.1],
      by linarith [Nat.lt_floor_add_one T]⟩ (right_mem_Icc.2 zero_le_one)
      (by linarith [Nat.lt_floor_add_one T])
  have himg : γ '' Icc (0 : ℝ) n = frontier (closedBall (0 : ℂ) 1) := by
    rw [frontier_closedBall (0 : ℂ) one_ne_zero]
    refine Subset.antisymm (fun z ⟨T, _, hz⟩ => hz ▸ by simp [hγ]) fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := exists_rim_eq hn (mem_sphere_zero_iff_norm.1 hz)
    have hiv := intermediate_value_Icc (Nat.cast_nonneg n) (hcont n le_rfl)
    rw [hΛ0, hΛn] at hiv
    obtain ⟨T, hT, hTy⟩ := hiv ⟨hy.1, hy.2.le⟩
    exact ⟨T, hT, by simp only [hγ, hTy]⟩
  have hinj : InjOn γ (Ico (0 : ℝ) n) := fun T hT T' hT' h => by
    obtain ⟨m, hm⟩ := (rim_eq_rim_iff hn).1 h
    have hnn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have b1 := hbd T hT
    have b2 := hbd T' hT'
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with h0 | h0 | h0
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
        nlinarith [b1.1, b2.2]
      · exact h0
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
        nlinarith [b2.1, b1.2]
    exact hmono.injOn hT hT' (by simpa [hm0] using hm)
  obtain ⟨f, g, hf, hfm, -, hgm, hgf, hfg, hfr, hft⟩ := exists_disc_loop
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩ hn
    ((continuous_rim n).comp_continuousOn (hcont n le_rfl))
    (by
      change rim n (Λ 0) = rim n (Λ n)
      rw [hΛ0, hΛn]
      exact (rim_eq_rim_iff hn).2 ⟨-1, by push_cast; ring⟩)
    hinj himg
  refine ⟨f, g, hf, hfm, hgm, hgf, hfg, fun z hz => ?_, fun l t ht => ?_⟩
  · rw [← hfr z hz, frontier_closedBall (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
  · have hl : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.2
    rw [hft _ ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.2]⟩]
    change rim n (Λ _) = _
    rw [hpiece l ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp only [add_sub_cancel_left]

/-- An inner point of a side of a polygon is on no other of its sides. -/
theorem side_eq_of_rim_eq {ι : Type} {sides : ι → ℕ} {s r : Σ i, Fin (sides i)} {t u : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hi : r.1 = s.1)
    (h : rim (sides r.1) (r.2 + u) = rim (sides s.1) (s.2 + t)) : r = s ∧ u = t := by
  obtain ⟨i, k⟩ := s
  obtain ⟨i', l⟩ := r
  subst hi
  obtain ⟨h₁, h₂⟩ := eq_of_rim_eq k.2 l.2 ht hu h.symm
  exact ⟨by rw [Fin.ext h₁], h₂.symm⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type} [Fintype ι]

/-- Polygons whose open sides have equal images in pairs give a presentation with the same sides,
vertices and adjacency. -/
theorem exists_presentation_of_arcs (sides : ι → ℕ) (two_le : ∀ i, 2 ≤ sides i)
    (map : ι → ℂ → X) (hcont : ∀ i, ContinuousOn (map i) (closedBall 0 1))
    (cover : ∀ x, ∃ i, ∃ z ∈ closedBall (0 : ℂ) 1, map i z = x)
    (interior : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
      map j w = map i z → j = i ∧ w = z)
    (partner : (Σ i, Fin (sides i)) → Σ i, Fin (sides i))
    (hpp : ∀ s, partner (partner s) = s) (hne : ∀ s, partner s ≠ s)
    (hex : ∀ s : Σ i, Fin (sides i), ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1,
      map (partner s).1 (rim (sides (partner s).1) ((partner s).2 + u)) =
        map s.1 (rim (sides s.1) (s.2 + t)))
    (hfib : ∀ s : Σ i, Fin (sides i), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
      map j w = map s.1 (rim (sides s.1) (s.2 + t)) →
        (j = s.1 ∧ w = rim (sides s.1) (s.2 + t)) ∨
          (j = (partner s).1 ∧ ∃ u ∈ Ioo (0 : ℝ) 1,
            w = rim (sides (partner s).1) ((partner s).2 + u))) :
    ∃ Q : PolygonPresentation X ι, Q.sides = sides ∧
      Q.vertexSet = range (fun s : Σ i, Fin (sides i) => map s.1 (rim (sides s.1) (s.2 + (0 : ℝ)))) ∧
      (∀ i j, Q.Adjacent i j ↔ ∃ s : Σ i, Fin (sides i), s.1 = i ∧ (partner s).1 = j) ∧
      ∀ i, ∀ x, (∃ z ∈ closedBall (0 : ℂ) 1, Q.map i z = x) ↔
        ∃ z ∈ closedBall (0 : ℂ) 1, map i z = x := by
  classical
  set pt : (Σ i, Fin (sides i)) → ℝ → X := fun s t => map s.1 (rim (sides s.1) (s.2 + t)) with hpt
  have hptc : ∀ s, Continuous (pt s) := fun s =>
    (hcont s.1).comp_continuous ((continuous_rim _).comp (by fun_prop)) fun _ =>
      rim_mem_closedBall _ _
  have huniq : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      pt (partner s) u = pt s t → pt (partner s) u' = pt s t → u' = u := by
    intro s t ht u hu u' hu' h h'
    rcases hfib (partner s) u hu (partner s).1 _ (rim_mem_closedBall _ _) (h'.trans h.symm) with
      ⟨-, h1⟩ | ⟨h0, w, hw, h1⟩
    · exact (side_eq_of_rim_eq hu hu' rfl h1).2
    · rw [hpp] at h0 h1
      exact (hne s (side_eq_of_rim_eq hw hu' h0 h1).1).elim
  choose U hU hUeq using hex
  set u : (Σ i, Fin (sides i)) → ℝ → ℝ :=
    fun s t => if ht : t ∈ Ioo (0 : ℝ) 1 then U s t ht else 0 with hu
  have hum : ∀ s, MapsTo (u s) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun s t ht => by
    simp only [hu, dif_pos ht]; exact hU s t ht
  have hue : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, pt (partner s) (u s t) = pt s t := fun s t ht => by
    simp only [hu, dif_pos ht]; exact hUeq s t ht
  have hinv : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, u (partner s) (u s t) = t := fun s t ht => by
    have h1 := hue (partner s) _ (hum s ht)
    rw [hue s t ht] at h1
    refine huniq (partner s) _ (hum s ht) t ht _ (Ioo_subset_Icc_self (hum _ (hum s ht))) ?_
      (h1.trans (hue s t ht).symm)
    rw [hpp]
    exact (hue s t ht).symm
  have hui : ∀ s, InjOn (u s) (Ioo (0 : ℝ) 1) := fun s t ht t' ht' h => by
    rw [← hinv s t ht, h, hinv s t' ht']
  have hus : ∀ s, SurjOn (u s) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := fun s y hy => by
    refine ⟨u (partner s) y, hum _ hy, ?_⟩
    have := hinv (partner s) y hy
    rwa [hpp] at this
  have huc : ∀ s, ContinuousOn (u s) (Ioo (0 : ℝ) 1) := fun s => by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨pt s ⁻¹' (pt (partner s) '' (C ∩ Icc (0 : ℝ) 1)),
      (((isCompact_Icc.inter_left hC).image (hptc _)).isClosed).preimage (hptc s), ?_⟩
    ext t
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨⟨u s t, ⟨h, Ioo_subset_Icc_self (hum s ht)⟩, hue s t ht⟩, ht⟩
    · rintro ⟨⟨y, ⟨hyC, hy⟩, hye⟩, ht⟩
      refine ⟨?_, ht⟩
      rw [mem_preimage, ← huniq s t ht (u s t) (hum s ht) y hy (hue s t ht) hye]
      exact hyC
  choose bb V hVc hV0 hV1 hVm hVI hVS hVu using fun s =>
    exists_extension_Ioo (hum s) (hui s) (hus s) (huc s)
  set e := Fintype.equivFin (Σ i, Fin (sides i)) with he
  set lead : (Σ i, Fin (sides i)) → Prop := fun s => e s < e (partner s) with hlead
  have hor : ∀ s, lead s ∨ lead (partner s) := fun s => by
    simp only [hlead, hpp]
    rcases lt_trichotomy (e s) (e (partner s)) with h | h | h
    · exact Or.inl h
    · exact (hne s (e.injective h.symm)).elim
    · exact Or.inr h
  have hnot : ∀ s, lead s → ¬lead (partner s) := fun s h h' => by
    simp only [hlead, hpp] at h h'
    exact lt_asymm h h'
  set vv : (Σ i, Fin (sides i)) → ℝ → ℝ := fun s => if lead s then id else V (partner s) with hvv
  have hvvc : ∀ s, ContinuousOn (vv s) (Icc (0 : ℝ) 1) ∧ vv s 0 = 0 ∧ vv s 1 = 1 ∧
      StrictMonoOn (vv s) (Icc (0 : ℝ) 1) ∧
      SurjOn (vv s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun s => by
    by_cases h : lead s
    · simp only [hvv, if_pos h]
      exact ⟨continuousOn_id, rfl, rfl, strictMonoOn_id, surjOn_id _⟩
    · simp only [hvv, if_neg h]
      exact ⟨hVc _, hV0 _, hV1 _, hVm _, hVS _⟩
  choose F G hF hFm hGm hGF hFG hFr hFs using fun i =>
    exists_disc_reparam (n := sides i) (by have := two_le i; omega)
      (fun l => vv ⟨i, l⟩) (fun l => (hvvc ⟨i, l⟩).1) (fun l => (hvvc ⟨i, l⟩).2.1)
      (fun l => (hvvc ⟨i, l⟩).2.2.1) (fun l => (hvvc ⟨i, l⟩).2.2.2.1)
  set fl : (Σ i, Fin (sides i)) → Bool :=
    fun s => if lead s then bb s else bb (partner s) with hfl
  have hpart : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, map s.1 (F s.1 (rim (sides s.1) (s.2 + t))) =
      pt s (vv s t) := fun s t ht => by
    rw [hFs s.1 s.2 t ht]
  have hleadglue : ∀ s, lead s → ∀ t ∈ Icc (0 : ℝ) 1,
      pt s t = pt (partner s) (V s (turnParam (bb s) t)) := by
    intro s _
    have hc : ContinuousOn (fun t => pt (partner s) (V s (turnParam (bb s) t)))
        (Icc (0 : ℝ) 1) := by
      refine (hptc _).comp_continuousOn ((hVc s).comp ?_ fun t ht => turnParam_mem_Icc.2 ht)
      cases bb s
      · exact continuousOn_id.congr fun t _ => by simp [turnParam]
      · exact ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).congr fun t _ => by
          simp [turnParam]
    exact EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1)
      (fun t ht => by simp only [hVu s t ht, hue s t ht]) (hptc s).continuousOn hc
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  let Q : PolygonPresentation X ι :=
    { sides := sides
      two_le := two_le
      map := fun i => map i ∘ F i
      continuousOn := fun i => (hcont i).comp (hF i) (hFm i)
      partner := partner
      partner_partner := hpp
      partner_ne := hne
      flipped := fl
      glue := fun s t ht => by
        change map s.1 (F s.1 _) = map (partner s).1 (F (partner s).1 _)
        rw [hpart s t ht, hpart _ _ (turnParam_mem_Icc.2 ht)]
        rcases hor s with h | h
        · simp only [hvv, hfl, if_pos h, if_neg (hnot s h), hpp, id_eq]
          exact hleadglue s h t ht
        · have h' : ¬lead s := fun h'' => hnot s h'' h
          simp only [hvv, hfl, if_pos h, if_neg h', id_eq]
          rw [hleadglue _ h _ (turnParam_mem_Icc.2 ht), turnParam_self, hpp]
      cover := fun x => by
        obtain ⟨i, z, hz, rfl⟩ := cover x
        exact ⟨i, G i z, hGm i hz, by simp [hFG i z hz]⟩
      interior_inj := fun i z hz j w hw h => by
        have hlt : F i z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 <|
          lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hFm i (ball_subset_closedBall hz))) fun h1 =>
            (mem_ball_zero_iff.1 hz).ne ((hFr i z (ball_subset_closedBall hz)).1 h1)
        obtain ⟨rfl, h2⟩ := interior i _ hlt j _ (hFm j hw) h
        exact ⟨rfl, by rw [← hGF j w hw, h2, hGF j z (ball_subset_closedBall hz)]⟩
      side_inj := fun s t ht j w hw h => by
        change map j (F j w) = map s.1 (F s.1 _) at h
        rw [hpart s t (Ioo_subset_Icc_self ht)] at h
        have hv : vv s t ∈ Ioo (0 : ℝ) 1 :=
          ⟨(hvvc s).2.1 ▸ (hvvc s).2.2.2.1 (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht)
              ht.1,
            (hvvc s).2.2.1 ▸ (hvvc s).2.2.2.1 (Ioo_subset_Icc_self ht)
              (right_mem_Icc.2 zero_le_one) ht.2⟩
        rcases hfib s _ hv j _ (hFm j hw) h with ⟨rfl, h2⟩ | ⟨rfl, y, hy, h2⟩
        · refine Or.inl ⟨rfl, ?_⟩
          rw [← hGF _ w hw, h2, ← hFs s.1 s.2 t (Ioo_subset_Icc_self ht),
            hGF _ _ (rim_mem_closedBall _ _)]
        · refine Or.inr ⟨rfl, ?_⟩
          obtain ⟨t', ht', hy'⟩ := (hvvc (partner s)).2.2.2.2 (Ioo_subset_Icc_self hy)
          have htt := turnParam_mem_Icc (b := fl s).2 (Ioo_subset_Icc_self ht)
          have hy2 : pt (partner s) (vv (partner s) (turnParam (fl s) t)) = pt s (vv s t) := by
            rcases hor s with h' | h'
            · simp only [hvv, hfl, if_pos h', if_neg (hnot s h'), hpp, id_eq]
              exact (hleadglue s h' t (Ioo_subset_Icc_self ht)).symm
            · have h'' : ¬lead s := fun h3 => hnot s h3 h'
              simp only [hvv, hfl, if_pos h', if_neg h'', id_eq]
              rw [hleadglue _ h' _ (turnParam_mem_Icc.2 (Ioo_subset_Icc_self ht)),
                turnParam_self, hpp]
          have hy3 : pt (partner s) y = pt s (vv s t) := by
            rw [← h]
            simp only [hpt, h2]
          have := huniq s _ hv y hy _ (by
            rcases hor (partner s) with h' | h'
            · simpa only [hvv, if_pos h', id_eq] using htt
            · rw [hpp] at h'
              simp only [hvv, if_neg (hnot s h')]
              exact hVI _ htt) hy3 hy2
          have hinjv := (hvvc (partner s)).2.2.2.1.injOn ht' htt (hy'.trans this.symm)
          rw [← hGF _ w hw, h2, ← hy', ← hFs (partner s).1 (partner s).2 t' ht',
            hGF _ _ (rim_mem_closedBall _ _), hinjv] }
  refine ⟨Q, rfl, ?_, fun i j => Iff.rfl, fun i x => ?_⟩
  · change range (fun s : Σ i, Fin (sides i) =>
      map s.1 (F s.1 (rim (sides s.1) (s.2 + (0 : ℝ))))) = _
    congr 1
    funext s
    rw [hpart s 0 (left_mem_Icc.2 zero_le_one), (hvvc s).2.1]
  · constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨F i z, hFm i hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨G i z, hGm i hz, by simp [Q, hFG i z hz]⟩

end Surface
