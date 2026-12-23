import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap

/-!
# The sides of beta circles in the map of a system

The orbit of a dart under the edge along its beta circle and the flip across the alpha axis is
made of all darts on the same side of the same circle.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.mem_side_toSquareMap_iff`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- On a bounded interval a circle has finitely many times of crossings. -/
theorem finite_times_inter_Icc (a : Bool) (i : Fin m) (x y : ℝ) :
    (F.times a i ∩ Icc x y).Finite := by
  obtain ⟨s, -, hs⟩ := (isCompact_Icc.inter_left (F.isClosed_times a i)).elim_nhds_subcover
    (fun u => {v | v ∈ F.times a i → v = u}) (fun u (_ : u ∈ F.times a i ∩ Icc x y) => by
      have h := eventually_nhdsWithin_iff.1 (F.eventually_notMem_times a i u)
      have ht : Tendsto (fun v => v - u) (𝓝 u) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' u 0 (by simp)
      filter_upwards [ht.eventually h] with v hv hvt
      by_contra hne
      exact hv (sub_ne_zero.2 hne) (by rwa [add_sub_cancel]))
  refine s.finite_toSet.subset fun v hv => ?_
  obtain ⟨u, hu, huv⟩ := mem_iUnion₂.1 (hs hv)
  exact (huv hv.1) ▸ hu

/-- The orbit of a dart along its beta circle consists of the darts on its side of that circle. -/
theorem mem_side_toSquareMap_iff {x e : H.Dart} :
    x ∈ F.toSquareMap.side e ↔ F.sideOf false x = F.sideOf false e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | refl => rfl
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      exacts [(sideOf_edgeStep false _).trans ih, (sideOf_flipDart false _).trans ih]
  obtain ⟨i, t, σ, v, hx⟩ := F.exists_dartAt false x
  obtain ⟨i', t₀, σ₀, v', he⟩ := F.exists_dartAt false e
  rw [hx.sideOf_eq, he.sideOf_eq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
  let P : ℝ → Prop := fun s => ∀ d τ, F.DartAt false i s τ v d → d ∈ F.toSquareMap.side e
  have hflip : ∀ {s τ d}, F.DartAt false i s τ v d → d ∈ F.toSquareMap.side e → P s := by
    intro s τ d hd hde d' τ' hd'
    obtain rfl | rfl : τ' = τ ∨ τ' = !τ := by cases τ <;> cases τ' <;> simp
    · exact hd'.eq hd ▸ hde
    · exact hd'.eq hd.flip_direction ▸ (SquareMap.fA_mem_side (M := F.toSquareMap) e).2 hde
  have hstep : ∀ {s τ}, s ∈ F.times false i → P s → ∃ s' ∈ F.times false i,
      0 < sgn τ * (s' - s) ∧ F.FreeBetween false i τ s s' ∧ P s' := by
    intro s τ hs hP
    obtain ⟨b, hb⟩ := F.exists_sign false i hs
    obtain ⟨j, r, r', τ', w, hlt, hfree, hd, hd'⟩ :=
      joined_edgeStep (F := F) false (_, quad false (b == τ) (b == v))
    obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd.rep_eq (hb τ v)
    have hs' := (hd'.add_int n)
    refine ⟨r' + n, hs'.mem_times, by linarith, fun y h1 h2 hy => ?_, hflip hs'
      ((SquareMap.sB_mem_side (M := F.toSquareMap) e).2 (hP _ _ (hb τ v)))⟩
    refine hfree (y - n) (by linarith) (by linarith) ?_
    rw [← F.times_add_int n, sub_add_cancel]
    exact hy
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t₀ ≤ t + n := ⟨⌈t₀ - t⌉, by linarith [Int.le_ceil (t₀ - t)]⟩
  have hx' := hx.add_int n
  obtain ⟨s, ⟨hst, hs1, hs2, hP⟩, hmax⟩ := ((F.finite_times_inter_Icc false i t₀ (t + n)).subset
    (show {s | s ∈ F.times false i ∧ t₀ ≤ s ∧ s ≤ t + n ∧ P s} ⊆ _ from
      fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩)).exists_maximal
      ⟨t₀, he.mem_times, le_rfl, hn, hflip he (SquareMap.self_mem_side (M := F.toSquareMap) e)⟩
  obtain rfl | hlt := hs2.eq_or_lt
  · exact hP x σ hx'
  obtain ⟨s', hst', hlt', hfree, hP'⟩ := hstep (τ := true) hst hP
  simp only [sgn_true, one_mul] at hlt'
  have hle : s' ≤ t + n := by
    by_contra! hgt
    exact hfree (t + n) (by simp; linarith) (by simp; linarith) hx'.mem_times
  have := hmax ⟨hst', by linarith, hle, hP'⟩ (by linarith)
  linarith

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
