import Canon.Geometry.Manifold.RiemannSurface.FatGraph
import Canon.Lemmas.RiemannSurface.FatGraphUnique
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The ends at a vertex of an oriented fat graph form one cycle

The cyclic order `next` of an oriented fat graph on a Riemann surface, which sends every end to
the end met first when turning around the vertex in the positive sense, runs through all the ends
at a vertex: they form one cycle of `next`.
-/

open Set

namespace RiemannSurface

/-- The angle by which a number is turned to point along another is positive. -/
theorem positiveAngle_pos (u w : ℂ) : 0 < positiveAngle u w :=
  (toIocMod_mem_Ioc Real.two_pi_pos 0 (w / u).arg).1

/-- Angles add up: if `w` comes before `w'` when turning from `u` in the positive sense, the
turn from `w` to `w'` is the rest of the turn from `u` to `w'`. -/
theorem positiveAngle_eq_sub {u w w' : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (h : positiveAngle u w < positiveAngle u w') :
    positiveAngle w w' = positiveAngle u w' - positiveAngle u w := by
  have h1 : ((w' / w).arg : Real.Angle) = ((w' / u).arg - (w / u).arg : ℝ) := by
    rw [Real.Angle.coe_sub, ← Complex.arg_div_coe_angle (div_ne_zero hw' hu) (div_ne_zero hw hu),
      div_div_div_cancel_right₀ hu]
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  have ha := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (w / u).arg
  have hb := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (w' / u).arg
  rw [positiveAngle, toIocMod_eq_iff]
  refine ⟨⟨sub_pos.2 h, ?_⟩, m + toIocDiv Real.two_pi_pos 0 (w' / u).arg -
    toIocDiv Real.two_pi_pos 0 (w / u).arg, ?_⟩
  · linarith [positiveAngle_le u w', positiveAngle_pos u w]
  · simp only [zsmul_eq_mul] at ha hb ⊢
    simp only [positiveAngle]
    push_cast
    linarith

end RiemannSurface

namespace RiemannSurface.OrientedFatGraph

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S]
  {P : Finset S} {V L : Type*} [Finite V] [Finite L]

/-- The ends in the cycle of an end lie at the vertex of that end. -/
theorem endVertex_eq_of_sameCycle (G : OrientedFatGraph S P V L) {h k : L × Bool}
    (hk : G.next.SameCycle h k) :
    endVertex G.source G.target k = endVertex G.source G.target h := by
  obtain ⟨i, rfl⟩ := hk.exists_nat_pow_eq
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, G.endVertex_next]
    exact ih ⟨n, rfl⟩

/-- Two ends at the same vertex lie in the same cycle of the cyclic order. -/
theorem sameCycle_next (G : OrientedFatGraph S P V L) {h h' : L × Bool}
    (hv : endVertex G.source G.target h = endVertex G.source G.target h') :
    G.next.SameCycle h h' := by
  obtain ⟨v, hv0⟩ : ∃ v, endVertex G.source G.target h = v := ⟨_, rfl⟩
  have hv' : endVertex G.source G.target h' = v := hv ▸ hv0
  -- a small circle around the vertex in a chart, and the points at which the ends cross it
  obtain ⟨ε, hε, H⟩ := G.next_spec v (chartAt ℂ (G.point v)) (chart_mem_atlas ℂ _)
    (mem_chart_source ℂ _)
  obtain ⟨t, Ht⟩ := H (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  let z : L × Bool → ℂ := fun k =>
    chartAt ℂ (G.point v) (endCurve G.arc k (t k)) - chartAt ℂ (G.point v) (G.point v)
  have hz : ∀ k, endVertex G.source G.target k = v → ‖z k‖ = ε / 2 :=
    fun k hk => (Ht k hk).1.2.2.2.2
  have hz0 : ∀ k, endVertex G.source G.target k = v → z k ≠ 0 := fun k hk => by
    rw [← norm_pos_iff, hz k hk]
    exact half_pos hε
  -- the crossing points of different ends are different
  have hB : ∀ k k', endVertex G.source G.target k = v → endVertex G.source G.target k' = v →
      k ≠ k' → z k ≠ z k' := by
    intro k k' hk hk' hne heq
    obtain ⟨⟨h0, hhalf, hsrc, -, -⟩, -⟩ := Ht k hk
    obtain ⟨⟨h0', hhalf', hsrc', -, -⟩, -⟩ := Ht k' hk'
    exact G.endCurve_ne_endCurve hne ⟨h0, hhalf⟩ ⟨h0', hhalf'⟩
      ((chartAt ℂ (G.point v)).injOn (hsrc _ ⟨h0.le, le_rfl⟩) (hsrc' _ ⟨h0'.le, le_rfl⟩)
        (sub_left_inj.1 heq))
  by_contra hnot
  -- an end `k` of the cycle of `h` from which the turn to `h'` is least
  obtain ⟨k, hkO, hkmin⟩ := Set.exists_min_image {k | G.next.SameCycle h k}
    (fun k => positiveAngle (z k) (z h')) (Set.toFinite _) ⟨h, Equiv.Perm.SameCycle.refl _ _⟩
  have hkv : endVertex G.source G.target k = v := (G.endVertex_eq_of_sameCycle hkO).trans hv0
  have hk' : h' ≠ k := fun e => hnot (e ▸ hkO)
  -- the end that follows `k` is in the cycle, comes strictly before `h'`, and is nearer to `h'`
  have hnO : G.next.SameCycle h (G.next k) := Equiv.Perm.sameCycle_apply_right.2 hkO
  have hnv : endVertex G.source G.target (G.next k) = v := (G.endVertex_next k).trans hkv
  have hn' : G.next k ≠ h' := fun e => hnot (e ▸ hnO)
  have hle : positiveAngle (z k) (z (G.next k)) ≤ positiveAngle (z k) (z h') :=
    (Ht k hkv).2.2 h' hv' hk'
  have hlt : positiveAngle (z k) (z (G.next k)) < positiveAngle (z k) (z h') :=
    lt_of_le_of_ne hle fun e => hB _ _ hnv hv' hn'
      (eq_of_positiveAngle_eq (hz0 k hkv) ((hz _ hnv).trans (hz _ hv').symm) e)
  have hsub := positiveAngle_eq_sub (hz0 k hkv) (hz0 _ hnv) (hz0 _ hv') hlt
  have hmin : positiveAngle (z k) (z h') ≤ positiveAngle (z (G.next k)) (z h') :=
    hkmin (G.next k) hnO
  linarith [positiveAngle_pos (z k) (z (G.next k))]

end RiemannSurface.OrientedFatGraph
