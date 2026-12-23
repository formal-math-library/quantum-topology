import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.UpperProduct
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.VerticalShift

/-!
# The class of a component shifted upwards

From a point just after one of its visits, a component of a link in general position that is
shifted slightly upwards goes once along itself, and its class is the product of the meridians of
the upper strands at the lower visits that it passes.

## Main results

* `Canon.LinkDiagram.Visits.spanClass_shift_eq_upperProduct`
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L)

/-- The next visit of a drawing is that of the diagram. -/
theorem nextVisit_eq (x : Fin D.numCrossings × Bool) : V.nextVisit x = D.nextVisit x := by
  show V.nextVisit x = D.visitOfSlot (D.edge (x.1, D.outSlot x.1 x.2))
  rw [V.edge_outSlot, D.visitOfSlot_inSlot]

/-- A point just after a visit has the meridian of the arc that leaves it. -/
theorem meridian_after_visit {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion)
    {g : Fin D.numCrossings × Fin 4 → FundamentalGroup ↥L.complement x₀}
    (hg : V.HasEndValues (L.meridian hx₀ V.generic) g) (v : Fin D.numCrossings × Bool) {η : ℝ}
    (hη : η < V.edgeLength v) (hη0 : 0 < η) :
    L.meridian hx₀ V.generic (V.comp v) (V.time v + η) = g (v.1, D.outSlot v.1 v.2) :=
  hg.eq_of_mem_edge (V.isArcFunction_meridian hx₀) v (k := 0)
    ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Shifted upwards, a component gives over one turn from just after a visit the product of the
upper meridians at its lower visits. -/
theorem spanClass_shift_eq_upperProduct {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion)
    {gμ : Fin D.numCrossings × Fin 4 → FundamentalGroup ↥L.complement x₀}
    (hgμ : V.HasEndValues (L.meridian hx₀ V.generic) gμ) (v : Fin D.numCrossings × Bool)
    {η : ℝ} (hη : ∀ x, η < V.edgeLength x) (hη0 : 0 < η) {ρ : ℝ} (hρ : 0 < ρ)
    (hρgap : ∀ c, ρ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
      L.curve (V.comp (c, false)) (V.time (c, false)) 2)
    {g : C(ℝ, ↥L.complement)} (hg : ∀ t, (g t).1 = L.curve (V.comp v) t + ρ • !₂[0, 0, 1])
    (ha : g (V.time v + η) ∈ L.upperRegion) (hb : g (V.time v + η + 1) ∈ L.upperRegion) :
    spanClass g L.isSimplyConnected_upperRegion hx₀ ha hb =
      D.upperProduct gμ v (Function.minimalPeriod D.nextVisit v) := by
  set i := V.comp v
  set N := Function.minimalPeriod D.nextVisit v
  set w : ℕ → Fin D.numCrossings × Bool := fun j => D.nextVisit^[j] v
  have hnext : ∀ j, V.nextVisit (w j) = w (j + 1) := fun j => by
    rw [nextVisit_eq, show w (j + 1) = D.nextVisit^[j + 1] v from rfl,
      Function.iterate_succ_apply']
  have hcomp : ∀ j, V.comp (w j) = i := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← hnext, V.comp_nextVisit, ih]
  have hN : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts D.nextVisit.injective v)
  have hper : w N = w 0 := Function.iterate_minimalPeriod
  have hmin : ∀ j, 0 < j → j < N → w j ≠ w 0 := fun j hj hjN h =>
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj.ne' hjN h
  -- the times of the visits along the component
  let T : ℕ → ℝ := fun j => V.time v + ∑ l ∈ Finset.range j, V.edgeLength (w l)
  have hT0 : T 0 = V.time v := by simp [T]
  have hTs : ∀ j, T (j + 1) = T j + V.edgeLength (w j) := fun j => by
    simp [T, Finset.sum_range_succ, add_assoc]
  have hT : ∀ j, ∃ m : ℤ, T j = V.time (w j) + m := fun j => by
    induction j with
    | zero => exact ⟨0, by simp [T, w]⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := (V.edgeLength_spec (w j)).2.2.1
      exact ⟨m + m', by rw [hTs, hm, ← hnext j]; push_cast; linarith⟩
  have hgap : ∀ j, ∀ u ∈ Ioo (T j) (T (j + 1)), ¬ L.IsDoublePoint (i, u) := by
    intro j u hu
    obtain ⟨m, hm⟩ := hT j
    rw [← hcomp j]
    exact V.not_isDoublePoint_edge (w j) (k := m) (by rwa [hTs, hm] at hu)
  have hmono : Monotone T := monotone_nat_of_le_succ fun j => by
    linarith [hTs j, (V.edgeLength_spec (w j)).1]
  have hcover : ∀ n, ∀ u ∈ Ico (T 0) (T n), L.IsDoublePoint (i, u) → ∃ j < n, u = T j := by
    intro n u hu hd
    induction n with
    | zero => exact absurd hu.2 (not_lt.2 hu.1)
    | succ n ih =>
      rcases lt_trichotomy u (T n) with h | h | h
      · obtain ⟨j, hj, he⟩ := ih ⟨hu.1, h⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact absurd hd (hgap n u ⟨h, hu.2⟩)
  have hone : T N = T 0 + 1 := by
    obtain ⟨m, hm⟩ := hT N
    rw [hper] at hm
    have hpos : T 0 < T N :=
      lt_of_lt_of_le (by linarith [hTs 0, (V.edgeLength_spec (w 0)).1]) (hmono hN : T 1 ≤ T N)
    have hm' : T N = T 0 + m := by rw [hT0]; exact hm
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    obtain rfl | hm1 := eq_or_lt_of_le (show (1 : ℤ) ≤ m from hm0)
    · simpa using hm'
    exfalso
    have hm2 : (1 : ℝ) < m := by exact_mod_cast hm1
    obtain ⟨j, hj, he⟩ := hcover N (T 0 + 1) ⟨by linarith, by linarith⟩ (by
      have := V.isDoublePoint_time v 1
      rw [hT0]; exact_mod_cast this)
    obtain ⟨m', hm''⟩ := hT j
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by subst h; linarith
    refine hmin j hj0 hj (V.eq_of_time_eq (k := m') (k' := 1) (hcomp j) ?_).1
    push_cast
    show V.time (w j) + _ = V.time v + _
    linarith
  -- the points just after the visits
  have hhalf : ∀ j, ∀ t ∈ Icc (T j + η) (T (j + 1) + η), t ≠ T (j + 1) → ¬ V.IsUnder i t := by
    intro j t ht hne h
    rcases lt_or_gt_of_ne hne with hl | hr
    · exact hgap j t ⟨by linarith [ht.1], hl⟩ h.isDoublePoint
    · exact hgap (j + 1) t ⟨hr, by linarith [ht.2, hη (w (j + 1)), hTs (j + 1)]⟩ h.isDoublePoint
  have hup : ∀ j, g (T j + η) ∈ L.upperRegion := fun j =>
    V.shift_mem_upperRegion hρ hg fun h =>
      hgap j _ ⟨by linarith, by linarith [hTs j, hη (w j)]⟩ h.isDoublePoint
  have hspan : ∀ j, spanClass g L.isSimplyConnected_upperRegion hx₀ (hup 0) (hup j) =
      D.upperProduct gμ v j := fun j => by
    induction j with
    | zero =>
      exact spanClass_eq_one L.isSimplyConnected_upperRegion hx₀ (hup 0) (hup 0) fun u hu => by
        rw [uIcc_self, mem_singleton_iff] at hu
        subst hu
        exact hup 0
    | succ j ih =>
      rw [← spanClass_mul L.isSimplyConnected_upperRegion hx₀ (hup 0) (hup j) (hup (j + 1)), ih,
        upperProduct_succ]
      congr 1
      obtain ⟨m', hm'⟩ := hT (j + 1)
      show _ = gμ ((w (j + 1)).1, 1) ^ D.longitudeExponent (w (j + 1))
      generalize hwj : w (j + 1) = x at hm' ⊢
      obtain ⟨c, b⟩ := x
      have hc : V.comp (c, b) = i := hwj ▸ hcomp (j + 1)
      have hlt : T j + η < T (j + 1) := by linarith [hTs j, hη (w j)]
      cases b
      · rw [V.spanClass_shift_eq_meridian hρ hρgap hg hx₀ (c := c) (k := m') hc
          ⟨by rw [← hm']; exact hlt, by rw [← hm']; linarith⟩
          (fun t ht hne => hhalf j t ht (hm' ▸ hne)) (hup j) (hup (j + 1)), ← hgμ.upper_left c]
        simp [longitudeExponent, sign]
      · rw [V.spanClass_shift_eq_one hρ hg hx₀ (fun t ht => ?_)]
        · simp [longitudeExponent]
        · rw [uIcc_of_le (by linarith)] at ht
          rcases eq_or_ne t (T (j + 1)) with rfl | h
          · rw [hm', ← hc]
            exact V.not_isUnder_upper c m'
          · exact hhalf j t ht h
  rw [← hspan N]
  congr 1
  · rw [hT0]
  · rw [hone, hT0]; ring

end Canon.LinkDiagram.Visits

end
