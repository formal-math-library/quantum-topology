/-
Walls behind the ends of the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaceOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls

/-!
# Walls behind the ends of the rays

The walls of a wide curve go on constantly behind the strip. If they are explicit over the rays of
the handles, they are so behind them.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.wall_eq_rate`: **the walls behind the rays**.
-/

open Complex Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

omit [T2Space M] [RiemannSurface S] in
/-- The axes of the handles end behind the edges of the strip. -/
theorem AlignedField.axisPlace_zero_neg (N : AlignedField F A H P ν ε δ μ B) (hd : 0 ≤ d)
    (hε : ε < 1 / 2) (hμ : 0 < μ) (j : Fin g ⊕ Fin g) : N.axisPlace 0 j < 0 := by
  rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ hd j)) (by linarith)

variable (N : AlignedField F A H P ν ε δ μ B) {s : FineScale w d} (hs : 156 ≤ s.room) (hw : 0 < w)
  (hd : 2 < d) (hε : ε ∈ Ico 0 (1 / 2)) (hμ : 0 < μ)
include hs hw hd hε hμ

/-- The rays are behind the edges of the strip. -/
theorem AlignedField.rayPlace_neg {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2)
    (j : Fin g ⊕ Fin g) : N.rayPlace s r j < 0 :=
  (N.rayPlace_add_le hs hw hd hε hμ le_rfl (add_zero r).le hr j).2.trans_lt
    (N.axisPlace_zero_neg (by linarith) hε.2 hμ j)

/-- **Walls that are rates over the rays** are rates behind them, if they go on constantly. -/
theorem AlignedField.wall_eq_rate {i : Fin g} {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {e : Bool}
    (h : ∀ r ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room),
      let x := edgePlaces (N.rayPlace s r) i e
      W x = -zeroSign (edgeHandle i e) * ((1 - 2 * ε) / μ * H.rate r) ∧ V x = 0)
    (h' : ∀ x, let q := edgePlaces (N.rayPlace s s.strip) i
      let x' := max (q false - 4 * μ) (min x (q true + 4 * μ))
      W x = W x' ∧ V x = V x') {x : ℝ}
    (hx : x ≤ N.rayPlace s (s.right + s.room) (edgeHandle i e)) :
    let k := (1 - 2 * ε) / μ
    let r := max (s.strip - 4 * (1 - 2 * ε))
      (s.right + k * (x - N.rayPlace s s.right (edgeHandle i e)))
    let x' := if e then 1 - x else x
    W x' = -zeroSign (edgeHandle i e) * (k * H.rate r) ∧ V x' = 0 := by
  intro k r x'
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hk : 0 < k := div_pos hc hμ
  have hl := s.hasLongRay
  have hst : s.strip < s.right := (s.hasLongRay_strip hs).lt
  have hb : s.right + s.room ≤ s.handle.tubeLength - 1 / 2 := by linarith [hl.add_le_tubeLength]
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, ∀ r, p r = N.rayPlace s s.right (edgeHandle i e) +
    (r - s.right) / k := ⟨_, fun _ => rfl⟩
  have hpr {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) : N.rayPlace s r (edgeHandle i e) = p r :=
    (N.rayPlace_eq_add s hs hw hd hr (by linarith [hl.nine_le]) _).trans (hp r).symm
  have hφ {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) :
      edgePlaces (N.rayPlace s r) i e = if e then 1 - p r else p r := by
    rw [← hpr hr]
    cases e <;> rfl
  have key : EqOn (fun r => (W (if e then 1 - p r else p r), V (if e then 1 - p r else p r)))
      (fun r => (-zeroSign (edgeHandle i e) * (k * H.rate r), 0))
      (Icc (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room)) := by
    rw [← closure_Ioo (by linarith [hl.nine_le] : s.strip - 4 * (1 - 2 * ε) < s.right + s.room).ne]
    refine EqOn.closure (fun r hr => ?_) ?_ ?_
    · have h1 := h r hr
      rw [hφ (hr.2.le.trans hb)] at h1
      exact Prod.ext h1.1 h1.2
    · have h1 : Continuous fun r : ℝ => if e then 1 - p r else p r := by
        simp only [hp]
        cases e <;> simp only [if_true, if_false, Bool.false_eq_true] <;> fun_prop
      exact (hW.comp h1).prodMk (hV.comp h1)
    · have := H.isRayProfile.contDiff_rate.continuous
      fun_prop
  have hx0 := hx.trans_lt (N.rayPlace_neg hs hw hd hε hμ hb _)
  have hr : r ≤ s.right + s.room := by
    refine max_le (by linarith [hl.nine_le]) ?_
    rw [hpr hb, hp, add_sub_cancel_left, ← sub_le_iff_le_add', le_div_iff₀ hk] at hx
    linarith
  have hpx : p r = max (N.rayPlace s s.strip (edgeHandle i e) - 4 * μ) x := by
    have h1 : Monotone p := fun r r' h => by
      rw [hp, hp]
      gcongr
    refine h1.map_max.trans (congrArg₂ max ?_ ?_)
    · rw [hpr (by linarith), hp, hp]
      simp only [k]
      field_simp
      ring
    · rw [hp, add_sub_cancel_left, mul_div_cancel_left₀ _ hk.ne', add_sub_cancel]
  have h1 : (if e then 1 - p r else p r) = max (edgePlaces (N.rayPlace s s.strip) i false - 4 * μ)
      (min x' (edgePlaces (N.rayPlace s s.strip) i true + 4 * μ)) := by
    have h1 (j : Fin g ⊕ Fin g) := N.rayPlace_neg hs hw hd hε hμ (r := s.strip) (by linarith) j
    rw [hpx]
    cases e <;> simp only [edgePlaces, edgeHandle, if_true, if_false, Bool.false_eq_true, x']
    · rw [min_eq_left (by linarith [h1 (.inl i)])]
    · rw [sub_add, min_sub_sub_left, max_comm x]
      refine (max_eq_right ?_).symm
      linarith [h1 (.inr i), max_lt (by linarith [h1 (.inl i)] :
        N.rayPlace s s.strip (.inl i) - 4 * μ < 0) hx0]
  rw [(h' x').1, (h' x').2, ← h1]
  exact Prod.ext_iff.1 (key ⟨le_max_left _ _, hr⟩)

end SeibergWitten.HeegaardPlug
