/-
Tangles without arcs and links: the closed components of a tangle, parametrised with period `1`,
form a link of `Canon.Knot.Basic`, parametrised with period `2π`, and every link that lies in
the open box arises in this way from a tangle without arcs.
-/
import Canon.Tangle.Basic
import Canon.Lemmas.Tangle.Ext
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {a c : ℕ}

/-- The link formed by the closed components of a tangle: its `j`-th component is the `j`-th
closed curve of the tangle, run with period `2π` instead of period `1`. -/
noncomputable def circleLink (T : TangleB a c) :
    Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c :=
  Knot.Link.ofContDiff (fun j t => T.circle j (t / (2 * Real.pi)))
    (fun j => (T.circle_contDiff j).comp (contDiff_id.div_const _))
    (fun j t => by
      have h : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
        field_simp
      show T.circle j ((t + 2 * Real.pi) / (2 * Real.pi)) = T.circle j (t / (2 * Real.pi))
      rw [h, T.circle_periodic j])
    (fun j t => by
      have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
        simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
      have hc : HasDerivAt (T.circle j) (deriv (T.circle j) (t / (2 * Real.pi)))
          (t / (2 * Real.pi)) :=
        ((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
      have h := (hc.scomp t hd).deriv
      show deriv (fun s => T.circle j (s / (2 * Real.pi))) t ≠ 0
      rw [show (fun s => T.circle j (s / (2 * Real.pi))) =
        T.circle j ∘ fun s : ℝ => s / (2 * Real.pi) from rfl, h]
      exact smul_ne_zero (one_div_ne_zero (by positivity)) (T.circle_deriv_ne_zero j _))
    (fun j j' s t h => by
      obtain ⟨hj, k, hk⟩ := T.circle_eq_imp h
      refine ⟨hj, k, ?_⟩
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp at hk
      linarith)

/-- The components of the link of closed components. -/
theorem circleLink_apply (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.circleLink j t = T.circle j (t / (2 * Real.pi)) := rfl

/-- The link of closed components has the closed components as its image. -/
theorem carrier_circleLink (T : TangleB a c) : T.circleLink.carrier = ⋃ j, range (T.circle j) := by
  unfold Knot.Link.carrier
  congr 1
  funext j
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t / (2 * Real.pi), rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨2 * Real.pi * t, ?_⟩
    rw [circleLink_apply]
    congr 1
    field_simp

/-- A tangle without arcs has the same image as the link of its closed components. -/
theorem carrier_circleLink_of_no_arcs (T : TangleB 0 c) : T.circleLink.carrier = T.carrier := by
  rw [carrier_circleLink]
  unfold carrier
  simp

/-- A link that lies in the open box of width `w` and height `h`, as a tangle without arcs in
that box: its `j`-th closed curve is the `j`-th component of the link, run with period `1`. -/
noncomputable def ofLink (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (L : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c) (hL : ∀ j t, L j t ∈ openBox w h) :
    TangleB 0 c where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  arc := fun i _ => i.elim0
  circle := fun j t => L j (2 * Real.pi * t)
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun j => (L.contDiff j).comp (contDiff_const.mul contDiff_id)
  circle_periodic := fun j t => by
    show L j (2 * Real.pi * (t + 1)) = L j (2 * Real.pi * t)
    rw [mul_add, mul_one, L.periodic j]
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun j t => by
    have hd : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hc : HasDerivAt (L j) (deriv (L j) (2 * Real.pi * t)) (2 * Real.pi * t) :=
      ((L.contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
    have h := (hc.scomp t hd).deriv
    rw [show (fun s => L j (2 * Real.pi * s)) = L j ∘ fun s : ℝ => 2 * Real.pi * s from rfl, h]
    exact smul_ne_zero (by positivity) (L.deriv_ne_zero j _)
  arc_injective := fun i => i.elim0
  circle_injective := fun j j' t ht t' ht' h => by
    obtain ⟨hj, k, hk⟩ := L.injective h
    refine ⟨hj, ?_⟩
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk' : t - t' = k := by
      have : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have h1 : (-1 : ℝ) < k := by rw [← hk']; linarith [ht.1, ht'.2]
    have h2 : (k : ℝ) < 1 := by rw [← hk']; linarith [ht.2, ht'.1]
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    rw [hk0] at hk'
    simpa [sub_eq_zero] using hk'
  arc_ne_circle := fun i => i.elim0
  arc_mem_openBox := fun i => i.elim0
  circle_mem_openBox := fun j t => hL j _
  arc_zero_mem := fun i => i.elim0
  arc_one_mem := fun i => i.elim0

/-- A tangle without arcs is the tangle of the link of its closed components. -/
theorem ofLink_circleLink (T : TangleB 0 c) :
    ofLink T.width T.height T.width_pos T.height_pos T.circleLink
      (fun j _ => T.circle_mem_openBox j _) = T := by
  refine ext_of (T' := T) rfl rfl (fun i => i.elim0) ?_
  intro j t
  show T.circle j (2 * Real.pi * t / (2 * Real.pi)) = T.circle j t
  congr 1
  field_simp

end TangleB
