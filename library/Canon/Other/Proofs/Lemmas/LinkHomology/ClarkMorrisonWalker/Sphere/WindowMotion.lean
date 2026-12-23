import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.HomogeneousLoops
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.LinkWindow

/-!
# Isotopies inside a window of parameters

A smooth family of arcs in place of a window of one component, standing still near its ends and
clear of the rest, gives links and an isotopy off the pole between them, curve by curve.

## Main definitions

* `Link.IsWindowMotion`, `Link.IsWindowMotion.stage`, `Link.IsWindowMotion.isotopy`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

open SphereTurn SphereIsotopy

namespace Link

/-- The parameter lies outside the window `[r, r + w]` of the component `k`. -/
def IsOutside {A : Link} (k : Fin A.numComponents) (r w : ℝ) (i : Fin A.numComponents) (t : ℝ) :
    Prop :=
  i = k → w < Int.fract (t - r)

/-- A family of arcs that can take the place of the window `[r, r + w]` of the component `k`. -/
structure IsWindowMotion (A : Link) (k : Fin A.numComponents) (r w δ : ℝ)
    (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  width_pos : 0 < w
  width_lt : w < 1
  margin_pos : 0 < δ
  smooth : ContDiff ℝ ∞ (uncurry G)
  germ : ∀ s, ∀ o ∈ Icc 0 w, o ≤ δ ∨ w - δ ≤ o → G s o = A.curve k (r + o)
  deriv_ne_zero : ∀ s, ∀ o ∈ Ioo 0 w, deriv (G s) o ≠ 0
  injOn : ∀ s, InjOn (G s) (Icc 0 w)
  ne_rest : ∀ s, ∀ o ∈ Icc 0 w, ∀ i t, A.IsOutside k r w i t → G s o ≠ A.curve i t

namespace IsWindowMotion

variable {A : Link} {k : Fin A.numComponents} {r w δ : ℝ}
  {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (h : A.IsWindowMotion k r w δ G)

/-- The curves of the link with the arc at the time `s` in the window. -/
def curve (_h : A.IsWindowMotion k r w δ G) (i : Fin A.numComponents) (s : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  if i = k then windowCurve r w (G s) (A.curve k) else A.curve i

theorem curve_cases (i : Fin A.numComponents) (s t : ℝ) :
    (i = k ∧ Int.fract (t - r) ∈ Icc 0 w ∧ h.curve i s t = G s (Int.fract (t - r))) ∨
      (A.IsOutside k r w i t ∧ h.curve i s t = A.curve i t) := by
  unfold curve
  split_ifs with hi
  · subst hi
    unfold windowCurve
    split_ifs with hw
    · exact .inl ⟨rfl, ⟨Int.fract_nonneg _, hw⟩, rfl⟩
    · exact .inr ⟨fun _ => not_le.1 hw, rfl⟩
  · exact .inr ⟨fun e => absurd e hi, rfl⟩

theorem curve_window (s : ℝ) {o : ℝ} (ho : o ∈ Icc 0 w) : h.curve k s (r + o) = G s o := by
  have hf : Int.fract (r + o - r) = o := by
    rw [add_sub_cancel_left]
    exact Int.fract_eq_self.2 ⟨ho.1, ho.2.trans_lt h.width_lt⟩
  rw [curve, if_pos rfl, windowCurve, hf, if_pos ho.2]

theorem curve_of_isOutside (s : ℝ) {i : Fin A.numComponents} {t : ℝ}
    (ht : A.IsOutside k r w i t) : h.curve i s t = A.curve i t := by
  rcases h.curve_cases i s t with ⟨hi, hm, -⟩ | ⟨-, e⟩
  · exact absurd hm.2 (not_le.2 (ht hi))
  · exact e

include h

theorem periodic_curve (i : Fin A.numComponents) (s : ℝ) : Periodic (h.curve i s) 1 := by
  unfold curve
  split_ifs
  exacts [periodic_windowCurve _ (A.periodic k), A.periodic i]

theorem contDiff_curve (i : Fin A.numComponents) : ContDiff ℝ ∞ (uncurry (h.curve i)) := by
  unfold curve
  split_ifs
  exacts [contDiff_windowCurve h.width_pos h.width_lt h.margin_pos (A.smooth k) (A.periodic k)
    h.smooth h.germ, (A.smooth i).comp contDiff_snd]

theorem deriv_curve_ne_zero (i : Fin A.numComponents) (s t : ℝ) :
    deriv (h.curve i s) t ≠ 0 := by
  unfold curve
  split_ifs
  swap
  · exact A.deriv_ne_zero i t
  rcases windowCurve_eventually h.width_pos h.width_lt h.margin_pos (A.periodic k) h.germ s t with
    he | ⟨hτ, he⟩
  · have he' : windowCurve r w (G s) (A.curve k) =ᶠ[𝓝 t] A.curve k :=
      ((continuous_const (y := s)).prodMk continuous_id).tendsto t |>.eventually he
    rw [he'.deriv_eq]
    exact A.deriv_ne_zero k t
  · have he' : windowCurve r w (G s) (A.curve k) =ᶠ[𝓝 t]
        fun x => G s (x - r - (⌊t - r⌋ : ℝ)) :=
      ((continuous_const (y := s)).prodMk continuous_id).tendsto t |>.eventually he
    rw [he'.deriv_eq,
      show (fun x => G s (x - r - (⌊t - r⌋ : ℝ))) = fun x => G s (x - (r + (⌊t - r⌋ : ℝ))) from
        funext fun x => by rw [sub_sub], deriv_comp_sub_const, ← sub_sub]
    exact h.deriv_ne_zero s _ hτ

theorem curve_eq_imp (i j : Fin A.numComponents) (s x y : ℝ)
    (e : h.curve i s x = h.curve j s y) : i = j ∧ ∃ m : ℤ, y = x + m := by
  rcases h.curve_cases i s x with ⟨rfl, hx, ex⟩ | ⟨hx, ex⟩ <;>
    rcases h.curve_cases j s y with ⟨rfl, hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] at e
  · have hf := h.injOn s hx hy e
    exact ⟨rfl, ⌊y - r⌋ - ⌊x - r⌋, by simp only [Int.fract] at hf; push_cast; linarith⟩
  · exact absurd e (h.ne_rest s _ hx _ _ hy)
  · exact absurd e.symm (h.ne_rest s _ hy _ _ hx)
  · exact A.eq_imp i j x y e

/-- The link with the arc at the time `s` in the window. -/
def stage (s : ℝ) : Link where
  numComponents := A.numComponents
  curve i := h.curve i s
  smooth i := (h.contDiff_curve i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := h.periodic_curve i s
  deriv_ne_zero i := h.deriv_curve_ne_zero i s
  eq_imp i j := h.curve_eq_imp i j s

/-- The isotopy from the link to the last stage. -/
def isotopy (h0 : ∀ s, s ≤ 0 → ∀ o ∈ Icc 0 w, G s o = A.curve k (r + o))
    (h1 : ∀ s, 1 ≤ s → ∀ o ∈ Icc 0 w, G s o = G 1 o) :
    SphereIsotopy A.toSphereLink (h.stage 1).toSphereLink :=
  SphereIsotopy.ofFamily (A := A) (B := h.stage 1) (Equiv.refl _) h.curve h.contDiff_curve
    h.periodic_curve h.deriv_curve_ne_zero (fun i j s => h.curve_eq_imp i j s)
    (fun i s hs => funext fun t => by
      rcases h.curve_cases i s t with ⟨rfl, hm, e⟩ | ⟨-, e⟩
      · rw [e, h0 s hs _ hm, apply_add_fract (A.periodic _)]
      · exact e)
    fun i s t hs => by
      rcases h.curve_cases i s t with ⟨rfl, hm, e⟩ | ⟨hm, e⟩
      · rw [e, h1 s hs _ hm]
        show _ = h.curve i 1 t
        simp only [curve, if_true, windowCurve, if_pos hm.2]
      · exact e.trans (h.curve_of_isOutside 1 hm).symm

omit h in
theorem isotopy_apply (h : A.IsWindowMotion k r w δ G) {h0 h1} (i : Fin A.numComponents)
    (s t : ℝ) : (h.isotopy h0 h1).curve i s t = (toSphereThree (h.curve i s t)).1 :=
  rfl

omit h in
theorem avoidsPole_isotopy (h : A.IsWindowMotion k r w δ G) {h0 h1} :
    (h.isotopy h0 h1).AvoidsPole :=
  fun _ _ _ => toSphereThree_ne_pole _

omit h in
theorem restage (h : A.IsWindowMotion k r w δ G) {G' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h' : A.IsWindowMotion k r w δ G') (s₀ : ℝ) :
    (h.stage s₀).IsWindowMotion k r w δ G' where
  width_pos := h'.width_pos
  width_lt := h'.width_lt
  margin_pos := h'.margin_pos
  smooth := h'.smooth
  germ s o ho hδ := (h'.germ s o ho hδ).trans
    ((h.curve_window s₀ ho).trans (h.germ s₀ o ho hδ)).symm
  deriv_ne_zero := h'.deriv_ne_zero
  injOn := h'.injOn
  ne_rest s o ho i t ht e := h'.ne_rest s o ho i t ht (e.trans (h.curve_of_isOutside s₀ ht))

end IsWindowMotion

end Link

end Canon

end
