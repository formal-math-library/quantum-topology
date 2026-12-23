/-
Surfaces in the product of a vertical plane with the time, given by one equation.
-/
import Canon.FurtherTheorems.TangleMovie
import Canon.Lemmas.Knot.Cobordism.SaddleSurface

/-!
# Flat surfaces

A smooth function `H` of the position `(x, z)` in the plane `y = 0` and the time `t` has a zero set
in the product of this plane with the time.  Where the derivative of `H` does not vanish the zero
set is a smooth surface, and the gradient of `H` orients it.  Births and deaths of circles and
saddles are surfaces of this kind, as are the products of flat tangles with the interval.

## Main definitions

* `FurtherTheorems.TangleMovie.flatSurface`: the zero set of `H`.
* `FurtherTheorems.TangleMovie.flatCoframe`: its orientation.

## Main result

* `FurtherTheorems.TangleMovie.exists_isPositiveChart_flatSurface`: regular points of the zero set lie
  in positive parametrizations.
-/

open Set
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

/-- The determinant of three vectors of `ℝ³`. -/
def det3 (g u w : ℝ × ℝ × ℝ) : ℝ :=
  g.1 * (u.2.1 * w.2.2 - u.2.2 * w.2.1) + g.2.1 * (u.2.2 * w.1 - u.1 * w.2.2) +
    g.2.2 * (u.1 * w.2.1 - u.2.1 * w.1)

/-- The gradient of a function of three variables. -/
noncomputable def gradient3 (H : ℝ × ℝ × ℝ → ℝ) (P : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ H P (1, 0, 0), fderiv ℝ H P (0, 1, 0), fderiv ℝ H P (0, 0, 1))

theorem fderiv_eq_gradient3 (H : ℝ × ℝ × ℝ → ℝ) (P v : ℝ × ℝ × ℝ) :
    fderiv ℝ H P v = v.1 * (gradient3 H P).1 + v.2.1 * (gradient3 H P).2.1 +
      v.2.2 * (gradient3 H P).2.2 := by
  have h : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, gradient3]

/-- The two-form of the determinant with a fixed first vector is the exterior product of two
forms. -/
theorem exists_wedge_eq_det3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E →L[ℝ] ℝ × ℝ × ℝ) (g : ℝ × ℝ × ℝ) :
    ∃ ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ), ∀ u w, Knot.wedge ab u w = det3 g (r u) (r w) := by
  let r₁ : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp r
  let r₂ : E →L[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp r
  let r₃ : E →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp r
  by_cases h : g.2.2 = 0
  · refine ⟨(g.1 • r₂ - g.2.1 • r₁, r₃), fun u w => ?_⟩
    show (g.1 * (r u).2.1 - g.2.1 * (r u).1) * (r w).2.2 -
      (g.1 * (r w).2.1 - g.2.1 * (r w).1) * (r u).2.2 = _
    rw [det3, h]
    ring
  · refine ⟨(r₁ - (g.1 / g.2.2) • r₃, g.2.2 • r₂ - g.2.1 • r₃), fun u w => ?_⟩
    show ((r u).1 - g.1 / g.2.2 * (r u).2.2) * (g.2.2 * (r w).2.1 - g.2.1 * (r w).2.2) -
      ((r w).1 - g.1 / g.2.2 * (r w).2.2) * (g.2.2 * (r u).2.1 - g.2.1 * (r u).2.2) = _
    rw [det3]
    field_simp
    ring

/-- A zero of `H` at which the first partial derivative does not vanish lies in a positive
parametrization, for a linear image of the zero set oriented by the gradient. -/
theorem exists_isPositiveChart_of_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} (j : (ℝ × ℝ × ℝ) →L[ℝ] E)
    (r : E →L[ℝ] ℝ × ℝ × ℝ) (hrj : ∀ P, r (j P) = P) {H : ℝ × ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hS : ∀ x, x ∈ S ↔ j (r x) = x ∧ H (r x) = 0)
    (hc : ∀ P u w, Knot.wedge (c (j P)) (j u) (j w) = det3 (gradient3 H P) u w)
    {P₀ : ℝ × ℝ × ℝ} (h0 : H P₀ = 0) (hd : fderiv ℝ H P₀ (1, 0, 0) ≠ 0) :
    ∃ V φ, Knot.IsPositiveChart S c V φ ∧ j P₀ ∈ φ '' V := by
  have hcont : Continuous fun P => fderiv ℝ H P (1, 0, 0) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨W, V, ψ, hW, hWsub, hV, hPV, hψ₀, hψ, hg, hz⟩ :=
    Knot.exists_graph_of_fderiv_ne_zero hH h0 hd
      (W₀ := {P | 0 < fderiv ℝ H P (1, 0, 0) * fderiv ℝ H P₀ (1, 0, 0)})
      (isOpen_lt continuous_const (hcont.mul continuous_const)) (mul_self_pos.2 hd)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := Knot.graph_chart j r hrj hS hW hV hψ hg hz
  have key : ∀ q ∈ V, ∃ m : ℝ, 0 < m ∧ Knot.wedge (c (j (ψ q, q)))
      (fderiv ℝ (fun bc => j (ψ bc, bc)) q (1, 0)) (fderiv ℝ (fun bc => j (ψ bc, bc)) q (0, 1)) =
        m * fderiv ℝ H P₀ (1, 0, 0) := by
    intro q hq
    have h1 := Knot.fderiv_graph_eq_zero hH hV hψ (fun q hq => (hg q hq).2) hq (1, 0)
    have h2 := Knot.fderiv_graph_eq_zero hH hV hψ (fun q hq => (hg q hq).2) hq (0, 1)
    have h3 : 0 < fderiv ℝ H (ψ q, q) (1, 0, 0) * fderiv ℝ H P₀ (1, 0, 0) := hWsub (hg q hq).1
    rw [fderiv_eq_gradient3] at h1 h2
    rw [hc4 q hq, hc4 q hq, hc]
    change 0 < (gradient3 H (ψ q, q)).1 * fderiv ℝ H P₀ (1, 0, 0) at h3
    generalize gradient3 H (ψ q, q) = g at h1 h2 h3
    generalize fderiv ℝ ψ q (1, 0) = a at h1 h2
    generalize fderiv ℝ ψ q (0, 1) = b at h1 h2
    generalize fderiv ℝ H P₀ (1, 0, 0) = D at h3 hd
    refine ⟨g.1 * D * (1 + a ^ 2 + b ^ 2) / D ^ 2, by positivity, ?_⟩
    simp only [one_mul, zero_mul, add_zero] at h1 h2
    have h4 : det3 g (a, 1, 0) (b, 0, 1) = g.1 * (1 + a ^ 2 + b ^ 2) := by
      simp only [det3]
      linear_combination -a * h1 - b * h2
    rw [h4]
    field_simp
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨Prod.swap ⁻¹' V, (fun bc => j (ψ bc, bc)) ∘ Prod.swap,
      Knot.isPositiveChart_comp_swap hV hc1 hc2 hc3 fun q hq => ?_, P₀.2.swap, hPV, ?_⟩
    · obtain ⟨m, hm, h⟩ := key q hq
      rw [Knot.wedge_swap, h]
      nlinarith
    · show j (ψ P₀.2, P₀.2) = j P₀
      rw [hψ₀]
  · refine ⟨V, fun bc => j (ψ bc, bc), ⟨hV, hc1, hc2, hc3, fun q hq => ?_⟩, P₀.2, hPV, ?_⟩
    · obtain ⟨m, hm, h⟩ := key q hq
      rw [h]
      positivity
    · show j (ψ P₀.2, P₀.2) = j P₀
      rw [hψ₀]

section Flat

/-- The linear map `(x, z, t) ↦ ((x, 0, z), t)`. -/
noncomputable def flatIncl : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The linear map `((x, y, z), t) ↦ (x, z, t)`. -/
noncomputable def flatCoord : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ))).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ))

@[simp] theorem flatIncl_apply (P : ℝ × ℝ × ℝ) : flatIncl P = ((P.1, 0, P.2.1), P.2.2) := rfl

@[simp] theorem flatCoord_apply (p : (ℝ × ℝ × ℝ) × ℝ) : flatCoord p = (p.1.1, p.1.2.2, p.2) := rfl

/-- The surface given by the equation `H (x, z, t) = 0` in the plane `y = 0`. -/
def flatSurface (H : ℝ × ℝ × ℝ → ℝ) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  {p | p.1.2.1 = 0 ∧ H (flatCoord p) = 0}

/-- The orientation of the surface `H = 0` by the gradient of `H`. -/
noncomputable def flatCoframe (H : ℝ × ℝ × ℝ → ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) :
    (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) :=
  (exists_wedge_eq_det3 flatCoord (gradient3 H (flatCoord p))).choose

theorem wedge_flatCoframe (H : ℝ × ℝ × ℝ → ℝ) (p u w : (ℝ × ℝ × ℝ) × ℝ) :
    Knot.wedge (flatCoframe H p) u w =
      det3 (gradient3 H (flatCoord p)) (flatCoord u) (flatCoord w) :=
  (exists_wedge_eq_det3 flatCoord (gradient3 H (flatCoord p))).choose_spec u w

theorem isClosed_flatSurface {H : ℝ × ℝ × ℝ → ℝ} (hH : Continuous H) :
    IsClosed (flatSurface H) :=
  (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (hH.comp flatCoord.continuous) continuous_const)

theorem mem_flatSurface_iff (H : ℝ × ℝ × ℝ → ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) :
    p ∈ flatSurface H ↔ flatIncl (flatCoord p) = p ∧ H (flatCoord p) = 0 := by
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · refine Prod.ext (Prod.ext rfl (Prod.ext h.symm rfl)) rfl
  · rw [← h]
    rfl

/-- A regular point of the surface `H = 0` lies in a positive parametrization. -/
theorem exists_isPositiveChart_flatSurface {H : ℝ × ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p ∈ flatSurface H) (hd : fderiv ℝ H (flatCoord p) ≠ 0) :
    ∃ V φ, Knot.IsPositiveChart (flatSurface H) (flatCoframe H) V φ ∧ p ∈ φ '' V := by
  have hfd : ∀ (σ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (P v : ℝ × ℝ × ℝ),
      fderiv ℝ (fun P => H (σ P)) P v = fderiv ℝ H (σ P) (σ v) := by
    intro σ P v
    have h1 : HasFDerivAt (fun P => H (σ P)) ((fderiv ℝ H (σ P)).comp σ) P :=
      (hH.differentiable (by simp) _).hasFDerivAt.comp _ σ.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have key : ∀ σ τ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, (∀ P, τ (σ P) = P) → (∀ P, σ (τ P) = P) →
      (∀ (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) u w,
        det3 (D (1, 0, 0), D (0, 1, 0), D (0, 0, 1)) (σ u) (σ w) =
          det3 (D (σ (1, 0, 0)), D (σ (0, 1, 0)), D (σ (0, 0, 1))) u w) →
      fderiv ℝ H (flatCoord p) (σ (1, 0, 0)) ≠ 0 →
      ∃ V φ, Knot.IsPositiveChart (flatSurface H) (flatCoframe H) V φ ∧ p ∈ φ '' V := by
    intro σ τ hτσ hστ hdet hσ
    obtain ⟨hp1, hp2⟩ := (mem_flatSurface_iff H p).1 hp
    have h := exists_isPositiveChart_of_fst (S := flatSurface H) (c := flatCoframe H)
      (H := fun P => H (σ P)) (flatIncl.comp σ) (τ.comp flatCoord) (fun P => hτσ P)
      (hH.comp σ.contDiff)
      (fun x => by
        rw [mem_flatSurface_iff]
        show _ ↔ flatIncl (σ (τ (flatCoord x))) = x ∧ H (σ (τ (flatCoord x))) = 0
        rw [hστ])
      (fun P u w => by
        refine (wedge_flatCoframe H _ _ _).trans ((hdet (fderiv ℝ H (σ P)) u w).trans ?_)
        simp only [gradient3, hfd])
      (P₀ := τ (flatCoord p)) (by rw [hστ, hp2]) (by rwa [hfd, hστ])
    rwa [show (flatIncl.comp σ) (τ (flatCoord p)) = p from
      (congrArg flatIncl (hστ (flatCoord p))).trans hp1] at h
  by_cases h1 : fderiv ℝ H (flatCoord p) (1, 0, 0) = 0
  · by_cases h2 : fderiv ℝ H (flatCoord p) (0, 1, 0) = 0
    · refine key Knot.permBCA Knot.permCAB (fun _ => rfl) (fun _ => rfl) (fun D u w => ?_)
        fun h3 => hd (ContinuousLinearMap.ext fun v => ?_)
      · have hσ : ∀ v, Knot.permBCA v = (v.2.1, v.2.2, v.1) := fun _ => rfl
        simp only [det3, hσ]
        ring
      · rw [fderiv_eq_gradient3, gradient3, h1, h2,
          show fderiv ℝ H (flatCoord p) (0, 0, 1) = 0 from h3]
        simp
    · refine key Knot.permCAB Knot.permBCA (fun _ => rfl) (fun _ => rfl) (fun D u w => ?_) h2
      have hσ : ∀ v, Knot.permCAB v = (v.2.2, v.1, v.2.1) := fun _ => rfl
      simp only [det3, hσ]
      ring
  · exact key (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl) h1

end Flat

end FurtherTheorems.TangleMovie
