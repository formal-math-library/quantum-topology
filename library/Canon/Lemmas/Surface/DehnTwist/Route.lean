/-
Re-routing a closed curve cut into pieces in the closed triangles of a triangulated surface.
-/
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy

/-!
# Re-routing a cut closed curve

A closed curve of a triangulated surface which is cut into pieces in the closed triangles
(`Surface.PuncturedIdealTriangulation.IsPiecewiseLift`) is freely homotopic to the closed curve
obtained by replacing the paths of some of its pieces by other paths of the same triangles, as
long as the new junction points again correspond under the gluings of the sides.  The new
paths used here run along two segments.

## Main definitions

* `Surface.route`: the path along two segments, from `A` through `M` to `B`.
* `Surface.rerouteLift`: the paths of the pieces of the re-routed curve.

## Main statements

* `Surface.PuncturedIdealTriangulation.IsPiecewiseLift.exists_reroute`: the re-routed paths are
  the pieces of a closed curve which is freely homotopic to the given one.
-/

open Set

noncomputable section

namespace Surface

/-- The path of the plane of barycentric coordinates which runs, over the interval
`[t₀, t₁]`, along the segment from `A` to `M` in the first half of the interval and along the
segment from `M` to `B` in the second half. -/
def route (A M B : Fin 3 → ℝ) (t₀ t₁ s : ℝ) : Fin 3 → ℝ :=
  if (s - t₀) / (t₁ - t₀) ≤ 1 / 2 then
    (1 - 2 * ((s - t₀) / (t₁ - t₀))) • A + (2 * ((s - t₀) / (t₁ - t₀))) • M
  else (2 - 2 * ((s - t₀) / (t₁ - t₀))) • M + (2 * ((s - t₀) / (t₁ - t₀)) - 1) • B

/-- A route starts at its first point. -/
theorem route_left (A M B : Fin 3 → ℝ) (t₀ t₁ : ℝ) : route A M B t₀ t₁ t₀ = A := by
  simp [route]

/-- A route ends at its last point. -/
theorem route_right (A M B : Fin 3 → ℝ) {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    route A M B t₀ t₁ t₁ = B := by
  have h1 : (t₁ - t₀) / (t₁ - t₀) = 1 := div_self (sub_pos.2 h).ne'
  rw [route, h1, if_neg (by norm_num)]
  norm_num

/-- Translating the interval of a route translates the route. -/
theorem route_add (A M B : Fin 3 → ℝ) (t₀ t₁ s : ℝ) :
    route A M B (t₀ + 1) (t₁ + 1) (s + 1) = route A M B t₀ t₁ s := by
  rw [route, route, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- A route is continuous. -/
theorem continuous_route (A M B : Fin 3 → ℝ) (t₀ t₁ : ℝ) :
    Continuous (route A M B t₀ t₁) := by
  unfold route
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
  intro s hs
  rw [hs]
  norm_num

/-- A route between points of the closed triangle stays in the closed triangle. -/
theorem route_mem {A M B : Fin 3 → ℝ} (hA : A ∈ stdSimplex ℝ (Fin 3))
    (hM : M ∈ stdSimplex ℝ (Fin 3)) (hB : B ∈ stdSimplex ℝ (Fin 3)) {t₀ t₁ s : ℝ}
    (h : t₀ < t₁) (hs : s ∈ Icc t₀ t₁) : route A M B t₀ t₁ s ∈ stdSimplex ℝ (Fin 3) := by
  have h0 : 0 ≤ (s - t₀) / (t₁ - t₀) := div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 h).le
  have h1 : (s - t₀) / (t₁ - t₀) ≤ 1 := (div_le_one (sub_pos.2 h)).2 (sub_le_sub_right hs.2 _)
  unfold route
  split_ifs with hle
  · exact convex_stdSimplex ℝ (Fin 3) hA hM (by linarith) (by linarith) (by ring)
  · exact convex_stdSimplex ℝ (Fin 3) hM hB (by linarith) (by linarith) (by ring)

open Classical in
/-- The paths of the pieces of a re-routed curve: the piece `κ` keeps its path `y κ` unless it
is marked by `sp`, in which case it runs from `P κ` through `Mp κ` to `Q κ` along two
segments. -/
def rerouteLift (sp : ℤ → Prop) (P Mp Q : ℤ → Fin 3 → ℝ) (t : ℤ → ℝ)
    (y : ℤ → ℝ → Fin 3 → ℝ) (κ : ℤ) (s : ℝ) : Fin 3 → ℝ :=
  if sp κ then route (P κ) (Mp κ) (Q κ) (t κ) (t (κ + 1)) s else y κ s

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S V F E}

/-- The path of a piece of the re-routed curve starts at `P κ`. -/
theorem rerouteLift_left {sp : ℤ → Prop} {P Mp Q : ℤ → Fin 3 → ℝ} {t : ℤ → ℝ}
    {y : ℤ → ℝ → Fin 3 → ℝ} (hPy : ∀ κ, ¬ sp κ → P κ = y κ (t κ)) (κ : ℤ) :
    rerouteLift sp P Mp Q t y κ (t κ) = P κ := by
  unfold rerouteLift
  split_ifs with h
  · exact route_left _ _ _ _ _
  · exact (hPy κ h).symm

/-- The path of a piece of the re-routed curve ends at `Q κ`. -/
theorem rerouteLift_right {sp : ℤ → Prop} {P Mp Q : ℤ → Fin 3 → ℝ} {t : ℤ → ℝ}
    {y : ℤ → ℝ → Fin 3 → ℝ} (ht : StrictMono t) (hQy : ∀ κ, ¬ sp κ → Q κ = y κ (t (κ + 1)))
    (κ : ℤ) : rerouteLift sp P Mp Q t y κ (t (κ + 1)) = Q κ := by
  unfold rerouteLift
  split_ifs with h
  · exact route_right _ _ _ (ht (lt_add_one κ))
  · exact (hQy κ h).symm

/-- **Re-routing a closed curve cut into pieces.**  Let a closed curve be cut into pieces in
the closed triangles of `T`, consecutive pieces meeting in corresponding points of two glued
sides.  Replace the paths of the marked pieces by paths along two segments, from `P κ` through
`Mp κ` to `Q κ`, such that the new junction points again correspond under the gluings.  The
new paths are the pieces of a closed curve which is freely homotopic to the given one. -/
theorem PuncturedIdealTriangulation.IsPiecewiseLift.exists_reroute {γ : ℝ → S} {m : ℕ}
    {t : ℤ → ℝ} {f : ℤ → F} {y : ℤ → ℝ → Fin 3 → ℝ} (h : T.IsPiecewiseLift γ m t f y)
    (ht : StrictMono t) {a b : ℤ → Fin 3}
    (hne : ∀ κ, (f κ, b κ) ≠ (f (κ + 1), a (κ + 1)))
    (hside : ∀ κ, T.side (f κ) (b κ) = T.side (f (κ + 1)) (a (κ + 1)))
    (hflip : ∀ κ, IsSideFlip (b κ) (a (κ + 1)) (y κ (t (κ + 1))) (y (κ + 1) (t (κ + 1))))
    {sp : ℤ → Prop} {P Mp Q : ℤ → Fin 3 → ℝ} (hsp : ∀ κ, sp (κ + m) ↔ sp κ)
    (hP : ∀ κ, P (κ + m) = P κ) (hMp : ∀ κ, Mp (κ + m) = Mp κ) (hQ : ∀ κ, Q (κ + m) = Q κ)
    (hPy : ∀ κ, ¬ sp κ → P κ = y κ (t κ)) (hQy : ∀ κ, ¬ sp κ → Q κ = y κ (t (κ + 1)))
    (hPm : ∀ κ, sp κ → P κ ∈ stdSimplex ℝ (Fin 3))
    (hMm : ∀ κ, sp κ → Mp κ ∈ stdSimplex ℝ (Fin 3))
    (hQm : ∀ κ, sp κ → Q κ ∈ stdSimplex ℝ (Fin 3))
    (hPQ : ∀ κ, IsSideFlip (b κ) (a (κ + 1)) (Q κ) (P (κ + 1))) :
    ∃ Λ : ℝ → S, T.IsPiecewiseLift Λ m t f (rerouteLift sp P Mp Q t y) ∧
      LoopHomotopic γ Λ := by
  classical
  have hzflip : ∀ κ, IsSideFlip (b κ) (a (κ + 1)) (rerouteLift sp P Mp Q t y κ (t (κ + 1)))
      (rerouteLift sp P Mp Q t y (κ + 1) (t (κ + 1))) := fun κ => by
    rw [rerouteLift_right ht hQy, rerouteLift_left hPy]
    exact hPQ κ
  have hy : ∀ κ s, rerouteLift sp P Mp Q t y (κ + m) (s + 1) = rerouteLift sp P Mp Q t y κ s := by
    intro κ s
    have e1 : t (κ + m + 1) = t (κ + 1) + 1 := by
      rw [show κ + (m : ℤ) + 1 = κ + 1 + m by ring, h.t_add]
    unfold rerouteLift
    simp only [hP, hMp, hQ, h.t_add, e1, route_add, h.y_add]
    exact if_congr (hsp κ) rfl rfl
  have hc : ∀ κ, ContinuousOn (rerouteLift sp P Mp Q t y κ) (Icc (t κ) (t (κ + 1))) := by
    intro κ
    unfold rerouteLift
    split_ifs with hs
    · exact (continuous_route _ _ _ _ _).continuousOn
    · exact h.continuousOn κ
  have hmem : ∀ κ, ∀ s ∈ Icc (t κ) (t (κ + 1)),
      rerouteLift sp P Mp Q t y κ s ∈ stdSimplex ℝ (Fin 3) := by
    intro κ s hs
    unfold rerouteLift
    split_ifs with hsp'
    · exact route_mem (hPm κ hsp') (hMm κ hsp') (hQm κ hsp') (ht (lt_add_one κ)) hs
    · exact h.mem hs
  obtain ⟨Λ, hΛ⟩ := T.exists_isPiecewiseLift (y := rerouteLift sp P Mp Q t y) h.pos h.monotone
    h.t_add h.f_add hy hc hmem fun κ h1 h2 =>
      T.faceMap_eq_of_isSideFlip (hne κ) (hside κ) (hzflip κ) h1 h2
  exact ⟨Λ, hΛ, h.loopHomotopic_of_isSideFlip hΛ fun κ =>
    ⟨b κ, a (κ + 1), hne κ, hside κ, hflip κ, hzflip κ⟩⟩

end Surface
