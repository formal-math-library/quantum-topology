/-
Grafting the graph of a function into the frame of a vertex of a marked diagram.
-/
import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Frame
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Graph

/-!
# Grafting a graph into the frame of a vertex

Let `e`, `ρ` be coordinates adapted to a vertex of a marked diagram `D`, passed at the parameters
`s₀` of the `i`-th circle and `t₀` of the `j`-th circle: in the window `|X| < 6` the first branch
is the horizontal axis `X ↦ (X, 0)` and the second branch is the diagonal `T ↦ (T, T)`.  For a
*profile* `G`, a smooth function which vanishes for `5 ≤ |X|`, stays in the window and meets the
diagonal transversally, the *graft* of `G` is the marked diagram whose first branch is replaced,
in the window, by the graph `X ↦ (X, G X)`.  Its vertices in the window are the points `(X, X)`
with `G X = X`, and their marks are prescribed by two predicates `mA`, `mB` on the real line: the
half-branch ahead of the vertex with coordinate `X` bounds the marked corner on the grafted
branch if `mA X`, and on the diagonal if `mB X`.  Outside the window nothing changes.

## Main definitions and results

* `Diagram.IsProfile`: the profiles.
* `Diagram.InWindow`: a parameter lies in the window of a branch.
* `Diagram.MarkedDiagram.IsVertexFrame.graft`: the graft, as a marked diagram.
* `Diagram.MarkedDiagram.IsVertexFrame.graft_apply_fst`, `graft_apply_of_not_inWindow`,
  `graft_isAhead_fst`, `graft_isAhead_snd`, `graft_isAhead_of_not_inWindow`: its curves and
  marks.
* `Diagram.MarkedDiagram.IsVertexFrame.hasDerivAt_chart_graft_fst`,
  `hasDerivAt_chart_graft_snd`: the velocities of its two branches in the window, read in the
  coordinates.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- A **profile**: a smooth function on the real line which vanishes at the points of absolute
value at least `5`, takes values of absolute value less than `6`, and whose graph meets the
diagonal transversally. -/
structure IsProfile (G : ℝ → ℝ) : Prop where
  /-- A profile is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- A profile vanishes at the points of absolute value at least `5`. -/
  eq_zero : ∀ X : ℝ, 5 ≤ |X| → G X = 0
  /-- A profile takes values of absolute value less than `6`. -/
  abs_lt : ∀ X : ℝ, |G X| < 6
  /-- The graph of a profile meets the diagonal transversally. -/
  deriv_ne_one : ∀ X : ℝ, G X = X → deriv G X ≠ 1

/-- The parameter `u` of the `k`-th circle lies in the window around the base parameter `s₀` of
the `i`-th circle: the circles are the same and the local coordinate of `u` is less than `6` in
absolute value. -/
def InWindow {n : ℕ} (i : Fin n) (s₀ ρ : ℝ) (k : Fin n) (u : ℝ) : Prop :=
  k = i ∧ |circleCoord s₀ ρ u| < 6

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {D : MarkedDiagram J F n} {i j : Fin n} {s₀ t₀ : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ρ : ℝ} {G : ℝ → ℝ}

/-- Two curves on the surface through one point whose velocities read in smooth local
coordinates are linearly independent have linearly independent velocities. -/
theorem linearIndependent_mfderiv_of_chart
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source) {γ₁ γ₂ : ℝ → F} {s t : ℝ}
    (h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ₁ s) (h₂ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ₂ t)
    (h : γ₁ s = γ₂ t) (hs : γ₁ s ∈ e.source)
    (hli : LinearIndependent ℝ ![deriv (fun u => e (γ₁ u)) s, deriv (fun u => e (γ₂ u)) t]) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) J γ₁ s (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) J γ₂ t (1 : ℝ)] : Fin 2 → E) := by
  rw [deriv_chart_comp_eq he h₁ hs, deriv_chart_comp_eq he h₂ (h ▸ hs)] at hli
  have key : ∀ (y y' : F) (v w : E), y = y' →
      LinearIndependent ℝ
        ![(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y' : E →L[ℝ] EuclideanSpace ℝ (Fin 2))
            w] →
      LinearIndependent ℝ ![v, w] := by
    rintro y _ v w rfl hvw
    have h2 : ![(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :
          E →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) w] =
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :
          E →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap ∘ ![v, w] := by
      funext k
      fin_cases k <;> rfl
    rw [h2] at hvw
    exact LinearIndependent.of_comp _ hvw
  exact key _ _ _ _ h hli

/-- The curves of the graft of the function `G`: on the window of the `i`-th circle around `s₀`
the curve is the graph of `G` read in the coordinates `e`, elsewhere it is the curve of `D`. -/
def graftFun (D : MarkedDiagram J F n) (i : Fin n) (s₀ : ℝ)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (G : ℝ → ℝ) (k : Fin n)
    (u : ℝ) : F :=
  open Classical in
  if InWindow i s₀ ρ k u then e.symm !₂[circleCoord s₀ ρ u, G (circleCoord s₀ ρ u)] else D k u

/-- The marks of the graft of the function `G` with the marks `mA` on the grafted branch and
`mB` on the diagonal: a parameter of a window carries a mark if its coordinate `X` is that of a
vertex, `G X = X`, and the predicate of its branch holds at `X`; the other parameters keep the
marks of `D`. -/
def graftMark (D : MarkedDiagram J F n) (i j : Fin n) (s₀ t₀ ρ : ℝ) (G : ℝ → ℝ)
    (mA mB : ℝ → Prop) (k : Fin n) (u : ℝ) : Prop :=
  (InWindow i s₀ ρ k u ∧ G (circleCoord s₀ ρ u) = circleCoord s₀ ρ u ∧
      mA (circleCoord s₀ ρ u)) ∨
    (InWindow j t₀ ρ k u ∧ G (circleCoord t₀ ρ u) = circleCoord t₀ ρ u ∧
      mB (circleCoord t₀ ρ u)) ∨
    (¬ InWindow i s₀ ρ k u ∧ ¬ InWindow j t₀ ρ k u ∧ D.IsAhead k u)

/-- The windows are invariant under a full turn of the circle. -/
theorem inWindow_add_two_pi (i : Fin n) (s₀ ρ : ℝ) (k : Fin n) (u : ℝ) :
    InWindow i s₀ ρ k (u + 2 * Real.pi) ↔ InWindow i s₀ ρ k u := by
  unfold InWindow
  rw [circleCoord_add_two_pi]

/-- The curve of the graft on the window. -/
theorem graftFun_of_abs_lt (D : MarkedDiagram J F n) {u : ℝ} (hu : |circleCoord s₀ ρ u| < 6) :
    D.graftFun i s₀ e ρ G i u = e.symm !₂[circleCoord s₀ ρ u, G (circleCoord s₀ ρ u)] :=
  if_pos ⟨rfl, hu⟩

/-- The curves of the graft outside the window. -/
theorem graftFun_of_not_inWindow {k : Fin n} {u : ℝ} (h : ¬ InWindow i s₀ ρ k u) :
    D.graftFun i s₀ e ρ G k u = D k u :=
  if_neg h

/-- The curves of the graft have period `2π`. -/
theorem graftFun_periodic (D : MarkedDiagram J F n) (i : Fin n) (s₀ : ℝ)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (G : ℝ → ℝ) (k : Fin n) :
    Function.Periodic (D.graftFun i s₀ e ρ G k) (2 * Real.pi) := by
  intro u
  by_cases hw : InWindow i s₀ ρ k u
  · have hw' := (inWindow_add_two_pi i s₀ ρ k u).2 hw
    obtain ⟨hki, hw⟩ := hw
    subst hki
    rw [graftFun_of_abs_lt D hw, graftFun_of_abs_lt D hw'.2, circleCoord_add_two_pi]
  · have hw' : ¬ InWindow i s₀ ρ k (u + 2 * Real.pi) := fun h =>
      hw ((inWindow_add_two_pi i s₀ ρ k u).1 h)
    rw [graftFun_of_not_inWindow hw, graftFun_of_not_inWindow hw', D.periodic k u]

namespace IsVertexFrame

/-- The points with both coordinates less than `6` in absolute value lie in the image of the
coordinates of a vertex frame. -/
theorem mem_target (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {x y : ℝ} (hx : |x| < 6) (hy : |y| < 6) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ e.target :=
  hf.window_subset ⟨by simpa using hx, by simpa using hy⟩

/-- In a vertex frame the first branch at a parameter of its window has the coordinates
`(X, 0)`, where `X` is the local coordinate of the parameter. -/
theorem apply_eq_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) :
    D i u ∈ e.source ∧ e (D i u) = !₂[circleCoord s₀ ρ u, 0] := by
  obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord s₀ hf.pos.ne' u
  have h1 : D i u = D i (s₀ + ρ * circleCoord s₀ ρ u) := by
    conv_lhs => rw [hm]
    exact (D.periodic i).int_mul m _
  rw [h1]
  exact hf.apply_fst _ hu

/-- In a vertex frame the second branch at a parameter of its window has the coordinates
`(T, T)`, where `T` is the local coordinate of the parameter. -/
theorem apply_eq_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord t₀ ρ u| < 6) :
    D j u ∈ e.source ∧ e (D j u) = !₂[circleCoord t₀ ρ u, circleCoord t₀ ρ u] := by
  obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord t₀ hf.pos.ne' u
  have h1 : D j u = D j (t₀ + ρ * circleCoord t₀ ρ u) := by
    conv_lhs => rw [hm]
    exact (D.periodic j).int_mul m _
  rw [h1]
  exact hf.apply_snd _ hu

/-- The two base parameters of a vertex frame are different points of the circles. -/
theorem not_sameParam (hf : D.IsVertexFrame i j s₀ t₀ e ρ) : ¬ SameParam i j s₀ t₀ := by
  rintro ⟨rfl, m, hm⟩
  have h1 := (hf.apply_fst 1 (by norm_num)).2
  have h2 := (hf.apply_snd 1 (by norm_num)).2
  have h3 : D i (s₀ + ρ * 1) = D i (t₀ + ρ * 1) := by
    have h4 : s₀ + ρ * 1 = t₀ + ρ * 1 + m * (2 * Real.pi) := by linarith
    rw [h4]
    exact (D.periodic i).int_mul m _
  rw [h3, h2, vec2_eq_iff] at h1
  exact one_ne_zero h1.2

/-- The two windows of a vertex frame are disjoint. -/
theorem not_inWindow_both (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {k : Fin n} {u : ℝ}
    (h1 : InWindow i s₀ ρ k u) (h2 : InWindow j t₀ ρ k u) : False := by
  obtain ⟨hki, h1⟩ := h1
  obtain ⟨hkj, h2⟩ := h2
  subst hki
  subst hkj
  have h3 := (hf.apply_eq_fst h1).2
  have h4 := (hf.apply_eq_snd h2).2
  rw [h3, vec2_eq_iff] at h4
  have hT : circleCoord t₀ ρ u = 0 := h4.2.symm
  have hX : circleCoord s₀ ρ u = 0 := h4.1.trans hT
  obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord s₀ hf.pos.ne' u
  obtain ⟨m', hm'⟩ := exists_int_eq_add_circleCoord t₀ hf.pos.ne' u
  rw [hX] at hm
  rw [hT] at hm'
  refine hf.not_sameParam ⟨rfl, m' - m, ?_⟩
  push_cast
  linarith

/-- A parameter of the first window and a parameter of the second window of a vertex frame are
different points of the circles. -/
theorem not_sameParam_of_abs_lt (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u w : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) (hw : |circleCoord t₀ ρ w| < 6) : ¬ SameParam i j u w := by
  intro h
  have h1 : circleCoord t₀ ρ u = circleCoord t₀ ρ w := circleCoord_eq_of_sameParam h
  exact hf.not_inWindow_both ⟨rfl, hu⟩ ⟨h.1, h1 ▸ hw⟩

/-- A point of the diagram which is a point of the first branch at a parameter of its window is
passed at a parameter of one of the two windows. -/
theorem inWindow_of_eq (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {k l : Fin n} {u t : ℝ}
    (h : D k u = D l t) (hl : InWindow i s₀ ρ l t) :
    InWindow i s₀ ρ k u ∨ InWindow j t₀ ρ k u := by
  obtain ⟨hli, hl⟩ := hl
  subst hli
  obtain ⟨h1, h2⟩ := hf.apply_eq_fst hl
  rw [← h] at h1 h2
  refine hf.isolated k u h1 ?_ ?_
  · rw [h2]
    simpa using hl
  · rw [h2]
    simp

/-- The point of the graft at a parameter of the window lies in the domain of the coordinates and
has the coordinates `(X, G X)`. -/
theorem chart_graftFun (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G) {u : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) :
    D.graftFun i s₀ e ρ G i u ∈ e.source ∧
      e (D.graftFun i s₀ e ρ G i u) = !₂[circleCoord s₀ ρ u, G (circleCoord s₀ ρ u)] := by
  have h1 := hf.mem_target hu (hG.abs_lt (circleCoord s₀ ρ u))
  rw [graftFun_of_abs_lt D hu]
  exact ⟨e.map_target h1, e.right_inv h1⟩

/-- The graft agrees with the diagram at the parameters at whose local coordinate the grafted
function vanishes. -/
theorem graftFun_eq_of_eq_zero (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {k : Fin n} {u : ℝ}
    (hu : G (circleCoord s₀ ρ u) = 0) : D.graftFun i s₀ e ρ G k u = D k u := by
  by_cases hw : InWindow i s₀ ρ k u
  · obtain ⟨hki, hw⟩ := hw
    subst hki
    rw [graftFun_of_abs_lt D hw, hu, ← (hf.apply_eq_fst hw).2]
    exact e.left_inv (hf.apply_eq_fst hw).1
  · exact graftFun_of_not_inWindow hw

/-- The graft agrees with the diagram at the parameters whose local coordinate is at least `5`
in absolute value. -/
theorem graftFun_eq_of_five_le (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    {k : Fin n} {u : ℝ} (hu : 5 ≤ |circleCoord s₀ ρ u|) : D.graftFun i s₀ e ρ G k u = D k u :=
  hf.graftFun_eq_of_eq_zero (hG.eq_zero _ hu)

/-- Near a parameter of the window, the graft is the graph of `G` run through at constant
horizontal speed. -/
theorem eventually_graftFun_eq (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) :
    ∀ᶠ w in 𝓝 u, D.graftFun i s₀ e ρ G i w =
      e.symm !₂[circleCoord s₀ ρ u + (w - u) / ρ, G (circleCoord s₀ ρ u + (w - u) / ρ)] := by
  filter_upwards [eventually_circleCoord_eq hf.pos hf.lt_pi hu,
    eventually_abs_circleCoord_lt hf.pos hf.lt_pi hu] with w hw1 hw2
  rw [graftFun_of_abs_lt D hw2, hw1]

/-- Near a parameter outside the window, the graft is the diagram. -/
theorem eventually_graftFun_eq_of_not_inWindow (hf : D.IsVertexFrame i j s₀ t₀ e ρ)
    (hG : IsProfile G) {k : Fin n} {u : ℝ} (h : ¬ InWindow i s₀ ρ k u) :
    ∀ᶠ w in 𝓝 u, D.graftFun i s₀ e ρ G k w = D k w := by
  by_cases hk : k = i
  · subst hk
    have h6 : ¬ |circleCoord s₀ ρ u| < 6 := fun h' => h ⟨rfl, h'⟩
    have hc : Continuous fun w : ℝ => |u - w| := by fun_prop
    have h1 : ∀ᶠ w in 𝓝 u, |u - w| < 1 * ρ := by
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      simpa using hf.pos
    filter_upwards [h1] with w hw
    refine hf.graftFun_eq_of_five_le hG (le_of_not_gt fun h5 => h6 ?_)
    have h7 := abs_circleCoord_lt_of_near hf.pos (by linarith [hf.lt_pi]) zero_le_one h5 hw
    linarith
  · exact Filter.Eventually.of_forall fun w => graftFun_of_not_inWindow fun hw => hk hw.1

/-- The curves of the graft are smooth. -/
theorem contMDiff_graftFun (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G) (k : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) J ∞ (D.graftFun i s₀ e ρ G k) := by
  intro u
  by_cases hw : InWindow i s₀ ρ k u
  · obtain ⟨hki, hw⟩ := hw
    subst hki
    have h1 : (!₂[circleCoord s₀ ρ u + (u - u) / ρ, G (circleCoord s₀ ρ u + (u - u) / ρ)] :
        EuclideanSpace ℝ (Fin 2)) ∈ e.target := by
      rw [sub_self, zero_div, add_zero]
      exact hf.mem_target hw (hG.abs_lt _)
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm
        (!₂[circleCoord s₀ ρ u + (u - u) / ρ, G (circleCoord s₀ ρ u + (u - u) / ρ)] :
          EuclideanSpace ℝ (Fin 2)) :=
      hf.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds h1)
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun w : ℝ => (!₂[circleCoord s₀ ρ u + (w - u) / ρ,
          G (circleCoord s₀ ρ u + (w - u) / ρ)] : EuclideanSpace ℝ (Fin 2))) u :=
      (contDiff_graph hG.contDiff _ u ρ).contMDiff.contMDiffAt
    exact (h2.comp u h3).congr_of_eventuallyEq (hf.eventually_graftFun_eq hw)
  · exact ((D.contMDiff k).contMDiffAt).congr_of_eventuallyEq
      (hf.eventually_graftFun_eq_of_not_inWindow hG hw)

/-- The velocity, read in the coordinates, of the graft at a parameter of the window. -/
theorem hasDerivAt_chart_graftFun (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    {u : ℝ} (hu : |circleCoord s₀ ρ u| < 6) :
    HasDerivAt (fun w => e (D.graftFun i s₀ e ρ G i w))
      !₂[1 / ρ, deriv G (circleCoord s₀ ρ u) / ρ] u := by
  have h1 : HasDerivAt G (deriv G (circleCoord s₀ ρ u)) (circleCoord s₀ ρ u) :=
    (hG.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  refine (hasDerivAt_graph h1 u ρ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_circleCoord_eq hf.pos hf.lt_pi hu,
    eventually_abs_circleCoord_lt hf.pos hf.lt_pi hu] with w hw1 hw2
  rw [(hf.chart_graftFun hG hw2).2, hw1]

/-- The velocity, read in the coordinates, of the second branch at a parameter of its window. -/
theorem hasDerivAt_chart_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u : ℝ}
    (hu : |circleCoord t₀ ρ u| < 6) :
    HasDerivAt (fun w => e (D j w)) !₂[1 / ρ, 1 / ρ] u := by
  refine (hasDerivAt_graph (hasDerivAt_id (circleCoord t₀ ρ u)) u ρ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_circleCoord_eq hf.pos hf.lt_pi hu,
    eventually_abs_circleCoord_lt hf.pos hf.lt_pi hu] with w hw1 hw2
  rw [(hf.apply_eq_snd hw2).2, hw1]
  rfl

/-- The velocity of the curves of the graft vanishes nowhere. -/
theorem mfderiv_graftFun_ne_zero (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (k : Fin n) (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) J (D.graftFun i s₀ e ρ G k) u ≠ 0 := by
  by_cases hw : InWindow i s₀ ρ k u
  · obtain ⟨hki, hw⟩ := hw
    subst hki
    intro h0
    have h1 : deriv (fun w => e (D.graftFun k s₀ e ρ G k w)) u = 0 := by
      rw [deriv_chart_comp_eq hf.contMDiffOn
        ((hf.contMDiff_graftFun hG k u).mdifferentiableAt (by simp))
        (hf.chart_graftFun hG hw).1, h0]
      exact map_zero _
    rw [(hf.hasDerivAt_chart_graftFun hG hw).deriv] at h1
    have h2 := congrFun (congrArg WithLp.ofLp h1) 0
    have h3 : ρ = 0 := by simpa using h2
    exact hf.pos.ne' h3
  · rw [Filter.EventuallyEq.mfderiv_eq (hf.eventually_graftFun_eq_of_not_inWindow hG hw)]
    exact D.mfderiv_ne_zero' k u

/-- Two parameters of the window at which the graft passes through the same point are the same
point of the circle. -/
theorem sameParam_of_graftFun_eq (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    {k l : Fin n} {s t : ℝ} (hk : InWindow i s₀ ρ k s) (hl : InWindow i s₀ ρ l t)
    (h : D.graftFun i s₀ e ρ G k s = D.graftFun i s₀ e ρ G l t) : SameParam k l s t := by
  obtain ⟨hki, hk⟩ := hk
  obtain ⟨hli, hl⟩ := hl
  subst hki
  subst hli
  have h1 := (hf.chart_graftFun hG hk).2
  have h2 := (hf.chart_graftFun hG hl).2
  rw [h, h2, vec2_eq_iff] at h1
  exact sameParam_of_circleCoord_eq hf.pos.ne' _ h1.1.symm

/-- If the graft passes through the same point at a parameter of the window and at a parameter
outside the window, then the second is a parameter of the window of the second branch with the
same local coordinate, and this coordinate is that of a point where the graph of `G` meets the
diagonal. -/
theorem of_graftFun_eq (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G) {l : Fin n}
    {s t : ℝ} (hs : |circleCoord s₀ ρ s| < 6) (hl : ¬ InWindow i s₀ ρ l t)
    (h : D.graftFun i s₀ e ρ G i s = D.graftFun i s₀ e ρ G l t) :
    l = j ∧ |circleCoord t₀ ρ t| < 6 ∧ circleCoord t₀ ρ t = circleCoord s₀ ρ s ∧
      G (circleCoord s₀ ρ s) = circleCoord s₀ ρ s := by
  rw [graftFun_of_not_inWindow hl] at h
  obtain ⟨h1, h2⟩ := hf.chart_graftFun hG hs
  rw [h] at h1 h2
  rcases hf.isolated l t h1 (by rw [h2]; simpa using hs)
    (by rw [h2]; simpa using hG.abs_lt _) with h3 | ⟨hlj, h3⟩
  · exact (hl h3).elim
  · subst hlj
    have h4 := (hf.apply_eq_snd h3).2
    rw [h2, vec2_eq_iff] at h4
    exact ⟨rfl, h3, h4.1.symm, h4.2.trans h4.1.symm⟩

/-- The graft passes through the point with coordinates `(X, X)` on both branches when the graph
of `G` meets the diagonal over `X`. -/
theorem graftFun_fst_eq_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {u w : ℝ}
    (hu : |circleCoord s₀ ρ u| < 6) (hw : circleCoord t₀ ρ w = circleCoord s₀ ρ u)
    (hG : G (circleCoord s₀ ρ u) = circleCoord s₀ ρ u) :
    D.graftFun i s₀ e ρ G i u = D.graftFun i s₀ e ρ G j w := by
  have hw' : |circleCoord t₀ ρ w| < 6 := hw ▸ hu
  have h1 : ¬ InWindow i s₀ ρ j w := fun h => hf.not_inWindow_both h ⟨rfl, hw'⟩
  rw [graftFun_of_not_inWindow h1, graftFun_of_abs_lt D hu, hG, ← hw,
    ← (hf.apply_eq_snd hw').2]
  exact e.left_inv (hf.apply_eq_snd hw').1

/-- Double points of the graft are transversal: the case of a parameter of the window and a
parameter outside. -/
theorem transversal_graftFun_aux (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    {l : Fin n} {s t : ℝ} (hs : |circleCoord s₀ ρ s| < 6) (hl : ¬ InWindow i s₀ ρ l t)
    (h : D.graftFun i s₀ e ρ G i s = D.graftFun i s₀ e ρ G l t) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) J (D.graftFun i s₀ e ρ G i) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) J (D.graftFun i s₀ e ρ G l) t (1 : ℝ)] : Fin 2 → E) := by
  obtain ⟨hlj, ht, -, hGX⟩ := hf.of_graftFun_eq hG hs hl h
  subst hlj
  refine linearIndependent_mfderiv_of_chart hf.contMDiffOn
    ((hf.contMDiff_graftFun hG i s).mdifferentiableAt (by simp))
    ((hf.contMDiff_graftFun hG l t).mdifferentiableAt (by simp)) h
    (hf.chart_graftFun hG hs).1 ?_
  have h1 : deriv (fun u => e (D.graftFun i s₀ e ρ G l u)) t = deriv (fun u => e (D l u)) t := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hf.eventually_graftFun_eq_of_not_inWindow hG hl] with w hw
    rw [hw]
  rw [h1, (hf.hasDerivAt_chart_graftFun hG hs).deriv, (hf.hasDerivAt_chart_snd ht).deriv]
  refine linearIndependent_of_planeDet_ne_zero ?_
  have h2 : planeDet (!₂[1 / ρ, deriv G (circleCoord s₀ ρ s) / ρ] : EuclideanSpace ℝ (Fin 2))
      !₂[1 / ρ, 1 / ρ] = (1 - deriv G (circleCoord s₀ ρ s)) / ρ ^ 2 := by
    simp only [planeDet]
    simp
    field_simp
  rw [h2]
  have h3 : 1 - deriv G (circleCoord s₀ ρ s) ≠ 0 := fun h0 =>
    hG.deriv_ne_one _ hGX (by linarith)
  exact div_ne_zero h3 (pow_ne_zero 2 hf.pos.ne')

/-- Double points of the graft are transversal. -/
theorem transversal_graftFun (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    {k l : Fin n} {s t : ℝ} (h : D.graftFun i s₀ e ρ G k s = D.graftFun i s₀ e ρ G l t)
    (hne : ¬ SameParam k l s t) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) J (D.graftFun i s₀ e ρ G k) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) J (D.graftFun i s₀ e ρ G l) t (1 : ℝ)] : Fin 2 → E) := by
  by_cases hk : InWindow i s₀ ρ k s <;> by_cases hl : InWindow i s₀ ρ l t
  · exact (hne (hf.sameParam_of_graftFun_eq hG hk hl h)).elim
  · obtain ⟨hki, hk⟩ := hk
    subst hki
    exact hf.transversal_graftFun_aux hG hk hl h
  · obtain ⟨hli, hl⟩ := hl
    subst hli
    exact LinearIndependent.pair_symm_iff.1 (hf.transversal_graftFun_aux hG hl hk h.symm)
  · rw [Filter.EventuallyEq.mfderiv_eq (hf.eventually_graftFun_eq_of_not_inWindow hG hk),
      Filter.EventuallyEq.mfderiv_eq (hf.eventually_graftFun_eq_of_not_inWindow hG hl)]
    rw [graftFun_of_not_inWindow hk, graftFun_of_not_inWindow hl] at h
    exact D.transversal h hne

/-- The graft has no triple points. -/
theorem no_triple_graftFun (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    {k l m : Fin n} {s t u : ℝ} (h : D.graftFun i s₀ e ρ G k s = D.graftFun i s₀ e ρ G l t)
    (h' : D.graftFun i s₀ e ρ G l t = D.graftFun i s₀ e ρ G m u) :
    SameParam k l s t ∨ SameParam l m t u ∨ SameParam k m s u := by
  by_cases hk : InWindow i s₀ ρ k s <;> by_cases hl : InWindow i s₀ ρ l t <;>
    by_cases hm : InWindow i s₀ ρ m u
  · exact Or.inl (hf.sameParam_of_graftFun_eq hG hk hl h)
  · exact Or.inl (hf.sameParam_of_graftFun_eq hG hk hl h)
  · exact Or.inr (Or.inr (hf.sameParam_of_graftFun_eq hG hk hm (h.trans h')))
  · obtain ⟨hki, hk⟩ := hk
    subst hki
    obtain ⟨hlj, -, h1, -⟩ := hf.of_graftFun_eq hG hk hl h
    obtain ⟨hmj, -, h2, -⟩ := hf.of_graftFun_eq hG hk hm (h.trans h')
    subst hlj
    subst hmj
    exact Or.inr (Or.inl (sameParam_of_circleCoord_eq hf.pos.ne' _ (h1.trans h2.symm)))
  · exact Or.inr (Or.inl (hf.sameParam_of_graftFun_eq hG hl hm h'))
  · obtain ⟨hli, hl⟩ := hl
    subst hli
    obtain ⟨hkj, -, h1, -⟩ := hf.of_graftFun_eq hG hl hk h.symm
    obtain ⟨hmj, -, h2, -⟩ := hf.of_graftFun_eq hG hl hm h'
    subst hkj
    subst hmj
    exact Or.inr (Or.inr (sameParam_of_circleCoord_eq hf.pos.ne' _ (h1.trans h2.symm)))
  · obtain ⟨hmi, hm⟩ := hm
    subst hmi
    obtain ⟨hlj, -, h1, -⟩ := hf.of_graftFun_eq hG hm hl h'.symm
    obtain ⟨hkj, -, h2, -⟩ := hf.of_graftFun_eq hG hm hk (h.trans h').symm
    subst hlj
    subst hkj
    exact Or.inl (sameParam_of_circleCoord_eq hf.pos.ne' _ (h2.trans h1.symm))
  · rw [graftFun_of_not_inWindow hk, graftFun_of_not_inWindow hl] at h
    rw [graftFun_of_not_inWindow hl, graftFun_of_not_inWindow hm] at h'
    exact D.no_triple h h'

/-- A mark of the graft sits at a parameter of a vertex of the graft. -/
theorem graftMark_crossing (hf : D.IsVertexFrame i j s₀ t₀ e ρ)
    {mA mB : ℝ → Prop} {k : Fin n} {u : ℝ} (h : D.graftMark i j s₀ t₀ ρ G mA mB k u) :
    ∃ l t, D.graftFun i s₀ e ρ G k u = D.graftFun i s₀ e ρ G l t ∧ ¬ SameParam k l u t := by
  rcases h with ⟨⟨hki, hu⟩, hGX, -⟩ | ⟨⟨hkj, hu⟩, hGT, -⟩ | ⟨hk, hk', hD⟩
  · subst hki
    have h1 : |ρ * circleCoord s₀ ρ u| < Real.pi := by
      rw [abs_mul, abs_of_pos hf.pos]
      nlinarith [hf.pos, hf.lt_pi]
    have h2 : circleCoord t₀ ρ (t₀ + ρ * circleCoord s₀ ρ u) = circleCoord s₀ ρ u :=
      circleCoord_base_add hf.pos.ne' h1
    exact ⟨j, t₀ + ρ * circleCoord s₀ ρ u, hf.graftFun_fst_eq_snd hu h2 hGX,
      hf.not_sameParam_of_abs_lt hu (by rw [h2]; exact hu)⟩
  · subst hkj
    have h1 : |ρ * circleCoord t₀ ρ u| < Real.pi := by
      rw [abs_mul, abs_of_pos hf.pos]
      nlinarith [hf.pos, hf.lt_pi]
    have h2 : circleCoord s₀ ρ (s₀ + ρ * circleCoord t₀ ρ u) = circleCoord t₀ ρ u :=
      circleCoord_base_add hf.pos.ne' h1
    have h3 : |circleCoord s₀ ρ (s₀ + ρ * circleCoord t₀ ρ u)| < 6 := by
      rw [h2]
      exact hu
    refine ⟨i, s₀ + ρ * circleCoord t₀ ρ u,
      (hf.graftFun_fst_eq_snd h3 h2.symm (by rw [h2]; exact hGT)).symm, fun hsame => ?_⟩
    exact hf.not_sameParam_of_abs_lt h3 hu ⟨hsame.1.symm, by
      obtain ⟨-, m, hm⟩ := hsame
      exact ⟨-m, by push_cast; linarith⟩⟩
  · obtain ⟨l, t, hlt, hne⟩ := D.isAhead_crossing hD
    have hl : ¬ InWindow i s₀ ρ l t := fun hl => by
      rcases hf.inWindow_of_eq hlt hl with h1 | h1
      · exact hk h1
      · exact hk' h1
    exact ⟨l, t, by rw [graftFun_of_not_inWindow hk, graftFun_of_not_inWindow hl, hlt], hne⟩

/-- The **graft** of the profile `G` into a vertex frame of the marked diagram `D`, with the
marks `mA` on the grafted branch and `mB` on the second branch: in the window the first branch
is replaced by the graph of `G`, and the vertex over the coordinate `X` of a point where the
graph meets the diagonal has its marked corner bounded by the half-branch ahead on the grafted
branch if `mA X`, and by the half-branch ahead on the diagonal if `mB X`. -/
def graft (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G) (mA mB : ℝ → Prop) :
    MarkedDiagram J F n where
  toFun := D.graftFun i s₀ e ρ G
  isManifold := D.isManifold
  t2Space := D.t2Space
  finrank_eq_two' := D.finrank_eq_two'
  contMDiff' := hf.contMDiff_graftFun hG
  periodic' := D.graftFun_periodic i s₀ e ρ G
  interior' k u := by
    by_cases hw : InWindow i s₀ ρ k u
    · obtain ⟨hki, hw⟩ := hw
      subst hki
      exact hf.isInteriorPoint _ (hf.chart_graftFun hG hw).1
    · rw [graftFun_of_not_inWindow hw]
      exact D.interior' k u
  mfderiv_ne_zero' := hf.mfderiv_graftFun_ne_zero hG
  transversal' _ _ _ _ h hne := hf.transversal_graftFun hG h hne
  no_triple' _ _ _ _ _ _ h h' := hf.no_triple_graftFun hG h h'
  IsAhead := D.graftMark i j s₀ t₀ ρ G mA mB
  isAhead_periodic' k u := by
    simp only [graftMark, InWindow, circleCoord_add_two_pi, D.isAhead_periodic]
  isAhead_crossing' _ _ h := hf.graftMark_crossing h

/-- The curves of the graft. -/
theorem graft_apply (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G) (mA mB : ℝ → Prop)
    (k : Fin n) (u : ℝ) : hf.graft hG mA mB k u = D.graftFun i s₀ e ρ G k u :=
  rfl

/-- The graft on the window of the first branch. -/
theorem graft_apply_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {u : ℝ} (hu : |circleCoord s₀ ρ u| < 6) :
    hf.graft hG mA mB i u ∈ e.source ∧
      e (hf.graft hG mA mB i u) = !₂[circleCoord s₀ ρ u, G (circleCoord s₀ ρ u)] :=
  hf.chart_graftFun hG hu

/-- The graft outside the window of the first branch. -/
theorem graft_apply_of_not_inWindow (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {k : Fin n} {u : ℝ} (h : ¬ InWindow i s₀ ρ k u) :
    hf.graft hG mA mB k u = D k u :=
  graftFun_of_not_inWindow h

/-- The graft on the window of the second branch. -/
theorem graft_apply_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {u : ℝ} (hu : |circleCoord t₀ ρ u| < 6) :
    hf.graft hG mA mB j u ∈ e.source ∧
      e (hf.graft hG mA mB j u) = !₂[circleCoord t₀ ρ u, circleCoord t₀ ρ u] := by
  rw [hf.graft_apply_of_not_inWindow hG mA mB fun h => hf.not_inWindow_both h ⟨rfl, hu⟩]
  exact hf.apply_eq_snd hu

/-- The velocity, read in the coordinates, of the first branch of the graft at a parameter of
its window. -/
theorem hasDerivAt_chart_graft_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {u : ℝ} (hu : |circleCoord s₀ ρ u| < 6) :
    HasDerivAt (fun w => e (hf.graft hG mA mB i w))
      !₂[1 / ρ, deriv G (circleCoord s₀ ρ u) / ρ] u :=
  hf.hasDerivAt_chart_graftFun hG hu

/-- The velocity, read in the coordinates, of the second branch of the graft at a parameter of
its window. -/
theorem hasDerivAt_chart_graft_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {u : ℝ} (hu : |circleCoord t₀ ρ u| < 6) :
    HasDerivAt (fun w => e (hf.graft hG mA mB j w)) !₂[1 / ρ, 1 / ρ] u := by
  refine (hf.hasDerivAt_chart_snd hu).congr_of_eventuallyEq ?_
  have h1 : ¬ InWindow i s₀ ρ j u := fun h => hf.not_inWindow_both h ⟨rfl, hu⟩
  filter_upwards [hf.eventually_graftFun_eq_of_not_inWindow hG h1] with w hw
  rw [graft_apply, hw]

/-- The marks of the graft on the window of the first branch. -/
theorem graft_isAhead_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {u : ℝ} (hu : |circleCoord s₀ ρ u| < 6) :
    (hf.graft hG mA mB).IsAhead i u ↔
      G (circleCoord s₀ ρ u) = circleCoord s₀ ρ u ∧ mA (circleCoord s₀ ρ u) := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact (hf.not_inWindow_both ⟨rfl, hu⟩ h).elim
    · exact (h ⟨rfl, hu⟩).elim
  · intro h
    exact Or.inl ⟨⟨rfl, hu⟩, h⟩

/-- The marks of the graft on the window of the second branch. -/
theorem graft_isAhead_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {u : ℝ} (hu : |circleCoord t₀ ρ u| < 6) :
    (hf.graft hG mA mB).IsAhead j u ↔
      G (circleCoord t₀ ρ u) = circleCoord t₀ ρ u ∧ mB (circleCoord t₀ ρ u) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩)
    · exact (hf.not_inWindow_both h ⟨rfl, hu⟩).elim
    · exact h
    · exact (h ⟨rfl, hu⟩).elim
  · intro h
    exact Or.inr (Or.inl ⟨⟨rfl, hu⟩, h⟩)

/-- The marks of the graft outside the two windows. -/
theorem graft_isAhead_of_not_inWindow (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {k : Fin n} {u : ℝ} (h1 : ¬ InWindow i s₀ ρ k u)
    (h2 : ¬ InWindow j t₀ ρ k u) : (hf.graft hG mA mB).IsAhead k u ↔ D.IsAhead k u := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩)
    · exact (h1 h).elim
    · exact (h2 h).elim
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨h1, h2, h⟩)

end IsVertexFrame

end MarkedDiagram

end Diagram
