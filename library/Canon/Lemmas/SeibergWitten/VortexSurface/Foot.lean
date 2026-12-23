/-
The point of a curve in the product of the line with a three-manifold that is below a given point.
-/
import Canon.Lemmas.Analysis.DerivBound.Implicit
import Canon.Lemmas.SeibergWitten.VortexSurface.PathBound

/-!
# Points of a curve below given points

A curve in `ℝ × Y` is given as the zeros of a function `f` whose values lie in a bundle, the image
of the projections `P`. From a point where `f` is small one reaches the curve along a vector `M w`;
here `w` solves an equation for which the implicit function theorem holds with bounds for all
derivatives.

## Main definitions

* `SeibergWitten.VortexSurface.Ambient.footEquation`: the equation.

## Main results

* `SeibergWitten.VortexSurface.Ambient.exists_foot`: the points of the curve.
-/

open Manifold Metric Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {V E W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Ambient

variable (A : Ambient e V)

include he in
/-- Functions with bounded derivatives, with another variable. -/
theorem derivBoundOn_fst {f : ℝ → Y → W} {K : Set V} {O : Set ((ℝ × V) × E)}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (h : HasPathBound e (fun _ => 1) f univ) (hO : IsOpen O) (hK : IsCompact K) (hKA : K ⊆ A.dom)
    (hOK : ∀ q ∈ O, q.1.2 ∈ K) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × V) × E => f q.1.1 (A.retract q.1.2)) O ∧
      ∀ N, DerivBoundOn N (fun _ => 1) (fun q : (ℝ × V) × E => f q.1.1 (A.retract q.1.2)) O := by
  have h1 := A.contDiffOn_comp hf
  have h2 : MapsTo Prod.fst O (univ ×ˢ A.dom) := fun q hq => ⟨trivial, hKA (hOK q hq)⟩
  refine ⟨h1.comp contDiffOn_fst h2, fun N => ?_⟩
  exact DerivBoundOn.comp hO subset_rfl (isOpen_univ.prod A.isOpen_dom)
    (T := {q : ℝ × V | q.2 ∈ K ∧ (q.1, A.retract q.2) ∈ (univ : Set (ℝ × Y))})
    (fun q hq => ⟨trivial, hKA hq.1⟩) h1 contDiffOn_fst h2 (fun q hq => ⟨hOK q hq, trivial⟩)
    (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
    (A.derivBoundOn_comp he hf h (fun _ => zero_le_one) hK hKA N)
    (DerivBoundOn.fderiv_clm (ContinuousLinearMap.fst ℝ (ℝ × V) E) O)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth functions on the ambient space are Lipschitz near the three-manifold. -/
theorem exists_norm_sub_le [CompactSpace Y] [ProperSpace V] {c : V → W}
    (hc : ContDiffOn ℝ ∞ c A.dom) {δ : ℝ} (hδA : cthickening δ (range A.emb) ⊆ A.dom) :
    ∃ C, 0 ≤ C ∧ ∀ y x, ‖x - A.emb y‖ < δ → ‖c x - c (A.emb y)‖ ≤ C * ‖x - A.emb y‖ := by
  obtain ⟨C, hC⟩ := (DerivBoundOn.of_isCompact (N := 1) A.isOpen_dom hc
    ((isCompact_range A.contMDiff_emb.continuous).cthickening (r := δ)) hδA).fderiv.exists_norm_le
  have h1 {y : Y} {x : V} (hx : x ∈ ball (A.emb y) δ) : x ∈ cthickening δ (range A.emb) :=
    thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨_, mem_range_self y, hx⟩)
  refine ⟨|C|, abs_nonneg C, fun y x hx => ?_⟩
  have hx' : x ∈ ball (A.emb y) δ := by rwa [mem_ball_iff_norm]
  refine (convex_ball (A.emb y) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => ?_)
    (fun z hz => ?_) (mem_ball_self ((norm_nonneg _).trans_lt hx)) hx'
  · exact (hc.contDiffAt (A.isOpen_dom.mem_nhds (hδA (h1 hz)))).differentiableAt (by simp)
  · exact (hC _ (h1 hz)).trans (by simpa using le_abs_self C)

include he in
/-- Functions with bounded derivatives are Lipschitz near the three-manifold. -/
theorem exists_norm_comp_sub_le [CompactSpace Y] [ProperSpace V] {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (h : HasPathBound e (fun _ => 1) f univ) {δ : ℝ} (hδA : cthickening δ (range A.emb) ⊆ A.dom) :
    ∃ C, 0 ≤ C ∧ ∀ (p : ℝ × Y) (x : ℝ × V), ‖x - (p.1, A.emb p.2)‖ < δ →
      ‖f x.1 (A.retract x.2) - f p.1 p.2‖ ≤ C * ‖x - (p.1, A.emb p.2)‖ := by
  obtain ⟨C, hC⟩ := (A.derivBoundOn_comp he hf h (fun _ => zero_le_one)
    ((isCompact_range A.contMDiff_emb.continuous).cthickening (r := δ)) hδA 1).fderiv.exists_norm_le
  refine ⟨|C|, abs_nonneg C, fun p x hx => ?_⟩
  set x₀ : ℝ × V := (p.1, A.emb p.2)
  have h1 {z : ℝ × V} (hz : z ∈ ball x₀ δ) : z.2 ∈ cthickening δ (range A.emb) := by
    rw [← ball_prod_same] at hz
    exact thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨_, mem_range_self p.2, hz.2⟩)
  have h2 := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := |C|)
    (f := fun x : ℝ × V => f x.1 (A.retract x.2)) (fun z hz => ((A.contDiffOn_comp hf).contDiffAt
      ((isOpen_univ.prod A.isOpen_dom).mem_nhds ⟨trivial, hδA (h1 hz)⟩)).differentiableAt (by simp))
    (fun z hz => (hC z ⟨h1 hz, trivial⟩).trans (by simpa using le_abs_self C))
    (mem_ball_self ((norm_nonneg _).trans_lt hx)) (mem_ball_iff_norm.2 hx)
  simpa only [x₀, A.retract_emb] using h2

/-- The point near the three-manifold that is reached from `x` along the vector `M w`. -/
def point (M : ℝ → Y → E →L[ℝ] ℝ × V) (q : (ℝ × V) × E) : ℝ × V :=
  (q.1.1, A.emb (A.retract q.1.2)) + M q.1.1 (A.retract q.1.2) q.2

include he in
/-- Points that are reached along short vectors are near the three-manifold, and depend on the point
and the vector with bounds for all derivatives. -/
theorem exists_point [CompactSpace Y] [T2Space Y] [ProperSpace V] {M : ℝ → Y → E →L[ℝ] ℝ × V}
    (hM : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E →L[ℝ] ℝ × V) ∞ fun p : ℝ × Y => M p.1 p.2)
    (h : HasPathBound e (fun _ => 1) M univ) {δ : ℝ} (hδ : 0 < δ)
    (hδA : cthickening δ (range A.emb) ⊆ A.dom) :
    ∃ ρ > 0, ContDiffOn ℝ ∞ (A.point M)
        ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ) ∧
      (∀ N, DerivBoundOn N (fun _ => 1) (fderiv ℝ (A.point M))
        ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ)) ∧
      MapsTo (A.point M) ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ)
        (univ ×ˢ thickening δ (range A.emb)) := by
  obtain ⟨C, hC⟩ := h []
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ > 0, |C| * ρ < δ :=
    ⟨δ / (|C| + 1), by positivity, by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]⟩
  have hO : IsOpen ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ : Set ((ℝ × V) × E)) :=
    (isOpen_univ.prod isOpen_thickening).prod isOpen_ball
  have hK := (isCompact_range A.contMDiff_emb.continuous).cthickening (r := δ)
  have hOK : ∀ q ∈ ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ : Set ((ℝ × V) × E)),
    q.1.2 ∈ cthickening δ (range A.emb) := fun q hq => thickening_subset_cthickening _ _ hq.1.2
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × V) ∞ fun y => ((0 : ℝ), A.emb y) :=
    contMDiff_const.prodMk_space A.contMDiff_emb
  obtain ⟨h2, h3⟩ := A.derivBoundOn_fst he (f := fun _ y => ((0 : ℝ), A.emb y))
    (h1.comp contMDiff_snd) (.const he h1) hO hK hδA hOK
  obtain ⟨h4, h5⟩ := A.derivBoundOn_fst he hM h hO hK hδA hOK
  have h7 (N : ℕ) : DerivBoundOn N (fun _ => 1) (fun q : (ℝ × V) × E => q.2)
      ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ) :=
    .snd fun q hq => (mem_ball_zero_iff.1 hq.2).le
  have h8 (N : ℕ) := DerivBoundOn.bilinear hO subset_rfl (.id ℝ (E →L[ℝ] ℝ × V)) h4 contDiffOn_snd
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (h5 N) (h7 N)
  simp only [mul_one] at h8
  have h9 := h2.add (h4.clm_apply contDiffOn_snd)
  have h10 (N : ℕ) := DerivBoundOn.add hO subset_rfl h2 (h4.clm_apply contDiffOn_snd) (h3 N) (h8 N)
  set L : (ℝ × V) × E →L[ℝ] ℝ × V := .inl ℝ ℝ V ∘L .fst ℝ ℝ V ∘L .fst ℝ (ℝ × V) E
  have h11 : A.point M = fun q => L q + (((0 : ℝ), A.emb (A.retract q.1.2)) +
      M q.1.1 (A.retract q.1.2) q.2) := by
    funext q
    simp [point, L, ← add_assoc]
  refine ⟨ρ, hρ, h11 ▸ L.contDiff.contDiffOn.add h9, fun N => ?_, fun q hq => ⟨trivial, ?_⟩⟩
  · refine (DerivBoundOn.add hO subset_rfl contDiffOn_const (h9.fderiv_of_isOpen hO (m := ∞)
      (by simp)) (.const L _) (h10 (N + 1)).fderiv).congr_eventuallyEq fun q hq => ?_
    filter_upwards [hO.mem_nhds hq] with q hq
    rw [h11]
    exact (L.hasFDerivAt.add ((h9.contDiffAt (hO.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  · refine mem_thickening_iff.2 ⟨A.emb (A.retract q.1.2), mem_range_self _, lt_of_le_of_lt ?_ hρC⟩
    have h12 : ‖M q.1.1 (A.retract q.1.2)‖ ≤ |C| :=
      (hC (q.1.1, A.retract q.1.2) trivial).trans (by simpa using le_abs_self C)
    rw [point, dist_eq_norm, Prod.snd_add, add_sub_cancel_left]
    exact (norm_snd_le _).trans ((ContinuousLinearMap.le_of_opNorm_le _ h12 _).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hq.2).le (abs_nonneg C)))

/-- The equation for the point of the curve below a given point. -/
def footEquation (f : ℝ → Y → E) (M : ℝ → Y → E →L[ℝ] ℍ[ℝ]) (P : ℝ → Y → E →L[ℝ] E)
    (q : (ℝ × V) × E) : E :=
  P q.1.1 (A.retract q.1.2) (f (A.point (fun t y => A.frame y ∘L M t y) q).1
    (A.retract (A.point (fun t y => A.frame y ∘L M t y) q).2)) +
      (q.2 - P q.1.1 (A.retract q.1.2) q.2)

variable {f : ℝ → Y → E} {M : ℝ → Y → E →L[ℝ] ℍ[ℝ]} {P : ℝ → Y → E →L[ℝ] E}

include he in
/-- The derivative at points of the three-manifold, along the frame. -/
theorem fderiv_comp_frame
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ fun p : ℝ × Y => f p.1 p.2) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : fderiv ℝ (fun q : ℝ × V => f q.1 (A.retract q.2)) (t, A.emb y) (A.frame y h) =
      pathDeriv e f t y h := by
  rw [A.fderiv_comp hf t (A.emb_mem y), A.coframe_frame he, A.retract_emb]

include he in
/-- The linearised equation. -/
theorem fderiv_footEquation
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ fun p : ℝ × Y => f p.1 p.2) {x : ℝ × V}
    (h : DifferentiableAt ℝ (A.footEquation f M P) (x, 0)) (w : E) :
    fderiv ℝ (A.footEquation f M P) (x, 0) (0, w) = P x.1 (A.retract x.2) (pathDeriv e f x.1
      (A.retract x.2) (M x.1 (A.retract x.2) w)) + (w - P x.1 (A.retract x.2) w) := by
  set y := A.retract x.2
  have h1 : HasFDerivAt (fun w => A.footEquation f M P (x, w))
      (fderiv ℝ (A.footEquation f M P) (x, 0) ∘L .inr ℝ (ℝ × V) E) 0 :=
    h.hasFDerivAt.comp (0 : E) (hasFDerivAt_prodMk_right x (0 : E))
  have h2 : DifferentiableAt ℝ (fun q : ℝ × V => f q.1 (A.retract q.2)) (x.1, A.emb y) :=
    ((A.contDiffOn_comp hf).contDiffAt ((isOpen_univ.prod A.isOpen_dom).mem_nhds
      ⟨trivial, A.emb_mem y⟩)).differentiableAt (by simp)
  set L : E →L[ℝ] ℝ × V := A.frame y ∘L M x.1 y
  have h3 : HasFDerivAt (fun w => (x.1, A.emb y) + L w) L (0 : E) :=
    L.hasFDerivAt.const_add _
  have h4 := h2.hasFDerivAt
  rw [← add_zero (x.1, A.emb y), ← map_zero L] at h4
  have h5 := ((P x.1 y).hasFDerivAt.comp (0 : E) (h4.comp (0 : E) h3)).add
    ((hasFDerivAt_id (0 : E)).sub (P x.1 y).hasFDerivAt)
  have h6 := congrArg (fun L : E →L[ℝ] E => L w) (h1.unique h5)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h6
  rw [map_zero, add_zero] at h6
  rw [← A.fderiv_comp_frame he hf]
  exact h6

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The value of the equation at zero. -/
theorem footEquation_zero (hPf : ∀ t y, P t y (f t y) = f t y) (x : ℝ × V) :
    A.footEquation f M P (x, 0) = f x.1 (A.retract x.2) := by
  simp [footEquation, point, A.retract_emb, hPf]

variable [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ V] {δ : ℝ}
  (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) ∞ fun p : ℝ × Y => f p.1 p.2)
  (hfb : HasPathBound e (fun _ => 1) f univ)
  (hM : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E →L[ℝ] ℍ[ℝ]) ∞ fun p : ℝ × Y => M p.1 p.2)
  (hMb : HasPathBound e (fun _ => 1) M univ)
  (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E →L[ℝ] E) ∞ fun p : ℝ × Y => P p.1 p.2)
  (hPb : HasPathBound e (fun _ => 1) P univ)
  (hδ : 0 < δ) (hδA : cthickening δ (range A.emb) ⊆ A.dom)

include he hf hfb hM hMb hP hPb hδ hδA in
/-- The equation has bounded derivatives. -/
theorem exists_derivBoundOn_footEquation : ∃ ρ > 0, ContDiffOn ℝ ∞ (A.footEquation f M P)
      ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ) ∧
    (∀ N, DerivBoundOn N (fun _ => 1) (A.footEquation f M P)
      ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ)) ∧
    ContDiffOn ℝ ∞ (A.point fun t y => A.frame y ∘L M t y)
      ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ) ∧
    (∀ N, DerivBoundOn N (fun _ => 1) (fderiv ℝ (A.point fun t y => A.frame y ∘L M t y))
      ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ)) ∧
    MapsTo (A.point fun t y => A.frame y ∘L M t y)
      ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ)
      (univ ×ˢ thickening δ (range A.emb)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have h1 := (A.contMDiff_frame he).comp (contMDiff_snd (M := ℝ) (I := 𝓘(ℝ, ℝ)))
  have h2 := HasPathBound.bilin he (f := fun _ => A.frame) h1 hM
    (.compL ℝ E ℍ[ℝ] (ℝ × V)) (fun _ => zero_le_one) (fun _ => zero_le_one) (S := univ)
    (.const he (A.contMDiff_frame he)) hMb
  simp only [mul_one] at h2
  have h3 := (ContinuousLinearMap.compL ℝ E ℍ[ℝ]
    (ℝ × V)).isBoundedBilinearMap.contDiff.comp_contMDiff (h1.prodMk_space hM)
  obtain ⟨ρ, hρ, h4, h5, h6⟩ := A.exists_point he (M := fun t y => A.frame y ∘L M t y) h3 h2 hδ hδA
  have hO : IsOpen ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ : Set ((ℝ × V) × E)) :=
    (isOpen_univ.prod isOpen_thickening).prod isOpen_ball
  have hK := (isCompact_range A.contMDiff_emb.continuous).cthickening (r := δ)
  have hOK : ∀ q ∈ ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball (0 : E) ρ : Set ((ℝ × V) × E)),
    q.1.2 ∈ cthickening δ (range A.emb) := fun q hq => thickening_subset_cthickening _ _ hq.1.2
  obtain ⟨h7, h8⟩ := A.derivBoundOn_fst he hP hPb hO hK hδA hOK
  obtain ⟨Q, hQ, hQb, hPQ⟩ : ∃ Q : ℝ → Y → E →L[ℝ] E,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun p : ℝ × Y => Q p.1 p.2) ∧
        HasPathBound e (fun _ => 1) Q univ ∧ ∀ t y w, Q t y w = w - P t y w := by
    have h7 := (-ContinuousLinearMap.id ℝ (E →L[ℝ] E)).contMDiff.comp hP
    have h8 := contMDiff_const (I := 𝓡 3) (M := Y) (I' := 𝓘(ℝ, E →L[ℝ] E)) (n := ∞)
      (c := ContinuousLinearMap.id ℝ E)
    exact ⟨_, (h8.comp contMDiff_snd).add h7, .add he (h8.comp contMDiff_snd) h7
      (fun _ => zero_le_one) (.const he h8) (.clm he hP _ (fun _ => zero_le_one) hPb),
      fun t y w => (sub_eq_add_neg _ _).symm⟩
  obtain ⟨h9, h10⟩ := A.derivBoundOn_fst he hQ hQb hO hK hδA hOK
  have h11 := (A.contDiffOn_comp hf).comp h4 fun q hq =>
    ⟨trivial, hδA (thickening_subset_cthickening _ _ (h6 hq).2)⟩
  have h12 (N : ℕ) := DerivBoundOn.comp hO subset_rfl (isOpen_univ.prod A.isOpen_dom)
    (T := {q : ℝ × V | q.2 ∈ cthickening δ (range A.emb) ∧
      (q.1, A.retract q.2) ∈ (univ : Set (ℝ × Y))})
    (fun q hq => ⟨trivial, hδA hq.1⟩) (A.contDiffOn_comp hf) h4
    (fun q hq => ⟨trivial, hδA (thickening_subset_cthickening _ _ (h6 hq).2)⟩)
    (fun q hq => ⟨thickening_subset_cthickening _ _ (h6 hq).2, trivial⟩) (fun _ _ => zero_le_one)
    (K := 1) (w := fun _ => 1) (fun _ _ => by simp)
    (A.derivBoundOn_comp he hf hfb (fun _ => zero_le_one) hK hδA N) (h5 N)
  have h13 : A.footEquation f M P = (fun q => P q.1.1 (A.retract q.1.2)
      (f (A.point (fun t y => A.frame y ∘L M t y) q).1
        (A.retract (A.point (fun t y => A.frame y ∘L M t y) q).2))) +
      fun q => Q q.1.1 (A.retract q.1.2) q.2 := by
    funext q
    simp [footEquation, hPQ]
  rw [h13]
  refine ⟨ρ, hρ, (h7.clm_apply h11).add (h9.clm_apply contDiffOn_snd), fun N => ?_, h4, h5, h6⟩
  have h14 := DerivBoundOn.bilinear hO subset_rfl (.id ℝ (E →L[ℝ] E)) h7 h11
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (h8 N) (h12 N)
  have h15 := DerivBoundOn.bilinear hO subset_rfl (.id ℝ (E →L[ℝ] E)) h9 contDiffOn_snd
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (h10 N)
      (.snd fun q hq => (mem_ball_zero_iff.1 hq.2).le)
  simp only [mul_one] at h14 h15
  exact .add hO subset_rfl (h7.clm_apply h11) (h9.clm_apply contDiffOn_snd) h14 h15

include he hf hfb hM hMb hP hPb hδ hδA in
/-- **Points of the curve** below given points, with bounds for all derivatives. -/
theorem exists_foot [FiniteDimensional ℝ E] (hPf : ∀ t y, P t y (f t y) = f t y)
    (hPP : ∀ t y w, P t y (P t y w) = P t y w) {c : ℝ} (hc : 0 < c) (hi : ∀ t y, ‖f t y‖ < c → ∀ w,
      c * ‖w‖ ≤ ‖P t y (pathDeriv e f t y (M t y w)) + (w - P t y w)‖) :
    ∃ (d C : ℝ) (F : ℝ × V → ℝ × V), 0 < d ∧ 0 ≤ C ∧
      ContDiffOn ℝ ∞ F {x | x.2 ∈ thickening δ (range A.emb) ∧ ‖f x.1 (A.retract x.2)‖ < d} ∧
      (∀ N, DerivBoundOn N (fun _ => 1) (fderiv ℝ F)
        {x | x.2 ∈ thickening δ (range A.emb) ∧ ‖f x.1 (A.retract x.2)‖ < d}) ∧ ∀ t y,
      ‖f t y‖ < d → (F (t, A.emb y)).2 ∈ thickening δ (range A.emb) ∧
        P t y (f (F (t, A.emb y)).1 (A.retract (F (t, A.emb y)).2)) = 0 ∧
        ‖F (t, A.emb y) - (t, A.emb y)‖ ≤ C * ‖f t y‖ ∧
        (∀ h, ‖fderiv ℝ F (t, A.emb y) (A.frame y h) - A.frame y h‖ ≤
          C * (‖pathDeriv e f t y h‖ + ‖f t y‖ * ‖h‖)) ∧
        (f t y = 0 → ∀ w, P t y w = w →
          P t y (pathDeriv e f t y (M t y w)) = pathDeriv e f t y (M t y w) →
            fderiv ℝ F (t, A.emb y) (A.frame y (M t y w)) = 0) ∧
        (∃ w, c / 2 * ‖w‖ ≤ ‖f t y‖ ∧ A.footEquation f M P ((t, A.emb y), w) = 0) ∧
        ∀ w, c / 2 * ‖w‖ ≤ d → A.footEquation f M P ((t, A.emb y), w) = 0 →
          F (t, A.emb y) = A.point (fun t y => A.frame y ∘L M t y) ((t, A.emb y), w) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨ρ, hρ, h1, h2, h3, h4, h5⟩ :=
    A.exists_derivBoundOn_footEquation he hf hfb hM hMb hP hPb hδ hδA
  set Ψ := A.point fun t y => A.frame y ∘L M t y
  set O : Set (ℝ × V) := {x | x.2 ∈ thickening δ (range A.emb) ∧ ‖f x.1 (A.retract x.2)‖ < c}
  have hOd : univ ×ˢ thickening δ (range A.emb) ⊆ (univ ×ˢ A.dom : Set (ℝ × V)) :=
    prod_mono_right ((thickening_subset_cthickening _ _).trans hδA)
  have hopen (d : ℝ) :
      IsOpen {x : ℝ × V | x.2 ∈ thickening δ (range A.emb) ∧ ‖f x.1 (A.retract x.2)‖ < d} := by
    have h6 := ((A.contDiffOn_comp hf).continuousOn.mono hOd).norm.isOpen_inter_preimage
      (isOpen_univ.prod isOpen_thickening) (isOpen_Iio (a := d))
    simpa [inter_def] using h6
  have hO : O ×ˢ ball (0 : E) ρ ⊆ (univ ×ˢ thickening δ (range A.emb)) ×ˢ ball 0 ρ :=
    prod_mono_left fun x hx => ⟨trivial, hx.1⟩
  have hO1 (x : ℝ × V) (hx : x ∈ O) (w : E) := A.fderiv_footEquation he (M := M) (P := P) hf
    ((h1.contDiffAt (((isOpen_univ.prod isOpen_thickening).prod isOpen_ball).mem_nhds
      ⟨⟨trivial, hx.1⟩, mem_ball_self hρ⟩)).differentiableAt (by simp)) w
  obtain ⟨d, g, hd, h6, h7, h8⟩ := exists_implicit_of_derivBoundOn (hopen c) hρ hc (h1.mono hO)
    (fun N => (h2 N).mono_set hO) fun x hx w => (hO1 x hx w).symm ▸ hi _ _ hx.2 w
  simp only [A.footEquation_zero hPf] at h6 h7 h8
  have hΩ := (isOpen_univ (X := ℝ)).prod (isOpen_thickening (δ := δ) (E := range A.emb))
  have hΩ' := hΩ.prod (isOpen_ball (x := (0 : E)) (ε := ρ))
  obtain ⟨C₁, hC₁, h9⟩ := DerivBoundOn.exists_norm_sub_le hΩ h3 (h4 0)
  obtain ⟨C₂, hC₂, h10⟩ := DerivBoundOn.exists_norm_sub_le hΩ
    (h3.fderiv_of_isOpen hΩ' (m := ∞) (by simp)) (h4 1).fderiv
  obtain ⟨C₃, hC₃, h11⟩ := DerivBoundOn.exists_norm_sub_le hΩ
    (h1.fderiv_of_isOpen hΩ' (m := ∞) (by simp)) (h2 2).fderiv.fderiv
  obtain ⟨C₄, h12⟩ := (h4 0).exists_norm_le
  obtain ⟨C₅, h13⟩ := HasPathBound.const he (A.contMDiff_frame he) (S := univ) []
  set S : Set (ℝ × V) := {x | x.2 ∈ thickening δ (range A.emb) ∧ ‖f x.1 (A.retract x.2)‖ < min d c}
  have hS : S ⊆ {x | x ∈ O ∧ ‖f x.1 (A.retract x.2)‖ < d} := fun x hx =>
    ⟨⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩, hx.2.trans_le (min_le_left _ _)⟩
  have hSg : MapsTo (fun x => (x, g x)) S ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball 0 ρ) :=
    fun x hx => ⟨⟨trivial, hx.1⟩, mem_ball_zero_iff.2 (h8 x (hS hx).1 (hS hx).2).1⟩
  have hgS := h6.mono hS
  set K := (c / 2)⁻¹
  have hK : 0 < K := by positivity
  refine ⟨min d c, C₁ * K + (C₂ * K * |C₅| + |C₄| * K + |C₄| * K * C₃ * K * |C₅|),
    fun x => Ψ (x, g x), lt_min hd hc, by positivity, h3.comp (contDiffOn_id.prodMk hgS) hSg,
    fun N => .fderiv_comp (hopen _) subset_rfl hΩ' subset_rfl h3 (contDiffOn_id.prodMk hgS) hSg hSg
      (h4 N) (.fderiv_graph (hopen _) subset_rfl hgS ((h7 (N + 1)).mono_set hS).fderiv),
    fun t y hty => ?_⟩
  set x : ℝ × V := (t, A.emb y) with hx0
  have hxf : f x.1 (A.retract x.2) = f t y := by rw [hx0, A.retract_emb]
  have hx : x ∈ S := ⟨self_subset_thickening hδ _ ⟨y, rfl⟩, hxf.symm ▸ hty⟩
  obtain ⟨hg1, hg2, hg3, hg5, hg4⟩ := h8 x (hS hx).1 (hS hx).2
  rw [hxf] at hg2
  have hxΩ (w : E) (hw : ‖w‖ < ρ) :
      (x, w) ∈ ((univ ×ˢ thickening δ (range A.emb)) ×ˢ ball 0 ρ : Set ((ℝ × V) × E)) :=
    ⟨⟨trivial, hx.1⟩, mem_ball_zero_iff.2 hw⟩
  have hΨ (w : E) (hw : ‖w‖ < ρ) := ((h3.contDiffAt (hΩ'.mem_nhds (hxΩ w hw))).differentiableAt
    (by simp)).hasFDerivAt
  have hH (w : E) (hw : ‖w‖ < ρ) := ((h1.contDiffAt (hΩ'.mem_nhds (hxΩ w hw))).differentiableAt
    (by simp)).hasFDerivAt
  have h00 : ‖(0 : E)‖ < ρ := by simpa using hρ
  have hgx := ((hgS.contDiffAt ((hopen _).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt (fun x => (x, g x)) ((ContinuousLinearMap.id ℝ (ℝ × V)).prod
      (fderiv ℝ g x)) x := (hasFDerivAt_id x).prodMk hgx
  have hF (a : ℝ × V) : fderiv ℝ (fun x => Ψ (x, g x)) x a =
      fderiv ℝ Ψ (x, g x) (a, fderiv ℝ g x a) :=
    congrArg (fun L : ℝ × V →L[ℝ] ℝ × V => L a)
      (HasFDerivAt.comp x (g := Ψ) (hΨ (g x) hg1) hG).fderiv
  have hΨ1 (h : ℍ[ℝ]) : fderiv ℝ Ψ (x, 0) (A.frame y h, 0) = A.frame y h := by
    have h14 := (HasFDerivAt.comp x (g := Ψ) (f := fun x => (x, (0 : E))) (hΨ 0 h00)
      (hasFDerivAt_prodMk_left x 0)).fderiv
    have h15 : Ψ ∘ (fun x => (x, (0 : E))) = fun q => (q.1, A.emb (A.retract q.2)) := by
      funext q
      simp [Ψ, point]
    have h16 := A.fderiv_comp_frame he (f := fun t y => (t, A.emb y))
      (contMDiff_fst.prodMk_space (A.contMDiff_emb.comp contMDiff_snd)) t y h
    rw [pathDeriv_emb, ← h15, h14] at h16
    exact h16
  have hΨ2 (w : E) : fderiv ℝ Ψ (x, 0) (0, w) = A.frame y (M t y w) := by
    have h14 := HasFDerivAt.comp 0 (g := Ψ) (f := fun w => (x, w)) (hΨ 0 h00)
      (hasFDerivAt_prodMk_right x (0 : E))
    have h15 : HasFDerivAt (Ψ ∘ (fun w => (x, w))) (A.frame y ∘L M t y) (0 : E) := by
      have h16 : Ψ ∘ (fun w => (x, w)) = fun w => x + (A.frame y ∘L M t y) w := by
        funext q
        simp [Ψ, point, x, A.retract_emb]
      exact h16 ▸ (A.frame y ∘L M t y).hasFDerivAt.const_add x
    exact congrArg (fun L : E →L[ℝ] ℝ × V => L w) (h14.unique h15)
  have hH1 (h : ℍ[ℝ]) : fderiv ℝ (A.footEquation f M P) (x, 0) (A.frame y h, 0) =
      pathDeriv e f t y h := by
    have h14 := (HasFDerivAt.comp x (g := A.footEquation f M P) (f := fun x => (x, (0 : E)))
      (hH 0 h00) (hasFDerivAt_prodMk_left x 0)).fderiv
    have h15 : A.footEquation f M P ∘ (fun x => (x, (0 : E))) = fun q => f q.1 (A.retract q.2) :=
      funext fun q => A.footEquation_zero hPf q
    rw [← A.fderiv_comp_frame he hf, ← h15, h14]
    rfl
  have hH2 (a : ℝ × V) : fderiv ℝ (A.footEquation f M P) (x, g x) (a, fderiv ℝ g x a) = 0 := by
    have h14 := (HasFDerivAt.comp x (g := A.footEquation f M P) (hH (g x) hg1)
      hG).congr_of_eventuallyEq (f₁ := fun _ => (0 : E)) ?_
    · exact congrArg (fun L : ℝ × V →L[ℝ] E => L a) (h14.unique (hasFDerivAt_const _ _))
    · filter_upwards [(hopen _).mem_nhds hx] with z hz
      exact (h8 z (hS hz).1 (hS hz).2).2.2.1.symm
  have hΨ0 : Ψ (x, 0) = x := by simp [Ψ, point, x, A.retract_emb]
  have hgK : ‖g x‖ ≤ K * ‖f t y‖ := by rwa [inv_mul_eq_div, le_div_iff₀ (half_pos hc), mul_comm]
  refine ⟨(h5 (hxΩ _ hg1)).2, ?_, ?_, fun h => ?_, fun h0 w hw hDw => ?_, ⟨g x, hg2, hg3⟩,
    fun w hw h0 => congrArg (fun w => Ψ (x, w)) (hg5 w (hw.trans (min_le_left _ _)) h0)⟩
  · have h14 := congrArg (P t y) hg3
    simpa only [footEquation, x, A.retract_emb, map_add, map_sub, hPP, sub_self, add_zero,
      map_zero] using h14
  · have h14 := h9 x ⟨trivial, hx.1⟩ (g x) hg1
    rw [hΨ0] at h14
    refine h14.trans ((mul_le_mul_of_nonneg_left hgK hC₁).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
  · set a := A.frame y h
    set z := fderiv ℝ g x a
    have ha : ‖a‖ ≤ |C₅| * ‖h‖ := (A.frame y).le_of_opNorm_le
      ((h13 (t, y) trivial).trans (by simpa using le_abs_self C₅)) h
    have e1 : ‖(a, (0 : E))‖ = ‖a‖ := by simp
    have e2 := (fderiv ℝ Ψ (x, g x) - fderiv ℝ Ψ (x, 0)).le_of_opNorm_le
      (h10 x ⟨trivial, hx.1⟩ _ hg1) (a, 0)
    have e3 := (fderiv ℝ (A.footEquation f M P) (x, g x) -
      fderiv ℝ (A.footEquation f M P) (x, 0)).le_of_opNorm_le (h11 x ⟨trivial, hx.1⟩ _ hg1) (a, 0)
    have e4 := (fderiv ℝ Ψ (x, g x)).le_of_opNorm_le
      ((h12 _ (hxΩ _ hg1)).trans (by simpa using le_abs_self C₄)) (0, z)
    rw [e1, sub_apply] at e2 e3
    rw [hΨ1] at e2
    rw [hH1] at e3
    have e5 : ‖((0 : ℝ × V), z)‖ = ‖z‖ := by simp
    rw [e5] at e4
    have e6 : ‖z‖ ≤ K * (‖pathDeriv e f t y h‖ + C₃ * ‖g x‖ * ‖a‖) := by
      have e7 := hg4 a
      rw [inv_mul_eq_div, le_div_iff₀ (half_pos hc), mul_comm]
      linarith [norm_sub_norm_le (fderiv ℝ (A.footEquation f M P) (x, g x) (a, 0))
        (pathDeriv e f t y h)]
    have e7 : fderiv ℝ (fun x => Ψ (x, g x)) x a - a =
        fderiv ℝ Ψ (x, g x) (a, 0) - a + fderiv ℝ Ψ (x, g x) (0, z) := by
      rw [hF, sub_add_eq_add_sub, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have e8 : ‖g x‖ * ‖a‖ ≤ K * ‖f t y‖ * (|C₅| * ‖h‖) :=
      mul_le_mul hgK ha (norm_nonneg _) (by positivity)
    rw [mul_assoc] at e2 e6
    calc _ ≤ C₂ * (‖g x‖ * ‖a‖) + |C₄| * ‖z‖ := e7 ▸ (norm_add_le _ _).trans (add_le_add e2 e4)
      _ ≤ C₂ * (K * ‖f t y‖ * (|C₅| * ‖h‖)) + |C₄| * (K * (‖pathDeriv e f t y h‖ +
          C₃ * (K * ‖f t y‖ * (|C₅| * ‖h‖)))) := by
        gcongr
        exact e6.trans (by gcongr)
      _ ≤ _ := by
        refine le_of_sub_nonneg (le_of_le_of_eq (b := (C₁ * K + C₂ * K * |C₅| +
          |C₄| * K * C₃ * K * |C₅|) * ‖pathDeriv e f t y h‖ +
            (C₁ * K + |C₄| * K) * (‖f t y‖ * ‖h‖)) (by positivity) ?_)
        ring
  · have g0 : g x = 0 := norm_le_zero_iff.1 (by simpa [h0] using hgK)
    have e1 := hH2 (A.frame y (M t y w))
    set z := fderiv ℝ g x (A.frame y (M t y w))
    have e2 := hO1 x (hS hx).1 (z + w)
    have e3 := hO1 x (hS hx).1 w
    simp only [x, A.retract_emb] at e2 e3
    have e4 : z = -w := by
      have e5 : fderiv ℝ (A.footEquation f M P) (x, 0) (0, z + w) = 0 := by
        have e6 : ((0 : ℝ × V), z + w) = (A.frame y (M t y w), z) - (A.frame y (M t y w), 0) +
          (0, w) := by simp
        rw [e6, map_add, map_sub, ← g0, e1, g0, hH1, e3, hDw, hw]
        abel
      have e6 := hi t y (by simpa [h0] using hc) (z + w)
      rw [← e2, e5, norm_zero] at e6
      exact eq_neg_of_add_eq_zero_left (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right e6 hc))
    have e5 : (A.frame y (M t y w), -w) = (A.frame y (M t y w), (0 : E)) - (0, w) := by simp
    rw [hF, g0]
    refine (congrArg (fun z => fderiv ℝ Ψ (x, 0) (A.frame y (M t y w), z)) e4).trans ?_
    simp only [e5, map_sub, hΨ1, hΨ2, sub_self]

end Ambient

end SeibergWitten.VortexSurface
