/-
The kink model between two replaced arcs of a core system over a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ReplaceArc
import Canon.Lemmas.Skein.Fibred.CrossMark
import Canon.Lemmas.SurfaceDiagram.Bigon
import Canon.Lemmas.SurfaceDiagram.LocalEqMoves

/-!
# The kink model between two replaced arcs

Let an arc of a core of a core system in a three-manifold fibred over a surface be replaced,
over a fibre chart, by two plane curves (`Skein.Fibred.replaceArc`) which in affine coordinates
of the plane of the chart are the kink and the finger of the model of
`Skein.LoopSkein.mk_eq_of_kink`.  Then the classes of the shadow diagrams of the two systems
differ by the factor `-A³` or `-A⁻³`, according to the slopes of the two branches of the kink at
its crossing and to the direction in which the height of the arc changes
(`Skein.Fibred.localEq_replaceArc_of_kink`).

## Main results

* `Skein.Fibred.exists_proj_replaceArc_eq_iff`: the points of the new system over a part of the
  plane which the old cores meet only in the window.
* `Skein.Fibred.exists_of_replaceArc_ne`: where two replacements of the same arc differ.
* `Skein.Fibred.IsShadowDiagram.mark_replaceArc_eq_of_cross`: the marked corners at a crossing
  of the new arc with itself, in affine coordinates.
* `Skein.Fibred.localEq_replaceArc_of_kink`: the kink model between two replaced arcs.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

/-! ### Affine coordinates of the plane -/

/-- The affine coordinates `x ↦ L (x - q)` of the plane, as a homeomorphism. -/
def affineCoord (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.addRight (-q)).trans L.toHomeomorph

/-- The affine coordinates of a point. -/
theorem affineCoord_apply (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q x : EuclideanSpace ℝ (Fin 2)) : affineCoord L q x = L (x - q) := by
  rw [sub_eq_add_neg]
  rfl

/-- The point with given affine coordinates. -/
theorem affineCoord_symm_apply (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q z : EuclideanSpace ℝ (Fin 2)) : (affineCoord L q).symm z = q + L.symm z := by
  have h : (affineCoord L q).symm z = L.symm z + - -q := rfl
  rw [h, neg_neg, add_comm]

/-- The affine coordinates are smooth. -/
theorem contDiff_affineCoord (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (affineCoord L q) := by
  have h : ⇑(affineCoord L q) = fun x => L (x - q) := funext (affineCoord_apply L q)
  rw [h]
  exact L.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The inverse of the affine coordinates is smooth. -/
theorem contDiff_affineCoord_symm (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (affineCoord L q).symm := by
  have h : ⇑(affineCoord L q).symm = fun z => q + L.symm z :=
    funext (affineCoord_symm_apply L q)
  rw [h]
  exact contDiff_const.add L.symm.contDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### The replaced arc -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of a point of the new arc in the window is the point of the new plane curve, read
back by the base chart. -/
theorem proj_replaceArc_of_abs_lt {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : |s - s₀| < ρ) :
    p (replaceArc ψ c i s₀ ρ w i s) = e.symm (w s) := by
  rw [replaceArc_of_abs_lt hρ hs, hψ.proj, shadow_planeLift_add_heightLift]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The new arc has the heights of the old one. -/
theorem chartHeight_replaceArc_of_abs_lt {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : |s - s₀| < ρ) :
    chartHeight ψ (replaceArc ψ c i s₀ ρ w i s) = chartHeight ψ (c i s) := by
  rw [replaceArc_of_abs_lt hρ hs, hψ.chartHeight_eq (mem_range_self _), hψ.fibreInv_apply,
    planeLift_add_heightLift_apply_two]

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The points of the new system over a part of the plane.**  Over a set `B` of the plane of
the base chart which the shadows of the old cores meet only in the window, the shadows of the
new cores are the points of the new plane curve. -/
theorem exists_proj_replaceArc_eq_iff {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ j s, p (c j s) ∈ e.symm '' B → j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {y : F} (hy : y ∈ e.source) (hyB : e y ∈ B) :
    (∃ j s, p (replaceArc ψ c i s₀ ρ w j s) = y) ↔ ∃ s, |s - s₀| < ρ ∧ w s = e y := by
  have htgt : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ e.target := fun z => by
    rw [hψ.target_eq]
    exact mem_univ z
  constructor
  · rintro ⟨j, s, hjs⟩
    by_cases h : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
    · obtain ⟨rfl, k, hk⟩ := h
      refine ⟨s + k, hk, ?_⟩
      rw [← hjs, hψ.proj_replaceArc hρ hk, e.right_inv (htgt _)]
    · rw [replaceArc_of_not h] at hjs
      exact absurd (hB j s ⟨e y, hyB, by rw [e.left_inv hy, hjs]⟩) h
  · rintro ⟨s, hs, hws⟩
    exact ⟨i, s, by rw [proj_replaceArc_of_abs_lt hψ hρ hs, hws, e.left_inv hy]⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Where two replacements of an arc differ.**  Two systems obtained by replacing the same arc
by two plane curves differ only at the parameters of the window, up to integers, at which the
two plane curves differ; there the shadows of the two points are the points of the two plane
curves. -/
theorem exists_of_replaceArc_ne {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    {w w' : ℝ → EuclideanSpace ℝ (Fin 2)} {j : Fin n} {s : ℝ}
    (hne : replaceArc ψ c i s₀ ρ w' j s ≠ replaceArc ψ c i s₀ ρ w j s) :
    ∃ s', |s' - s₀| < ρ ∧ w' s' ≠ w s' ∧ p (replaceArc ψ c i s₀ ρ w j s) = e.symm (w s') ∧
      p (replaceArc ψ c i s₀ ρ w' j s) = e.symm (w' s') := by
  by_cases h : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
  · obtain ⟨rfl, k, hk⟩ := h
    refine ⟨s + k, hk, fun hww => hne ?_, hψ.proj_replaceArc hρ hk, hψ.proj_replaceArc hρ hk⟩
    rw [replaceArc_of_abs_add_lt hρ hk, replaceArc_of_abs_add_lt hρ hk, hww]
  · exact absurd (by rw [replaceArc_of_not h, replaceArc_of_not h]) hne

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The height along an arc with nowhere vanishing vertical velocity.**  If the arc of a core
in a window of parameters lies over the domain of the base chart of a fibre chart and its height
has nowhere vanishing derivative there, then the height increases along the window if its
derivative is positive at one parameter, and decreases if it is negative. -/
theorem chartHeight_lt_of_forall_deriv_ne_zero {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ : ℝ}
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source)
    (hz : ∀ s, |s - s₀| < ρ → deriv (fun s => chartHeight ψ (c i s)) s ≠ 0) {a b : ℝ}
    (ha : |a - s₀| < ρ) (hb : |b - s₀| < ρ) (hab : a < b) :
    (0 < deriv (fun s => chartHeight ψ (c i s)) a →
      chartHeight ψ (c i a) < chartHeight ψ (c i b)) ∧
    (deriv (fun s => chartHeight ψ (c i s)) a < 0 →
      chartHeight ψ (c i b) < chartHeight ψ (c i a)) := by
  set z : ℝ → ℝ := fun s => chartHeight ψ (c i s) with hzdef
  have hdiff : ∀ s, |s - s₀| < ρ → DifferentiableAt ℝ z s := by
    intro s hs
    have hr : c i s ∈ range ψ := hψ.mem_range _ (hc.2.2.2.2 i s) (hsrc s hs)
    obtain ⟨hΓ, -⟩ := hψ.deriv_chart_shadow (hc.1 i).contMDiffAt hr
    have h2 : DifferentiableAt ℝ (fun t => heightL (fibreInv ψ (c i t))) s :=
      heightL.differentiableAt.comp s (hΓ.differentiableAt (by simp))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(hc.1 i).continuous.continuousAt.preimage_mem_nhds
      (hψ.isOpen_range.mem_nhds hr)] with t ht
    rw [heightL_apply]
    exact hψ.chartHeight_eq ht
  have hconv : Convex ℝ {s : ℝ | |s - s₀| < ρ} := by
    have h : {s : ℝ | |s - s₀| < ρ} = Ioo (s₀ - ρ) (s₀ + ρ) := by
      ext s
      simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h]
    exact convex_Ioo _ _
  have hsign := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hconv (f := z)
    (f' := deriv z) (fun s hs => (hdiff s hs).hasDerivAt.hasDerivWithinAt) (m := 0) hz
  have hIcc : ∀ t ∈ Icc a b, |t - s₀| < ρ := by
    intro t ht
    rw [abs_lt] at ha hb ⊢
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn z (Icc a b) := fun t ht =>
    (hdiff t (hIcc t ht)).continuousAt.continuousWithinAt
  constructor
  · intro hpos
    have hall : ∀ s, |s - s₀| < ρ → 0 < deriv z s := by
      rcases hsign with h | h
      · exact absurd (h a ha) (not_lt.2 hpos.le)
      · exact h
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
      fun t ht => hall t (hIcc t (interior_subset ht))
    exact hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  · intro hneg
    have hall : ∀ s, |s - s₀| < ρ → deriv z s < 0 := by
      rcases hsign with h | h
      · exact h
      · exact absurd (h a ha) (not_lt.2 hneg.le)
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
      fun t ht => hall t (hIcc t (interior_subset ht))
    exact hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- **The marked corners at a crossing of the new arc with itself.**  Let a core system with an
arc replaced by the plane curve `w` be a core system with regular shadows, and let `w` pass
through the point `(6, 0)` of the affine coordinates `x ↦ L (x - q)`, which preserve the
orientation, at two parameters `a` and `b` of the window, running along the line
`y = ε (x - 6)` near `a` and along the line `y = -ε (x - 6)` near `b`, where `ε = ±1`; let the
old arc be higher at `a` than at `b`.  Then the marked pair of corners of a shadow diagram at
the crossing is the set where `ε (y² - bigonGap x ²)` is positive, in the chart made of the
base chart and the affine coordinates. -/
theorem IsShadowDiagram.mark_replaceArc_eq_of_cross {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} {i : Fin n} {s₀ ρ : ℝ} (hρ : ρ < 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} (hcw : IsCoreSystem I (replaceArc ψ c i s₀ ρ w))
    (hrw : IsRegularOver o p (replaceArc ψ c i s₀ ρ w) Set.univ)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : 0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)))
    (q : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : |a - s₀| < ρ) (hb : |b - s₀| < ρ)
    (hab : a ≠ b) (hKa : L (w a - q) = !₂[6, 0]) (hKb : L (w b - q) = !₂[6, 0]) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hla : ∀ᶠ s in 𝓝 a, (L (w s - q)) 1 = ε * ((L (w s - q)) 0 - 6))
    (hlb : ∀ᶠ s in 𝓝 b, (L (w s - q)) 1 = -(ε * ((L (w s - q)) 0 - 6)))
    (hh : chartHeight ψ (c i b) < chartHeight ψ (c i a))
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p (replaceArc ψ c i s₀ ρ w) D) :
    D.mark ((e.transHomeomorph (affineCoord L q)).symm !₂[6, 0]) =
      ((fun y => 0 < ε * ((e.transHomeomorph (affineCoord L q)) y 1 ^ 2 -
        bigonGap ((e.transHomeomorph (affineCoord L q)) y 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 ((e.transHomeomorph (affineCoord L q)).symm !₂[6, 0])) Prop) := by
  have htgt : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ e.target := fun z => by
    rw [hψ.target_eq]
    exact mem_univ z
  have hpa : p (replaceArc ψ c i s₀ ρ w i a) = e.symm (w a) :=
    proj_replaceArc_of_abs_lt hψ hρ.le ha
  have hpb : p (replaceArc ψ c i s₀ ρ w i b) = e.symm (w b) :=
    proj_replaceArc_of_abs_lt hψ hρ.le hb
  have hwab : w a = w b := sub_left_injective (L.injective (hKa.trans hKb.symm))
  have hpt : (e.transHomeomorph (affineCoord L q)).symm !₂[6, 0] =
      p (replaceArc ψ c i s₀ ρ w i a) := by
    rw [hpa]
    change e.symm ((affineCoord L q).symm !₂[6, 0]) = _
    rw [affineCoord_symm_apply, ← hKa, L.symm_apply_apply, add_sub_cancel]
  rw [hpt]
  have hsrc_a : p (replaceArc ψ c i s₀ ρ w i a) ∈ e.source := by
    rw [hpa]
    exact e.map_target (htgt _)
  have hsrc_b : p (replaceArc ψ c i s₀ ρ w i b) ∈ e.source := by
    rw [hpb]
    exact e.map_target (htgt _)
  have hev : ∀ x, |x - s₀| < ρ → ∀ᶠ s in 𝓝 x, e (p (replaceArc ψ c i s₀ ρ w i s)) = w s := by
    intro x hx
    have hopen : IsOpen {s : ℝ | |s - s₀| < ρ} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hx] with s hs
    rw [proj_replaceArc_of_abs_lt hψ hρ.le hs, e.right_inv (htgt _)]
  have hLsub : ∀ v : EuclideanSpace ℝ (Fin 2),
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v + -(L q) = L (v - q) :=
    fun v => by
      rw [map_sub, sub_eq_add_neg]
      rfl
  refine hD.mark_eq_of_cross hψ (e' := e.transHomeomorph (affineCoord L q))
    (L := (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) (t := -(L q))
    ?_ ?_ ?_ hsrc_a ?_ ?_
    ((hψ.contDiffAt_comp (hcw.1 i) (hcw.2.2.2.2 i a) hsrc_a).hasStrictDerivAt (by simp))
    ((hψ.contDiffAt_comp (hcw.1 i) (hcw.2.2.2.2 i b) hsrc_b).hasStrictDerivAt (by simp))
    (hrw.1 e ψ hψ i a (mem_univ _) hsrc_a) (hrw.1 e ψ hψ i b (mem_univ _) hsrc_b) hε ?_ ?_ ?_
  · exact hL
  · intro y hy
    refine ⟨hy, ?_⟩
    rw [hLsub]
    exact affineCoord_apply L q (e y)
  · rintro ⟨-, k, hk⟩
    have h1 : |b - a| < 1 := by
      rw [abs_lt] at ha hb ⊢
      exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    have h2 : b - a = k := by rw [hk]; ring
    rw [h2] at h1
    have h3 : |k| < 1 := by exact_mod_cast h1
    have h4 : k = 0 := Int.abs_lt_one_iff.1 h3
    rw [h4] at hk
    exact hab (by simpa using hk.symm)
  · rw [hpa, hpb, hwab]
  · change affineCoord L q (e (p (replaceArc ψ c i s₀ ρ w i a))) = _
    rw [hpa, e.right_inv (htgt _), affineCoord_apply, hKa]
  · filter_upwards [hev a ha, hla] with s hs1 hs2
    rw [hs1, hLsub]
    exact hs2
  · filter_upwards [hev b hb, hlb] with s hs1 hs2
    rw [hs1, hLsub]
    exact hs2
  · rw [chartHeight_replaceArc_of_abs_lt hψ hρ.le hb, chartHeight_replaceArc_of_abs_lt hψ hρ.le ha]
    exact hh

/-! ### The kink -/

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- (RIG) **The kink model between two replaced arcs.**  Let `c` be a core system and let the
arc of its `i`-th core in the window `|s - s₀| < ρ` lie over the domain of the base chart of a
fibre chart, with nowhere vanishing vertical velocity; let `B` be a set of the plane of the base
chart over which the cores have no other points than those of the window.  Let `w₂` and `w₃` be
plane curves such that `c` with the arc replaced by `w₂`, and by `w₃`, is a core system with
regular shadows.  Suppose that in the affine coordinates `x ↦ L (x - q)`, which preserve the
orientation and whose window `bigonKinkWindow` lies in `B`, the curve `w₂` is the kink of the
model (see `Skein.LoopSkein.mk_eq_of_kink`), with its crossing at the parameters `a < b`,
where it runs on the lines of slopes `τ` and `-τ`, `τ = ± 1`, and `w₃` is the finger of the
model, the two curves agreeing beyond the window.  Then the class of a shadow diagram of the
first system is the class of a shadow diagram of the second times `-A³` to the power `-τ` times
the sign of the vertical velocity of the arc; the two shadow diagrams are locally equal up to
this factor in the domain of the chart, for the diagrams of every marked surface `(F, B₀)`. -/
theorem localEq_replaceArc_of_kink [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {B₀ : Set F} (hB₀ : B₀ ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ : ℝ} (hρ2 : ρ < 1 / 2)
    (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source)
    (hz : ∀ s, |s - s₀| < ρ → deriv (fun s => chartHeight ψ (c i s)) s ≠ 0)
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ j s, p (c j s) ∈ e.symm '' B → j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    {w₂ w₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc₂ : IsCoreSystem I (replaceArc ψ c i s₀ ρ w₂))
    (hr₂ : IsRegularOver o p (replaceArc ψ c i s₀ ρ w₂) Set.univ)
    (hc₃ : IsCoreSystem I (replaceArc ψ c i s₀ ρ w₃))
    (hr₃ : IsRegularOver o p (replaceArc ψ c i s₀ ρ w₃) Set.univ)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : 0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)))
    (q : EuclideanSpace ℝ (Fin 2)) (hWB : ∀ z ∈ bigonKinkWindow, q + L.symm z ∈ B)
    (hK : ∀ z ∈ bigonKinkWindow,
      (∃ s, |s - s₀| < ρ ∧ L (w₂ s - q) = z) ↔
        (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨
          (0 ≤ z 0 ∧ |z 1| = |bigonGap (z 0)|))
    (hD : ∀ z ∈ bigonKinkWindow,
      (∃ s, |s - s₀| < ρ ∧ L (w₃ s - q) = z) ↔
        (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨
          (0 ≤ z 0 ∧ |z 1| = roundedAbs (bigonGap (z 0))))
    (h₂₃ : ∀ s, |s - s₀| < ρ → 22 < (L (w₂ s - q)) 0 ∨ 22 < (L (w₃ s - q)) 0 → w₃ s = w₂ s)
    (hbox₂ : ∀ s, |s - s₀| < ρ → (L (w₂ s - q)) 0 ≤ 22 →
      -6 ≤ (L (w₂ s - q)) 0 ∧ |(L (w₂ s - q)) 1| ≤ 17)
    (hbox₃ : ∀ s, |s - s₀| < ρ → (L (w₃ s - q)) 0 ≤ 22 →
      -6 ≤ (L (w₃ s - q)) 0 ∧ |(L (w₃ s - q)) 1| ≤ 17)
    {a b : ℝ} (ha : |a - s₀| < ρ) (hb : |b - s₀| < ρ) (hab : a < b)
    (hKa : L (w₂ a - q) = !₂[6, 0]) (hKb : L (w₂ b - q) = !₂[6, 0]) {τ : ℤ}
    (hτ : τ = 1 ∨ τ = -1)
    (hla : ∀ᶠ s in 𝓝 a, (L (w₂ s - q)) 1 = τ * ((L (w₂ s - q)) 0 - 6))
    (hlb : ∀ᶠ s in 𝓝 b, (L (w₂ s - q)) 1 = -τ * ((L (w₂ s - q)) 0 - 6))
    {DK DF : SurfaceDiagram (∅ : Set F)}
    (hDK : IsShadowDiagram o p (replaceArc ψ c i s₀ ρ w₂) DK)
    (hDF : IsShadowDiagram o p (replaceArc ψ c i s₀ ρ w₃) DF) :
    LocalEq T R A B₀ e.source
      (-τ * SignType.sign (deriv (fun s => chartHeight ψ (c i s)) a)) DK DF := by
  have htgt : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ e.target := fun z => by
    rw [hψ.target_eq]
    exact mem_univ z
  -- the chart of the model
  have he's : IsSmoothChart (𝓡 2) (e.transHomeomorph (affineCoord L q)) :=
    (hp.2 e ψ hψ).transHomeomorph _ (contDiff_affineCoord L q) (contDiff_affineCoord_symm L q)
  have he'apply : ∀ y, (e.transHomeomorph (affineCoord L q)) y = L (e y - q) := fun y =>
    affineCoord_apply L q (e y)
  have he'symm : ∀ z, (e.transHomeomorph (affineCoord L q)).symm z = e.symm (q + L.symm z) :=
    fun z => congrArg e.symm (affineCoord_symm_apply L q z)
  have htgt' : ∀ z, z ∈ (e.transHomeomorph (affineCoord L q)).target := fun z => by
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    exact htgt _
  have hW : {z : EuclideanSpace ℝ (Fin 2) | -7 ≤ z 0 ∧ z 0 ≤ 23 ∧ |z 1| ≤ 34} ⊆
      (e.transHomeomorph (affineCoord L q)).target := fun z _ => htgt' z
  have hΩ : (e.transHomeomorph (affineCoord L q)).source ⊆ e.source :=
    (OpenPartialHomeomorph.transHomeomorph_source _ _).le
  -- the points of the window lie over `B`
  have hwinB : ∀ y, (e.transHomeomorph (affineCoord L q)) y ∈ bigonKinkWindow → e y ∈ B := by
    intro y hy
    have h := hWB _ hy
    rwa [he'apply, L.symm_apply_apply, add_sub_cancel] at h
  -- the carriers in the window
  have hcar : ∀ (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      ∀ y ∈ (e.transHomeomorph (affineCoord L q)).source,
      (e.transHomeomorph (affineCoord L q)) y ∈ bigonKinkWindow →
      ((∃ j s, p (replaceArc ψ c i s₀ ρ w j s) = y) ↔
        ∃ s, |s - s₀| < ρ ∧ L (w s - q) = (e.transHomeomorph (affineCoord L q)) y) := by
    intro w y hy hwin
    rw [exists_proj_replaceArc_eq_iff hψ hρ2.le hB hy (hwinB y hwin)]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [he'apply]
    exact ⟨fun h => by rw [h], fun h => sub_left_injective (L.injective h)⟩
  have hK' : ∀ y ∈ (e.transHomeomorph (affineCoord L q)).source,
      (e.transHomeomorph (affineCoord L q)) y ∈ bigonKinkWindow →
      (y ∈ DK.carrier ↔
        ((e.transHomeomorph (affineCoord L q)) y 0 < 0 ∧
          |bigonGap ((e.transHomeomorph (affineCoord L q)) y 0)| =
            roundedAbs ((e.transHomeomorph (affineCoord L q)) y 1)) ∨
        (0 ≤ (e.transHomeomorph (affineCoord L q)) y 0 ∧
          |(e.transHomeomorph (affineCoord L q)) y 1| =
            |bigonGap ((e.transHomeomorph (affineCoord L q)) y 0)|)) := by
    intro y hy hwin
    rw [hDK.1]
    exact (hcar w₂ y hy hwin).trans (hK _ hwin)
  have hD' : ∀ y ∈ (e.transHomeomorph (affineCoord L q)).source,
      (e.transHomeomorph (affineCoord L q)) y ∈ bigonKinkWindow →
      (y ∈ DF.carrier ↔
        ((e.transHomeomorph (affineCoord L q)) y 0 < 0 ∧
          |bigonGap ((e.transHomeomorph (affineCoord L q)) y 0)| =
            roundedAbs ((e.transHomeomorph (affineCoord L q)) y 1)) ∨
        (0 ≤ (e.transHomeomorph (affineCoord L q)) y 0 ∧
          |(e.transHomeomorph (affineCoord L q)) y 1| =
            roundedAbs (bigonGap ((e.transHomeomorph (affineCoord L q)) y 0)))) := by
    intro y hy hwin
    rw [hDF.1]
    exact (hcar w₃ y hy hwin).trans (hD _ hwin)
  -- the box in which the two arcs differ
  have hboxW : {z : EuclideanSpace ℝ (Fin 2) | -6 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ 17} ⊆
      bigonKinkWindow := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], lt_of_le_of_lt hz.2.2 (by norm_num)⟩
  have hKc : IsCompact ((e.transHomeomorph (affineCoord L q)).symm ''
      {z : EuclideanSpace ℝ (Fin 2) | -6 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ 17}) :=
    (isCompact_plane_box _ _ _).image_of_continuousOn
      ((e.transHomeomorph (affineCoord L q)).continuousOn_symm.mono fun z _ => htgt' z)
  have hKo := hKc.isClosed.isOpen_compl
  have hdiff : ∀ j s, replaceArc ψ c i s₀ ρ w₃ j s ≠ replaceArc ψ c i s₀ ρ w₂ j s →
      p (replaceArc ψ c i s₀ ρ w₂ j s) ∈ (e.transHomeomorph (affineCoord L q)).symm ''
        {z : EuclideanSpace ℝ (Fin 2) | -6 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ 17} ∧
      p (replaceArc ψ c i s₀ ρ w₃ j s) ∈ (e.transHomeomorph (affineCoord L q)).symm ''
        {z : EuclideanSpace ℝ (Fin 2) | -6 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ 17} := by
    intro j s hne
    obtain ⟨s', hs', hww, h2, h3⟩ := exists_of_replaceArc_ne hψ hρ2.le hne
    have hx : ¬ (22 < (L (w₂ s' - q)) 0 ∨ 22 < (L (w₃ s' - q)) 0) := fun h =>
      hww (h₂₃ s' hs' h)
    rw [not_or, not_lt, not_lt] at hx
    have hb2 := hbox₂ s' hs' hx.1
    have hb3 := hbox₃ s' hs' hx.2
    refine ⟨⟨L (w₂ s' - q), ⟨hb2.1, hx.1, hb2.2⟩, ?_⟩, ⟨L (w₃ s' - q), ⟨hb3.1, hx.2, hb3.2⟩, ?_⟩⟩
    · rw [h2, he'symm, L.symm_apply_apply, add_sub_cancel]
    · rw [h3, he'symm, L.symm_apply_apply, add_sub_cancel]
  -- outside the window
  have hoff : ∀ y, (y ∈ (e.transHomeomorph (affineCoord L q)).source →
        (e.transHomeomorph (affineCoord L q)) y ∉ bigonKinkWindow) →
      (y ∈ DF.carrier ↔ y ∈ DK.carrier) ∧ DF.mark y = DK.mark y := by
    intro y hy
    have hyK : y ∉ (e.transHomeomorph (affineCoord L q)).symm ''
        {z : EuclideanSpace ℝ (Fin 2) | -6 ≤ z 0 ∧ z 0 ≤ 22 ∧ |z 1| ≤ 17} := by
      rintro ⟨z, hz, rfl⟩
      refine hy ((e.transHomeomorph (affineCoord L q)).map_target (htgt' z)) ?_
      rw [(e.transHomeomorph (affineCoord L q)).right_inv (htgt' z)]
      exact hboxW hz
    constructor
    · rw [hDF.1, hDK.1]
      constructor
      · rintro ⟨j, s, rfl⟩
        by_cases h : replaceArc ψ c i s₀ ρ w₃ j s = replaceArc ψ c i s₀ ρ w₂ j s
        · exact ⟨j, s, by rw [← h]⟩
        · exact absurd (hdiff j s h).2 hyK
      · rintro ⟨j, s, rfl⟩
        by_cases h : replaceArc ψ c i s₀ ρ w₃ j s = replaceArc ψ c i s₀ ρ w₂ j s
        · exact ⟨j, s, by rw [h]⟩
        · exact absurd (hdiff j s h).1 hyK
    · refine hDK.mark_eq_of_eventually_eq hp hc₂ hc₃ hr₂ hr₃ hDF (hKo.mem_nhds hyK) ?_ ?_
      · intro j s hjs
        refine ⟨j, id, contDiffAt_id, by rw [deriv_id]; exact one_ne_zero, ?_⟩
        have hcont : Continuous fun r => p (replaceArc ψ c i s₀ ρ w₃ j r) :=
          hp.1.continuous_comp (hc₃.1 j).continuous (hc₃.2.2.2.2 j)
        filter_upwards [(hKo.preimage hcont).mem_nhds hjs] with r hr
        by_contra h
        exact hr (hdiff j r h).2
      · intro j s hjs
        refine ⟨j, s, ?_⟩
        by_contra h
        exact hjs (hdiff j s h).1
  -- the heights at the crossing
  obtain ⟨hup, hdown⟩ := chartHeight_lt_of_forall_deriv_ne_zero hψ hc i hsrc hz ha hb hab
  have hτ' : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1 := by
    rcases hτ with rfl | rfl <;> simp
  have hm1 : ¬ ((-1 : ℝ) = 1) := by norm_num
  rcases lt_or_gt_of_ne (hz a ha) with hneg | hpos
  · -- the height decreases: the branch at `a` is the upper one
    have hm := IsShadowDiagram.mark_replaceArc_eq_of_cross hψ hρ2 hc₂ hr₂ L hL q ha hb hab.ne hKa
      hKb hτ' hla (hlb.mono fun s hs => by rw [hs, neg_mul]) (hdown hneg) hDK
    refine (LocalEq.of_kink (T := T) (R := R) (A := A) hB₀ hT he's hW hΩ hK' hτ' hm hD'
      hoff).congr ?_
    rw [sign_neg hneg]
    rcases hτ with rfl | rfl
    · simp
    · simp [hm1]
  · -- the height increases: the branch at `b` is the upper one
    have hτ'' : (-(τ : ℝ)) = 1 ∨ (-(τ : ℝ)) = -1 := by
      rcases hτ with rfl | rfl <;> simp
    have hm := IsShadowDiagram.mark_replaceArc_eq_of_cross hψ hρ2 hc₂ hr₂ L hL q hb ha hab.ne'
      hKb hKa hτ'' hlb (hla.mono fun s hs => by rw [hs]; ring) (hup hpos) hDK
    refine (LocalEq.of_kink (T := T) (R := R) (A := A) hB₀ hT he's hW hΩ hK' hτ'' hm hD'
      hoff).congr ?_
    rw [sign_pos hpos]
    rcases hτ with rfl | rfl
    · simp [hm1]
    · simp

end Skein.Fibred
