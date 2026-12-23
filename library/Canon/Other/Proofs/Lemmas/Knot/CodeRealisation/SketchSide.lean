import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.SpliceSketch
import Mathlib.Topology.Order.IntermediateValue

/-!
# The lifted link on one side of a sketch

Sketches of two codes may have the same arcs in a region of the plane, up to the speed in which
the arcs of cut edges are run. The links that lift them then agree over that region, directions
included.

## Main results

* `Canon.LinkDiagram.IsSketchSide.exists_eq`: two lifted links with the same side agree over it.
* `Canon.LinkDiagram.exists_cap_isSketchSide`, `Canon.LinkDiagram.IsSketchSide.ofHalves`: the sides
  of a capped sketch and of a sketch glued from half arcs.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open CodeRealisation

namespace CodeRealisation

/-- A plane curve lifted to the height `a` near its start and `b` near its end, and to the plane
in its middle half. -/
def lifted (f : ℝ → ℝ × ℝ) (a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(f t).1, (f t).2, a * (1 - ramp (4 * t)) + b * ramp (4 * t - 3)]

/-- The point of the plane below a point of space. -/
def belowPoint (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (p 0, p 1)

/-- A lifted curve lies over the plane curve. -/
@[simp] theorem belowPoint_lifted (f : ℝ → ℝ × ℝ) (a b t : ℝ) :
    belowPoint (lifted f a b t) = f t := by
  simp [belowPoint, lifted]

/-- A lift turned round is the lift of the curve turned round. -/
theorem lifted_one_sub {f g : ℝ → ℝ × ℝ} (h : ∀ t, g t = f (1 - t)) (a b t : ℝ) :
    lifted g b a t = lifted f a b (1 - t) := by
  have h₁ := ramp_one_sub (4 * t)
  have h₂ := ramp_one_sub (4 * (1 - t))
  rw [show 1 - 4 * t = 4 * (1 - t) - 3 by ring] at h₁
  rw [show 1 - 4 * (1 - t) = 4 * t - 3 by ring] at h₂
  simp only [lifted, h, h₁, h₂]
  congr 2
  simp only [Matrix.vecCons, Fin.cons_inj, and_true, true_and]
  ring

/-- A lifted smooth curve is smooth. -/
theorem contDiff_lifted {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (lifted f a b) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simp [lifted]
    exact contDiff_fst.comp hf
  · simp [lifted]
    exact contDiff_snd.comp hf
  · simp only [lifted]
    exact (contDiff_const.mul (contDiff_const.sub
      (contDiff_ramp.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (contDiff_ramp.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- A change of the parameter that keeps the steps near the start and has passed one by the
middle. -/
structure IsSlow (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  strictMono : StrictMono φ
  deriv_pos : ∀ t, 0 < deriv φ t
  zero : φ 0 = 0
  one_le : 1 ≤ φ (1 / 2)
  ramp_four : ∀ t, ramp (4 * φ t) = ramp (4 * t)

/-- The change of speed of a join is such a change. -/
theorem isSlow_stretch : IsSlow stretch :=
  ⟨contDiff_stretch, strictMono_stretch, deriv_stretch_pos, stretch_zero, stretch_half.ge,
    ramp_four_stretch⟩

/-- Twice the change of speed of a join is such a change. -/
theorem isSlow_stretch_comp : IsSlow (fun t => stretch (stretch t)) where
  smooth := contDiff_stretch.comp contDiff_stretch
  strictMono := strictMono_stretch.comp strictMono_stretch
  deriv_pos t := by
    have h := ((contDiff_stretch.differentiable (by simp)) (stretch t)).hasDerivAt.comp t
      ((contDiff_stretch.differentiable (by simp)) t).hasDerivAt
    rw [Function.comp_def] at h
    rw [h.deriv]
    exact mul_pos (deriv_stretch_pos _) (deriv_stretch_pos _)
  zero := by simp
  one_le := by
    show 1 ≤ stretch (stretch (1 / 2))
    rw [stretch_half, stretch_one]
    norm_num
  ramp_four t := (ramp_four_stretch _).trans (ramp_four_stretch t)

/-- The lift of a curve run with a slow change of parameter, before it has passed one. -/
theorem IsSlow.lifted_eventuallyEq {φ : ℝ → ℝ} (hφ : IsSlow φ) {f g : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : φ t < 1) (e : g =ᶠ[𝓝 t] f ∘ φ) (a b : ℝ) :
    lifted g a b =ᶠ[𝓝 t] lifted f a 0 ∘ φ := by
  have ht' : t < 1 / 2 := hφ.strictMono.lt_iff_lt.1 (ht.trans_le hφ.one_le)
  filter_upwards [e, eventually_lt_nhds (show t < 13 / 16 by linarith)] with u hu hu'
  have : ramp (4 * u - 3) = 0 := ramp_of_le (by linarith)
  simp [lifted, hu, hφ.ramp_four, this]

/-- A slow change takes every value below one on the first half. -/
theorem IsSlow.exists_eq {φ : ℝ → ℝ} (hφ : IsSlow φ) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u < 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, φ t = u := by
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    hφ.smooth.continuous.continuousOn (show u ∈ Icc (φ 0) (φ (1 / 2)) from
      ⟨hφ.zero.symm ▸ h₀, h₁.le.trans hφ.one_le⟩)
  exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, e⟩

end CodeRealisation

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The height at which a slot is passed: one on the upper strand and zero on the lower. -/
def slotLevel (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) : ℝ :=
  if (x.2 : ℕ) % 2 = 1 then 1 else 0

/-- The direction in which a slot is run: one along the orientation, minus one against it. -/
def slotDirection (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) : ℝ :=
  if D.isOutgoing x then 1 else -1

/-- The level of a slot is the level of its visit. -/
theorem slotLevel_eq (x : Fin D.numCrossings × Fin 4) :
    D.slotLevel x = D.visitLevel (D.slotVisit x) := by
  simp [slotLevel, visitLevel, slotVisit]

variable (K : D.toUnorientedDiagram.Sketch Finset.univ [])

/-- The lifted arc from a slot along its edge. -/
def slotLift (x : Fin D.numCrossings × Fin 4) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  lifted (K.curve x) (D.slotLevel x) (D.slotLevel (D.edge x))

/-- The lifted arc of a visit is that of its outgoing slot. -/
theorem liftedArc_eq (w : Fin D.numCrossings × Bool) :
    liftedArc K w = slotLift K (D.visitOut w) := by
  have h₁ : D.slotLevel (D.visitOut w) = D.visitLevel w := by rw [slotLevel_eq, slotVisit_visitOut]
  have h₂ : D.slotLevel (D.edge (D.visitOut w)) = D.visitLevel (D.visitPerm w) := by
    rw [slotLevel_eq, ← D.visitPerm_slotVisit (D.isOutgoing_visitOut w), slotVisit_visitOut]
  funext t
  simp [liftedArc, slotLift, lifted, visitArc, h₁, h₂]

/-- A lifted arc seen from the other end of its edge. -/
theorem slotLift_edge (x : Fin D.numCrossings × Fin 4) :
    slotLift K (D.edge x) = fun t => slotLift K x (1 - t) := by
  funext t
  simpa [slotLift, D.edge_edge] using lifted_one_sub
    (K.closed x (Finset.mem_univ _) List.not_mem_nil).2.2 (D.slotLevel x) (D.slotLevel (D.edge x)) t

/-- The velocity of a cycle repeats with period one. -/
theorem deriv_cycleCurve_add_intCast (q : D.VisitCycle) (s : ℝ) (k : ℤ) :
    deriv (cycleCurve K q) (s + k) = deriv (cycleCurve K q) s := by
  rw [← deriv_comp_add_const]
  congr 1
  funext u
  simpa [componentCurve] using ((periodic_componentCurve K (.inl q)).int_mul k) u

/-- At each point a cycle runs along the lift of an outgoing slot. -/
theorem exists_slotLift_eq (q : D.VisitCycle) (s : ℝ) :
    ∃ x, D.isOutgoing x = true ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
      cycleCurve K q s = slotLift K x t ∧
      deriv (cycleCurve K q) s = c • deriv (slotLift K x) t := by
  have h₁ : HasDerivAt (fun u : ℝ => (D.cycleLength q : ℝ) * u) (D.cycleLength q : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (D.cycleLength q : ℝ)
  refine ⟨D.visitOut (D.cycleVisit q ⌊(D.cycleLength q : ℝ) * s⌋), D.isOutgoing_visitOut _,
    Int.fract ((D.cycleLength q : ℝ) * s), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    D.cycleLength q,
    Nat.cast_pos.2 (D.cycleLength_pos q), ?_, ?_⟩
  · rw [← liftedArc_eq]
    rfl
  · rw [← liftedArc_eq]
    exact ((hasDerivAt_spliced (fun _ => contDiff_liftedArc K _) (seam_cycle K q) _).scomp s
      h₁).deriv

/-- The lift of every slot is run by a cycle, along or against it as the orientation says. -/
theorem exists_cycleCurve_eq (x : Fin D.numCrossings × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (q : D.VisitCycle) (s : ℝ), ∃ c : ℝ, 0 < c ∧ cycleCurve K q s = slotLift K x t ∧
      deriv (cycleCurve K q) s = (c * D.slotDirection x) • deriv (slotLift K x) t := by
  suffices key : ∀ x, D.isOutgoing x = true → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ (q : D.VisitCycle) (s : ℝ), ∃ c : ℝ, 0 < c ∧ cycleCurve K q s = slotLift K x t ∧
        deriv (cycleCurve K q) s = c • deriv (slotLift K x) t by
    cases hx : D.isOutgoing x
    · obtain ⟨q, s, c, hc, e, e'⟩ := key (D.edge x) (by rw [isOutgoing_edge, hx]; rfl) (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [slotLift_edge] at e e'
      simp only [sub_sub_cancel] at e
      refine ⟨q, s, c, hc, e, ?_⟩
      rw [deriv_comp_const_sub, sub_sub_cancel] at e'
      simp [e', slotDirection, hx]
    · obtain ⟨q, s, c, hc, e, e'⟩ := key x hx t ht
      exact ⟨q, s, c, hc, e, by simp [e', slotDirection, hx]⟩
  clear! x t
  intro x hx t ht
  set q : D.VisitCycle := Quotient.mk _ (D.slotVisit x) with hq
  obtain ⟨k, hk⟩ := D.exists_cycleVisit (D.slotVisit x)
  rw [← hq] at hk
  have hn : (0 : ℝ) < D.cycleLength q := Nat.cast_pos.2 (D.cycleLength_pos q)
  have hlift : liftedArc K (D.cycleVisit q k) = slotLift K x := by
    rw [liftedArc_eq, hk, D.visitOut_slotVisit hx]
  have near : spliced (fun k => liftedArc K (D.cycleVisit q k)) =ᶠ[𝓝 ((k : ℝ) + t)]
      fun u => liftedArc K (D.cycleVisit q k) (u - k) := by
    refine (spliced_eventuallyEq (seam_cycle K q) _).trans ?_
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · rw [show ⌊(k : ℝ) + t⌋ = k from Int.floor_eq_iff.2 ⟨by linarith [ht.1], by linarith⟩]
    · rw [show ⌊(k : ℝ) + 1⌋ = k + 1 by simp]
      have hc : Tendsto (fun u : ℝ => u - k) (𝓝 ((k : ℝ) + 1)) (𝓝 1) := by
        simpa using (continuous_id.sub continuous_const).tendsto ((k : ℝ) + 1)
          (f := fun u : ℝ => u - k)
      filter_upwards [hc.eventually (seam_cycle K q k)] with u hu
      rw [hu]
      push_cast
      ring_nf
  have hs : (D.cycleLength q : ℝ) * (((k : ℝ) + t) / D.cycleLength q) = k + t :=
    mul_div_cancel₀ _ hn.ne'
  refine ⟨q, ((k : ℝ) + t) / D.cycleLength q, D.cycleLength q, hn, ?_, ?_⟩
  · simp only [cycleCurve, hs, near.self_of_nhds, hlift, add_sub_cancel_left]
  · have hd : DifferentiableAt ℝ (slotLift K x) t :=
      hlift ▸ (contDiff_liftedArc K _).differentiable (by simp) t
    have h₂ : HasDerivAt (spliced fun k => liftedArc K (D.cycleVisit q k))
        (deriv (slotLift K x) t) ((D.cycleLength q : ℝ) * (((k : ℝ) + t) / D.cycleLength q)) := by
      rw [hs]
      refine HasDerivAt.congr_of_eventuallyEq ?_ near
      simp only [hlift]
      exact HasDerivAt.comp_sub_const _ _ (by simpa using hd.hasDerivAt)
    have h₁ : HasDerivAt (fun u : ℝ => (D.cycleLength q : ℝ) * u) (D.cycleLength q : ℝ)
        (((k : ℝ) + t) / D.cycleLength q) := by
      simpa using (hasDerivAt_id _).const_mul (D.cycleLength q : ℝ)
    exact (h₂.scomp _ h₁).deriv

/-! ### Sides -/

variable {P : LinkDiagram}

/-- Over the region `U` the sketch `K` has the arcs `f` of the slots of `P`, those of the slots
in `O` only before their ends and run with the changes of parameter `φ`. -/
structure IsSketchSide (ι : Fin P.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4)
    (f : Fin P.numCrossings × Fin 4 → ℝ → ℝ × ℝ) (O : List (Fin P.numCrossings × Fin 4))
    (φ : Fin P.numCrossings × Fin 4 → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop where
  slot : ∀ y, (ι y).2 = y.2
  isOutgoing : ∀ y, D.isOutgoing (ι y) = P.isOutgoing y
  edge : ∀ y, y ∉ O → D.edge (ι y) = ι (P.edge y)
  curve : ∀ y, y ∉ O → K.curve (ι y) = f y
  slow : ∀ y ∈ O, IsSlow (φ y)
  curve_near : ∀ y ∈ O, ∀ t, φ y t < 1 → K.curve (ι y) =ᶠ[𝓝 t] f y ∘ φ y
  smooth : ∀ y, ContDiff ℝ ∞ (f y)
  cover : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, K.curve x t ∈ U →
    ∃ y, x = ι y ∧ (y ∉ O ∨ φ y t < 1) ∨ D.edge x = ι y ∧ (y ∉ O ∨ φ y (1 - t) < 1)

namespace IsSketchSide

variable {K} {ι : Fin P.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
  {f : Fin P.numCrossings × Fin 4 → ℝ → ℝ × ℝ} {O : List (Fin P.numCrossings × Fin 4)}
  {φ : Fin P.numCrossings × Fin 4 → ℝ → ℝ} {U : Set (ℝ × ℝ)}

variable (f O) in
/-- The lifted pieces of a side: whole arcs, and the starts of arcs of cut edges. -/
def piece (y : Fin P.numCrossings × Fin 4) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  lifted (f y) (P.slotLevel y) (if y ∈ O then 0 else P.slotLevel (P.edge y))

/-- An arc that is not cut is a piece. -/
theorem slotLift_of_notMem (h : IsSketchSide K ι f O φ U) {y : Fin P.numCrossings × Fin 4}
    (hy : y ∉ O) :
    slotLift K (ι y) = piece f O y := by
  simp [slotLift, piece, slotLevel, h.slot, h.edge y hy, h.curve y hy, hy]

/-- The start of a cut arc runs along a piece. -/
theorem slotLift_of_mem (h : IsSketchSide K ι f O φ U) {y : Fin P.numCrossings × Fin 4} (hy : y ∈ O)
    {t : ℝ} (ht : φ y t < 1) : slotLift K (ι y) =ᶠ[𝓝 t] piece f O y ∘ φ y := by
  simpa [slotLift, piece, slotLevel, h.slot, hy] using
    (h.slow y hy).lifted_eventuallyEq ht (h.curve_near y hy t ht) (P.slotLevel y) _

/-- The points of a lifted link over a side are on its pieces. -/
theorem exists_piece (h : IsSketchSide K ι f O φ U) {q : D.VisitCycle} {s : ℝ}
    (hU : belowPoint (cycleCurve K q s) ∈ U) :
    ∃ y, ∃ u ∈ Icc (0 : ℝ) 1, (u < 1 ∨ y ∉ O) ∧ cycleCurve K q s = piece f O y u := by
  obtain ⟨x, -, t, ht, -, -, e, -⟩ := exists_slotLift_eq K q s
  suffices key : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, x = ι y → (y ∉ O ∨ φ y t < 1) →
      ∃ u ∈ Icc (0 : ℝ) 1, (u < 1 ∨ y ∉ O) ∧ slotLift K x t = piece f O y u by
    rw [e, slotLift, belowPoint_lifted] at hU
    rw [e]
    obtain ⟨y, ⟨hy, hy'⟩ | ⟨hy, hy'⟩⟩ := h.cover x t ht hU
    · obtain ⟨u, hu⟩ := key x t ht y hy hy'
      exact ⟨y, u, hu⟩
    · obtain ⟨u, hu, hu₁, hu₂⟩ := key (D.edge x) (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ y hy hy'
      refine ⟨y, u, hu, hu₁, ?_⟩
      simpa [slotLift_edge] using hu₂
  rintro x t ht y rfl hy
  by_cases hyO : y ∈ O
  · have hlt := hy.resolve_left (not_not.2 hyO)
    exact ⟨φ y t, ⟨(h.slow y hyO).zero.symm.le.trans ((h.slow y hyO).strictMono.monotone ht.1),
      hlt.le⟩, Or.inl hlt, (h.slotLift_of_mem hyO hlt).self_of_nhds⟩
  · exact ⟨t, ht, Or.inr hyO, by rw [h.slotLift_of_notMem hyO]⟩

/-- Each piece of a side is run by the lifted link, along or against it as the orientation
says. -/
theorem exists_cycle (h : IsSketchSide K ι f O φ U) (y : Fin P.numCrossings × Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u < 1 ∨ y ∉ O) :
    ∃ (q : D.VisitCycle) (s : ℝ), ∃ c : ℝ, 0 < c ∧ cycleCurve K q s = piece f O y u ∧
      deriv (cycleCurve K q) s = (c * P.slotDirection y) • deriv (piece f O y) u := by
  have hdir : D.slotDirection (ι y) = P.slotDirection y := by
    simp [slotDirection, h.isOutgoing]
  by_cases hyO : y ∈ O
  · have hu1 := hu'.resolve_right (not_not.2 hyO)
    obtain ⟨t, ht, htu⟩ := (h.slow y hyO).exists_eq hu.1 hu1
    have near := h.slotLift_of_mem hyO (t := t) (htu ▸ hu1)
    obtain ⟨q, s, c, hc, e, e'⟩ := exists_cycleCurve_eq K (ι y) ht
    refine ⟨q, s, c * deriv (φ y) t, mul_pos hc ((h.slow y hyO).deriv_pos t), ?_, ?_⟩
    · rw [e, near.self_of_nhds, Function.comp_apply, htu]
    · have hd : DifferentiableAt ℝ (piece f O y) u :=
        ((contDiff_lifted (h.smooth y) _ _).differentiable (by simp)) u
      have hd' := (htu.symm ▸ hd).hasDerivAt.scomp t
        (((h.slow y hyO).smooth.differentiable (by simp)) t).hasDerivAt
      rw [e', near.deriv_eq, hd'.deriv, htu, hdir, smul_smul]
      congr 1
      ring
  · obtain ⟨q, s, c, hc, e, e'⟩ := exists_cycleCurve_eq K (ι y) hu
    rw [h.slotLift_of_notMem hyO, hdir] at e'
    exact ⟨q, s, c, hc, by rw [e, h.slotLift_of_notMem hyO], e'⟩

/-- Two lifted links with the same side run alike over it. -/
theorem exists_eq (h : IsSketchSide K ι f O φ U) {D' : LinkDiagram}
    {K' : D'.toUnorientedDiagram.Sketch Finset.univ []}
    {ι' : Fin P.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    {φ' : Fin P.numCrossings × Fin 4 → ℝ → ℝ} (h' : IsSketchSide K' ι' f O φ' U)
    {q : D.VisitCycle} {s : ℝ} (hU : belowPoint (cycleCurve K q s) ∈ U) :
    ∃ (q' : D'.VisitCycle) (s' : ℝ), cycleCurve K' q' s' = cycleCurve K q s ∧
      ∃ c : ℝ, 0 < c ∧ deriv (cycleCurve K q) s = c • deriv (cycleCurve K' q') s' := by
  obtain ⟨y, u, hu, hu', e⟩ := h.exists_piece hU
  obtain ⟨q₀, s₀, c₀, hc₀, e₀, d₀⟩ := h.exists_cycle y hu hu'
  obtain ⟨q', s', c', hc', e', d'⟩ := h'.exists_cycle y hu hu'
  obtain ⟨hq, k, hk⟩ := componentCurve_eq K
    (show componentCurve K (.inl q₀) s₀ = componentCurve K (.inl q) s from e₀.trans e.symm)
  obtain rfl := Sum.inl_injective hq
  refine ⟨q', s', e'.trans e.symm, c₀ / c', div_pos hc₀ hc', ?_⟩
  rw [hk, deriv_cycleCurve_add_intCast, d₀, d', smul_smul, ← mul_assoc, div_mul_cancel₀ _ hc'.ne']

/-- The side of a sketch turned half round. -/
theorem halfTurn (h : IsSketchSide K ι f O φ U) {C H : ℝ}
    (hH : ∀ x : Fin D.numCrossings × Fin 4, x.1 ∈ (Finset.univ : Finset (Fin D.numCrossings)) →
      ∀ t ∈ Icc (0 : ℝ) 1, C - H < (K.curve x t).2) :
    IsSketchSide (K.halfTurn C H hH) ι (fun y t => halfTurned C (f y t)) O φ
      (halfTurned C ⁻¹' U) where
  slot := h.slot
  isOutgoing := h.isOutgoing
  edge := h.edge
  curve y hy := by
    funext t
    show halfTurned C (K.curve (ι y) t) = _
    rw [h.curve y hy]
  slow := h.slow
  curve_near y hy t ht := by
    filter_upwards [h.curve_near y hy t ht] with u hu
    show halfTurned C (K.curve (ι y) u) = halfTurned C (f y (φ y u))
    rw [hu, Function.comp_apply]
  smooth y := contDiff_halfTurned_comp C (h.smooth y)
  cover x t ht hU := h.cover x t ht (by
    have h₂ : halfTurned C (halfTurned C (K.curve x t)) = K.curve x t := by
      simp [halfTurned]
    exact h₂ ▸ hU)

/-- The sketch glued from half arcs has, over a region that the other half arcs avoid, the side
of the half arcs in it. -/
theorem ofHalves {point : Fin D.numCrossings → ℝ × ℝ} {rot : Fin D.numCrossings → Fin 4} {H : ℝ}
    {O' : Finset (Fin D.numCrossings × Fin 4)} {g : Fin D.numCrossings × Fin 4 → ℝ → ℝ × ℝ}
    (h : D.toUnorientedDiagram.IsHalves point rot H O' g)
    (hslot : ∀ y, (ι y).2 = y.2) (hout : ∀ y, D.isOutgoing (ι y) = P.isOutgoing y)
    (hedge : ∀ y, y ∉ O → D.edge (ι y) = ι (P.edge y))
    (hO : ∀ y, ι y ∈ O' ↔ y ∈ O) (hg : ∀ y, g (ι y) = f y)
    (hcover : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, g x t ∈ U → (t < 1 ∨ x ∉ O') ∧ ∃ y, x = ι y) :
    IsSketchSide (UnorientedDiagram.Sketch.ofHalves h) ι f O (fun _ => stretch) U where
  slot := hslot
  isOutgoing := hout
  edge := hedge
  curve y hy := (UnorientedDiagram.gluedCurve_of_notMem (fun e => hy ((hO y).1 e))).trans (hg y)
  slow _ _ := isSlow_stretch
  curve_near y hy t ht := by
    show UnorientedDiagram.gluedCurve O' g (ι y) =ᶠ[𝓝 t] _
    rw [UnorientedDiagram.gluedCurve_of_mem ((hO y).2 hy)]
    filter_upwards [contDiff_stretch.continuous.continuousAt.eventually
      (eventually_lt_nhds ht)] with u hu
    simp [joined, hu.le, hg]
  smooth y := hg y ▸ h.smooth (ι y)
  cover x t ht hU := by
    obtain ⟨x', a, ha, e, hx'O, -, hx'⟩ := h.gluedCurve_cases (x := x) ht
    change UnorientedDiagram.gluedCurve O' g x t ∈ U at hU
    rw [e] at hU
    obtain ⟨ha', y, rfl⟩ := hcover x' a ha hU
    rcases hx' with ⟨hx, rfl, -⟩ | ⟨hx, -, rfl, rfl⟩ | ⟨hx, -, hxe, rfl⟩
    · exact ⟨y, Or.inl ⟨rfl, Or.inl fun e => hx ((hO y).2 e)⟩⟩
    · exact ⟨y, Or.inl ⟨rfl, Or.inr (ha'.resolve_right (not_not.2 hx))⟩⟩
    · refine ⟨y, Or.inr ⟨hxe.symm, Or.inr ?_⟩⟩
      show stretch (1 - t) < 1
      rw [stretch_one_sub]
      exact ha'.resolve_right (not_not.2 (hx'O.2 hx))

end IsSketchSide

/-! ### Capped sketches -/

variable {z : Fin D.numCrossings × Fin 4}

/-- A capped sketch of one open edge has the side of the sketch below its top line, and its arc
is in the plane of the sketch elsewhere. -/
theorem exists_cap_isSketchSide
    (K₁ : D.toUnorientedDiagram.Sketch Finset.univ [z, D.edge z]) :
    ∃ K' : D.toUnorientedDiagram.Sketch Finset.univ [],
      K'.point = K₁.point ∧
      (∃ φ, IsSketchSide K' id K₁.curve [z, D.edge z] φ {p | p.2 < K₁.height}) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, K₁.height ≤ (K'.curve x t).2 →
        ramp (4 * t) = 1 ∧ ramp (4 * t - 3) = 0 := by
  obtain ⟨K', -, hpt, -, hz, hother⟩ :=
    UnorientedDiagram.Sketch.exists_cap (A := []) (B := []) K₁
  have hne : D.edge z ≠ z := D.edge_ne z
  have hrev : ∀ t, K'.curve (D.edge z) t = K'.curve z (1 - t) :=
    (K'.closed z (Finset.mem_univ _) List.not_mem_nil).2.2
  let φ : Fin D.numCrossings × Fin 4 → ℝ → ℝ :=
    fun y => if y = z then fun t => stretch (stretch t) else stretch
  have hclosed : ∀ y, y ∉ [z, D.edge z] → K'.curve y = K₁.curve y := fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [hother y hy.1 hy.2]
    exact K₁.raisedCurve_of_notMem _ (by simp [hy.1, hy.2])
  have hzmem : z ∈ [z, D.edge z] ∧ D.edge z ∈ [z, D.edge z] := by simp
  -- the arc where neither start applies
  have middle : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ stretch (stretch t) → 1 ≤ stretch (1 - t) →
      K₁.height ≤ (K'.curve z t).2 := by
    intro t ht h₁ h₂
    rw [stretch_one_sub] at h₂
    have hs : stretch t ≤ 1 := by linarith
    rw [hz]
    simp only [joined, hs, if_true]
    split_ifs with h
    · rw [le_antisymm h h₁, K₁.curve_one hzmem.1]
    · have h2 : stretch (stretch t) - 1 ∈ Ioc (0 : ℝ) 1 :=
        ⟨by linarith [not_le.1 h], by linarith [strictMono_stretch.monotone hs, stretch_one]⟩
      have hr₀ := ramp_nonneg (stretch (stretch t) - 1)
      have hr₁ := ramp_le_one (stretch (stretch t) - 1)
      simp only [arch, archHeight]
      nlinarith [h2.1, h2.2]
  have hflat : ∀ φ', IsSlow φ' → ∀ t, 1 ≤ φ' t → ramp (4 * t) = 1 := fun φ' hφ' t h => by
    rw [← hφ'.ramp_four, ramp_of_ge (by linarith)]
  refine ⟨K', hpt, ⟨φ, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, hclosed, fun y _ => ?_, ?_,
    fun y => K₁.smooth y (Finset.mem_univ _), ?_⟩, ?_⟩
  · simp only [φ]
    split_ifs
    exacts [isSlow_stretch_comp, isSlow_stretch]
  · intro y hy t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp only [φ, if_true] at ht ⊢
      filter_upwards [(contDiff_stretch.comp contDiff_stretch).continuous.continuousAt.eventually
        (eventually_lt_nhds ht)] with u hu
      simp only [Function.comp_apply] at hu
      have hu' : stretch u ≤ 1 := (le_stretch _).trans hu.le
      simp [hz, joined, hu', hu.le]
    · simp only [φ, if_neg hne] at ht ⊢
      filter_upwards [contDiff_stretch.continuous.continuousAt.eventually
        (eventually_lt_nhds ht)] with u hu
      show K'.curve (D.edge z) u = _
      rw [hrev, hz]
      have hu' : ¬ stretch (1 - u) ≤ 1 := by rw [stretch_one_sub]; linarith
      simp only [joined, Function.comp_apply]
      rw [if_neg hu', stretch_one_sub]
      ring_nf
  · intro x t ht hU
    by_cases hx : x ∈ [z, D.edge z]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      by_contra hn
      simp only [id_eq, not_exists, not_or, not_and, not_not, not_lt] at hn
      rcases hx with rfl | rfl
      · have h₁ := ((hn _).1 rfl).2
        have h₂ := ((hn _).2 rfl).2
        simp only [φ, if_true, if_neg hne] at h₁ h₂
        exact not_lt.2 (middle t ht h₁ h₂) hU
      · have h₁ := ((hn _).1 rfl).2
        have h₂ := ((hn _).2 (D.edge_edge z)).2
        simp only [φ, if_true, if_neg hne] at h₁ h₂
        refine not_lt.2 ?_ (show (K'.curve (D.edge z) t).2 < K₁.height from hU)
        rw [hrev]
        exact middle _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ h₂ (by rwa [sub_sub_cancel])
    · exact ⟨x, Or.inl ⟨rfl, Or.inl hx⟩⟩
  · intro x t ht hge
    -- a start that applies puts the point below the line
    have start : ∀ (y : Fin D.numCrossings × Fin 4) (φ' : ℝ → ℝ), IsSlow φ' →
        y ∈ [z, D.edge z] → ∀ s ∈ Icc (0 : ℝ) 1, φ' s < 1 →
        K'.curve y s = K₁.curve y (φ' s) → (K'.curve y s).2 < K₁.height := by
      intro y φ' hφ' hy s hs hlt e
      rw [e]
      exact K₁.below y (Finset.mem_univ _) _ ⟨hφ'.zero.symm.le.trans (hφ'.strictMono.monotone hs.1),
        hlt⟩
    suffices key : ∀ t ∈ Icc (0 : ℝ) 1, K₁.height ≤ (K'.curve z t).2 →
        ramp (4 * t) = 1 ∧ ramp (4 * (1 - t)) = 1 by
      have flip : ∀ t : ℝ, ramp (4 * t - 3) = 1 - ramp (4 * (1 - t)) := fun t => by
        rw [← ramp_one_sub]; ring_nf
      by_cases hx : x ∈ [z, D.edge z]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · obtain ⟨h₁, h₂⟩ := key t ht hge
          exact ⟨h₁, by rw [flip, h₂, sub_self]⟩
        · rw [hrev] at hge
          obtain ⟨h₁, h₂⟩ := key (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hge
          rw [sub_sub_cancel] at h₂
          exact ⟨h₂, by rw [flip, h₁, sub_self]⟩
      · refine absurd hge (not_le.2 ?_)
        rw [hclosed x hx]
        exact K₁.snd_lt (Finset.mem_univ _) ht (Or.inr hx)
    intro t ht hge
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    constructor
    · refine hflat _ isSlow_stretch_comp t (not_lt.1 fun h => ?_)
      refine not_lt.2 hge (start z _ isSlow_stretch_comp hzmem.1 t ht h ?_)
      rw [hz]
      simp [joined, (le_stretch _).trans h.le, h.le]
    · refine hflat _ isSlow_stretch (1 - t) (not_lt.1 fun h => ?_)
      refine not_lt.2 ((congrArg Prod.snd (by rw [hrev, sub_sub_cancel])).trans_ge hge :
        K₁.height ≤ (K'.curve (D.edge z) (1 - t)).2) (start _ _ isSlow_stretch hzmem.2 _ ht' h ?_)
      rw [hrev, hz]
      have hs : ¬ stretch (1 - (1 - t)) ≤ 1 := by rw [stretch_one_sub (1 - t)]; linarith
      simp only [joined]
      rw [if_neg hs, stretch_one_sub (1 - t)]
      ring_nf

end LinkDiagram

end Canon
