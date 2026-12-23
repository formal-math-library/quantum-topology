import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.SketchSide
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# A splice is a diagram of a connected sum

The sketch of a splice is lifted together with the sketches of its two parts, capped. The three
links agree on the two sides of the line between the parts, which a quarter turn takes to the
plane `x = 0`. So they are a plane sum.

## Main results

* `Canon.LinkDiagram.IsSpliceVia.exists_isConnectedSum`
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

open CodeRealisation

namespace CodeRealisation

/-- The turn by a quarter about the vertical axis through `(0, h)`, clockwise. -/
def quarterTurn (h : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun s p => !₂[Real.cos (Real.pi / 2 * s) * p 0 + Real.sin (Real.pi / 2 * s) * (p 1 - h),
      h - Real.sin (Real.pi / 2 * s) * p 0 + Real.cos (Real.pi / 2 * s) * (p 1 - h), p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [Function.uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by
      ext j; fin_cases j <;> simp [mul_add, Real.cos_add, Real.sin_add] <;> ring)

/-- Where the quarter turn takes a point. -/
theorem quarterTurn_apply (h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (quarterTurn h).toFun 1 p = !₂[p 1 - h, h - p 0, p 2] := by
  simp [quarterTurn, AmbientIsotopy.ofFlow]

/-- A component of the velocity is the velocity of the component. -/
theorem deriv_apply {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (j : Fin 3) : deriv (fun u => f u j) t = deriv f t j :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

end CodeRealisation

namespace Link

/-- Two links that run alike over a region of the plane and a moved one give a planar closure,
when the region becomes the half-space, the first link is flat off it and enters it. -/
theorem isPlanarClosure_move {σ : ℝ} {U : Set (ℝ × ℝ)} (ψ : AmbientIsotopy) {M₁ M : Link}
    (hU : ∀ p, 0 < σ * ψ.toFun 1 p 0 ↔ belowPoint p ∈ U)
    (hz : ∀ p, ψ.toFun 1 p 2 = p 2)
    (h₁ : ∀ i s, belowPoint (M₁.curve i s) ∈ U → ∃ j t, M.curve j t = M₁.curve i s)
    (h₂ : ∀ j t, belowPoint (M.curve j t) ∈ U → ∃ i s, M₁.curve i s = M.curve j t ∧
      ∃ c : ℝ, 0 < c ∧ deriv (M.curve j) t = c • deriv (M₁.curve i) s)
    (hflat : ∀ i s, belowPoint (M₁.curve i s) ∉ U → M₁.curve i s 2 = 0)
    (hin : ∀ i, ∃ s, belowPoint (M₁.curve i s) ∈ U) :
    IsPlanarClosure σ (M₁.move ψ) (M.move ψ) := by
  refine ⟨?_, fun i j s t e hpos => ?_, fun i s h => ?_, fun i => ?_⟩
  · ext p
    simp only [mem_inter_iff, image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨⟨i, s, rfl⟩, hp⟩
      obtain ⟨j, t, e⟩ := h₁ i s ((hU _).1 hp)
      exact ⟨⟨j, t, congrArg (ψ.toFun 1) e⟩, hp⟩
    · rintro ⟨⟨j, t, rfl⟩, hp⟩
      obtain ⟨i, s, e, -⟩ := h₂ j t ((hU _).1 hp)
      exact ⟨⟨i, s, congrArg (ψ.toFun 1) e⟩, hp⟩
  · obtain ⟨i', s', e', c, hc, d⟩ := h₂ j t ((hU _).1 hpos)
    obtain ⟨rfl, k, hk⟩ := M₁.eq_imp i i' s s' ((ψ.injective_at 1 e).trans e'.symm)
    refine ⟨c, hc, ?_⟩
    have hψ : Differentiable ℝ (ψ.toFun 1) := (ψ.smooth_at 1).differentiable (by simp)
    have dM : HasDerivAt (fun u => ψ.toFun 1 (M.curve j u))
        (fderiv ℝ (ψ.toFun 1) (M.curve j t) (deriv (M.curve j) t)) t :=
      (hψ _).hasFDerivAt.comp_hasDerivAt t ((M.smooth j).differentiable (by simp) t).hasDerivAt
    have dM₁ : HasDerivAt (fun u => ψ.toFun 1 (M₁.curve i u))
        (fderiv ℝ (ψ.toFun 1) (M₁.curve i s) (deriv (M₁.curve i) s)) s :=
      (hψ _).hasFDerivAt.comp_hasDerivAt s ((M₁.smooth i).differentiable (by simp) s).hasDerivAt
    have hs : deriv (M₁.curve i) s' = deriv (M₁.curve i) s := by
      rw [hk, ← deriv_comp_add_const]
      congr 1
      funext u
      simpa using ((M₁.periodic i).int_mul k) u
    show deriv (fun u => ψ.toFun 1 (M.curve j u)) t =
      c • deriv (fun u => ψ.toFun 1 (M₁.curve i u)) s
    rw [dM.deriv, dM₁.deriv, d, hs, ψ.injective_at 1 e, map_smul]
  · show ψ.toFun 1 (M₁.curve i s) 2 = 0
    rw [hz]
    exact hflat i s fun hp => not_lt.2 h ((hU _).2 hp)
  · obtain ⟨s, hs⟩ := hin i
    exact ⟨s, (hU _).2 hs⟩

end Link

namespace LinkDiagram

variable {D D' P : LinkDiagram} {K : D.toUnorientedDiagram.Sketch Finset.univ []}
  {K' : D'.toUnorientedDiagram.Sketch Finset.univ []}
  {ι : Fin P.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
  {ι' : Fin P.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
  {f : Fin P.numCrossings × Fin 4 → ℝ → ℝ × ℝ} {O : List (Fin P.numCrossings × Fin 4)}
  {φ φ' : Fin P.numCrossings × Fin 4 → ℝ → ℝ} {U : Set (ℝ × ℝ)}

/-- Two lifted links with the same side and the same circles in it run alike over it. -/
theorem IsSketchSide.exists_curve_eq (h : IsSketchSide K ι f O φ U)
    (h' : IsSketchSide K' ι' f O φ' U)
    (hc : ∀ j t, belowPoint (componentCurve K (.inr j) t) ∈ U →
      ∃ j', componentCurve K' (.inr j') = componentCurve K (.inr j))
    (i : Fin (sketchLink K).numComponents) (s : ℝ)
    (hU : belowPoint ((sketchLink K).curve i s) ∈ U) :
    ∃ i' s', (sketchLink K').curve i' s' = (sketchLink K).curve i s ∧
      ∃ c : ℝ, 0 < c ∧ deriv ((sketchLink K).curve i) s = c •
        deriv ((sketchLink K').curve i') s' := by
  simp only [sketchLink] at hU ⊢
  generalize componentIndex i = i₀ at hU ⊢
  rcases i₀ with q | j
  · obtain ⟨q', s', e, c, hc, d⟩ := h.exists_eq h' hU
    refine ⟨componentIndex.symm (.inl q'), s', ?_, c, hc, ?_⟩ <;> rw [Equiv.apply_symm_apply]
    exacts [e, d]
  · obtain ⟨j', e⟩ := hc j s hU
    refine ⟨componentIndex.symm (.inr j'), s, ?_, 1, one_pos, ?_⟩ <;>
      rw [Equiv.apply_symm_apply, e]
    rw [one_smul]

/-- A lifted link is flat where all its lifted arcs are. -/
theorem sketchLink_flat (K : D.toUnorientedDiagram.Sketch Finset.univ []) {V : Set (ℝ × ℝ)}
    (hflat : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, K.curve x t ∉ V →
      ramp (4 * t) = 1 ∧ ramp (4 * t - 3) = 0)
    (i : Fin (sketchLink K).numComponents) (s : ℝ)
    (hV : belowPoint ((sketchLink K).curve i s) ∉ V) : (sketchLink K).curve i s 2 = 0 := by
  simp only [sketchLink] at hV ⊢
  generalize componentIndex i = i₀ at hV ⊢
  rcases i₀ with q | j
  · obtain ⟨x, -, t, ht, -, -, e, -⟩ := exists_slotLift_eq K q s
    simp only [componentCurve] at hV ⊢
    rw [e, slotLift, belowPoint_lifted] at hV
    obtain ⟨h₁, h₂⟩ := hflat x t ht hV
    simp [e, slotLift, lifted, h₁, h₂]
  · simp [componentCurve]

/-- Every component of a lifted link passes over a crossing or is a free circle. -/
theorem sketchLink_enters (K : D.toUnorientedDiagram.Sketch Finset.univ []) {V : Set (ℝ × ℝ)}
    (hpoint : ∀ c, K.point c ∈ V)
    (hcircle : ∀ j, ∃ t, belowPoint (componentCurve K (.inr j) t) ∈ V)
    (i : Fin (sketchLink K).numComponents) :
    ∃ s, belowPoint ((sketchLink K).curve i s) ∈ V := by
  simp only [sketchLink]
  generalize componentIndex i = i₀
  rcases i₀ with q | j
  · refine ⟨0, ?_⟩
    show componentPlane K (.inl q) 0 ∈ V
    rw [componentPlane_of_passes K (p := (Sum.inl q, 0)) (w := D.cycleVisit q 0)
      ⟨q, 0, rfl, by simp, rfl⟩]
    exact hpoint _
  · exact hcircle j

/-- A splice of planar codes, whose first has no free circle, draws a connected sum of links
drawn by the two codes. -/
theorem IsSpliceVia.exists_isConnectedSum {D₁ D₂ : LinkDiagram}
    {e : Fin D₁.numCrossings ⊕ Fin D₂.numCrossings ≃ Fin D.numCrossings}
    {x₁ : Fin D₁.numCrossings × Fin 4} {x₂ : Fin D₂.numCrossings × Fin 4}
    (h : IsSpliceVia D D₁ D₂ e x₁ x₂) (hp₁ : D₁.IsPlanar) (hp₂ : D₂.IsPlanar)
    (hfree₁ : D₁.numFreeCircles = 0) (hfree : D.numFreeCircles = D₂.numFreeCircles)
    {L : Link} (hL : D.Represents L) :
    ∃ L₁ L₂ : Link, D₁.Represents L₁ ∧ D₂.Represents L₂ ∧ L₁.IsConnectedSum L₂ L := by
  classical
  have hne₁ : D₁.edge x₁ ≠ x₁ := D₁.edge_ne x₁
  have hne₂ : D₂.edge x₂ ≠ x₂ := D₂.edge_ne x₂
  obtain ⟨S₁⟩ := (UnorientedDiagram.IsPlanar.isPeeled_cut hp₁ x₁).exists_sketch
  obtain ⟨S₂⟩ := (UnorientedDiagram.IsPlanar.isPeeled_cut hp₂ x₂).exists_sketch
  let p₁ : Fin D₁.numCrossings × Fin 4 → ℝ := fun y => if y = x₁ then -1 else 1
  let p₂ : Fin D₂.numCrossings × Fin 4 → ℝ := fun y => if y = x₂ then -1 else 1
  let K₁ := S₁.relayout p₁ (by simp [p₁, hne₁])
  let K₂ := S₂.relayout p₂ (by simp [p₂, hne₂])
  obtain ⟨C₁, hC₁, ⟨φ₁, hside₁⟩, hflat₁⟩ := exists_cap_isSketchSide K₁
  obtain ⟨C₂, hC₂, ⟨φ₂, hside₂⟩, hflat₂⟩ := exists_cap_isSketchSide K₂
  set h₁ := K₁.height
  set C := K₁.height + K₂.height with hC
  -- a height above everything
  obtain ⟨H, hH, hH₁, hH₂⟩ : ∃ H, h₁ + 1 < H ∧
      (∀ y, ∀ t ∈ Icc (0 : ℝ) 1, C - H < (K₂.curve y t).2) ∧
      ∀ y : Fin D₂.numCrossings × Fin 4, y.1 ∈ (Finset.univ : Finset (Fin D₂.numCrossings)) →
        ∀ t ∈ Icc (0 : ℝ) 1, C - H < (C₂.curve y t).2 := by
    have bound : ∀ g : Fin D₂.numCrossings × Fin 4 → ℝ → ℝ × ℝ, (∀ y, Continuous (g y)) →
        ∃ B, ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, B ≤ (g y t).2 := by
      intro g hg
      have hb : BddBelow (⋃ y, (fun t => (g y t).2) '' Icc (0 : ℝ) 1) :=
        (isCompact_iUnion fun y => isCompact_Icc.image (continuous_snd.comp (hg y))).bddBelow
      obtain ⟨B, hB⟩ := hb
      exact ⟨B, fun y t ht => hB (mem_iUnion.2 ⟨y, t, ht, rfl⟩)⟩
    obtain ⟨B, hB⟩ := bound K₂.curve fun y => (K₂.smooth y (Finset.mem_univ _)).continuous
    obtain ⟨B', hB'⟩ := bound C₂.curve fun y => (C₂.smooth y (Finset.mem_univ _)).continuous
    refine ⟨max (h₁ + 2) (max (C - B + 1) (C - B' + 1)), ?_, fun y t ht => ?_, fun y _ t ht => ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · linarith [hB y t ht, le_max_left (C - B + 1) (C - B' + 1),
        le_max_right (h₁ + 2) (max (C - B + 1) (C - B' + 1))]
    · linarith [hB' y t ht, le_max_right (C - B + 1) (C - B' + 1),
        le_max_right (h₁ + 2) (max (C - B + 1) (C - B' + 1))]
  have hK : Matches K₁ K₂ H := by
    refine ⟨?_, ?_, ?_, hH₁⟩
    · show p₂ x₂ = -p₁ (D₁.edge x₁)
      simp [p₁, p₂, hne₁]
    · show p₂ (D₂.edge x₂) = -p₁ x₁
      simp [p₁, p₂, hne₂]
    · show h₁ < H
      linarith
  let G := h.splicedSketch hK
  let C₂' := C₂.halfTurn C H hH₂
  let U₁ : Set (ℝ × ℝ) := {p | p.2 < h₁}
  let U₂ : Set (ℝ × ℝ) := halfTurned C ⁻¹' {p | p.2 < K₂.height}
  have hU₂ : ∀ p, p ∈ U₂ ↔ h₁ < p.2 := fun p => by
    simp only [U₂, mem_preimage, halfTurned, mem_ofPred_eq, hC, h₁]
    constructor <;> intro <;> linarith
  have slots : ∀ x, (∃ y, x = spliceSlot₁ e y) ∨ ∃ y, x = spliceSlot₂ e y := fun x => by
    obtain ⟨y | y, rfl⟩ := (spliceSlot e).surjective x
    exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨y, rfl⟩]
  have hleft : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, (K₁.curve y t).2 ≤ h₁ := fun y t ht =>
    K₁.snd_le (Finset.mem_univ _) ht
  have hright : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, h₁ ≤ (halfTurned C (K₂.curve y t)).2 := fun y t ht => by
    have := K₂.snd_le (x := y) (Finset.mem_univ _) ht
    simp only [halfTurned, hC, h₁]
    linarith
  have hend₁ : ∀ y ∈ [x₁, D₁.edge x₁], (K₁.curve y 1).2 = h₁ := fun y hy => by
    rw [K₁.curve_one hy]
  have hend₂ : ∀ y ∈ [x₂, D₂.edge x₂], (halfTurned C (K₂.curve y 1)).2 = h₁ := fun y hy => by
    rw [K₂.curve_one hy]
    simp [halfTurned, hC, h₁]
  have hG₁ : IsSketchSide G (spliceSlot₁ e) K₁.curve [x₁, D₁.edge x₁] (fun _ => stretch) U₁ := by
    refine IsSketchSide.ofHalves (h.isHalves hK) (fun _ => rfl) (fun y => ?_) (fun y hy => ?_)
      (fun y => spliceSlot₁_mem_cutSlots) (fun y => halfArc_spliceSlot₁ y) fun x t ht hU => ?_
    · simp [isOutgoing, spliceSlot₁, h.isPositive₁]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      exact h.edge_of_ne₁ y hy.1 hy.2
    · rcases slots x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [halfArc_spliceSlot₁] at hU
        refine ⟨?_, y, rfl⟩
        rcases lt_or_eq_of_le ht.2 with h' | rfl
        · exact Or.inl h'
        · refine Or.inr fun hy => ?_
          exact (ne_of_lt hU) (hend₁ y (spliceSlot₁_mem_cutSlots.1 hy))
      · rw [halfArc_spliceSlot₂] at hU
        exact absurd (hright y t ht) (not_le.2 hU)
  have hG₂ : IsSketchSide G (spliceSlot₂ e) (fun y t => halfTurned C (K₂.curve y t))
      [x₂, D₂.edge x₂] (fun _ => stretch) U₂ := by
    refine IsSketchSide.ofHalves (h.isHalves hK) (fun _ => rfl) (fun y => ?_) (fun y hy => ?_)
      (fun y => spliceSlot₂_mem_cutSlots) (fun y => halfArc_spliceSlot₂ y) fun x t ht hU => ?_
    · simp [isOutgoing, spliceSlot₂, h.isPositive₂]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      exact h.edge_of_ne₂ y hy.1 hy.2
    · rw [hU₂] at hU
      rcases slots x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [halfArc_spliceSlot₁] at hU
        exact absurd (hleft y t ht) (not_le.2 hU)
      · rw [halfArc_spliceSlot₂] at hU
        refine ⟨?_, y, rfl⟩
        rcases lt_or_eq_of_le ht.2 with h' | rfl
        · exact Or.inl h'
        · refine Or.inr fun hy => ?_
          exact (ne_of_gt hU) (hend₂ y (spliceSlot₂_mem_cutSlots.1 hy))
  have hM₂ : IsSketchSide C₂' id (fun y t => halfTurned C (K₂.curve y t)) [x₂, D₂.edge x₂] φ₂ U₂ :=
    hside₂.halfTurn hH₂
  -- where the sketch of the splice is on the line
  have hline : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (G.curve x t).2 = h₁ →
      x ∈ cutSlots e x₁ x₂ ∧ t = 1 / 2 := by
    intro x t ht hy
    obtain ⟨x', a, ha, he, hxO, -, hx⟩ := (h.isHalves hK).gluedCurve_cases (x := x) ht
    change (UnorientedDiagram.gluedCurve _ _ x t).2 = h₁ at hy
    rw [he] at hy
    have : a = 1 ∧ x' ∈ cutSlots e x₁ x₂ := by
      rcases slots x' with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [halfArc_spliceSlot₁] at hy
        by_contra hn
        refine (ne_of_lt (K₁.snd_lt (x := y) (Finset.mem_univ _) ha ?_)) hy
        rcases lt_or_eq_of_le ha.2 with h' | rfl
        exacts [Or.inl h', Or.inr fun hm => hn ⟨rfl, spliceSlot₁_mem_cutSlots.2 hm⟩]
      · rw [halfArc_spliceSlot₂] at hy
        by_contra hn
        have := K₂.snd_lt (x := y) (Finset.mem_univ _) ha (by
          rcases lt_or_eq_of_le ha.2 with h' | rfl
          exacts [Or.inl h', Or.inr fun hm => hn ⟨rfl, spliceSlot₂_mem_cutSlots.2 hm⟩])
        simp only [halfTurned, h₁] at hy
        linarith
    obtain ⟨rfl, hm⟩ := this
    refine ⟨hxO.1 hm, ?_⟩
    rcases hx with ⟨hx, -⟩ | ⟨-, -, -, hs⟩ | ⟨-, hs, -, hs'⟩
    · exact absurd (hxO.1 hm) hx
    · exact strictMono_stretch.injective (hs.symm.trans stretch_half.symm)
    · linarith
  -- the sketch of the splice at the middle of a cut edge
  have hmid : ∀ x ∈ cutSlots e x₁ x₂, ∃ a σ : ℝ, σ ≠ 0 ∧ (a = -1 ∨ a = 1) ∧
      (G.curve x =ᶠ[𝓝 (1 / 2)] fun u => (a, h₁ + σ * (stretch u - 1))) ∧
      ∀ᶠ v in 𝓝 (1 : ℝ), halfArc e K₁ K₂ x v = (a, h₁ + σ * (v - 1)) := by
    intro x hx
    obtain ⟨a, σ, hσ, ha, near⟩ : ∃ a σ : ℝ, σ ≠ 0 ∧ (a = -1 ∨ a = 1) ∧
        ∀ᶠ v in 𝓝 (1 : ℝ), halfArc e K₁ K₂ x v = (a, h₁ + σ * (v - 1)) := by
      rcases slots x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · refine ⟨p₁ y, 1, one_ne_zero, ?_, ?_⟩
        · simp only [p₁]; split_ifs <;> simp
        · filter_upwards [K₁.top y (spliceSlot₁_mem_cutSlots.1 hx)] with v hv
          rw [halfArc_spliceSlot₁, hv, one_mul]
          rfl
      · refine ⟨-p₂ y, -1, by norm_num, ?_, ?_⟩
        · simp only [p₂]; split_ifs <;> simp
        · filter_upwards [K₂.top y (spliceSlot₂_mem_cutSlots.1 hx)] with v hv
          rw [halfArc_spliceSlot₂]
          simp only [hv, halfTurned, Prod.mk.injEq]
          refine ⟨rfl, ?_⟩
          simp only [h₁]
          ring
    refine ⟨a, σ, hσ, ha, ?_, near⟩
    show UnorientedDiagram.gluedCurve _ _ x =ᶠ[𝓝 (1 / 2)] _
    rw [UnorientedDiagram.gluedCurve_of_mem hx]
    rcases joined_eventuallyEq (g := fun v => halfArc e K₁ K₂ (D.edge x) (1 - v))
      ((h.isHalves hK).seam x hx) (1 / 2) with ⟨-, ev⟩ | ⟨hlt, -⟩
    · refine ev.trans ?_
      have hs : Tendsto stretch (𝓝 (1 / 2)) (𝓝 1) := by
        have := contDiff_stretch.continuous.tendsto (1 / 2)
        rwa [stretch_half] at this
      filter_upwards [hs.eventually near] with u hu
      exact hu
    · rw [stretch_half] at hlt
      exact absurd hlt (lt_irrefl _)
  set M := sketchLink G
  set ψ := quarterTurn h₁
  have hψ₀ : ∀ p, ψ.toFun 1 p 0 = p 1 - h₁ := fun p => by simp [ψ, quarterTurn_apply]
  have hψ₂ : ∀ p, ψ.toFun 1 p 2 = p 2 := fun p => by simp [ψ, quarterTurn_apply]
  have circle_high : ∀ {E : LinkDiagram} (S : E.toUnorientedDiagram.Sketch Finset.univ []) j t,
      S.height + 1 ≤ (belowPoint (componentCurve S (.inr j) t)).2 := fun S j t => by
    simp [belowPoint, componentCurve]
    linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
  have hGH : G.height = H := rfl
  have hCH : C₂'.height = H := rfl
  -- a point of the link over the line
  have hline' : ∀ i s, M.curve i s 1 = h₁ → ∃ x ∈ cutSlots e x₁ x₂, ∃ c : ℝ, 0 < c ∧
      M.curve i s = slotLift G x (1 / 2) ∧
      deriv (M.curve i) s = c • deriv (slotLift G x) (1 / 2) := by
    intro i s hs
    simp only [M, sketchLink] at hs ⊢
    generalize componentIndex i = i₀ at hs ⊢
    rcases i₀ with q | j
    · obtain ⟨x, -, t, ht, c, hc, he, hd⟩ := exists_slotLift_eq G q s
      have : (G.curve x t).2 = h₁ := by
        simpa [componentCurve, he, slotLift, lifted] using hs
      obtain ⟨hx, rfl⟩ := hline x t ht this
      exact ⟨x, hx, c, hc, he, hd⟩
    · have := circle_high G j s
      simp only [belowPoint, hs, hGH] at this
      linarith
  have hmid' : ∀ x ∈ cutSlots e x₁ x₂,
      ∃ a, (a = -1 ∨ a = 1) ∧ slotLift G x (1 / 2) = !₂[a, h₁, 0] := by
    intro x hx
    obtain ⟨a, σ, -, ha, ev, -⟩ := hmid x hx
    refine ⟨a, ha, ?_⟩
    simp only [slotLift, lifted, ev.self_of_nhds, stretch_half,
      ramp_of_ge (show (3 : ℝ) / 4 ≤ 4 * (1 / 2) by norm_num),
      ramp_of_le (show (4 : ℝ) * (1 / 2) - 3 ≤ 1 / 4 by norm_num)]
    simp
  refine ⟨sketchLink C₁, sketchLink C₂', ⟨_, (sketchLink C₁).isIsotopic_refl,
    isProjectionOf_sketchLink C₁⟩, ⟨_, (sketchLink C₂').isIsotopic_refl,
    isProjectionOf_sketchLink C₂'⟩, ?_⟩
  refine ⟨(sketchLink C₁).move ψ, (sketchLink C₂').move ψ, M.move ψ, Link.isIsotopic_move _ _,
    Link.isIsotopic_move _ _,
    (hL.isIsotopic ⟨M, M.isIsotopic_refl, isProjectionOf_sketchLink G⟩).trans
      (M.isIsotopic_move ψ), ?_, ?_, ?_, ?_⟩
  · -- two crossings of the plane
    set Z := {p : Fin (M.move ψ).numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
      (M.move ψ).curve p.1 p.2 0 = 0}
    have inj : InjOn (fun p : Fin M.numComponents × ℝ => M.curve p.1 p.2) Z := by
      rintro ⟨i, s⟩ ⟨hs, -⟩ ⟨j, t⟩ ⟨ht, -⟩ he
      obtain ⟨rfl, k, hk⟩ := M.eq_imp i j s t he
      simp only at hs ht hk
      have h₃ : ((k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.2, hs.1]
      have h₄ : ((-1 : ℤ) : ℝ) < (k : ℤ) := by push_cast; linarith [ht.1, hs.2]
      rw [Int.cast_lt] at h₃ h₄
      obtain rfl : k = 0 := by omega
      simp [hk]
    refine inj.ncard_image.symm.trans ?_
    suffices himg : (fun p : Fin M.numComponents × ℝ => M.curve p.1 p.2) '' Z =
        {!₂[(-1 : ℝ), h₁, 0], !₂[(1 : ℝ), h₁, 0]} by
      rw [himg, ncard_pair]
      intro he
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) he
      norm_num at this
    apply Subset.antisymm
    · rintro _ ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      change ψ.toFun 1 (M.curve i s) 0 = 0 at hs
      rw [hψ₀, sub_eq_zero] at hs
      obtain ⟨x, hx, c, -, he, -⟩ := hline' i s hs
      obtain ⟨a, ha, ha'⟩ := hmid' x hx
      show M.curve i s ∈ _
      rw [he, ha']
      rcases ha with rfl | rfl <;> simp
    · have hit : ∀ y ∈ [x₁, D₁.edge x₁], !₂[p₁ y, h₁, 0] ∈
          (fun p : Fin M.numComponents × ℝ => M.curve p.1 p.2) '' Z := by
        intro y hy
        have hx := spliceSlot₁_mem_cutSlots (e := e) (x₂ := x₂) (x₁ := x₁).2 hy
        obtain ⟨a, σ, -, -, ev, near⟩ := hmid _ hx
        have ha : a = p₁ y := by
          have := congrArg Prod.fst near.self_of_nhds
          rw [halfArc_spliceSlot₁, K₁.curve_one hy] at this
          exact this.symm
        obtain ⟨q, s, c, -, he, -⟩ := exists_cycleCurve_eq G (spliceSlot₁ e y)
          (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
        have hp : M.curve (componentIndex.symm (.inl q)) (Int.fract s) = !₂[p₁ y, h₁, 0] := by
          simp only [M, sketchLink, Equiv.apply_symm_apply]
          have := ((periodic_componentCurve G (.inl q)).sub_int_mul_eq ⌊s⌋ (x := s))
          rw [mul_one] at this
          rw [Int.fract, this]
          refine he.trans ?_
          simp only [slotLift, lifted, ev.self_of_nhds, stretch_half, ha,
            ramp_of_ge (show (3 : ℝ) / 4 ≤ 4 * (1 / 2) by norm_num),
            ramp_of_le (show (4 : ℝ) * (1 / 2) - 3 ≤ 1 / 4 by norm_num)]
          simp
        refine ⟨(componentIndex.symm (.inl q), Int.fract s),
          ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, hp⟩
        show ψ.toFun 1 (M.curve _ _) 0 = 0
        rw [hψ₀, hp]
        simp
      rintro p (rfl | rfl)
      · simpa [p₁] using hit x₁ (by simp)
      · simpa [p₁, hne₁] using hit (D₁.edge x₁) (by simp)
  · -- the crossings are transversal
    intro i s hs
    change ψ.toFun 1 (M.curve i s) 0 = 0 at hs
    show deriv (fun u => ψ.toFun 1 (M.curve i u) 0) s ≠ 0
    simp only [hψ₀] at hs ⊢
    rw [deriv_sub_const]
    obtain ⟨x, hx, c, hc, -, hd⟩ := hline' i s (sub_eq_zero.1 hs)
    obtain ⟨a, σ, hσ, -, ev, -⟩ := hmid x hx
    have hG : DifferentiableAt ℝ (slotLift G x) (1 / 2) :=
      (contDiff_lifted (G.smooth x (Finset.mem_univ _)) _ _).differentiable (by simp) _
    have h2 : HasDerivAt (fun u => (slotLift G x u) 1) (σ * deriv stretch (1 / 2)) (1 / 2) := by
      refine ((((contDiff_stretch.differentiable (by simp)) _).hasDerivAt.sub_const 1).const_mul
        σ |>.const_add h₁).congr_of_eventuallyEq ?_
      filter_upwards [ev] with u hu
      simp [slotLift, lifted, hu]
    rw [deriv_apply ((M.smooth i).differentiable (by simp) s) 1, hd, PiLp.smul_apply,
      ← deriv_apply hG 1, h2.deriv, smul_eq_mul]
    exact mul_ne_zero hc.ne' (mul_ne_zero hσ (deriv_stretch_pos _).ne')
  · -- the first summand
    refine Link.isPlanarClosure_move (U := U₁) ψ (fun p => ?_) hψ₂ (fun i s hi => ?_)
      (fun j t hj => ?_) (sketchLink_flat C₁ fun x t ht hx => hflat₁ x t ht (not_lt.1 hx))
      (sketchLink_enters C₁ (fun c => ?_) fun j => (Fin.cast hfree₁ j).elim0)
    · rw [hψ₀]
      simp only [U₁, belowPoint, mem_ofPred_eq]
      constructor <;> intro <;> linarith
    · obtain ⟨j, t, e, -⟩ := IsSketchSide.exists_curve_eq hside₁ hG₁
        (fun j => (Fin.cast hfree₁ j).elim0) i s hi
      exact ⟨j, t, e⟩
    · refine IsSketchSide.exists_curve_eq hG₁ hside₁ (fun j t hj => ?_) j t hj
      have hj' : (belowPoint (componentCurve G (.inr j) t)).2 < h₁ := hj
      linarith [circle_high G j t, hGH]
    · rw [hC₁]
      exact K₁.point_below (Finset.mem_univ _)
  · -- the second summand
    refine Link.isPlanarClosure_move (U := U₂) ψ (fun p => ?_) hψ₂ (fun i s hi => ?_)
      (fun j t hj => ?_) (sketchLink_flat C₂' fun x t ht hx => ?_)
      (sketchLink_enters C₂' (fun c => ?_) fun j => ⟨0, ?_⟩)
    · rw [hψ₀, hU₂]
      simp only [belowPoint]
      constructor <;> intro <;> linarith
    · obtain ⟨j, t, e, -⟩ := IsSketchSide.exists_curve_eq hM₂ hG₂
        (fun j _ _ => ⟨Fin.cast hfree.symm j, by funext t; simp [componentCurve, hGH, hCH]⟩) i s hi
      exact ⟨j, t, e⟩
    · exact IsSketchSide.exists_curve_eq hG₂ hM₂
        (fun j _ _ => ⟨Fin.cast hfree j, by funext t; simp [componentCurve, hGH, hCH]⟩) j t hj
    · rw [hU₂, not_lt] at hx
      change (halfTurned C (C₂.curve x t)).2 ≤ h₁ at hx
      refine hflat₂ x t ht ?_
      simp only [halfTurned, hC, h₁] at hx
      linarith
    · rw [hU₂]
      show h₁ < (halfTurned C (C₂.point c)).2
      rw [hC₂]
      have := K₂.point_below (c := c) (Finset.mem_univ _)
      simp only [halfTurned, hC, h₁]
      linarith
    · rw [hU₂]
      linarith [circle_high C₂' j 0, hCH]

end LinkDiagram

end Canon
