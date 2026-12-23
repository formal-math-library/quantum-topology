/-
The round closure of the levels of a drawing is the drawing.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandLayout
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.MovingIso
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.DrawnLanes
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Labels

/-!
# The closed levels are the drawing

The round closure carries every vertical piece of the level of the coupons, of the lanes of the
word and of the vertical ribbons to a piece of a drawn strand over an interval of turns, framed
upwards and run against the turn by the ribbons that point up in the box.  Put together along the
strands these pieces are the arcs and the components of the link of the drawing.

## Main results

* `ShortProofs.SurgeryHQFT.slotLabel_pow_slot`, `ShortProofs.SurgeryHQFT.slotLabel_component`:
  the labels along an arc and along a component.
* `ShortProofs.SurgeryHQFT.isDrawnDepth_wordDepth`: the depth of the word in the box.
* `ShortProofs.SurgeryHQFT.map_boxMap_levels`: the closed levels are the link and the drawing.
-/

open CategoryTheory TensorCat DefectTQFT RibbonGraphB FieldTheoryResults.SurgeryHQFT Set
open DefectTQFT.SurgeryHQFT.OpenBook (linkStrand linkFigure curvesFigure stretchHeight boxMap IsBox)
open Braid (strand strandPerm)
open scoped ContDiff Real

universe w w' v' v u v₁ u₁

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-! ### Ribbons along the drawn strands -/

section Turns

variable {n : ℕ} (W : List (Fin (n - 1) × Bool))

/-- The drawn strand from the slot `k` in space, as a function of the number of turns. -/
def turnCurve (k : Fin n) (x : ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (spacePoint n (drawnPoint W k (2 * π * x)) (2 * π * x))

theorem differentiable_turnCurve (k : Fin n) : Differentiable ℝ (turnCurve W k) := by
  have hz : ContDiff ℝ ∞ fun x : ℝ => drawnPlace n (drawnPoint W k (2 * π * x)) :=
    (contDiff_drawnPlace n).comp
      ((Exact.contDiff_drawnPoint W k).comp (contDiff_const.mul contDiff_id))
  have hb : Differentiable ℝ (boxMap ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 fun x => x) := by
    unfold DefectTQFT.SurgeryHQFT.OpenBook.boxMap
    fun_prop
  have e : turnCurve W k = fun x => boxMap ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 (fun x => x)
      ((drawnPlace n (drawnPoint W k (2 * π * x))).1,
        (drawnPlace n (drawnPoint W k (2 * π * x))).2, x) :=
    funext fun x => (boxMap_drawnPlace (fun x => x) _ x).symm
  rw [e]
  exact hb.comp ((hz.fst.prodMk (hz.snd.prodMk contDiff_id)).differentiable (by simp))

/-- A turn later a drawn strand is the strand from the slot that it has reached. -/
theorem turnCurve_add_natCast (k : Fin n) (x : ℝ) (i : ℕ) :
    turnCurve W k (x + i) = turnCurve W ((strandPerm W ^ i) k) x := by
  have e : 2 * π * (x + i) = 2 * π * x + ((i : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  simp only [turnCurve, spacePoint, e, Exact.drawnPoint_add_int_mul,
    Braid.ClosedBraid.cyl_add_int_mul_two_pi, zpow_natCast]

variable {A : Type u₁} [Category.{v₁} A]

/-- The ribbon along a drawn strand over some turns, framed upwards and run against the turn
by the direction that points up in the box. -/
def turnRibbon (k : Fin n) (I : Set ℝ) (p : A × Bool) : Figure A :=
  curveFigureOn I (turnCurve W k) (fun _ => (0, 0, 1)) (-outward p.2) p.1

variable {W} {k : Fin n} {p : A × Bool}

theorem turnRibbon_mono {I J : Set ℝ} (h : I ⊆ J) : turnRibbon W k I p ≤ turnRibbon W k J p :=
  ⟨fun _ ⟨s, hs, r⟩ => ⟨s, h hs, r⟩, le_rfl⟩

/-- A ribbon is below a figure if pieces of it through all its points are. -/
theorem turnRibbon_le {I : Set ℝ} {F : Figure A}
    (h : ∀ s ∈ I, ∃ J : Set ℝ, s ∈ J ∧ turnRibbon W k J p ≤ F) : turnRibbon W k I p ≤ F :=
  ⟨fun _ ⟨s, hs, r⟩ => (h s hs).elim fun _ hJ => hJ.2.1 ⟨s, hJ.1, r⟩, fun _ => False.elim⟩

theorem turnRibbon_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    turnRibbon W k (Icc a b) p ⊔ turnRibbon W k (Icc b c) p = turnRibbon W k (Icc a c) p := by
  rw [turnRibbon, turnRibbon, turnRibbon, ← curveFigureOn_union, Icc_union_Icc_eq_Icc hab hbc]

/-- A ribbon of a later turn runs along the strand from the slot reached. -/
theorem turnRibbon_shift (i : ℕ) (a b : ℝ) :
    turnRibbon W ((strandPerm W ^ i) k) (Icc a b) p = turnRibbon W k (Icc (a + i) (b + i)) p := by
  have h := curveFigureOn_comp_affine_of_pos (Icc a b) (turnCurve W k)
    (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (-outward p.2) p.1 one_pos (i : ℝ)
  simp only [one_mul, image_add_const_Icc, turnCurve_add_natCast] at h
  exact h

/-- A change of parameter that runs backwards turns the direction round. -/
theorem curveFigureOn_comp_of_deriv_neg {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {a c : ℝ} (hac : a ≤ c)
    (hd : ∀ s ∈ Icc a c, deriv ρ s < 0) (v : ℝ × ℝ × ℝ) (σ : ℝ) (X : A) :
    curveFigureOn (Icc a c) (γ ∘ ρ) (fun _ => v) σ X =
      curveFigureOn (Icc (ρ c) (ρ a)) γ (fun _ => v) (-σ) X := by
  have hanti : StrictAntiOn ρ (Icc a c) := strictAntiOn_of_deriv_neg (convex_Icc a c)
    hρ.continuous.continuousOn fun x hx => hd x (interior_subset hx)
  have hder : ∀ s, deriv (γ ∘ ρ) s = deriv ρ s • deriv γ (ρ s) := fun s =>
    ((hγ _).hasDerivAt.scomp s (hρ s).hasDerivAt).deriv
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨ρ s, ⟨hanti.antitoneOn hs (right_mem_Icc.2 hac) hs.2,
      hanti.antitoneOn (left_mem_Icc.2 hac) hs hs.1⟩, x * -deriv ρ s,
      mul_pos hx (neg_pos.2 (hd s hs)), y, hy, e * deriv ρ s, ?_⟩
    simp only [hder, smul_smul, Function.comp_apply]
    ring_nf
  · rintro ⟨_, hu, x, hx, y, hy, e, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' hac hρ.continuous.continuousOn hu
    have h := hd s hs
    refine ⟨s, hs, x / -deriv ρ s, div_pos hx (neg_pos.2 h), y, hy, e / deriv ρ s, ?_⟩
    simp only [hder, smul_smul, Function.comp_apply, div_mul_cancel₀ e h.ne,
      show x / -deriv ρ s * σ * deriv ρ s = x * -σ by field_simp [h.ne]]

variable {τ : ℝ → ℝ}

/-- The round closure frames towards the top. -/
theorem fderiv_boxMap_front {R b μ : ℝ} (h : Differentiable ℝ (boxMap R b μ τ))
    (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (boxMap R b μ τ) q (1, 0, 0) = μ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  refine ((h q).hasFDerivAt.hasLineDerivAt _).unique ?_
  show HasDerivAt (fun s : ℝ => boxMap R b μ τ (q + s • (1, 0, 0))) _ 0
  rw [show (fun s : ℝ => boxMap R b μ τ (q + s • (1, 0, 0))) =
      fun s => boxMap R b μ τ q + s • (μ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) from funext fun s => by
    simp [DefectTQFT.SurgeryHQFT.OpenBook.boxMap]; ring]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)

/-- **A moving place that follows a drawn strand closes to a ribbon along it.** -/
theorem map_boxMap_track (hτ : ContDiff ℝ ∞ τ) (hd : ∀ u, deriv τ u < 0) (a : ℝ) {b : ℝ}
    (hb : 0 < b) {P : ℝ → ℝ × ℝ} (hP : Differentiable ℝ P) {s t : ℝ} (hst : s < t) (i : ℕ)
    (heq : ∀ h ∈ Icc s t,
      drawnPlace n (drawnPoint W k (2 * π * (τ (a + b * h) + i))) = P h) :
    ((curveFigureOn (Icc s t) (fun h => ((P h).1, (P h).2, h))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward p.2) p.1).map (stretchHeight a b)).map
          (boxMap ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 τ) =
      turnRibbon W k (Icc (τ (a + b * t) + i) (τ (a + b * s) + i)) p := by
  have hτd : Differentiable ℝ τ := hτ.differentiable (by simp)
  have hbox : Differentiable ℝ (boxMap ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 τ) := by
    unfold DefectTQFT.SurgeryHQFT.OpenBook.boxMap
    fun_prop
  have hρd : Differentiable ℝ fun h => τ (a + b * h) + (i : ℝ) := by fun_prop
  have hρ : ∀ h, deriv (fun h => τ (a + b * h) + (i : ℝ)) h < 0 := fun h => by
    have e := (hτd (a + b * h)).hasDerivAt.comp h (((hasDerivAt_id h).const_mul b).const_add a)
    rw [show deriv (fun h => τ (a + b * h) + (i : ℝ)) h = _ from (e.add_const (i : ℝ)).deriv]
    exact mul_neg_of_neg_of_pos (hd _) (by simpa using hb)
  have hfr : ∀ q : ℝ × ℝ × ℝ, fderiv ℝ (stretchHeight a b) q (1, 0, 0) = (1, 0, 0) := fun q => by
    simp [(DefectTQFT.SurgeryHQFT.OpenBook.hasFDerivAt_stretchHeight a b q).fderiv]
  rw [curveFigureOn_map (DefectTQFT.SurgeryHQFT.OpenBook.differentiable_stretchHeight a b)
    (by fun_prop)]
  simp only [hfr]
  -- the closure doubles the framing, which a figure does not see
  have hscale : ∀ (γ : ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) (σ : ℝ),
      curveFigureOn (Icc s t) γ (fun _ => (2 : ℝ) • v) σ p.1 =
        curveFigureOn (Icc s t) γ (fun _ => v) σ p.1 := fun γ v σ => by
    refine Prod.ext (Set.ext fun z => ?_) rfl
    constructor <;> rintro ⟨u, hu, x, hx, y, hy, e, rfl⟩
    · exact ⟨u, hu, x, hx, y * 2, by positivity, e, by rw [smul_smul]⟩
    · exact ⟨u, hu, x, hx, y / 2, by positivity, e, by
        rw [smul_smul, div_mul_cancel₀ y two_ne_zero]⟩
  have hdγ := (DefectTQFT.SurgeryHQFT.OpenBook.differentiable_stretchHeight a b).comp
    (show Differentiable ℝ fun h => ((P h).1, (P h).2, h) by fun_prop)
  rw [curveFigureOn_map hbox hdγ]
  simp only [fderiv_boxMap_front hbox]
  rw [hscale, curveFigureOn_congr hst (hbox.comp hdγ)
    (γ' := turnCurve W k ∘ fun h => τ (a + b * h) + (i : ℝ))
    (ν' := fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    ((differentiable_turnCurve W k).comp hρd) (fun h hh => ?_) (fun _ _ => rfl),
    curveFigureOn_comp_of_deriv_neg (differentiable_turnCurve W k) hρd hst.le fun h _ => hρ h]
  · rfl
  simp only [Function.comp_apply, stretchHeight, turnCurve, ← heq h hh]
  rw [boxMap_drawnPlace]
  simp only [spacePoint]
  rw [show 2 * π * (τ (a + b * h) + (i : ℝ)) =
    2 * π * τ (a + b * h) + ((i : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    Braid.ClosedBraid.cyl_add_int_mul_two_pi]

/-- A straight leg closes to a ribbon along a strand resting in its slot. -/
theorem map_boxMap_leg (hτ : ContDiff ℝ ∞ τ) (hd : ∀ u, deriv τ u < 0) (a : ℝ) {b : ℝ}
    (hb : 0 < b) {s t : ℝ} (hst : s < t) (i : ℕ) (j : Fin n)
    (heq : ∀ h ∈ Icc s t, drawnPoint W k (2 * π * (τ (a + b * h) + i)) = ((j : ℕ) : ℂ)) :
    ((legFigure n s t p j).map (stretchHeight a b)).map
        (boxMap ((n : ℝ) + 3 / 4) ((n : ℝ) + 1 / 2) 2 τ) =
      turnRibbon W k (Icc (τ (a + b * t) + i) (τ (a + b * s) + i)) p :=
  map_boxMap_track hτ hd a hb (differentiable_const (drawnPlace n ((j : ℕ) : ℂ))) hst i
    fun h hh => by rw [heq h hh]

/-- The depth at which a drawing reads the word over the upper half of the unit interval. -/
theorem isDrawnDepth_wordDepth (hτ : ContDiff ℝ ∞ τ) (hd : ∀ u, deriv τ u < 0)
    (hlin : ∀ u ∈ Icc (0 : ℝ) (1 / 2), τ u = 3 / 16 - 3 / 4 * u) (h1 : τ 1 = -25 / 32)
    (W : List (Fin (n - 1) × Bool)) :
    IsDrawnDepth W.length fun t => (W.length : ℝ) * (2 * τ ((1 + t) / 2) + 3 / 2) := by
  refine ⟨contDiff_const.mul ((contDiff_const.mul
    (hτ.comp ((contDiff_const.add contDiff_id).div_const _))).add contDiff_const), ?_⟩
  have hanti : StrictAnti τ := strictAnti_of_deriv_neg hd
  have h2 : τ (1 / 2) = -3 / 16 := by rw [hlin _ ⟨by norm_num, le_rfl⟩]; norm_num
  have ht : Continuous τ := hτ.continuous
  have e₁ : ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), -1 / 4 < τ ((1 + d) / 2) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (ht.comp ((continuous_const.add continuous_id).div_const 2))).mem_nhds
        (by simp only [mem_ofPred_eq, Function.comp_apply]; norm_num; linarith [h2]))
  have e₂ : ∀ᶠ d in nhdsWithin (0 : ℝ) (Ioi 0), τ (1 - d / 2) < -3 / 4 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt
      (ht.comp (continuous_const.sub (continuous_id.div_const 2))) continuous_const).mem_nhds
        (by simp only [mem_ofPred_eq, Function.comp_apply, id]; norm_num; linarith [h1]))
  obtain ⟨δ, ⟨hδ₁, hδ₂⟩, hδ⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have := hanti.antitone (show (1 + t) / 2 ≤ (1 + δ) / 2 by linarith)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  · have := hanti.antitone (show 1 - δ / 2 ≤ (1 + t) / 2 by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)

end Turns

/-! ### The labels -/

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

theorem getElem?_slotLabel (j : Fin Q.slots) :
    (layerTop P.drawnInputs Q.shift Q.segments)[(j : ℕ)]?.map Prod.snd = some (slotLabel Q j) := by
  rw [List.getElem?_eq_getElem (j.isLt.trans_eq Q.length_eq.symm)]
  rfl

/-- **The labels along an arc** are the arc. -/
theorem slotLabel_pow_slot (a : P.graph.Arc) {i : ℕ} (hi : i < Q.turns a) :
    slotLabel Q ((strandPerm Q.word ^ i) (Q.slot a)) = Sum.inl a := by
  suffices h : (layerTop P.drawnInputs Q.shift Q.segments)[
      ((strandPerm Q.word ^ i) (Q.slot a) : ℕ)]?.map Prod.snd = some (Sum.inl a) from
    Option.some_injective _ ((getElem?_slotLabel Q _).symm.trans h)
  induction i with
  | zero => exact Q.label_slot a
  | succ i ih =>
    have hp := (Q.isPassing_iff _).2 fun a' e => Q.turns_between a (i + 1) i.succ_pos hi a' e.symm
    rw [pow_succ', Equiv.Perm.mul_apply] at hp ⊢
    rw [← Q.label_of_isPassing hp]
    exact ih (by omega)

/-- **The labels along a component** of the link are the component. -/
theorem slotLabel_component (c : Fin Q.components) (i : ℕ) :
    slotLabel Q ((strandPerm Q.word ^ i) (Q.componentSlot c)) = Sum.inr c :=
  Option.some_injective _ ((getElem?_slotLabel Q _).symm.trans (label_component Q c i))

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [RightRigidCategory A]
  (γ : GraphColours P.graph A) (col : Fin Q.components → A)

omit [MonoidalCategory A] [RightRigidCategory A] in
/-- Vertical ribbons over the places of the slots are legs. -/
theorem cylinder_drawnRow {n : ℕ} (a : Fin n → A × Bool) :
    (drawnRow a).cylinder = ⨆ j, legFigure n 0 1 (a j) j := by
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  exact iSup_range

omit [MonoidalCategory A] [RightRigidCategory A] in
/-- The coloured squares of the level close to the drawn coupons. -/
theorem map_boxMap_levelSquare {τ : ℝ → ℝ}
    (hlin : ∀ u ∈ Icc (0 : ℝ) (1 / 2), τ u = 3 / 16 - 3 / 4 * u) (c : Fin P.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    boxMap ((Q.slots : ℝ) + 3 / 4) ((Q.slots : ℝ) + 1 / 2) 2 τ
        (stretchHeight 0 (1 / 2) (levelSquare Q c q)) = couponSquare Q c q := by
  obtain ⟨-, hy₀, hy₁⟩ := hq
  have hu : τ (0 + 1 / 2 * (1 / 6 + q.2 * (5 / 6 - 1 / 6))) = 1 / 8 - q.2 / 4 := by
    rw [hlin _ ⟨by linarith, by linarith⟩]; ring
  set p : ℝ := (P.firstSlot Q.segments c : ℝ) - 3 / 8 with hp
  set w : ℝ := (P.graph.size c : ℝ) - 1 / 4 with hw
  have e : stretchHeight 0 (1 / 2) (levelSquare Q c q) =
      ((drawnPlace Q.slots ((p + q.1 * w : ℝ) : ℂ)).1,
        (drawnPlace Q.slots ((p + q.1 * w : ℝ) : ℂ)).2,
          0 + 1 / 2 * (1 / 6 + q.2 * (5 / 6 - 1 / 6))) := by
    simp only [stretchHeight, levelSquare, drawnPlace, ← hp, ← hw, Complex.ofReal_re,
      Complex.ofReal_im, zero_div, sub_zero]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ring
  rw [e, boxMap_drawnPlace, hu, couponSquare, drawnCoupon]
  simp only [← hp, ← hw, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
  congr 2
  ring

omit [RightRigidCategory A] in
/-- **The closed levels are the link and the drawing.** The level of the coupons in the lower
half of the cube, the lanes of the word in its upper half and vertical ribbons above close to
the link and the drawn figure. -/
theorem map_boxMap_levels {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ u, deriv τ u < 0)
    (h4 : ∀ u, τ (u + 4) = τ u - 1) (hlin : ∀ u ∈ Icc (0 : ℝ) (1 / 2), τ u = 3 / 16 - 3 / 4 * u)
    (h1 : τ 1 = -25 / 32)
    (h : IsDrawnDepth Q.word.length
      fun t => (Q.word.length : ℝ) * (2 * τ ((1 + t) / 2) + 3 / 2)) :
    ((levelFigure Q γ col).map (stretchHeight 0 (1 / 2)) ⊔
        (((drawnLanes Q.word _ h).tracks (fun i => (slotColour Q γ col i).1)
          fun i => (slotColour Q γ col i).2).figure).map (stretchHeight (1 / 2) (1 / 2)) ⊔
        (drawnRow (slotColour Q γ col)).cylinder.map (stretchHeight 1 3)).map
          (boxMap ((Q.slots : ℝ) + 3 / 4) ((Q.slots : ℝ) + 1 / 2) 2 τ) =
      linkFigure Q.link col ⊔ drawnFigure Q γ := by
  have hπ := Real.pi_pos
  have hanti : Antitone τ := (strictAnti_of_deriv_neg hd).antitone
  set σ := strandPerm Q.word
  set Θ := boxMap ((Q.slots : ℝ) + 3 / 4) ((Q.slots : ℝ) + 1 / 2) 2 τ
  set T := fun j I => turnRibbon Q.word j I (slotColour Q γ col j)
  set SQ : Figure A :=
    (∅, range fun c => (unitSquare.domRestrict (couponSquare Q c), Arrow.mk (γ.hom c)))
  have hmid : τ (1 / 2) = -3 / 16 := by rw [hlin _ ⟨by norm_num, le_rfl⟩]; norm_num
  have h0 : τ 0 = 3 / 16 := by rw [hlin _ ⟨le_rfl, by norm_num⟩]; norm_num
  have h4' : τ 4 = -13 / 16 := by
    rw [show (4 : ℝ) = 0 + 4 by norm_num, h4, h0]; norm_num
  have hrest : ∀ (j : Fin Q.slots) (y : ℝ), y ∈ Icc (-1 / 4 : ℝ) (1 / 4) →
      drawnPoint Q.word j (2 * π * y) = ((j : ℕ) : ℂ) := fun j y hy =>
    Exact.drawnPoint_of_abs_le Q.word j (abs_le.2 ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩)
  -- the pieces
  have hlow : ∀ j, ((legFigure Q.slots 0 (1 / 6) (slotColour Q γ col j) j).map
      (stretchHeight 0 (1 / 2))).map Θ = T j (Icc (1 / 8) (3 / 16)) := fun j => by
    rw [map_boxMap_leg (W := Q.word) (k := j) hτ hd 0 (by norm_num) (by norm_num) 0 j
      fun u hu => ?_]
    · rw [hlin _ ⟨by norm_num, by norm_num⟩, hlin _ ⟨by norm_num, by norm_num⟩]
      norm_num [T]
    · obtain ⟨hu₀, hu₁⟩ := hu
      refine hrest j _ ?_
      rw [hlin _ ⟨by linarith, by linarith⟩, Nat.cast_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
  have hpass : ∀ j, ((legFigure Q.slots (1 / 6) (5 / 6) (slotColour Q γ col j) j).map
      (stretchHeight 0 (1 / 2))).map Θ = T j (Icc (-1 / 8) (1 / 8)) := fun j => by
    rw [map_boxMap_leg (W := Q.word) (k := j) hτ hd 0 (by norm_num) (by norm_num) 0 j
      fun u hu => ?_]
    · rw [hlin _ ⟨by norm_num, by norm_num⟩, hlin _ ⟨by norm_num, by norm_num⟩]
      norm_num [T]
    · obtain ⟨hu₀, hu₁⟩ := hu
      refine hrest j _ ?_
      rw [hlin _ ⟨by linarith, by linarith⟩, Nat.cast_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
  have hupp : ∀ j, ((legFigure Q.slots (5 / 6) 1 (slotColourBelow Q γ col j) j).map
      (stretchHeight 0 (1 / 2))).map Θ = T (σ.symm j) (Icc (13 / 16) (7 / 8)) := fun j => by
    rw [map_boxMap_leg (W := Q.word) (k := σ.symm j) hτ hd 0 (by norm_num) (by norm_num) 1 j
      fun u hu => ?_]
    · rw [hlin _ ⟨by norm_num, by norm_num⟩, hlin _ ⟨by norm_num, by norm_num⟩]
      norm_num [T, slotColourBelow, σ]
    · obtain ⟨hu₀, hu₁⟩ := hu
      rw [show 2 * π * (τ (0 + 1 / 2 * u) + ((1 : ℕ) : ℝ)) =
        2 * π * τ (0 + 1 / 2 * u) + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        Exact.drawnPoint_add_int_mul, zpow_one, Equiv.apply_symm_apply]
      refine hrest j _ ?_
      rw [hlin _ ⟨by linarith, by linarith⟩]
      exact ⟨by linarith, by linarith⟩
  have hword : ∀ j, ((curveFigure
      (fun u => (((drawnLanes Q.word _ h).pos j u).1, ((drawnLanes Q.word _ h).pos j u).2, u))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (slotColour Q γ col j).2)
      (slotColour Q γ col j).1).map (stretchHeight (1 / 2) (1 / 2))).map Θ =
        T j (Icc (7 / 32) (13 / 16)) := fun j => by
    rw [curveFigure, map_boxMap_track (W := Q.word) (k := j) hτ hd (1 / 2) (by norm_num)
      (((drawnLanes Q.word _ h).contDiff_pos j).differentiable (by simp)) zero_lt_one 1
      fun u hu => ?_]
    · norm_num [h1, hmid, T]
    · have hu' : 0 ≤ τ (1 / 2 + 1 / 2 * u) + 1 ∧ τ (1 / 2 + 1 / 2 * u) + 1 < 1 := by
        have e₁ := hanti (show 1 / 2 + 1 / 2 * u ≤ 1 by linarith [hu.2])
        have e₂ := hanti (show 1 / 2 ≤ 1 / 2 + 1 / 2 * u by linarith [hu.1])
        constructor <;> linarith
      have e : 2 * π * (τ (1 / 2 + 1 / 2 * u) + ((1 : ℕ) : ℝ)) / (2 * π) =
          τ (1 / 2 + 1 / 2 * u) + 1 := by
        push_cast; field_simp
      rw [drawnLanes_pos, drawnPoint, e, Int.fract_eq_self.2 hu', Int.floor_eq_zero_iff.2 hu']
      simp only [zpow_zero, Equiv.Perm.one_apply]
      ring_nf
  have hcyl : ∀ j, ((legFigure Q.slots 0 1 (slotColour Q γ col j) j).map
      (stretchHeight 1 3)).map Θ = T j (Icc (3 / 16) (7 / 32)) := fun j => by
    rw [map_boxMap_leg (W := Q.word) (k := j) hτ hd 1 (by norm_num) zero_lt_one 1 j
      fun u hu => ?_]
    · norm_num [h1, h4', T]
    · have e₁ := hanti (show 1 ≤ 1 + 3 * u by linarith [hu.1])
      have e₂ := hanti (show 1 + 3 * u ≤ 4 by linarith [hu.2])
      exact hrest j _ ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hsq : Figure.map Θ (Figure.map (stretchHeight 0 (1 / 2)) ((∅,
      range fun c => (unitSquare.domRestrict (levelSquare Q c), Arrow.mk (γ.hom c))) :
        Figure A)) = SQ := by
    refine Prod.ext (by simp [Figure.map, SQ]) ?_
    simp only [Figure.map, SQ, ← range_comp]
    exact congrArg range (funext fun c => Prod.ext
      (funext fun e => map_boxMap_levelSquare Q hlin c e.2) rfl)
  -- the left hand side
  have hfour : ∀ j, T j (Icc (1 / 8) (3 / 16)) ⊔ T j (Icc (13 / 16) (7 / 8)) ⊔
      T j (Icc (7 / 32) (13 / 16)) ⊔ T j (Icc (3 / 16) (7 / 32)) =
        T j (Icc (1 / 8) (7 / 8)) := fun j => by
    simp only [T]
    rw [← turnRibbon_union (show (1 / 8 : ℝ) ≤ 3 / 16 by norm_num)
      (show (3 / 16 : ℝ) ≤ 7 / 8 by norm_num),
      ← turnRibbon_union (show (3 / 16 : ℝ) ≤ 7 / 32 by norm_num)
      (show (7 / 32 : ℝ) ≤ 7 / 8 by norm_num),
      ← turnRibbon_union (show (7 / 32 : ℝ) ≤ 13 / 16 by norm_num)
      (show (13 / 16 : ℝ) ≤ 7 / 8 by norm_num)]
    ac_rfl
  have hleft : ((levelFigure Q γ col).map (stretchHeight 0 (1 / 2)) ⊔
      (((drawnLanes Q.word _ h).tracks (fun i => (slotColour Q γ col i).1)
        fun i => (slotColour Q γ col i).2).figure).map (stretchHeight (1 / 2) (1 / 2)) ⊔
      (drawnRow (slotColour Q γ col)).cylinder.map (stretchHeight 1 3)).map Θ =
      ((⨆ j, T j (Icc (1 / 8) (7 / 8))) ⊔
        ⨆ j : {j : Fin Q.slots // ∀ a, Q.slot a ≠ j}, T j.1 (Icc (-1 / 8) (1 / 8))) ⊔ SQ := by
    rw [MovingPoints.figure_eq_iSup_curveFigure, cylinder_drawnRow, levelFigure]
    simp only [Figure.map_sup, Figure.map_iSup, hlow, hupp, hpass, hcyl, hsq]
    rw [Equiv.iSup_comp (g := fun j => T j (Icc (13 / 16) (7 / 8))) σ.symm]
    refine (congrArg (fun z => _ ⊔ z ⊔ _) (iSup_congr hword)).trans ?_
    simp only [← hfour, iSup_sup_eq]
    ac_rfl
  -- the link
  set p := fun c => Function.minimalPeriod σ (Q.componentSlot c)
  have hp : ∀ c, 0 < p c := fun c => Braid.ClosedBraid.minimalPeriod_pos σ _
  have hlink : linkFigure Q.link col =
      ⨆ c, turnRibbon Q.word (Q.componentSlot c) (Icc 0 (p c : ℝ)) (col c, false) := by
    refine Eq.trans ?_ (iSup_congr fun c => ?_) (b :=
      ⨆ c, curveFigure (linkStrand Q.link c) (fun _ => (0, 0, 1)) 1 (col c))
    · exact Prod.ext (by simp [linkFigure, curvesFigure, Prod.fst_iSup])
        (by simp [linkFigure, curvesFigure, curveFigure, Prod.snd_iSup])
    · have e : linkStrand Q.link c =
          fun s => turnCurve Q.word (Q.componentSlot c) ((p c : ℝ) * s + 0) := funext fun s => by
        simp only [linkStrand, turnCurve, Q.link_eq, add_zero, p, σ]
        ring_nf
      have h := curveFigureOn_comp_affine_of_pos (Icc 0 1) (turnCurve Q.word (Q.componentSlot c))
        (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 1 (col c) (Nat.cast_pos.2 (hp c)) 0
      rw [image_affine_Icc' (Nat.cast_pos.2 (hp c))] at h
      rw [curveFigure, e, h]
      simp [turnRibbon, outward]
  -- the arcs
  have harcs : drawnFigure Q γ = (⨆ a, turnRibbon Q.word (Q.slot a)
      (Icc (1 / 8) ((Q.turns a : ℝ) - 1 / 8)) (γ.colour a, true)) ⊔ SQ := by
    refine Eq.trans ?_ (congrArg (· ⊔ SQ) (iSup_congr fun a => ?_)) (b :=
      (⨆ a, curveFigure (arcCurve Q a) (fun _ => (0, 0, 1)) 1 (γ.colour a)) ⊔ SQ)
    · refine Prod.ext ?_ ?_ <;>
        simp [drawnFigure, SQ, curveFigure, Prod.fst_iSup, Prod.snd_iSup]
    · set ρ := fun s => drawnAngle (Q.turns a) (1 - s) / (2 * π)
      have hρd : Differentiable ℝ ρ := (((Exact.contDiff_drawnAngle _).comp
        (contDiff_const.sub contDiff_id)).div_const _).differentiable (by simp)
      have hρ : ∀ s, deriv ρ s < 0 := fun s => by
        have e := (((Exact.contDiff_drawnAngle (Q.turns a)).differentiable (by simp)
          (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)).div_const (2 * π)
        rw [show deriv ρ s = _ from e.deriv]
        exact div_neg_of_neg_of_pos (by
          nlinarith [Exact.deriv_drawnAngle_pos (Q.turns_pos a) (1 - s)]) (by positivity)
      have e : arcCurve Q a = turnCurve Q.word (Q.slot a) ∘ ρ := funext fun s => by
        have e' : 2 * π * ρ s = drawnAngle (Q.turns a) (1 - s) := by
          simp only [ρ]; field_simp
        simp [arcCurve, drawnArc, turnCurve, e']
      rw [curveFigure, e, curveFigureOn_comp_of_deriv_neg (differentiable_turnCurve _ _) hρd
        zero_le_one fun s _ => hρ s]
      have e₀ : ρ 0 = (Q.turns a : ℝ) - 1 / 8 := by
        simp only [ρ, sub_zero, (Exact.drawnAngle_near_ends _).2 1 (by norm_num)]
        field_simp; ring
      have e₁ : ρ 1 = 1 / 8 := by
        simp only [ρ, sub_self, (Exact.drawnAngle_near_ends _).1 0 (by norm_num)]
        field_simp; ring
      simp [turnRibbon, outward, e₀, e₁]
  rw [hleft, hlink, harcs, ← sup_assoc]
  congr 1
  -- the strands are put together
  set M := (⨆ j, T j (Icc (1 / 8) (7 / 8))) ⊔
    ⨆ j : {j : Fin Q.slots // ∀ a, Q.slot a ≠ j}, T j.1 (Icc (-1 / 8) (1 / 8))
  set R := (⨆ c, turnRibbon Q.word (Q.componentSlot c) (Icc 0 (p c : ℝ)) (col c, false)) ⊔
    ⨆ a, turnRibbon Q.word (Q.slot a) (Icc (1 / 8) ((Q.turns a : ℝ) - 1 / 8)) (γ.colour a, true)
  have hTarc : ∀ a i, i < Q.turns a → ∀ b c : ℝ, T ((σ ^ i) (Q.slot a)) (Icc b c) =
      turnRibbon Q.word (Q.slot a) (Icc (b + i) (c + i)) (γ.colour a, true) := fun a i hi b c => by
    simp only [T, slotColour, σ, slotLabel_pow_slot Q a hi, signedColour, Sum.elim_inl,
      turnRibbon_shift]
  have hTlink : ∀ c (i : ℕ) (b d : ℝ), T ((σ ^ i) (Q.componentSlot c)) (Icc b d) =
      turnRibbon Q.word (Q.componentSlot c) (Icc (b + i) (d + i)) (col c, false) :=
    fun c i b d => by
    simp only [T, slotColour, σ, slotLabel_component Q c i, signedColour, Sum.elim_inr,
      turnRibbon_shift]
  have hcolour : ∀ c (i : ℕ), slotColour Q γ col ((σ ^ i) (Q.componentSlot c)) = (col c, false) :=
    fun c i => by
    simp only [slotColour, σ, slotLabel_component Q c i, signedColour, Sum.elim_inr]
  -- a component's piece over an interval within one turn is on the link
  have hring : ∀ c (i : ℕ) {b d : ℝ}, 0 ≤ b → d ≤ 1 →
      T ((σ ^ i) (Q.componentSlot c)) (Icc b d) ≤ R := fun c i b d hb hd' => by
    have hi : (σ ^ i) (Q.componentSlot c) = (σ ^ (i % p c)) (Q.componentSlot c) := by
      simp only [← Equiv.Perm.iterate_eq_pow, p, Function.iterate_mod_minimalPeriod_eq]
    have hlt : ((i % p c : ℕ) : ℝ) + 1 ≤ p c := by exact_mod_cast Nat.mod_lt i (hp c)
    rw [hi, hTlink]
    exact le_sup_of_le_left (le_iSup_of_le c (turnRibbon_mono (Icc_subset_Icc
      (by linarith [Nat.cast_nonneg (α := ℝ) (i % p c)]) (by linarith))))
  refine le_antisymm (sup_le (iSup_le fun j => ?_) (iSup_le fun ⟨j, hj⟩ => ?_))
    (sup_le (iSup_le fun c => ?_) (iSup_le fun a => ?_))
  · rcases Q.cover j with ⟨a, i, hi, rfl⟩ | ⟨c, hc⟩
    · have hi' : (i : ℝ) + 1 ≤ Q.turns a := by exact_mod_cast hi
      rw [hTarc a i hi]
      exact le_sup_of_le_right (le_iSup_of_le a (turnRibbon_mono (Icc_subset_Icc
        (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith))))
    · obtain ⟨i, rfl⟩ := hc.exists_nat_pow_eq
      exact hring c i (by norm_num) (by norm_num)
  · rcases Q.cover j with ⟨a, i, hi, rfl⟩ | ⟨c, hc⟩
    · rcases i.eq_zero_or_pos with rfl | hi₀
      · exact absurd rfl (hj a)
      have hi' : (i : ℝ) + 1 ≤ Q.turns a := by exact_mod_cast hi
      have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
      rw [hTarc a i hi]
      exact le_sup_of_le_right (le_iSup_of_le a (turnRibbon_mono
        (Icc_subset_Icc (by linarith) (by linarith))))
    · obtain ⟨i, rfl⟩ := hc.exists_nat_pow_eq
      simp only [T]
      rw [← turnRibbon_union (show (-1 / 8 : ℝ) ≤ 0 by norm_num)
        (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
      refine sup_le ?_ (hring c i le_rfl (by norm_num))
      -- the part before the angle `0` is the end of the turn before
      obtain ⟨q, hq⟩ : ∃ q, p c = q + 1 := ⟨p c - 1, (Nat.sub_add_cancel (hp c)).symm⟩
      have e : (σ ^ i) (Q.componentSlot c) = (σ ^ 1) ((σ ^ (i + q)) (Q.componentSlot c)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show 1 + (i + q) = i + p c by omega, pow_add,
          Equiv.Perm.mul_apply]
        congr 1
        simp only [← Equiv.Perm.iterate_eq_pow, p, Function.iterate_minimalPeriod]
      rw [hcolour, e, turnRibbon_shift, ← hcolour c (i + q)]
      exact hring c (i + q) (by norm_num) (by norm_num)
  · refine turnRibbon_le fun s ⟨hs₀, hs₁⟩ => ?_
    obtain ⟨i, hi₀, hi₁⟩ : ∃ i : ℕ, (i : ℝ) - 1 / 8 ≤ s ∧ s < i + 7 / 8 :=
      ⟨⌊s + 1 / 8⌋₊, by linarith [Nat.floor_le (show 0 ≤ s + 1 / 8 by linarith)],
        by linarith [Nat.lt_floor_add_one (s + 1 / 8)]⟩
    rcases le_total s ((i : ℝ) + 1 / 8) with hs | hs
    · refine ⟨Icc (-1 / 8 + i) (1 / 8 + i), ⟨by linarith, by linarith⟩, ?_⟩
      rw [← hTlink]
      exact le_sup_of_le_right (le_iSup_of_le ⟨(σ ^ i) (Q.componentSlot c), fun a e =>
        not_sameCycle_slot Q c a ⟨(i : ℤ), by rw [zpow_natCast]; exact e.symm⟩⟩ le_rfl)
    · refine ⟨Icc (1 / 8 + i) (7 / 8 + i), ⟨by linarith, by linarith⟩, ?_⟩
      rw [← hTlink]
      exact le_sup_of_le_left (le_iSup_of_le ((σ ^ i) (Q.componentSlot c)) le_rfl)
  · refine turnRibbon_le fun s ⟨hs₀, hs₁⟩ => ?_
    obtain ⟨i, hi₀, hi₁⟩ : ∃ i : ℕ, (i : ℝ) - 1 / 8 ≤ s ∧ s < i + 7 / 8 :=
      ⟨⌊s + 1 / 8⌋₊, by linarith [Nat.floor_le (show 0 ≤ s + 1 / 8 by linarith)],
        by linarith [Nat.lt_floor_add_one (s + 1 / 8)]⟩
    have hle : i ≤ Q.turns a := by
      have : (i : ℝ) ≤ Q.turns a := by linarith
      exact_mod_cast this
    rcases hle.lt_or_eq with hlt | rfl
    · rcases le_or_gt ((i : ℝ) + 1 / 8) s with hs | hs
      · refine ⟨Icc (1 / 8 + i) (7 / 8 + i), ⟨by linarith, by linarith⟩, ?_⟩
        rw [← hTarc a i hlt]
        exact le_sup_of_le_left (le_iSup_of_le ((σ ^ i) (Q.slot a)) le_rfl)
      · have hpos : 0 < i := Nat.pos_of_ne_zero fun e => by
          subst e; simp only [Nat.cast_zero, zero_add] at hs; linarith
        refine ⟨Icc (-1 / 8 + i) (1 / 8 + i), ⟨by linarith, by linarith⟩, ?_⟩
        rw [← hTarc a i hlt]
        exact le_sup_of_le_right (le_iSup_of_le ⟨(σ ^ i) (Q.slot a), fun a' e =>
          Q.turns_between a i hpos hlt a' e.symm⟩ le_rfl)
    · -- the last point
      have hlt : Q.turns a - 1 < Q.turns a := Nat.sub_lt (Q.turns_pos a) one_pos
      have hc : ((Q.turns a - 1 : ℕ) : ℝ) = Q.turns a - 1 := by
        rw [Nat.cast_sub (Q.turns_pos a)]; simp
      refine ⟨Icc (1 / 8 + ((Q.turns a - 1 : ℕ) : ℝ)) (7 / 8 + ((Q.turns a - 1 : ℕ) : ℝ)),
        ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩, ?_⟩
      rw [← hTarc a _ hlt]
      exact le_sup_of_le_left (le_iSup_of_le ((σ ^ (Q.turns a - 1)) (Q.slot a)) le_rfl)

end ShortProofs.SurgeryHQFT

end
