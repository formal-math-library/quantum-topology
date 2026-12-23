/-
Families of smooth curves with one more mark.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Recon.Framed.Reparametrise

/-!
# One more mark

A smooth curve gets one more mark at a point off its marks, a ball family one more section off
the sections.  Near a point of a fibre off the marks, the nearby points of the nearby fibres,
read by a fibred chart, form a family of one dimension more with one mark more.

## Main definitions

* `StableMappingClass.Recon.extraMark`: a smooth curve with one more mark.
* `StableMappingClass.Recon.BallFamilyData.addMark`: a family with one more section.

## Main results

* `StableMappingClass.Recon.BallFamilyData.exists_pointFamily`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- A smooth curve with a further mark at a point off its marks. -/
@[reducible] def extraMark (C : StableNodalCurve g n) (hC : C.nodes = 0) (y : C.carrier)
    (hy : y ∉ range C.mark) : StableNodalCurve g (n + 1) where
  carrier := C.carrier
  compactSpace := C.compactSpace
  nodes := C.nodes
  node := C.node
  mark := Fin.snoc C.mark y
  injective_branch := C.injective_branch
  injective_mark := Fin.snoc_injective_iff.2 ⟨C.injective_mark, hy⟩
  mark_ne_branch _ p := (Fin.cast hC p.1).elim0
  connected := C.connected
  genus_eq := C.genus_eq
  stable x hx := (C.stable x hx).trans <| add_le_add_left (Nat.card_le_card_of_injective
    (fun j => ⟨j.1.castSucc, by simpa using j.2⟩)
    fun _ _ h => Subtype.ext (Fin.castSucc_injective n (congrArg Subtype.val h))) _

namespace BallFamilyData

/-- A family with one more section, at the points `pt` of the fibres. -/
def addMark (B : BallFamilyData g n d) (pt : ∀ b, (B.curve b).carrier)
    (hpt : ∀ b, pt b ∉ range (B.curve b).mark) (s : (Fin d → ℂ) → B.total)
    (hs : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) s (ball 0 1))
    (hsb : ∀ b, B.incl b (pt b) = s b) : BallFamilyData g (n + 1) d where
  curve b := extraMark (B.curve b) (B.nodes_eq b) (pt b) (hpt b)
  nodes_eq b := B.nodes_eq b
  total := B.total
  proj := B.proj
  sect := Fin.snoc B.sect s
  incl := B.incl
  range_proj := B.range_proj
  mdifferentiable_proj := B.mdifferentiable_proj
  surjective_mfderiv := B.surjective_mfderiv
  isCompact_preimage := B.isCompact_preimage
  isSection_sect j := by
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact ⟨hs, fun b hb => by rw [← hsb ⟨b, hb⟩, B.proj_incl]⟩
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact B.isSection_sect j
  isFibre_incl b := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := B.isFibre_incl b
    refine ⟨h1, h2, h3, h4, fun j => ?_⟩
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact hsb b
    | cast j => simp only [Fin.snoc_castSucc]; exact h5 j

/-- The sections avoid an open set round any point of a fibre off the marks. -/
theorem isOpen_avoiding (B : BallFamilyData g n d) :
    IsOpen {y : B.total | ∀ j, B.sect j (B.proj y) ≠ y} := by
  have h : ∀ j, IsOpen {y : B.total | B.sect j (B.proj y) ≠ y} := fun j =>
    isOpen_ne_fun ((B.isSection_sect j).1.continuousOn.comp_continuous B.continuous_proj
      fun y => B.range_proj (mem_range_self y)) continuous_id
  simpa only [ofPred_forall] using isOpen_iInter_of_finite h

/-- **The family of points near a point.**  Near a point of a fibre off the marks, there are
fibred coordinates `(z, b)` and the family over the pairs `(b, z)` of the fibres with a further
mark at the point with these coordinates. -/
theorem exists_pointFamily (B : BallFamilyData g n d) (b₀ : BallBase d)
    {x₀ : (B.curve b₀).carrier} (hx₀ : x₀ ∉ range (B.curve b₀).mark) :
    ∃ (r : ℝ) (hr : 0 < r) (hsub : ball (b₀ : Fin d → ℂ) r ⊆ ball 0 1)
      (Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))) (P : BallFamilyData g (n + 1) (d + 1)),
      r ≤ 1 ∧ B.incl b₀ x₀ ∈ Ψ.source ∧ Ψ (B.incl b₀ x₀) = (0, 0) ∧
      (∀ y ∈ Ψ.source, (Ψ y).2 = B.proj y - b₀) ∧
      MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Ψ.symm Ψ.target ∧
      ball (0 : ℂ) 1 ×ˢ ball (0 : Fin d → ℂ) r ⊆ Ψ.target ∧
      ∀ c : BallBase (d + 1), ∃ (y : (B.curve (ballShift hr hsub (baseFst c))).carrier)
        (hy : y ∉ range (B.curve (ballShift hr hsub (baseFst c))).mark),
        P.curve c = extraMark _ (B.nodes_eq _) y hy ∧
        B.incl _ y = Ψ.symm ((baseSnd c : Fin 1 → ℂ) 0, (r : ℂ) • (baseFst c : Fin d → ℂ)) := by
  classical
  have hmemU : B.incl b₀ x₀ ∈ {y : B.total | ∀ j, B.sect j (B.proj y) ≠ y} := fun j h => by
    rw [B.proj_incl, ← (B.isFibre_incl b₀).2.2.2.2 j] at h
    exact hx₀ ⟨j, (B.isFibre_incl b₀).2.1 h⟩
  obtain ⟨Ψ, hmem, hU, h0, hsnd, hd, hd', δ, hδ, hprod⟩ := exists_discChart
    (V := Fin (d + 1) → ℂ) B.isOpen_avoiding B.mdifferentiable_proj.mdifferentiableOn hmemU
    (B.surjective_mfderiv _) (by simp)
  simp only [B.proj_incl] at hsnd
  obtain ⟨R, hR, hR1⟩ : ∃ R > (0 : ℝ), ball (b₀ : Fin d → ℂ) R ⊆ ball 0 1 :=
    Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds b₀.2)
  set r := min (min δ R) 1
  have hr : 0 < r := lt_min (lt_min hδ hR) one_pos
  have hsub : ball (b₀ : Fin d → ℂ) r ⊆ ball 0 1 :=
    (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hR1
  have htarget : ball (0 : ℂ) 1 ×ˢ ball (0 : Fin d → ℂ) r ⊆ Ψ.target :=
    (prod_mono subset_rfl (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))).trans
      hprod
  -- the point over a pair of parameters
  set e := (appendEquiv d 1).symm.toContinuousLinearMap
  set u : (Fin (d + 1) → ℂ) → ℂ × (Fin d → ℂ) := fun v => ((e v).2 0, (r : ℂ) • (e v).1)
  have hu : ∀ c : BallBase (d + 1), u c ∈ Ψ.target := fun c => by
    refine htarget ⟨mem_ball_zero_iff.2 ((norm_le_pi_norm _ 0).trans_lt
      (mem_ball_zero_iff.1 (baseSnd c).2)), mem_ball_zero_iff.2 ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 (baseFst c).2)
  have hproj : ∀ c : BallBase (d + 1),
      B.proj (Ψ.symm (u c)) = (ballShift hr hsub (baseFst c) : Fin d → ℂ) := fun c => by
    have h := hsnd _ (Ψ.map_target (hu c))
    rw [Ψ.right_inv (hu c)] at h
    exact (sub_eq_iff_eq_add'.1 h.symm)
  have hy : ∀ c : BallBase (d + 1), ∃ y, B.incl (ballShift hr hsub (baseFst c)) y = Ψ.symm (u c) :=
    fun c => (B.isFibre_incl _).2.2.2.1.superset (hproj c)
  choose y hy using hy
  have hynot : ∀ c, y c ∉ range (B.curve (ballShift hr hsub (baseFst c))).mark := fun c => by
    rintro ⟨j, hj⟩
    refine hU (Ψ.map_target (hu c)) j ?_
    rw [hproj, ← (B.isFibre_incl _).2.2.2.2 j, hj, hy]
  -- the section
  set F := (B.restrict hr hsub).prodBall 1
  set Q : (Fin (d + 1) → ℂ) → B.overBall (b₀ : Fin d → ℂ) r := fun v =>
    if h : v ∈ ball (0 : Fin (d + 1) → ℂ) 1 then
      B.restrictIncl hr hsub (baseFst ⟨v, h⟩) (y ⟨v, h⟩)
    else B.restrictIncl hr hsub (baseFst (ballCentre (d + 1))) (y (ballCentre (d + 1)))
  set t : (Fin (d + 1) → ℂ) → ballOpens 1 := fun v =>
    if h : (e v).2 ∈ ball (0 : Fin 1 → ℂ) 1 then ⟨_, h⟩ else ⟨0, mem_ball_self one_pos⟩
  have hQ : ∀ c : BallBase (d + 1), Q c = B.restrictIncl hr hsub (baseFst c) (y c) := fun c =>
    dif_pos c.2
  have ht : ∀ c : BallBase (d + 1), t c = ⟨_, (baseSnd c).2⟩ := fun c => dif_pos (baseSnd c).2
  have hs : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1 + 1) → ℂ)
      (fun v => (B.restrict hr hsub).toProdTotal 1 (Q v, t v)) (ball 0 1) := by
    intro v hv
    have hev : ∀ w ∈ ball (0 : Fin (d + 1) → ℂ) 1, (Q w : B.total) = Ψ.symm (u w) := fun w hw => by
      rw [hQ ⟨w, hw⟩]
      exact hy ⟨w, hw⟩
    have hlin : Differentiable ℂ u := by
      have h1 : Differentiable ℂ fun w => (e w).2 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
          ((ContinuousLinearMap.snd ℂ _ _).comp e)).differentiable
      exact h1.prodMk (((ContinuousLinearMap.fst ℂ _ _).comp e).differentiable.const_smul (r : ℂ))
    have hQd : MDifferentiableWithinAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) Q
        (ball 0 1) v := by
      refine mdifferentiableWithinAt_opens_iff.1 (MDifferentiableWithinAt.congr ?_ hev (hev v hv))
      exact ((hd'.mdifferentiableAt (Ψ.open_target.mem_nhds (hu ⟨v, hv⟩))).comp v
        (hlin v).mdifferentiableAt).mdifferentiableWithinAt
    have htd : MDifferentiableWithinAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin 1 → ℂ) t (ball 0 1) v :=
      mdifferentiableWithinAt_opens_iff.1 (MDifferentiableWithinAt.congr
        (((ContinuousLinearMap.snd ℂ _ _).comp e).mdifferentiable.mdifferentiableOn v hv)
        (fun w hw => congrArg Subtype.val (ht ⟨w, hw⟩)) (congrArg Subtype.val (ht ⟨v, hv⟩)))
    exact ((((B.restrict hr hsub).contMDiff_toProdTotal 1).1.mdifferentiable (by simp) _
      ).comp_mdifferentiableWithinAt v (hQd.prodMk htd))
  refine ⟨r, hr, hsub, Ψ, F.addMark y hynot _ hs fun c => ?_, min_le_right _ _, hmem, h0, hsnd, hd,
    hd', htarget, fun c => ⟨y c, hynot c, rfl, hy c⟩⟩
  rw [hQ, ht]
  rfl

end BallFamilyData

end StableMappingClass.Recon
