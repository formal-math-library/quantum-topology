import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering

/-!
# Slab bands upside down

The reflection of the slab in its middle level exchanges the faces and keeps the line of sight and
the half plane of the fields at the ends. So it carries slab bands and their homotopies to slab
bands and homotopies, with the numbering exchanged.

## Main definitions

* `Canon.slabFlip`, `Canon.flipCurve`, `Canon.flipField`
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ}

/-- The linear part of the reflection of the slab in its middle level. -/
def slabFlipLinear : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))

@[simp] lemma slabFlipLinear_apply (v : E) : slabFlipLinear v = !₂[v 0, v 1, -v 2] := by
  ext j
  fin_cases j <;> simp [slabFlipLinear]
  ring

/-- The reflection of the slab in its middle level. -/
def slabFlip (x : E) : E := slabFlipLinear x + EuclideanSpace.single 2 1

@[simp] lemma slabFlip_apply (x : E) : slabFlip x = !₂[x 0, x 1, 1 - x 2] := by
  ext j
  fin_cases j <;> simp [slabFlip]
  ring

lemma slabFlip_slabFlip (x : E) : slabFlip (slabFlip x) = x := by
  ext j
  fin_cases j <;> simp

lemma slabFlipLinear_slabFlipLinear (v : E) : slabFlipLinear (slabFlipLinear v) = v := by
  ext j
  fin_cases j <;> simp

@[simp] lemma slabFlipLinear_sightVector : slabFlipLinear sightVector = sightVector := by
  ext j
  fin_cases j <;> simp [sightVector]

/-- The curves upside down. -/
def flipCurve {X : Type*} (γ : Fin a ⊕ Fin l → X → E) (c : Fin a ⊕ Fin l) (t : X) : E :=
  slabFlip (γ c t)

/-- The fields upside down. -/
def flipField {X : Type*} (W : Fin a ⊕ Fin l → X → E) (c : Fin a ⊕ Fin l) (t : X) : E :=
  slabFlipLinear (W c t)

lemma flipCurve_flipCurve {X : Type*} (γ : Fin a ⊕ Fin l → X → E) :
    flipCurve (flipCurve γ) = γ :=
  funext fun c => funext fun t => slabFlip_slabFlip (γ c t)

lemma flipField_flipField {X : Type*} (W : Fin a ⊕ Fin l → X → E) :
    flipField (flipField W) = W :=
  funext fun c => funext fun t => slabFlipLinear_slabFlipLinear (W c t)

lemma contDiff_slabFlip : ContDiff ℝ ∞ slabFlip := slabFlipLinear.contDiff.add contDiff_const

/-- The framed points of a band upside down. -/
lemma slabFramedPoints_flip (γ W : Fin a ⊕ Fin l → ℝ → E) :
    slabFramedPoints (flipCurve γ) (flipField W) =
      (fun x => (slabFlip x.1, slabFlipLinear x.2)) '' slabFramedPoints γ W := by
  simp only [slabFramedPoints, image_iUnion, image_image]
  rfl

lemma isRight_sumComm (p : Fin n ⊕ Fin m) : (Equiv.sumComm _ _ p).isRight = !p.isRight := by
  cases p <;> rfl

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- A slab band upside down is a slab band, the faces exchanged. -/
theorem IsSlabBand.flip (h : IsSlabBand e γ W) :
    IsSlabBand (e.trans (Equiv.sumComm _ _)) (flipCurve γ) (flipField W) := by
  have hd : ∀ c, ∀ t ∈ slabTimes c, derivWithin (flipCurve γ c) (slabTimes c) t =
      slabFlipLinear (derivWithin (γ c) (slabTimes c) t) := fun c t ht =>
    ((slabFlipLinear.hasFDerivAt.comp_hasDerivWithinAt t
      ((h.smooth c).differentiableOn (by simp) t ht).hasDerivWithinAt).add_const _).derivWithin
        (uniqueDiffOn_slabTimes c t ht)
  have hmem : ∀ z : ℝ, z ∈ Ioo (0 : ℝ) 1 → 1 - z ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  exact
  { smooth := fun c => contDiff_slabFlip.comp_contDiffOn (h.smooth c)
    smooth_field := fun c => slabFlipLinear.contDiff.comp_contDiffOn (h.smooth_field c)
    periodic := fun i t => congrArg slabFlip (h.periodic i t)
    periodic_field := fun i t => congrArg slabFlipLinear (h.periodic_field i t)
    independent := fun c t ht => by
      rw [hd c t ht]
      refine LinearIndependent.pair_iff.2 fun x y he =>
        LinearIndependent.pair_iff.1 (h.independent c t ht) x y ?_
      have := congrArg slabFlipLinear he
      simpa only [map_add, map_smul, map_zero, flipField, slabFlipLinear_slabFlipLinear] using this
    eq_imp := fun c d s hs t ht he => h.eq_imp c d s hs t ht
      (slabFlip_slabFlip (γ c s) ▸ slabFlip_slabFlip (γ d t) ▸ congrArg slabFlip he)
    arc_mem_slab := fun i t ht => by simpa [flipCurve] using hmem _ (h.arc_mem_slab i t ht)
    circle_mem_slab := fun i t => by simpa [flipCurve] using hmem _ (h.circle_mem_slab i t)
    end_height := fun i b => by
      simp only [flipCurve, slabFlip_apply, Equiv.trans_apply]
      simp only [tangleBoundaryPoint_two, isRight_sumComm]
      rw [show (γ (.inl i) ((b : ℕ) : ℝ)) 2 = _ from h.end_height i b, tangleBoundaryPoint_two]
      cases e (i, b) <;> simp
    bottom_strictMono := fun j k hjk => by simpa [flipCurve] using h.top_strictMono hjk
    top_strictMono := fun j k hjk => by simpa [flipCurve] using h.bottom_strictMono hjk
    transverse := fun i b => by
      rw [show derivWithin (flipCurve γ (.inl i)) (Icc 0 1) ((b : ℕ) : ℝ) = _ from
        hd (.inl i) _ (by fin_cases b <;> simp [slabTimes])]
      have := h.transverse i b
      revert this
      rcases hp : e (i, b) with x | x <;> simp [faceSign, hp, slabTimes]
    end_field := fun i b => by simpa [flipField] using h.end_field i b }

/-- A smooth family upside down. -/
theorem IsSlabFamily.flip {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} (h : IsSlabFamily e F G) :
    IsSlabFamily (e.trans (Equiv.sumComm _ _)) (flipCurve F) (flipField G) :=
  ⟨fun c => contDiff_slabFlip.comp_contDiffOn (h.smooth c),
    fun c => slabFlipLinear.contDiff.comp_contDiffOn (h.smooth_field c), fun u => (h.band u).flip⟩

/-- Homotopic bands are homotopic upside down. -/
theorem SlabHomotopic.flip {γ' W' : Fin a ⊕ Fin l → ℝ → E}
    (h : SlabHomotopic e (γ, W) (γ', W')) :
    SlabHomotopic (e.trans (Equiv.sumComm _ _)) (flipCurve γ, flipField W)
      (flipCurve γ', flipField W') := by
  obtain ⟨F, G, hF, h⟩ := h
  exact ⟨_, _, hF.flip, fun c t ht =>
    ⟨⟨congrArg slabFlip (h c t ht).1.1, congrArg slabFlipLinear (h c t ht).1.2⟩,
      congrArg slabFlip (h c t ht).2.1, congrArg slabFlipLinear (h c t ht).2.2⟩⟩

end Canon
