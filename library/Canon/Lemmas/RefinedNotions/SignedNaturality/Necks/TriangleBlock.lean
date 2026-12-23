/-
Operators on the triangle that split along a decomposition of the fibre.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField

/-!
# Block operators on the triangle

An operator on the triangle whose coefficients are block diagonal, with a bijective second block,
is the operator of the first block stabilised.  So the framings of the first block frame it, with
the same relative and transported signs.

## Main results

* `RefinedNotions.SignedNecks.isStabilisedMap_triangleFieldOperator`: the stabilised operator.
* `RefinedNotions.SignedNecks.isFraming_liftBorder_triangle`,
  `RefinedNotions.SignedNecks.relSign_liftBorder_triangle`,
  `RefinedNotions.SignedNecks.transportSign_liftBorder_triangle`: the framings and the signs.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d n m k l : ℕ}

/-- A linear map keeps the right-hand sides. -/
theorem comp_mem_triangleTargets (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ)) {f : ℝ × ℝ → Fin k → ℂ}
    (hf : f ∈ triangleTargets k) : (fun p => L (f p)) ∈ triangleTargets l := by
  obtain ⟨h0, hs, he, hc⟩ := mem_triangleTargets_iff.1 hf
  exact mem_triangleTargets_iff.2 ⟨fun p hp => by simp [h0 p hp], L.contDiff.comp_contDiffOn hs,
    fun σ => ((he σ).comp_contDiff L.contDiff).congr_limit fun _ _ => (map_zero L).symm,
    (hc.comp_contDiff L.contDiff).congr_limit fun _ _ => (map_zero L).symm⟩

/-- A linear map that keeps real vectors keeps the unknowns. -/
theorem comp_mem_triangleSections (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ))
    (hL : ∀ v ∈ realVectors k, L v ∈ realVectors l) {ξ : ℝ × ℝ → Fin k → ℂ}
    (hξ : ξ ∈ triangleSections k) : (fun p => L (ξ p)) ∈ triangleSections l :=
  ⟨comp_mem_triangleTargets L hξ.1, fun t => ⟨hL _ (hξ.2 t).1, hL _ (hξ.2 t).2⟩⟩

/-- An operator commutes with a linear map that intertwines its coefficients. -/
theorem triangleFieldOperator_comp (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ))
    {A B : ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} {A' B' : ℝ × ℝ → (Fin l → ℂ) →L[ℝ] (Fin l → ℂ)}
    (hA : ∀ p ∈ triangleStrip, ∀ v, L (A p v) = A' p (L v))
    (hB : ∀ p ∈ triangleStrip, ∀ v, L (B p v) = B' p (L v)) {ξ : ℝ × ℝ → Fin k → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ triangleStrip) :
    triangleFieldOperator A' B' (fun p => L (ξ p)) =
      fun p => L (triangleFieldOperator A B ξ p) := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · have h := (L.hasFDerivAt.comp_hasFDerivWithinAt p
      (differentiableWithinAt_strip hξ hp).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_strip p hp.1)
    rw [triangleFieldOperator_apply _ _ _ hp, triangleFieldOperator_apply _ _ _ hp,
      show fderivWithin ℝ (fun q => L (ξ q)) strip p = _ from h, map_smul, map_add, map_add,
      hA p hp, hB p hp]
    rfl
  · rw [triangleFieldOperator_of_notMem _ _ _ hp, triangleFieldOperator_of_notMem _ _ _ hp,
      map_zero]

variable (e : FibreSplitting d n m) {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {C D : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {A' B' : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- **A block operator is the operator of the first block stabilised.** -/
theorem isStabilisedMap_triangleFieldOperator
    (hCD : BijOn (triangleFieldOperator C D) (triangleSections n) (triangleTargets n))
    (hA : ∀ p ∈ triangleStrip, A' p = blockMap e (A p) (C p))
    (hB : ∀ p ∈ triangleStrip, B' p = blockMap e (B p) (D p)) :
    IsStabilisedMap (triangleFieldOperator A B) (triangleFieldOperator A' B')
      (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleSectionSubmodule m)
      (triangleTargetSubmodule m) (inclSection e) (projSection e) (inclSection e)
      (projSection e) where
  isLinearMap := isLinearMap_triangleFieldOperator _ _
  incl_mem _ hu := comp_mem_triangleSections e.inl (fun _ hv => e.inl_mem_realVectors hv) hu
  proj_mem _ hu :=
    comp_mem_triangleSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hu
  inclTarget_mem _ hf := comp_mem_triangleTargets e.inl hf
  projTarget_mem _ hf := comp_mem_triangleTargets e.fst hf
  proj_incl u _ := funext fun p => e.fst_inl (u p)
  projTarget_incl f _ := funext fun p => e.fst_inl (f p)
  map_incl u hu := triangleFieldOperator_comp e.inl (fun p hp v => by rw [hA p hp, blockMap_inl])
    (fun p hp v => by rw [hB p hp, blockMap_inl]) hu.1.2.1
  projTarget_map u hu := (triangleFieldOperator_comp e.fst
    (fun p hp v => by rw [hA p hp, fst_blockMap])
    (fun p hp v => by rw [hB p hp, fst_blockMap]) hu.1.2.1).symm
  complement f hf hf0 := by
    have hf0' : ∀ p, e.fst (f p) = 0 := fun p => congrFun hf0 p
    obtain ⟨η, hη, hηf⟩ := hCD.surjOn (comp_mem_triangleTargets e.snd hf)
    refine ⟨fun p => e.inr (η p), ⟨comp_mem_triangleSections e.inr
      (fun _ hv => e.inr_mem_realVectors hv) hη, funext fun p => e.fst_inr (η p), ?_⟩, ?_⟩
    · rw [triangleFieldOperator_comp e.inr (A := C) (B := D)
        (fun p hp v => by rw [hA p hp, blockMap_inr])
        (fun p hp v => by rw [hB p hp, blockMap_inr]) hη.1.2.1]
      funext p
      rw [show triangleFieldOperator C D η p = e.snd (f p) from congrFun hηf p]
      conv_rhs => rw [← e.inl_add_inr (f p), hf0' p, map_zero, zero_add]
    · rintro w ⟨hw, hw0, hwf⟩
      have h := hCD.injOn (comp_mem_triangleSections e.snd
        (fun _ hv => (e.fst_snd_mem_realVectors hv).2) hw) hη (Eq.trans ?_ hηf.symm)
      · funext p
        conv_lhs => rw [← e.inl_add_inr (w p), show e.fst (w p) = 0 from congrFun hw0 p,
          map_zero, zero_add]
        rw [← congrFun h p]
      · refine (triangleFieldOperator_comp e.snd (A := A') (B := B') (A' := C) (B' := D)
          (fun p hp v => by rw [hA p hp, snd_blockMap])
          (fun p hp v => by rw [hB p hp, snd_blockMap]) hw.1.2.1).trans ?_
        funext p
        exact congrArg e.snd (congrFun hwf p)

/-- The forms of the first block are forms of the whole fibre. -/
theorem proj_mem_triangleForms {l : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hl : l ∈ triangleForms d) :
    (fun u => l (projSection e u)) ∈ triangleForms m := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hl
  exact ⟨p, ℓ.comp e.fst, hp, rfl⟩

/-- The forms of the whole fibre restrict to forms of the first block. -/
theorem incl_mem_triangleForms {l : (ℝ × ℝ → Fin m → ℂ) → ℝ} (hl : l ∈ triangleForms m) :
    (fun u => l (inclSection e u)) ∈ triangleForms d := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hl
  exact ⟨p, ℓ.comp e.inl, hp, rfl⟩

variable (hCD : BijOn (triangleFieldOperator C D) (triangleSections n) (triangleTargets n))
  (hA : ∀ p ∈ triangleStrip, A' p = blockMap e (A p) (C p))
  (hB : ∀ p ∈ triangleStrip, B' p = blockMap e (B p) (D p))
include hCD hA hB

/-- A lifted framing frames the block operator. -/
theorem isFraming_liftBorder_triangle {f : StripBorder d}
    (hf : f.IsFraming (triangleFieldOperator A B) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    (liftBorder e f).IsFraming (triangleFieldOperator A' B') (triangleSections m)
      (triangleTargets m) (triangleForms m) :=
  (isStabilisedMap_triangleFieldOperator e hCD hA hB).isFraming_transport
    (fun _ hl => proj_mem_triangleForms e hl) hf

/-- Lifted framings have the same relative sign. -/
theorem relSign_liftBorder_triangle {f g : StripBorder d}
    (hf : f.IsFraming (triangleFieldOperator A B) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hg : g.IsFraming (triangleFieldOperator A B) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    relSign (triangleFieldOperator A' B') (triangleSections m) (triangleTargets m)
        (triangleForms m) (liftBorder e f) (liftBorder e g) =
      relSign (triangleFieldOperator A B) (triangleSections d) (triangleTargets d)
        (triangleForms d) f g :=
  (isStabilisedMap_triangleFieldOperator e hCD hA hB).relSign_transport
    (fun _ hl => proj_mem_triangleForms e hl) (isLinearMap_triangleFieldOperator A B) hf hg

omit hA hB in
/-- **Lifted framings have the same transported sign** along a path of block operators. -/
theorem transportSign_liftBorder_triangle
    {A B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A' B' : ℝ → ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip, A' t p = blockMap e (A t p) (C p))
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ triangleStrip, B' t p = blockMap e (B t p) (D p))
    {f g : StripBorder d} {s : ℤ}
    (hf : f.IsFraming (triangleFieldOperator (A 0) (B 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hg : g.IsFraming (triangleFieldOperator (A 1) (B 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hs : TransportSign (fun t => triangleFieldOperator (A t) (B t)) (triangleSections d)
      (triangleTargets d) (triangleForms d) f g s) :
    TransportSign (fun t => triangleFieldOperator (A' t) (B' t)) (triangleSections m)
      (triangleTargets m) (triangleForms m) (liftBorder e f) (liftBorder e g) s := by
  refine transportSign_transport (U0 := triangleSectionSubmodule d)
    (T0 := triangleTargetSubmodule d) (U0' := triangleSectionSubmodule m)
    (T0' := triangleTargetSubmodule m) (fun t ht => isStabilisedMap_triangleFieldOperator e hCD
    (hA t ht) (hB t ht)) (fun t ht w hw hw0 => ?_) (fun _ hl => proj_mem_triangleForms e hl)
    (fun _ hl => incl_mem_triangleForms e hl) (fun l hl u v => ?_) hf hg hs
  · funext p
    by_cases hp : p ∈ triangleStrip
    · have hw' : ∀ q, e.fst (w q) = 0 := fun q => congrFun hw0 q
      have hd : ∀ v : ℝ × ℝ, e.fst (fderivWithin ℝ w strip p v) = 0 := fun v => by
        have h := (e.fst.hasFDerivAt.comp_hasFDerivWithinAt p
          (differentiableWithinAt_strip hw.1.2.1 hp).hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_strip p hp.1)
        rw [show (⇑e.fst ∘ w) = fun _ => (0 : Fin d → ℂ) from funext hw',
          show fderivWithin ℝ (fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) strip p = 0 by simp] at h
        exact (DFunLike.congr_fun h v).symm
      rw [triangleFieldOperator_apply _ _ _ hp, triangleFieldOperator_apply _ _ _ hp, hA t ht p hp,
        hB t ht p hp, hA 0 (left_mem_Icc.2 zero_le_one) p hp,
        hB 0 (left_mem_Icc.2 zero_le_one) p hp]
      simp [blockMap, hd, hw']
    · rw [triangleFieldOperator_of_notMem _ _ _ hp, triangleFieldOperator_of_notMem _ _ _ hp]
  · obtain ⟨p, ℓ, -, rfl⟩ := hl
    simp

end RefinedNotions.SignedNecks

end
