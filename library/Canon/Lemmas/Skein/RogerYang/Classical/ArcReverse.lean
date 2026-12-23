/-
The value of an arc read from its other end.
-/
import Canon.Lemmas.Skein.FrameSign.StripFrame
import Canon.Lemmas.Skein.RogerYang.Classical.ArcFamily
import Canon.Lemmas.Skein.RogerYang.Classical.EndTurn
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Param

/-!
# An arc read backwards

Read from its other end an arc has its frames turned by a half turn about the framing, and its
end vectors change places and change by the signs of the half turns at the ends.  The determinant
is antisymmetric and the half turns at the two directions of one line at a puncture have opposite
signs, so the value does not change.

## Main statements

* `Skein.RogerYang.Classical.arcBandValue_comp_endFlip`: the value of the reversed arc.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign
open Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)}

/-- The frame at the opposite direction and slope is the frame turned by half a turn. -/
theorem punctureFrame_add_pi {v : Sbar} {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) (θ a : ℝ) :
    punctureFrame j N v κ (θ + Real.pi) a =
      rot (punctureFrame j N v κ θ (-a)) 0 2 (by decide) Real.pi := by
  rw [punctureFrame, punctureFrame,
    ← flagFrame_neg_left (punctureFrame_cross_ne_zero hj hN θ (-a)), planeDir_add_pi]
  congr 1
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ := immersionDeriv (𝓡 2) j v
  change A (-planeDir κ θ) + a • _ = -(A (planeDir κ θ) + (-a) • _)
  rw [map_neg, neg_add, _root_.neg_smul, neg_neg]

/-- The derivative of an arc read from its other end. -/
theorem mfderivWithin_comp_endFlip {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (β ∘ endFlip true) bandRect (t, 0) v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (1 - t, 0) (-v.1, v.2) := by
  have hu := KRel.uniqueMDiffOn_bandRect ((t, 0) : ℝ × ℝ) (core_mem_bandRect ht)
  have h : HasFDerivAt (endFlip true)
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((t, 0) : ℝ × ℝ) :=
    (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
  have hc := mfderivWithin_comp ((t, 0) : ℝ × ℝ)
    ((hβ _ (mapsTo_endFlip true (core_mem_bandRect ht))).mdifferentiableWithinAt (by simp))
    h.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (mapsTo_endFlip true) hu
  rw [mfderivWithin_eq_fderivWithin,
    h.hasFDerivWithinAt.fderivWithin hu.uniqueDiffWithinAt] at hc
  refine (congrFun (congrArg DFunLike.coe hc) v).trans ?_
  rfl

/-- The slopes of an arc read from its other end. -/
theorem endSlope_comp_endFlip {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    endSlope (β ∘ endFlip true) t = -endSlope β (1 - t) := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (1 - t, 0)
  have h : coreVelocity (β ∘ endFlip true) t = -D (1, 0) := by
    refine (mfderivWithin_comp_endFlip hβ ht (1, 0)).trans ?_
    change D (-1, 0) = -D (1, 0)
    rw [← map_neg]
    simp
  rw [endSlope, h, Prod.snd_neg, Prod.fst_neg, norm_neg, neg_div]
  rfl

variable [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {p : ℍ → S}
  {Γ : Subgroup SL(2, ℝ)} {h : Puncture ι → ℝ} {E : ∀ v, EndModel ι j N p Γ v (h v)}

/-- The frames of an arc read from its other end. -/
theorem rectFrame_comp_endFlip
    {τ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ) → Fin 3 → ℝ}
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ) {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (himm : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (1 - t, 0))) :
    rectFrame τ (β ∘ endFlip true) (t, 0) =
      rot (rectFrame τ β (1 - t, 0)) 0 2 (by decide) Real.pi := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (1 - t, 0)
  have hne : crossProduct (τ ⟨β (1 - t, 0), D (1, 0)⟩) (τ ⟨β (1 - t, 0), D (0, 1)⟩) ≠ 0 := by
    refine hτ.cross_ne_zero (LinearIndependent.pair_iff.2 fun a b hab => ?_)
    change a • D (1, 0) + b • D (0, 1) = 0 at hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have e' : D ((a, b) : ℝ × ℝ) = 0 := by simpa using hab
    have e : ((a, b) : ℝ × ℝ) = 0 := himm (e'.trans (map_zero D).symm)
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have e1 := mfderivWithin_comp_endFlip hβ ht (1, 0)
  have e2 := mfderivWithin_comp_endFlip hβ ht (0, 1)
  have e3 : D (-1, 0) = (-1 : ℝ) • D (1, 0) := by
    rw [← map_smul]
    simp
  refine (congrArg₂ flagFrame
    (congrArg (fun w => τ ⟨β (1 - t, 0), w⟩) (e1.trans e3))
    (congrArg (fun w => τ ⟨β (1 - t, 0), w⟩)
      (e2.trans (congrArg D (show ((-(0 : ℝ), (1 : ℝ)) : ℝ × ℝ) = (0, 1) by simp))))).trans ?_
  refine (congrArg (flagFrame · _) (hτ.map_smul _ _ (D (1, 0)))).trans ?_
  rw [neg_one_smul]
  exact flagFrame_neg_left hne

/-- **The value of an arc read from its other end.** -/
theorem arcBandValue_comp_endFlip [T2Space Sbar] (hι : IsEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    {β : ℝ × ℝ → Sbar × ℝ} (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β)) :
    arcBandValue E (β ∘ endFlip true) = arcBandValue E β := by
  obtain ⟨-, -, hs, himm, -⟩ := id hβ
  have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => β q.2) (univ ×ˢ bandRect) :=
    (hs 0).comp (f := fun q : ℝ × ℝ × ℝ => q.2) contDiff_snd.contMDiff.contMDiffOn
      fun q hq => hq.2
  obtain ⟨v₀, v₁, θ₀, θ₁, M₀, M₁, -, -, -, -, H⟩ :=
    exists_isArcData_family (E := E) hι hfin hΓ (B := fun _ => β) hB fun _ _ => hβ
  obtain ⟨e₀, e₁, ⟨α, hα, hp, g₀, g₁⟩, hF₀, hF₁⟩ := H 0 (left_mem_Icc.2 zero_le_one)
  set τ := thickenedParallelization (𝓡 2) j N
  set a₀ := endSlope β 0
  set a₁ := endSlope β 1
  set t₀ := θ₀ 0
  set t₁ := θ₁ 0
  rw [add_zero] at hF₀
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs0 : endSlope (β ∘ endFlip true) 0 = -a₁ := by
    rw [endSlope_comp_endFlip (hs 0) h01, sub_zero]
  have hs1 : endSlope (β ∘ endFlip true) 1 = -a₀ := by
    rw [endSlope_comp_endFlip (hs 0) h11, sub_self]
  -- the data of the arc and of the reversed arc
  have hd : IsArcData E β
      ((((punctureSign j N v₀.1 (E v₀).coord t₀ a₀ : ℤˣ) : ℤ) • mobVec M₀ (E v₀).vec),
        (((punctureSign j N v₁.1 (E v₁).coord (t₁ + Real.pi) a₁ : ℤˣ) : ℤ) •
          mobVec M₁ (E v₁).vec)) :=
    ⟨α, v₀, v₁, e₀, e₁, hα, hp, by simpa using g₀ 0 a₀, g₁ _ _⟩
  have hd' : IsArcData E (β ∘ endFlip true)
      ((((punctureSign j N v₁.1 (E v₁).coord t₁ (-a₁) : ℤˣ) : ℤ) • mobVec M₁ (E v₁).vec),
        (((punctureSign j N v₀.1 (E v₀).coord (t₀ + Real.pi) (-a₀) : ℤˣ) : ℤ) •
          mobVec M₀ (E v₀).vec)) := by
    refine ⟨fun t => α (1 - t), v₁, v₀, e₁.trans (by simp [endFlip]),
      e₀.trans (by simp [endFlip]), hα.comp (Continuous.continuousOn (by fun_prop))
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun t ht => ?_, ?_, ?_⟩
    · exact hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [hs0]
      simpa using g₁ 0 (-a₁)
    · rw [hs1, funext fun t => show α (1 - (1 - t)) = α t by rw [sub_sub_cancel]]
      exact g₀ _ _
  -- the frames
  set F : ℝ → Frame := fun t => rectFrame τ β (t, 0)
  have hF : ContinuousOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hc : ContinuousOn (fun q : ℝ × ℝ => F q.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_rectFrame hτ (B := fun _ => β) hB fun _ _ t ht =>
        himm 0 _ (core_mem_bandRect ht)
    exact hc.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (Continuous.continuousOn (by fun_prop))
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  have hrot : ContinuousOn (fun t => rot (F t) 0 2 (by decide) Real.pi) (uIcc 0 1) :=
    hF.mul continuousOn_const
  have hflip : seg (fun t => rectFrame τ (β ∘ endFlip true) (t, 0)) 0 1 =
      seg F 0 1 * halfTurnSign (F 0) * halfTurnSign (F 1) := by
    rw [halfTurnSign, halfTurnSign, ← seg_rot_right hF]
    refine Eq.trans ?_ (seg_symm _ 0 1)
    have h := segValue_comp (φ := spin) (η := spider) (a := 0) (b := 1) ordConnected_uIcc hrot
      (θ := fun t => 1 - t) (by fun_prop) fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht ⊢
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_zero, sub_self] at h
    refine (segValue_congr fun t ht => ?_).trans h
    rw [uIcc_of_le zero_le_one] at ht
    exact rectFrame_comp_endFlip hτ (hs 0) ht
      (himm 0 _ (core_mem_bandRect ⟨by linarith [ht.2], by linarith [ht.1]⟩))
  have hh₀ := punctureSign_add_pi (hj v₀.1) (hN v₀.1) (E v₀).coord_pos t₀ (-a₀)
  have hh₁ := punctureSign_add_pi (hj v₁.1) (hN v₁.1) (E v₁).coord_pos t₁ a₁
  have hF1 : halfTurnSign (F 1) =
      -halfTurnSign (punctureFrame j N v₁.1 (E v₁).coord t₁ (-a₁)) := by
    rw [show F 1 = _ from hF₁, punctureFrame_add_pi (hj _) (hN _), halfTurnSign_rot]
  rw [arcBandValue_eq hΓ hι.injective hj hN hd, arcBandValue_eq hΓ hι.injective hj hN hd', hflip,
    hh₀, hh₁, neg_neg, hF1, show F 0 = _ from hF₀]
  set x := punctureSign j N v₀.1 (E v₀).coord t₀ a₀
  set y := punctureSign j N v₁.1 (E v₁).coord t₁ (-a₁)
  set c := halfTurnSign (punctureFrame j N v₀.1 (E v₀).coord t₀ a₀)
  set d := halfTurnSign (punctureFrame j N v₁.1 (E v₁).coord t₁ (-a₁))
  rcases Int.units_eq_one_or x with h | h <;> rcases Int.units_eq_one_or y with h' | h' <;>
    rcases Int.units_eq_one_or c with h'' | h'' <;>
    rcases Int.units_eq_one_or d with h''' | h''' <;>
    simp [h, h', h'', h''', vecDet] <;> ring

end Skein.RogerYang.Classical
