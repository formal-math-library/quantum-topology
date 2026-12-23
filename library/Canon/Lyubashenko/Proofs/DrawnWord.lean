import Canon.Bridge.Proofs.Knot.MorseWord.Realisation
import Canon.Lyubashenko.Proofs.SphereLinkBridge
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy

/-!
# A word drawn with the blackboard framing

The closed curves of a framed tangle with the blackboard framing that draws a closed sliced word,
seen from the front, are a link whose projection is the diagram of the word, and turning carries
the framing of the tangle to the vertical field, which is the blackboard framing of that link up
to homotopy.

## Main results

* `Lyubashenko.representsFramed_of_isMorseWord`
-/

noncomputable section

open Set Real
open Canon Canon.SlicedTangle

namespace Lyubashenko

/-- The vertical field of a curve with immersed shadow is deformed to its blackboard field. -/
theorem areFramingsHomotopic_vertical {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsShadowImmersed γ) :
    AreFramingsHomotopic γ (fun _ => !₂[(0 : ℝ), 0, 1]) (blackboardField γ) := by
  have hk : IsFraming γ (normalField γ (fun _ => 0) fun _ => 1) :=
    hγ.isFraming_normalField contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      fun _ => .inr one_ne_zero
  have hb : IsFraming γ (normalField γ (fun _ => 1) fun _ => 0) :=
    hγ.isFraming_normalField contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
      fun _ => .inl one_ne_zero
  have hv : normalField γ (fun _ => 0) (fun _ => 1) = fun _ => !₂[(0 : ℝ), 0, 1] :=
    funext fun t => by simp [normalField]
  have hh : normalField γ (fun _ => 1) (fun _ => 0) = blackboardField γ :=
    funext fun t => by simp [normalField]
  rw [← hv, ← hh]
  refine areFramingsHomotopic_of_segment hk hb fun s _ t c he => ?_
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) he
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) he
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) he
  simp [normalField, blackboardField] at e0 e1 e2
  have hp := hγ.sq_pos t
  have hs : s = 0 := by
    by_contra hs
    have : s * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = 0 := by
      linear_combination deriv γ t 0 * e1 - deriv γ t 1 * e0
    exact hp.ne' ((mul_eq_zero.1 this).resolve_left hs)
  subst hs
  have hc : c ≠ 0 := fun h => by simp [h] at e2
  simp only [zero_mul, neg_zero, zero_eq_mul, hc, false_or] at e0 e1
  simp [e0, e1] at hp

variable {c : ℕ}

/-- The closed curves of a tangle with the blackboard framing, seen in period one, are turned by
a rotation to the blackboard link of the tangle seen from the front. -/
theorem isIsotopic_blackboard_drawnLink (T : FramedTangleB 0 c) (hb : T.IsBlackboard)
    (himm : ∀ i t, deriv ((TangleB.drawnLink T.toTangleB).shadow i) t ≠ 0) :
    (T.circleFramedLink.mapLinear TangleB.tripleOfEuclid.symm).toPeriodOneFramed.IsIsotopic
      ((TangleB.drawnLink T.toTangleB).blackboard himm) := by
  set F := (T.circleFramedLink.mapLinear TangleB.tripleOfEuclid.symm).toPeriodOneFramed
  have hc : ∀ (i : Fin c) (t : ℝ), F.curve i t = TangleB.tripleOfEuclid.symm (T.circle i t) :=
    fun i t => by
      show TangleB.tripleOfEuclid.symm (T.circle i (2 * π * t / (2 * π))) = _
      rw [mul_div_cancel_left₀ t (by positivity : (2 * π : ℝ) ≠ 0)]
  let Φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p 0, p 2, -p 1]
      map_add' := fun p q => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun r p => by ext j; fin_cases j <;> simp }
  have hψ : (CapMoves.rotate (-(π / 2))).toFun 1 = Φ.toContinuousLinearMap := by
    funext p
    rw [CapMoves.rotate_apply]
    ext j
    fin_cases j <;> simp [Φ]
  have himg : ∀ q : ℝ × ℝ × ℝ, Φ (TangleB.tripleOfEuclid.symm q) = TangleB.turned q := fun q => by
    obtain ⟨p, rfl⟩ := TangleB.tripleOfEuclid.surjective q
    rw [ContinuousLinearEquiv.symm_apply_apply]
    ext j
    fin_cases j <;> simp [Φ, TangleB.turned, TangleB.tripleOfEuclid_apply]
  refine ⟨Equiv.refl (Fin c), CapMoves.rotate (-(π / 2)), fun _ => .id, fun (i : Fin c) t => ?_,
    fun (i : Fin c) => ?_⟩
  · rw [hψ, hc]
    exact (himg _).trans (TangleB.drawnLink_curve T.toTangleB i t).symm
  · have h := areFramingsHomotopic_vertical (Link.isShadowImmersed himm i)
    have hvec : (fun t => fderiv ℝ ((CapMoves.rotate (-(π / 2))).toFun 1) (F.curve i t)
        (F.framing i t)) = fun _ => !₂[(0 : ℝ), 0, 1] := funext fun t => by
      rw [hψ, ContinuousLinearMap.fderiv]
      show Φ (TangleB.tripleOfEuclid.symm (T.circleFrame i (2 * π * t / (2 * π)))) = _
      rw [hb.2, himg]
      simp [TangleB.turned]
    show AreFramingsHomotopic (fun t => (TangleB.drawnLink T.toTangleB).curve i t) _
      (fun t => blackboardField ((TangleB.drawnLink T.toTangleB).curve i) t)
    rw [hvec]
    exact h

/-- **A drawn word is a diagram of the framed link of its closed curves.** -/
theorem representsFramed_of_isMorseWord (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hd : UnorientedWord.CupsReachCrossings (d.slices.map (·.forgetDirections)))
    {T : FramedTangleB 0 c} (hb : T.IsBlackboard)
    (hW : T.toTangleB.IsMorseWord (d.slices.map slabOfSlice)) :
    d.linkDiagram.RepresentsFramed
      (T.circleFramedLink.mapLinear TangleB.tripleOfEuclid.symm).toPeriodOneFramed := by
  set U := T.toTangleB with hU
  have hbot : U.botWord = [] := TangleB.faceWord_of_no_arcs _ false
  have htop : U.topWord = [] := TangleB.faceWord_of_no_arcs _ true
  obtain ⟨js₀, hjs₀⟩ := (hbot ▸ hW.isLevelWord_botWord :
    U.IsLevelWord 0 U.width 0 []).exists_isLevelList
  obtain ⟨js₁, hjs₁⟩ := (htop ▸ hW.isLevelWord_topWord :
    U.IsLevelWord 0 U.width U.height []).exists_isLevelList
  obtain rfl : js₀ = [] := List.eq_nil_of_length_eq_zero hjs₀.length_eq
  obtain rfl : js₁ = [] := List.eq_nil_of_length_eq_zero hjs₁.length_eq
  have himm : ∀ i t, deriv ((TangleB.drawnLink U).shadow i) t ≠ 0 := fun (i : Fin c) t => by
    rw [TangleB.deriv_drawnLink_shadow]
    exact hW.proj_ne_zero (j := (U.circle i t, deriv (U.circle i) t)) (Or.inr ⟨i, t, rfl⟩)
  suffices hP : d.linkDiagram.IsProjectionOf (TangleB.drawnLink U) from
    ⟨_, hP, (isIsotopic_blackboard_drawnLink T hb hP.1.immersed).symm⟩
  rcases eq_or_ne d.slices [] with he | hne
  · have h0 : c = 0 := Kontsevich.ParenthesizedDiagram.eq_zero_of_isMorseWord_nil
      (T := U) (by simpa [he] using hW)
    refine Traced.isProjectionOf (X := []) d (he ▸ Traced.nil []) himm List.nodup_nil ?_ ?_ <;>
      exact fun (i : Fin c) => (h0 ▸ i).elim0
  obtain ⟨X, hT, hnd, -, hcov, hsep⟩ := TangleB.exists_traced d.slices hne d.isPath
    U.height_pos.le le_rfl le_rfl hW hjs₀ hjs₁
  have hmem : ∀ (i : Fin c) u, U.circleHeight i u ∈ Icc 0 U.height := fun i u =>
    ⟨(U.circle_mem_openBox i u).2.2.2.2.1.le, (U.circle_mem_openBox i u).2.2.2.2.2.le⟩
  refine Traced.isProjectionOf d hT himm hnd (fun (i : Fin c) u hdp => ?_) fun (i : Fin c) => ?_
  · obtain ⟨p, hp, h⟩ := hcov i u (hmem i u) hdp
    rw [← TangleB.drawnLink_curve] at h
    exact ⟨p, hp, h⟩
  · obtain ⟨u, u', hu, hu', hlt⟩ := exists_two_critical hW i
    obtain ⟨v₁, v₂, R, X₁, X₂, hv, h₁, h₂, w, hw⟩ :=
      hsep i u u' hu hu' (hmem i u).1 hlt (hmem i u').2
    refine Traced.hasDoublePoint h₁ h₂ (by simp [TangleB.levelPoints]) (hv ▸ hd) _ hw i w ?_
    exact TangleB.drawnLink_curve U i w

end Lyubashenko
