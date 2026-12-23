/-
Glued fields of pieces tangent to the tori of their ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndCoordinates
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ExteriorStep

/-!
# Gluing fields tangent to the tori

Let the fields of all pieces of a cut but one be tangent to all tori of their ends.  Then their
glued field is horizontal on the whole outer halves of the ends of that one piece, which lie in
the other pieces, and where the push of a piece is the identity it is the field of the piece up to
a positive factor.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_gluedField_tangent`: the glued field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder
open Canon (differential)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- The two sides of a seam are read by the flip, in either direction. -/
private theorem IsMatched.sideMap_not_seamFlip (h : C.IsMatched d r) (k : Fin C.numSeams)
    (c : Bool) (y : Fin 3 → ℝ) :
    C.sideMap d (k, c) y = C.sideMap d (k, !c) (seamFlip y) := by
  cases c
  · exact h.sideMap_flip k y
  · exact ((h.sideMap_flip k (seamFlip y)).trans (by rw [seamFlip_seamFlip])).symm

/-- No piece is on both sides of a seam. -/
private theorem IsMatched.side_fst_ne (h : C.IsMatched d r) (k : Fin C.numSeams) (c : Bool) :
    (C.side (k, !c)).1 ≠ (C.side (k, c)).1 := fun he => by
  have h0 : C.sideMap d (k, c) 0 = C.sideMap d (k, !c) 0 := by
    rw [h.sideMap_not_seamFlip k c 0]
    congr 1
    funext j
    fin_cases j <;> simp [seamFlip]
  obtain ⟨q, -, hq⟩ := sideMap_eq_incl_torusEnd (d := d) (k, c) (0 : Fin 3 → ℝ)
  obtain ⟨q', -, hq'⟩ := sideMap_eq_incl_torusEnd (d := d) (k, !c) (0 : Fin 3 → ℝ)
  rw [hq, hq'] at h0
  have key : ∀ σ σ' : Σ a, Fin (P a).numEnds, σ'.1 = σ.1 →
      C.incl σ.1 ((P _).torusEnd σ.2 q) = C.incl σ'.1 ((P _).torusEnd σ'.2 q') → σ = σ' := by
    rintro ⟨a, i⟩ ⟨a', i'⟩ (rfl : a' = a) e
    by_contra hne
    exact disjoint_left.1 ((P a').disjoint_torusEnd fun hi => hne (by subst hi; rfl)) ⟨q, rfl⟩
      ⟨q', ((C.isOpenEmbedding_incl a').injective e).symm⟩
  simpa using congrArg Prod.snd (C.side.injective (key _ _ he h0))

/-- The flip as a linear map. -/
private def flipLinear : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]

private theorem coe_flipLinear : ⇑flipLinear = seamFlip :=
  funext fun v => funext fun j => by fin_cases j <;> simp [flipLinear, seamFlip]

/-- The push in coordinates keeps horizontal vectors. -/
private theorem fderiv_seamLift_of_two (y : Fin 3 → ℝ) {v : Fin 3 → ℝ} (hv : v 2 = 0) :
    fderiv ℝ seamLift y v = v := by
  have hs : HasFDerivAt (fun z : Fin 3 → ℝ => seamPush (z 2) - z 2)
      ((deriv seamPush (y 2) - 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
      y := by
    have hd : HasDerivAt seamPush (deriv seamPush (y 2)) (y 2) :=
      (contDiff_seamPush.differentiable (by simp) (y 2)).hasDerivAt
    refine ((hd.comp_hasFDerivAt (f := fun z : Fin 3 → ℝ => z 2) y
      (hasFDerivAt_apply 2 y)).sub (hasFDerivAt_apply 2 y)).congr_fderiv ?_
    ext z
    simp [sub_mul]
  have h : HasFDerivAt seamLift _ y := (hasFDerivAt_id y).add (hs.smul_const (Pi.single 2 1))
  rw [h.fderiv]
  simp [hv]

namespace Neck

variable {N : C.Neck d}

/-- **Fields tangent to the tori glue to a field** which is horizontal on the ends of the piece
left over and, where the push is the identity, is the field of the piece up to positive
factors. -/
theorem exists_gluedField_tangent [Finite ι] (h : C.IsMatched d r) (a₀ : ι)
    (W : ∀ a, (P a).Field) (hW : ∀ a, IsEndField (d a).isFrame (d a).endField (W a))
    (hWd : ∀ a z, 1 < (d a).exhaustion z →
      direction (d a).isFrame (W a) z = direction (d a).isFrame (d a).endField z)
    (htan : ∀ a, a ≠ a₀ → ∀ i y, ∃ v : Fin 3 → ℝ, v 2 = 0 ∧
      (W a ((P a).endMap i ((d a).endCoord i) y) : E3) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ((P a).endMap i ((d a).endCoord i)) y v) :
    ∃ vs : M.Field, N.IsGluedField W vs ∧
      (∀ x, 0 < (d a₀).exhaustion x → ∀ X : TangentSpace (𝓡 3) x,
        differential (𝓡 3) (𝓡 3) (C.incl a₀) x X = (vs (C.incl a₀ x) : E3) →
          (d a₀).isFrame.coeff 2 x X = 0) ∧
      ∀ a z, (d a).push =ᶠ[𝓝 z] id → ∃ c : ℝ, 0 < c ∧
        (vs (C.incl a z) : E3) = c • (mfderiv (𝓡 3) (𝓡 3) (C.incl a) z (W a z) : E3) := by
  obtain ⟨vs, hvs, hvs0, hvsU, hvsp⟩ := N.exists_gluedField h W hW hWd
  have hv : N.IsGluedField W vs := ⟨hvs, hvs0, hvsU, hvsp, hW, hWd⟩
  let u : M.Field := fun x => ∑ i, direction N.isFrame vs x i • N.frame i x
  -- the glued field on a pushed piece
  have hpush : ∀ a z, ∃ c : ℝ, 0 < c ∧ (vs (C.pushed d a z) : E3) =
      c • (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (W a z) : E3) := fun a z => by
    obtain ⟨c, hc, hcu⟩ := exists_mfderiv_pushed_eq hv (u := u) (fun _ => rfl) a z
    set x := C.pushed d a z
    set K := Real.sqrt (∑ j, N.isFrame.coeff j x (vs x) ^ 2)
    have hK : 0 < K := Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (sum_sq_coeff_ne_zero N.isFrame (hvs0 x)).symm)
    have hu : (vs x : E3) = K • (u x : E3) := by
      conv_lhs => rw [N.isFrame.coeff_sum_eq vs (mem_univ x)]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.smul_sum.symm
      show _ = K • ((K⁻¹ * _) • _)
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
    refine ⟨K / c, div_pos hK hc, ?_⟩
    rw [hu, hcu, smul_smul, div_mul_cancel₀ K hc.ne']
  refine ⟨vs, hv, fun x hx => ?_, fun a z hz => ?_⟩
  · obtain ⟨i, y, hy, rfl⟩ := (d a₀).exists_endMap_eq hx
    suffices H : ∀ σ : Σ a, Fin (P a).numEnds, ∀ s, C.side s = σ → σ.1 = a₀ → ∀ X : E3,
        (mfderiv (𝓡 3) (𝓡 3) (C.incl σ.1) ((P _).endMap σ.2 ((d _).endCoord σ.2) y) X : E3) =
          vs (C.incl σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) y)) →
        (d σ.1).isFrame.coeff 2 ((P _).endMap σ.2 ((d _).endCoord σ.2) y) X = 0 from
      fun X hX => H ⟨a₀, i⟩ _ (C.side.apply_symm_apply _) rfl X hX
    rintro σ ⟨k, c⟩ rfl ha X hX
    set i₁ := (C.side (k, c)).2
    set i₂ := (C.side (k, !c)).2
    set Ψ := (P (C.side (k, c)).1).endMap i₁ ((d _).endCoord i₁) with hΨ
    set Θ := (P (C.side (k, !c)).1).endMap i₂ ((d _).endCoord i₂) with hΘ
    have hflip2 : seamFlip y 2 < 0 := by simpa [seamFlip] using hy
    obtain ⟨t, ht⟩ := exists_seamPush_eq hflip2
    set y' : Fin 3 → ℝ := Function.update (seamFlip y) 2 t
    have hy' : seamLift y' = seamFlip y := funext fun j => by
      by_cases hj : j = 2
      · subst hj
        simp [y', ht]
      · simp [y', seamLift_apply_of_ne _ hj, Function.update_of_ne hj]
    obtain ⟨v, hv2, hvW⟩ := htan _ (fun he => h.side_fst_ne k c (he.trans ha.symm)) i₂ y'
    obtain ⟨c', hc', hcv⟩ := hpush _ (Θ y')
    have hside : C.pushed d (C.side (k, !c)).1 ∘ Θ =
        (C.incl (C.side (k, c)).1 ∘ Ψ) ∘ (flipLinear ∘ seamLift) := funext fun w => by
      show C.pushed d _ (Θ w) = C.sideMap d (k, c) (flipLinear (seamLift w))
      rw [hΘ, C.pushed_endMap, coe_flipLinear, h.sideMap_not_seamFlip k c, seamFlip_seamFlip]
    have hval : flipLinear (seamLift y') = y := by rw [hy', coe_flipLinear, seamFlip_seamFlip]
    have hat : C.pushed d (C.side (k, !c)).1 (Θ y') = C.incl (C.side (k, c)).1 (Ψ y) :=
      (congrFun hside y').trans (congrArg (C.incl _ ∘ Ψ) hval)
    have hΨd : ∀ w, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ w := fun w =>
      (TorusManifold.contMDiff_endMap _ i₁ _).mdifferentiableAt (by simp)
    have hΘd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Θ y' :=
      (TorusManifold.contMDiff_endMap _ i₂ _).mdifferentiableAt (by simp)
    have hld : DifferentiableAt ℝ seamLift y' := by
      have := contDiff_seamPush.differentiable (by simp)
      unfold seamLift
      fun_prop
    have hder : (mfderiv (𝓡 3) (𝓡 3) (C.pushed d (C.side (k, !c)).1) (Θ y')
        (W _ (Θ y')) : E3) = mfderiv (𝓡 3) (𝓡 3) (C.incl (C.side (k, c)).1) (Ψ y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ y (flipLinear v)) := by
      refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (C.pushed d (C.side (k, !c)).1) (Θ y')) hvW).trans ?_
      refine (DFunLike.congr_fun (mfderiv_comp y'
        ((C.isLocalDiffeomorph_pushed d _).mdifferentiable (by simp) _) hΘd).symm v).trans ?_
      have hg : ∀ w, MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.incl (C.side (k, c)).1 ∘ Ψ) w :=
        fun w => ((C.isLocalDiffeomorph_incl _).mdifferentiable (by simp) _).comp w (hΨd w)
      rw [hside, mfderiv_comp y' (hg _) (flipLinear.differentiableAt.comp y' hld).mdifferentiableAt,
        mfderiv_eq_fderiv, fderiv_comp y' flipLinear.differentiableAt hld, flipLinear.fderiv]
      show mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.incl (C.side (k, c)).1 ∘ Ψ)
        (flipLinear (seamLift y')) (flipLinear (fderiv ℝ seamLift y' v)) = _
      rw [fderiv_seamLift_of_two y' hv2, hval, mfderiv_comp y
        ((C.isLocalDiffeomorph_incl _).mdifferentiable (by simp) _) (hΨd y)]
      rfl
    set Y : E3 := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ y (flipLinear v)
    have hXY : X = c' • Y := by
      refine ((C.isLocalDiffeomorph_incl (C.side (k, c)).1 (Ψ y)).mfderivToContinuousLinearEquiv
        (by simp)).injective (hX.trans ?_)
      rw [← hat, hcv, hder]
      exact (map_smul _ _ _).symm
    set e := d (C.side (k, c)).1
    have hflat : ∀ l, e.isFrame.coeff 2 (Ψ y) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ y
        (Pi.single l 1)) = (Pi.single l 1 : Fin 3 → ℝ) 2 := fun l => by
      rw [hΨ, e.mfderiv_endMap i₁ y hy l, flatField, e.isFrame.coeff_sum_smul (mem_univ _)]
      fin_cases l <;> simp [axisTurn]
    rw [hXY]
    refine (map_smul _ _ _).trans (mul_eq_zero_of_right _ ?_)
    show e.isFrame.coeff 2 (Ψ y) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ y (flipLinear v)) = 0
    let D : (Fin 3 → ℝ) →L[ℝ] E3 := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ y
    let κ : E3 →ₗ[ℝ] ℝ := e.isFrame.coeff 2 (Ψ y)
    have hlin : ∀ w : Fin 3 → ℝ, κ (D w) = w 2 := fun w => by
      have hw : w = ∑ l, w l • (Pi.single l 1 : Fin 3 → ℝ) := by
        funext j; fin_cases j <;> simp [Fin.sum_univ_three]
      conv_lhs => rw [hw, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      refine (Finset.sum_congr rfl fun l _ => congrArg (w l * ·) (hflat l)).trans ?_
      simp [Fin.sum_univ_three]
    refine (hlin _).trans ?_
    simp [coe_flipLinear, seamFlip, hv2]
  · obtain ⟨c, hc, hcv⟩ := hpush a z
    have hev : (C.pushed d a : (P a).carrier → M.carrier) =ᶠ[𝓝 z] C.incl a := by
      filter_upwards [hz] with w hw
      exact congrArg (C.incl a) hw
    refine ⟨c, hc, ?_⟩
    rw [← hev.eq_of_nhds, hcv, hev.mfderiv_eq]

end Neck

end SeibergWitten.TorsionSide.TorusCut

end
