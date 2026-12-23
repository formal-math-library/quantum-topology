/-
The page turns of an open book that is changed near its binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TurningFlow
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ControlFields
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.ThinTube

/-!
# Page turns with given values off a tube

An open book may be changed inside a tube about its binding.  The pages of the new open book can be
turned as before off the tube.

## Main results

* `RefinedNotions.OpenBookClass.exists_isTurnedBook_of_eqOn`: the page turn.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

open FurtherProofs.ContactClass Manifold3
open FarFloer.Contact (turningCurve turningVelocity)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The velocity of a page turn is a smooth field.  Along it the angle grows at unit speed, and in
the tube it is the rotation. -/
theorem exists_velocity (h : IsTurnedBook o T ρ H) :
    ∃ Y : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, IsMIntegralCurve (fun s => H s x) Y) ∧
      (∀ i q, ‖q.2‖ ≤ 1 → Y (T i q) = turningVelocity T i q) ∧
      ∀ x ∉ K.carrier, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (Y x)) = Complex.I * ρ x := by
  obtain ⟨Y, hY, hYH⟩ := IsSmoothTurn.exists_velocity (π := ρ) (T := T) (H := H)
    ⟨fun x hx => ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩,
      h.angle_tube, h.contMDiff, h.map_add, h.isPageTurn, h.turn_tube⟩
  have hY0 : ∀ x, (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) 0 (1 : ℝ)) = Y (H 0 x) := fun x =>
    (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) (hYH x 0).mfderiv).trans
      (one_smul ℝ (Y (H 0 x) : EuclideanSpace ℝ (Fin 3)))
  refine ⟨Y, hY, hYH, fun i q hq => ?_, fun x hx => ?_⟩
  · have h1 := hY0 (T i q)
    rw [h.turn_zero] at h1
    rw [← h1, turningVelocity, show turningCurve T i q = fun s => H s (T i q) from
      funext fun s => (h.turn_tube i q hq s).symm]
    rfl
  · have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ (H 0 x) := by
      rw [h.turn_zero]
      exact (h.contMDiffAt_angle x hx).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_apply (0 : ℝ) h1
      ((h.contMDiff_orbit x).mdifferentiable (by simp) 0) (1 : ℝ)
    have hexp : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * ρ x) (Complex.I * ρ x) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const
        (ρ x)
      simpa [Circle.coe_exp] using this
    rw [show ρ ∘ (fun t => H t x) = fun t => (Circle.exp t : ℂ) * ρ x from
      funext fun t => h.angle_turn t hx, mfderiv_eq_fderiv, hexp.hasFDerivAt.fderiv] at h2
    have key : ∀ y, y = x → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ y (Y y)) = Complex.I * ρ x →
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (Y x)) = Complex.I * ρ x := by
      rintro y rfl h
      exact h
    refine key (H 0 x) (h.turn_zero x) ?_
    rw [← hY0 x]
    exact h2.symm.trans (one_smul ℝ (Complex.I * ρ x))

/-- The page turn keeps the open tube. -/
theorem notMem_openTube_turn (h : IsTurnedBook o T ρ H) {x : M} (hx : x ∉ T.openTube) (t : ℝ) :
    H t x ∉ T.openTube := fun hc => hx <| by
  obtain ⟨i, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hc
  rw [mem_ball_zero_iff] at hq
  have h1 := h.turn_tube i q hq.le (-t)
  rw [he, ← h.map_add, neg_add_cancel, h.turn_zero] at h1
  exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by simpa using hq⟩, h1.symm⟩

variable [T2Space M] [CompactSpace M]

/-- **The pages of an open book that is changed in a tube are turned as before off the tube.** -/
theorem exists_isTurnedBook_of_eqOn (h : IsTurnedBook o T ρ H) {C : Set M} (hC : IsCompact C)
    (hCT : C ⊆ T.openTube) (hK : K.carrier ⊆ C) {K' : Knot.Link (𝓡 3) M 1} {ρ' : M → ℂ}
    (hb : IsSupportingOpenBook.IsOpenBook o K' ρ') (hK' : K'.carrier ⊆ C)
    (hρ : ∀ x ∉ C, ρ' x = ρ x) :
    ∃ (T' : Knot.Tube K') (H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), IsTurnedBook o T' ρ' H' ∧
      (∀ i p, T' i p ∈ T.openTube) ∧ ∀ x ∉ T.openTube, ∀ t, H' t x = H t x := by
  have hTo : IsOpen T.openTube := T.isOpen_openTube
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    hC.isClosed (hCT.trans_eq hTo.interior_eq.symm)
  obtain ⟨O, hO, hCO, hOχ⟩ := (eventually_nhdsSet_iff_exists.1
    (hχ1.and (hTo.mem_nhdsSet.2 hCT)))
  -- a thin tube about the new binding with a page turn
  obtain ⟨T', H₀, h₁, hTO⟩ := exists_isTurnedBook hb hO (hK'.trans hCO)
  -- the velocities are mixed
  obtain ⟨Y, hY, hYH, -, hYρ⟩ := exists_velocity h
  obtain ⟨Y', hY', -, hYT', hYρ'⟩ := exists_velocity h₁
  let R : (x : M) → TangentSpace (𝓡 3) x := fun x => χ x • Y' x + (1 - χ x) • Y x
  have hR : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 3) M)) :=
    (χ.contMDiff.smul_section hY').add_section ((contMDiff_const.sub χ.contMDiff).smul_section hY)
  have hRO : ∀ x ∈ O, R x = Y' x := fun x hx => by
    simp only [R]
    rw [(hOχ x hx).1, one_smul, sub_self, zero_smul, add_zero]
  obtain ⟨H', hH', hadd', hturn', htube', hHR⟩ := exists_turningFlow (π := ρ')
    (T := T') hR (fun i q hq => (hRO _ (hTO i q)).trans (hYT' i q hq))
    (fun x hx => (h₁.contMDiffAt_angle x hx).mdifferentiableAt (by simp)) fun x hx => by
      by_cases hxC : x ∈ C
      · rw [hRO x (hCO hxC)]
        exact hYρ' x hx
      · have h1 : ρ' =ᶠ[𝓝 x] ρ := by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy using hρ y hy
        have h2 := hYρ x fun hc => hxC (hK hc)
        have h3 := hYρ' x hx
        rw [← hρ x hxC] at h2
        rw [← h1.mfderiv_eq] at h2
        show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x (χ x • Y' x + (1 - χ x) • Y x) = _
        rw [map_add, map_smul, map_smul]
        refine (congrArg₂ (fun a b : ℂ => χ x • a + (1 - χ x) • b) h3 h2).trans ?_
        rw [← add_smul, add_sub_cancel, one_smul]
  refine ⟨T', H', { h₁ with
    contMDiff := hH'
    map_add := hadd'
    isPageTurn := hturn'
    turn_tube := htube' }, fun i p => (hOχ _ (hTO i p)).2, fun x hx t => ?_⟩
  have h1 : IsMIntegralCurve (fun s => H s x) R := fun r => by
    have h2 : χ (H r x) = 0 := hχ0 _ (notMem_openTube_turn h hx r)
    have h3 : R (H r x) = Y (H r x) := by
      simp only [R]
      rw [h2, zero_smul, sub_zero, one_smul, zero_add]
    rw [h3]
    exact hYH x r
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hR.of_le (by simp)) (hHR x) h1 ((hturn'.2.1 x).trans (h.turn_zero x).symm)) t

end RefinedNotions.OpenBookClass
