/-
Trajectories have signs, and translations in time keep them.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign

/-!
# The sign of a trajectory

If near every point of the switch square of a trajectory some border frames continuously, an
auxiliary pair exists, the glued borders keep their orientations far from the diagonal and any two
auxiliary pairs glue with one orientation, then the trajectory has a sign, and every translate of
it has the same sign.  These are the hypotheses of `existsUnique_isOrbitSign`.

* `FarTopology.InstantonClosed.exists_isTrajectorySign_translate`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {A : ℝ → Form M} {fα fβ : Border (PairPath M) (PairPath M)}

/-- **Every trajectory has a sign and translations keep it**, when its switch square is framed,
auxiliary pairs exist and glue, and all of them give one orientation at the two ends. -/
theorem exists_isTrajectorySign_translate
    (hL : IsLocallyFramed e fun t => hessian P π (A t))
    (haux : ∃ bA c, IsAuxiliaryPair P π bA c A)
    (hglue : ∀ bA c, IsAuxiliaryPair P π bA c A → ∃ R,
      IsGluedFraming e (fun t => hessian P π (A t)) bA fα (switchEarly R) ∧
        IsGluedFraming e (fun t => hessian P π (A t)) c fβ (switchLate R))
    (hrel : ∀ bA c bA' c', IsAuxiliaryPair P π bA c A → IsAuxiliaryPair P π bA' c' A →
      ∀ᶠ T : ℝ in atTop,
        relSign (switchOperator (fun t => hessian P π (A t)) (T, -T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder bA' fα (T, -T)) (gluedBorder bA fα (T, -T)) = 1 ∧
          relSign (switchOperator (fun t => hessian P π (A t)) (-T, T))
            (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
            (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1) :
    ∃ σ, ∀ τ, IsTrajectorySign P π fα fβ (fun t => A (t + τ)) σ := by
  set L := fun t => hessian P π (A t) with hLdef
  -- one unit for every auxiliary pair, at all translations
  have hpair : ∀ bA c, IsAuxiliaryPair P π bA c A → ∃ s : ℤ, IsUnit s ∧ ∃ R, ∀ τ T : ℝ,
      R + |τ| ≤ 2 * T → TransportSign
        (fun r => pathOperator (fun t => L (switchTime T r t + τ))
          fun t => Real.smoothTransition (-switchTime (-T) r t))
        (orientationSections e) (orientationSections e) (evalForms M)
        ((bA.transport (shift (T - τ)) (shift (-(T - τ)))).append
          (fα.transport (shift (-T)) (shift T)))
        ((c.transport (shift (-T - τ)) (shift (T + τ))).append
          (fβ.transport (shift T) (shift (-T)))) s := by
    intro bA c h
    obtain ⟨R, hE, hT⟩ := hglue bA c h
    obtain ⟨s, hsu, hs⟩ := exists_transportSign_switchTime hL hE hT
    exact ⟨s, hsu, R, hs⟩
  obtain ⟨bA, c, h0⟩ := haux
  obtain ⟨σ, hσu, R, hσ⟩ := hpair bA c h0
  -- all pairs give it
  have hall : ∀ bA' c', IsAuxiliaryPair P π bA' c' A → ∀ s : ℤ, (∃ R', ∀ τ T : ℝ,
      R' + |τ| ≤ 2 * T → TransportSign
        (fun r => pathOperator (fun t => L (switchTime T r t + τ))
          fun t => Real.smoothTransition (-switchTime (-T) r t))
        (orientationSections e) (orientationSections e) (evalForms M)
        ((bA'.transport (shift (T - τ)) (shift (-(T - τ)))).append
          (fα.transport (shift (-T)) (shift T)))
        ((c'.transport (shift (-T - τ)) (shift (T + τ))).append
          (fβ.transport (shift T) (shift (-T)))) s) → s = σ := by
    rintro bA' c' h' s ⟨R', hs⟩
    obtain ⟨T, ⟨h1, h2⟩, hTR, hTR'⟩ := ((hrel bA c bA' c' h0 h').and
      ((eventually_ge_atTop (R / 2)).and (eventually_ge_atTop (R' / 2)))).exists
    have k := hσ 0 T (by rw [abs_zero]; linarith)
    have k' := hs 0 T (by rw [abs_zero]; linarith)
    simp only [sub_zero, add_zero] at k k'
    simp only [gluedBorder, switchOperator, neg_neg] at h1 h2
    rw [coe_orientationSubmodule] at h1 h2
    have hop : ∀ r : ℝ, pathOperator (fun t => L (switchTime T r t))
        (fun t => Real.smoothTransition (-switchTime (-T) r t)) =
          pathOperator (fun t => L (t - ((1 - r) * T + r * -T)))
            fun t => Real.smoothTransition (-(t - ((1 - r) * -T + r * T))) := fun r => by
      simp only [switchTime]
      congr 1
      · funext t; congr 1; ring
      · funext t; congr 1; ring
    have e0 := hop 0
    have e1 := hop 1
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at e0 e1
    have f0 := SingularInstanton.isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
    have f1 := SingularInstanton.isFraming_of_relSign_ne_zero (h2.trans_ne one_ne_zero)
    rw [← e0] at h1 f0
    rw [← e1] at h2 f1
    have hch := transportSign_change_ends k f0.2.1 f0.1 f1.1 f1.2.1
    simp only [h1, h2, one_mul, mul_one] at hch
    exact (hch.eq_sign k').symm
  refine ⟨σ, fun τ => ⟨hσu, ?_, fun b' c' h' ρ _ hglued => ?_⟩⟩
  · refine ⟨_, _, isAuxiliaryPair_transport_shift h0 τ, max 0 ((R + |τ|) / 2), fun T hT => ?_⟩
    have k := hσ τ T (by linarith [le_max_right 0 ((R + |τ|) / 2)])
    have hb := transport_shift_shift T (-τ) bA
    have hc := transport_shift_shift (-T) (-τ) c
    simp only [neg_neg, ← sub_eq_add_neg] at hb hc
    rw [hb, hc]
    simpa [show -(-T - τ) = T + τ by ring] using k
  · -- pull the pair back to `A`
    have hp := isAuxiliaryPair_transport_shift h' (-τ)
    simp only [neg_neg, neg_add_cancel_right] at hp
    obtain ⟨s, -, R', hs⟩ := hpair _ _ hp
    obtain ⟨T₀, hT₀⟩ := hglued
    obtain ⟨T, hT, hT'⟩ := ((eventually_ge_atTop T₀).and
      (eventually_ge_atTop ((R' + |τ|) / 2))).exists
    have k := hs τ T (by linarith)
    have hb := transport_shift_shift (T - τ) τ b'
    have hc := transport_shift_shift (-T - τ) τ c'
    simp only [sub_add_cancel, neg_neg] at hb hc
    rw [show T + τ = -(-T - τ) by ring, hb, hc] at k
    rw [← hall _ _ hp s ⟨R', hs⟩]
    exact (hT₀ T hT).eq_sign k

end FarTopology.InstantonClosed

end
