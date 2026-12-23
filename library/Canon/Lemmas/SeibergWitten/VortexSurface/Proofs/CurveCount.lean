/-
The currents of index one count trajectories for data near those of a contact form.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPathExists
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.FlatCount
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.VortexFamily

/-!
# Counting trajectories by currents near a contact form

The contact form is changed in thin tubes around the short closed orbits so that it becomes flat
there. Then the currents of index one count the trajectories for large perturbations.

## Main result

* `SeibergWitten.VortexSurface.exists_isCurveCount`
-/

open EmbeddedContact EmbeddedContact.Flat Filter FarFloer.Taubes Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}
  {s₀ t : Manifold.VectorFieldClass (𝓡 3) Y} {A : Type*} [CommRing A]

/-- **The currents of index one count trajectories** for thin changes of the contact form. -/
theorem exists_isCurveCount {d : FarFloer.Taubes.OrientationData α J} (hA : HasLineCounts o d Γ A)
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
    (hJ : IsRegularStructure α J) (hs₀ : Manifold3.IsContactSpinClass o α s₀)
    (ht : SmoothEulerStructure.IsTranslate Γ s₀ t) (hP : IsReebPath P o α v)
    (hPJ : leftMul (P.isLocalFrameOn 0) v = complexStructure α J)
    (hPt : (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞)) {L : ℝ}
    (hL : Generator α Γ → ∃ m : Generator α Γ, action α m.1 ≤ L) :
    ∃ (n : ℕ) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → Y) (H : Fin n → ℝ × ℂ → ℝ) (k g : Y → ℍ[ℝ])
      (C : ℝ), (∀ i, 0 < T i) ∧ (∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      IsUnitHomotopic k ∧ IsUnitHomotopic g ∧
      (∀ i t, turnedFrame k (P.frame 0) 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame k (P.frame 0) 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame k (P.frame 0) 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (P' : DataPath Y)
        (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v' : Y → Fin 3 → ℝ) (c' : ℝ),
        IsReebPath P' o α' v' ∧ IsZeroEnergy P' α' v' c' ∧ IsThinChange Ψ k g C δ P P' α α' v v' ∧
        ∃ k₀ : Generator α Γ → ℤ, ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
          ∃ (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
            (hq : IsTame (P'.datum r).isLocalFrameOn (P'.datum r).field q),
            (P'.datum r).IsSmallChange δ q ∧
            IsAdmissiblePerturbation (P'.datum r).isLocalFrameOn (P'.datum r).field q ∧
              ∃ (d' : ((P'.datum r).perturb hq).OrientationData) (w : _) (ε : Generator α Γ → Aˣ),
                IsCurveCount (fun m => action α m.1) (fun p m => (integralCount d Γ p m : A)) k₀ L η
                  ((P'.datum r).perturb hq) d' (reebEnergy (Y := Y) P' α' c') w ε := by
  -- a level a little higher, without orbit sets in between
  obtain ⟨L₀, hL₀, hgap⟩ : ∃ L₀ > L, ∀ q, Manifold3.IsOrbitSet α q → action α q ≤ L₀ →
      action α q ≤ L := by
    have h1 : ∀ᶠ x in 𝓝[>] L, ∀ q ∈ {q | Manifold3.IsOrbitSet α q ∧ action α q ≤ L + 1},
        action α q ≤ x → action α q ≤ L :=
      (eventually_all_finite (EmbeddedContact.finite_setOf_action_le hα hn (L + 1))).2 fun q _ => by
        rcases le_or_gt (action α q) L with h | h
        · exact .of_forall fun _ _ => h
        · filter_upwards [Ioo_mem_nhdsGT h] with x hx h'
          exact absurd h' (not_le.2 hx.2)
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT (lt_add_one L))).exists
    exact ⟨x, hx'.1, fun q hq h => hx q ⟨hq, h.trans hx'.2.le⟩ h⟩
  obtain ⟨n, T, ρ, Ψ, H, k, g, C, hT, hΨ, hd, hk, hg, hkΨ, h⟩ := exists_isFlatPath (Γ := Γ)
    (L := L₀) (L₁ := L₀ + 1) hn hJ d hP hPJ hPt (by linarith)
  refine ⟨n, T, ρ, Ψ, H, k, g, C, hT, hΨ, hd, hk, hg, hkΨ, h.mono fun δ hδ => ?_⟩
  obtain ⟨P', α', v', c', S, hP', hc', hth, hP't, ⟨R⟩⟩ := hδ
  have hS (q : Fin n → ℕ) : ∑ i, q i * (S i).period ≠ L₀ := fun h => by
    let γ (i : Fin n) (t : ℝ) : Y := S i (t, 0)
    have h1 : action α (∑ i, Finsupp.single (range (γ i)) (q i)) = L₀ := by
      rw [action_sum, ← h]
      exact Finset.sum_congr rfl fun i _ => action_single hα (hP'.isReebOrbit i) _
    refine absurd (hgap _ (fun D hD => ?_) h1.le) (by rw [h1]; exact not_le.2 hL₀)
    classical
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hD)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
    exact ⟨_, _, hP'.isReebOrbit i, rfl⟩
  obtain ⟨r, h0, hr, g', x, k', hx⟩ := hP'.exists_isVortexFamily (Γ := Γ) hα hc' (lt_add_one L₀)
    (fun m h => hL₀.not_ge (h ▸ hgap _ m.2.1.1 h.le)) hs₀ ht hP't
  obtain ⟨R'⟩ := R.nonempty_shrink h0 hr
  exact ⟨P', α', v', c', hP'.toIsReebPath, hc', hth, (hP'.shrink h0 hr).exists_isCurveCount hA hα
    hn (lt_add_one L₀) hS hc' hx hJ R' hL₀
    (fun m => ⟨fun h => h.trans_lt hL₀, fun h => hgap _ m.2.1.1 h.le⟩) hL⟩

end SeibergWitten.VortexSurface
