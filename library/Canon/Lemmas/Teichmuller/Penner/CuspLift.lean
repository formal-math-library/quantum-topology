/-
A homeomorphism of a punctured surface isotopic to the identity lifts to a map keeping the cusps.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspIsotopy
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds

/-!
# Lifts of homeomorphisms isotopic to the identity

* `Teichmuller.IsUniformization.exists_lift_of_isotopicB`: such a homeomorphism of the punctured
  surface has a lift that commutes with the group and keeps every cusp coordinate.
* `Teichmuller.exists_nhds_of_isotopicB`: it fixes every puncture.
-/

open UpperHalfPlane Topology Set Filter unitInterval
open scoped MatrixGroups

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)}
  {p : ℍ → S} {ι : S → Sbar} {g n : ℕ}

/-- A homeomorphism isotopic to the identity is the end of a family of homeomorphisms that starts
at the identity. -/
theorem exists_family_of_isotopicB {h : S ≃ₜ S} (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ f : I → S ≃ₜ S, Continuous (fun x : I × S => f x.1 x.2) ∧ (∀ x, f 0 x = x) ∧
      ∀ x, f 1 x = h x := by
  obtain ⟨F⟩ := hh
  refine ⟨fun t => (F.prop' (symm t)).homeomorph _, ?_, fun x => ?_, fun x => ?_⟩
  · exact F.continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)
  · simp
  · simp

/-- A homeomorphism isotopic to the identity carries the points near a puncture to points near
it. -/
theorem exists_nhds_of_isotopicB (hι : Surface.IsPuncturedSurface ι g n) {h : S ≃ₜ S}
    (hh : h.IsotopicB (Homeomorph.refl S)) {v : Sbar} (hv : v ∉ range ι) {N : Set Sbar}
    (hN : N ∈ 𝓝 v) : ∃ V ∈ 𝓝 v, ∀ x : S, ι x ∈ V → ι (h x) ∈ N := by
  obtain ⟨f, hfc, hf0, hf1⟩ := exists_family_of_isotopicB hh
  obtain ⟨V, hV, hVN⟩ := exists_nhds_isotopy_mem hι f hfc hf0 hv hN
  exact ⟨V, hV, fun x hx => hf1 x ▸ hVN 1 x hx⟩

/-- **The lift that keeps the cusps.** A homeomorphism of a punctured surface isotopic to the
identity has a lift that commutes with the group and carries high points of every cusp coordinate
to high points of the same coordinate. -/
theorem IsUniformization.exists_lift_of_isotopicB (hp : IsUniformization Δ p)
    (hι : Surface.IsPuncturedSurface ι g n) {h : S ≃ₜ S}
    (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ F : C(ℍ, ℍ), (∀ u, p (F u) = h (p u)) ∧ (∀ γ ∈ Δ, ∀ u, F (γ • u) = γ • F u) ∧
      ∀ v ∉ range ι, ∀ c : SL(2, ℝ), IsCuspChart Δ (ι ∘ p) v c →
        ∀ Y : ℝ, ∃ Y' : ℝ, ∀ u ∈ cuspHoroball c Y', F u ∈ cuspHoroball c Y := by
  obtain ⟨f, hfc, hf0, hf1⟩ := exists_family_of_isotopicB hh
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  let ρ : C(I × ℍ, S) := ⟨fun x => f x.1 (p x.2),
    hfc.comp (continuous_fst.prodMk (hp.2.1.continuous.comp continuous_snd))⟩
  have hρ0 : ∀ u, ρ (0, u) = p (ContinuousMap.id ℍ u) := fun u => hf0 (p u)
  set H := cov.liftHomotopy ρ (ContinuousMap.id ℍ) hρ0
  have hlift : ∀ t u, p (H (t, u)) = f t (p u) :=
    fun t u => congrFun (cov.liftHomotopy_lifts _ _ hρ0) (t, u)
  have hH0 : ∀ u, H (0, u) = u := fun u => cov.liftHomotopy_zero _ _ hρ0 u
  refine ⟨H.comp ((ContinuousMap.const ℍ 1).prodMk (ContinuousMap.id ℍ)),
    fun u => (hlift 1 u).trans (hf1 _), fun γ hγ u => ?_, fun v hv c hc Y => ?_⟩
  · have hcomm : (fun x : I × ℍ => H (x.1, γ • x.2)) = fun x => γ • H x := by
      refine cov.eq_of_comp_eq
        (H.continuous.comp (continuous_fst.prodMk ((continuous_const_smul γ).comp continuous_snd)))
        ((continuous_const_smul γ).comp H.continuous) (funext fun x => ?_) (0, u) ?_
      · simp only [Function.comp_apply]
        rw [hlift, hp.apply_smul hγ, hp.apply_smul hγ, ← hlift]
      · rw [hH0, hH0]
    exact congrFun hcomm (1, u)
  · have hnear : ∀ N ∈ 𝓝 v, ∃ V ∈ 𝓝 v, ∀ t u, (ι ∘ p) u ∈ V → (ι ∘ p) (H (t, u)) ∈ N := by
      intro N hN
      obtain ⟨V, hV, hVN⟩ := exists_nhds_isotopy_mem hι f hfc hf0 hv hN
      refine ⟨V, hV, fun t u hu => ?_⟩
      rw [Function.comp_apply, hlift]
      exact hVN t _ hu
    obtain ⟨Y', hY'⟩ := hc.exists_forall_lift_mem_horoball (comp_ne_of_notMem_range hv)
      (hp.exists_smul_of_comp_eq hι.2.1.injective) H.continuous hnear hH0 Y
    exact ⟨Y', fun u hu => hY' 1 u hu⟩

end Teichmuller
