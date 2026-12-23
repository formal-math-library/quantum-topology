/-
Freely homotopic simple closed curves of a closed surface are carried to each other by isotopies.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Surface.CutSystem.Action.Proofs.Homotopic

/-!
# Homotopic curves and ambient isotopy

On a closed surface of some genus, two simple closed curves with freely homotopic parameters, one
of them not null homotopic, are carried to each other by an isotopy of the surface. Both are
smoothed by ambient isotopies, and homotopic smooth curves are ambient isotopic.

## Main results

* `Surface.exists_family_of_loopHomotopic`
-/

open Set Function Topology FurtherProofs
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- **Homotopic simple closed curves of a closed surface are ambient isotopic.** -/
theorem exists_family_of_loopHomotopic {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {γ γ' : ℝ → S} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) (hγ' : Continuous γ') (hγ'p : Periodic γ' 1)
    (hγ'i : ∀ s t, γ' s = γ' t → ∃ m : ℤ, t = s + m)
    (hnull : ∀ x, ¬LoopHomotopic γ fun _ => x) (hH : LoopHomotopic γ γ') :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' range γ = range γ' := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  have : CompactSpace S := hS.compactSpace
  have : CompactSpace (standard g) := e.compactSpace
  -- a smooth parameter, with the isotopy onto it
  have hsmooth : ∀ {δ : ℝ → S}, Continuous δ → Periodic δ 1 →
      (∀ s t, δ s = δ t → ∃ m : ℤ, t = s + m) →
      ∃ (x : Canon.SimpleClosedCurve (𝓡 2) (standard g)) (ε : ℝ) (F : I → standard g ≃ₜ standard g),
        (ε = 1 ∨ ε = -1) ∧ Continuous (fun p : I × standard g => F p.1 p.2) ∧
        F 0 = Homeomorph.refl _ ∧ F 1 '' range (e ∘ δ) = x.range ∧
        LoopHomotopic (e ∘ δ) fun t => x.toFun (ε * t) := by
    intro δ hδ hδp hδi
    have hC := isSimpleClosedCurve_range_of_periodic (e.continuous.comp hδ) (hδp.comp e)
      fun s t h => hδi s t (e.injective h)
    obtain ⟨x, F, hF, h0, -, h1⟩ := exists_isotopy_image_eq_smooth isClosed_empty hC
      (disjoint_empty _)
    obtain ⟨ε, hε, hh⟩ := exists_sign_loopHomotopic x.contMDiff_toFun.continuous x.periodic
      x.injective_mod (δ := F 1 ∘ e ∘ δ) ((F 1).continuous.comp (e.continuous.comp hδ))
      ((hδp.comp e).comp (F 1)) (fun s t h => hδi s t (e.injective ((F 1).injective h)))
      (by rw [range_comp, h1]; rfl)
    refine ⟨x, ε, F, hε, hF, h0, h1, LoopHomotopic.trans ?_ hh⟩
    exact ⟨fun p => F (projIcc (0 : ℝ) 1 zero_le_one p.1) (e (δ p.2)),
      hF.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
        (e.continuous.comp (hδ.comp continuous_snd))),
      fun t => by simp [projIcc_left, h0], fun t => by simp [projIcc_right],
      fun u t => congrArg _ (congrArg e (hδp t))⟩
  obtain ⟨x, δ₁, F, hδ₁, hF, hF0, hF1, hxh⟩ := hsmooth hγ hγp hγi
  obtain ⟨y, δ₂, G, hδ₂, hG, hG0, hG1, hyh⟩ := hsmooth hγ' hγ'p hγ'i
  -- the smooth curves over the half-plane
  obtain ⟨W, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin (standardOrientation g)
  have : T2Space W := Φ.toHomeomorph.t2Space
  have : BoundarylessManifold (𝓡∂ 2) W := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hsys : ∀ (z : Canon.SimpleClosedCurve (𝓡 2) (standard g)) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      IsCurveSystem (fun (_ : Fin 1) s => Φ (z.toFun (ε * s))) ∧
        range (fun s => Φ (z.toFun (ε * s))) = Φ '' z.range := fun z ε hε => by
    refine ⟨isCurveSystem_diffeomorph_comp Φ (z := fun _ : Fin 1 => z) (δ := fun _ => ε)
      (fun _ => hε) fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    have h1 := iUnion_range_comp_mul Φ (z := fun _ : Fin 1 => z) (δ := fun _ => ε) fun _ => hε
    rwa [iUnion_const, iUnion_const] at h1
  obtain ⟨-, Ψ, hΨ1, hΨ0, him⟩ := CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o'
    (hsys x δ₁ hδ₁).1 (hsys y δ₂ hδ₂).1 (fun _ p hp => hnull (e.symm (Φ.symm p)) (by
      have h2 := (hp.comp Φ.symm.continuous).comp e.symm.continuous
      have h3 := hxh.comp e.symm.continuous
      simp only [Function.comp_def, Diffeomorph.symm_apply_apply] at h2
      simp only [Function.comp_def, Homeomorph.symm_apply_apply] at h3
      exact h3.trans h2))
    fun _ => ((hxh.symm.trans (hH.comp e.continuous)).trans hyh).comp Φ.continuous
  simp only [iUnion_const, (hsys x δ₁ hδ₁).2, (hsys y δ₂ hδ₂).2] at him
  let K : I → standard g ≃ₜ standard g := fun t => Φ.toHomeomorph.trans
    ((Skein.SurfaceDiagram.timeMap Ψ.toHomeomorph hΨ1 t).trans Φ.toHomeomorph.symm)
  have hK : Continuous fun p : I × standard g => K p.1 p.2 :=
    Φ.toHomeomorph.symm.continuous.comp (continuous_snd.comp (Ψ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (Φ.toHomeomorph.continuous.comp continuous_snd))))
  have hK0 : K 0 = Homeomorph.refl _ := Homeomorph.ext fun p => by
    show Φ.symm (Ψ (((0 : I) : ℝ), Φ p)).2 = p
    rw [Set.Icc.coe_zero, hΨ0, Φ.symm_apply_apply]
  have hK1 : K 1 '' x.range = y.range := by
    rw [show ⇑(K 1) = Φ.symm ∘ (fun p => (Ψ (1, p)).2) ∘ Φ from rfl, image_comp, image_comp,
      him, ← image_comp]
    simp
  have hGs : Continuous fun p : I × standard g => (G p.1).symm p.2 := by
    let E : I × standard g ≃ I × standard g :=
      (Equiv.refl I).prodShear fun t => (G t).toEquiv
    have hc : Continuous E := continuous_fst.prodMk hG
    exact continuous_snd.comp (hc.continuous_symm_of_equiv_compact_to_t2)
  refine ⟨fun t => (e.trans (((F t).trans (K t)).trans (G t).symm)).trans e.symm, ?_, ?_, ?_⟩
  · exact e.symm.continuous.comp (hGs.comp (continuous_fst.prodMk (hK.comp (continuous_fst.prodMk
      (hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))))))
  · refine Homeomorph.ext fun p => ?_
    simp [hF0, hK0, hG0]
  · rw [show ⇑((e.trans (((F 1).trans (K 1)).trans (G 1).symm)).trans e.symm) =
      e.symm ∘ (G 1).symm ∘ K 1 ∘ F 1 ∘ e from rfl, image_comp, image_comp, image_comp, image_comp,
      ← range_comp e γ, hF1, hK1, ← hG1, range_comp e γ']
    simp [image_image]

end Surface
