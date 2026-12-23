/-
The transport of a system of orientations along tamed structures exists and is unique.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedLinks
import Canon.StatementNotions.SignedPerturbation

/-!
# Transport of systems of orientations

A system of orientations is transported along a path of tamed structures.  On a diagram every
system has a transport, which at the end of the path is unique: it gives every framing one sign.
The transport along the reversed path leads back.

## Main results

* `StatementNotions.IsTransportAlong.reverse`: transport back along the path.
* `StatementNotions.IsTransportAlong.sign_eq`: the transport is unique.
* `StatementNotions.exists_isTransportAlong`: the transport exists.
-/

open scoped Manifold ContDiff
open FloerAnalysis FloerAnalysis.Orientation HeegaardFloer FurtherProofs.ContactClass Set
  SingularInstanton

noncomputable section

namespace StatementNotions

section Tori

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {𝒥 𝒥' 𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {Tα Tβ : Set M} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα Tβ} {o'' : CoherentOrientation 𝒥'' Tα Tβ}

/-- **`StatementNotions.IsTransportAlong` can be undone**: if `o'` is the transport of `o` along a
path of structures, then `o` is the transport of `o'` along the reversed path. -/
theorem IsTransportAlong.reverse (h : IsTransportAlong L o o') :
    IsTransportAlong (fun τ => L (1 - τ)) o' o := by
  have hm : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨h.1.comp (by fun_prop) hm, fun τ hτ => h.2.1 _ (hm τ hτ),
    fun x y φ r b b' σ hr hσ => ?_⟩
  have hσ' := hσ.reverse (U0 := sectionSubmodule d) (T0 := targetSubmodule d) fun τ _ =>
    isLinearMap_operator r _
  simp only [sub_sub_cancel] at hσ'
  have h1 := h.2.2 x y φ r b' b σ hr hσ'
  simp only [sub_zero, sub_self]
  rw [h1, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- **`StatementNotions.IsTransportAlong` determines the orientations** at the end of a path of tamed
structures: two transports of one system give every framing there the same sign. -/
theorem IsTransportAlong.sign_eq [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (L τ)) (h : IsTransportAlong L o o')
    (h' : IsTransportAlong L o o'') {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : M) y}
    {r : StripRep d M} (hr : r.IsOver φ) {b : StripBorder d}
    (hb : b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ (L 1) r b = o''.sign φ (L 1) r b := by
  obtain ⟨c, hc⟩ := (hL 0 ⟨le_rfl, zero_le_one⟩).exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed (r := fun _ => r) hF (fun τ hτ => ⟨hL τ hτ, hr⟩)
    h.1 (isContinuousFamily_const hr) c b
  obtain ⟨σ, rfl⟩ := hσ.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun τ _ => isLinearMap_operator r _) hc hb
  rw [h.2.2 x y φ r c b σ hr hσ, h'.2.2 x y φ r c b σ hr hσ]

end Tori

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {or : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram or}

/-- **`StatementNotions.IsTransportAlong` has a solution**: every system of orientations of a diagram
of positive genus has a transport along a path of tamed structures that starts at a nearly symmetric
one, and any other transport agrees with it at the end of the path. -/
theorem exists_isTransportAlong (hg : 0 < D.genus) (o : D.Orientations)
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (L τ))
    (hc : ContinuousOn L (Icc 0 1))
    (h0 : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric (L 0)) :
    ∃ O : CoherentOrientation {L 1} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      IsTransportAlong L o O ∧
      ∀ (𝒥 : Set D.StructurePath)
        (O' : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))),
        IsTransportAlong L o O' → ∀ (x y : ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)))
          (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) y)
          (r : StripRep _ _) (b : StripBorder _), r.IsOver φ →
          b.IsFraming (r.operator (L 1)) (stripSections _) (stripTargets _) (stripForms _) →
          O'.sign φ (L 1) r b = O.sign φ (L 1) r b := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨p, hp⟩ := exists_tamedExtension (A := AnalyticBridge.data D hd) o
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have h : IsTransportAlong L o (FarFloer.Signs.restrictPaths p fun J hJ =>
      (mem_singleton_iff.1 hJ) ▸ hL 1 ⟨zero_le_one, le_rfl⟩ :
        CoherentOrientation {L 1} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) := by
    refine ⟨hc, fun τ hτ => isFormTamed_of_isTamedPath (hL τ hτ), fun x y φ r b b' σ hr hσ => ?_⟩
    obtain ⟨hb, hb'⟩ := hσ.isFraming σ.ne_zero
    exact (p.sign_transport φ L (fun _ => r) b b' σ (fun τ hτ => ⟨hL τ hτ, hr⟩) hc
      (isContinuousFamily_const hr) hb hb' hσ).trans (congrArg _ (hp φ (L 0) r b h0 hr hb))
  exact ⟨_, h, fun 𝒥 O' hO' x y φ r b hr hb => hO'.sign_eq hF hL h hr hb⟩

end Diagram

end StatementNotions

end
