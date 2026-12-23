/-
The boundary operator as an endomorphism of the states of bounded order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.LaplacianCommutes
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MasterImage
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.MasterImage

/-!
# `Ω` on states of bounded order with residual fields

The operator `ħ² Δ + Ω` maps states of bounded order to such states, and so does the Laplacian of
the residual fields.  So `Ω` is an endomorphism of the module of these states over the Laurent
series in `ħ`, next to any residual fields.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.mem_boundedOrderStates_boundary`
* `QuantisationTheory.BVBFV.RegularPrimitive.exists_boundaryEndomorphism`: **the endomorphism.**
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  {V : Interaction n P.M ι} (W : ResidualSpace P) (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
  {F F' G G' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- The image under `Ω` as an image under `ħ² Δ + Ω`. -/
theorem isFormalImage_boundary_iff_master :
    IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F F' ↔
      IsFormalImage (W.master V) F
        (F' + (HahnSeries.single 2 1 : LaurentSeries ℂ) • NormalisedMaster.laplacian W F) := by
  have h := isFormalImage_masterOperator_iff_boundary (V := V) W W.propagator F
    (F' + (HahnSeries.single 2 1 : LaurentSeries ℂ) • NormalisedMaster.laplacian W F)
  rw [add_sub_cancel_right] at h
  exact h.symm

include hn in
/-- Images under `Ω` add. -/
theorem isFormalImage_boundary_add
    (hF : IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F F')
    (hG : IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) G G') :
    IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) (F + G) (F' + G') := by
  rw [isFormalImage_boundary_iff_master] at *
  rw [laplacian_add, smul_add, add_add_add_comm]
  exact isFormalImage_add
    (hasCombinations_masterOperator (G := W.gaugeData) _ hn P.isClopen_aPart) hF hG

variable [DecidableEq ι] (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
  (hhidden : HiddenFacesVanish V W.gaugeData)

include hn hcme hV hhidden h3

/-- **Images of states of bounded order under `Ω` are states of bounded order.** -/
theorem mem_boundedOrderStates_boundary
    (hF : F ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (h : IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F F') :
    F' ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation := by
  have hm := mem_boundedOrderStates_master W hn hcme hV hhidden h3 hF
    ((isFormalImage_boundary_iff_master W).1 h)
  simpa using Submodule.sub_mem _ hm (Submodule.smul_mem _ (HahnSeries.single 2 1 : LaurentSeries ℂ)
    (laplacian_mem_boundedOrderStates W hF))

/-- **`Ω` is an endomorphism of the states of bounded order**, next to any residual fields. -/
theorem exists_boundaryEndomorphism (hwords : HasBoundedWords V W.gaugeData) :
    ∃ Ω : Module.End (LaurentSeries ℂ)
        (boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation),
      ∀ F, IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F.1 (Ω F).1 := by
  have hex : ∀ F : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
      ∃ F', IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F.1 F' := by
    rintro ⟨F, ⟨hF, -, -⟩, c, hc⟩
    obtain ⟨F', h⟩ := exists_isFormalImage_masterOperator (G := W.gaugeData) (V := V)
      P.boundaryOrientation hn h3 hF hc
    exact ⟨_, (isFormalImage_masterOperator_iff_boundary W W.propagator F F').1 h⟩
  choose L hL using hex
  have huniq : ∀ {F G₁ G₂ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point →
        LaurentSeries ℂ},
      IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F G₁ →
      IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) F G₂ → G₁ = G₂ :=
    fun h₁ h₂ => funext fun l => HahnSeries.ext (funext fun e => (h₁ l e).2.trans (h₂ l e).2.symm)
  have hsmul : ∀ (κ : LaurentSeries ℂ)
      (F : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation),
      IsFormalImage (boundaryOperator V W.gaugeData P.boundaryOrientation) (κ • F.1) (κ • L F) :=
    fun κ F => by
      rw [isFormalImage_boundary_iff_master, laplacian_smul, smul_comm, ← smul_add]
      exact isFormalImage_masterOperator_series_smul W W.propagator hn h3 hwords F.2
        ((isFormalImage_boundary_iff_master W).1 (hL F)) κ
  exact ⟨{  toFun := fun F => ⟨L F, mem_boundedOrderStates_boundary W hn h3 hcme hV hhidden F.2
              (hL F)⟩
            map_add' := fun F G => Subtype.ext (huniq (hL (F + G))
              (isFormalImage_boundary_add W hn (hL F) (hL G)))
            map_smul' := fun κ F => Subtype.ext (huniq (hL (κ • F)) (hsmul κ F)) }, hL⟩

end QuantisationTheory.BVBFV.RegularPrimitive

end
