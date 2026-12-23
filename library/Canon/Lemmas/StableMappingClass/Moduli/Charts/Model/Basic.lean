/-
The model family near its origin.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelBase
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Continuity
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism

/-!
# The model family near its origin

Two model curves at one parameter are isomorphic, so the model family has the curve itself at the
origin, and its classes depend continuously on the coordinates.

## Main results

* `CoverDiscs.IsModelCurve.exists_nodalIso`, `CoverDiscs.exists_iso_curveFamily_zero`.
* `CoverDiscs.continuousOn_mk_curveFamily`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- Two model curves at one parameter are isomorphic, by their identifications. -/
theorem IsModelCurve.exists_nodalIso {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}
    {D D' : StableNodalCurve g n} {e : F.Carrier w hw ≃ₜ D.carrier}
    {ι : Fin D.nodes ≃ F.keptNode w} {e' : F.Carrier w hw ≃ₜ D'.carrier}
    {ι' : Fin D'.nodes ≃ F.keptNode w} (hD : F.IsModelCurve w hw D e ι)
    (hD' : F.IsModelCurve w hw D' e' ι') :
    ∃ φ, IsNodalIso D D' φ ∧ ∀ x, φ.toEquiv (e x) = e' x := by
  have := F.riemannSurface_carrier w hw
  obtain ⟨a, ha⟩ := exists_biholomorph_of_bijective hD.holomorphic e.isOpenEmbedding e.bijective
  obtain ⟨b, hb⟩ := exists_biholomorph_of_bijective hD'.holomorphic e'.isOpenEmbedding e'.bijective
  have happ : ∀ x, (biholTrans (biholSymm a) b).toEquiv (e x) = e' x := fun x => by
    have : e x = a.toEquiv x := (congrFun ha x).symm
    simp [biholTrans, biholSymm, this, ← hb]
  refine ⟨biholTrans (biholSymm a) b, isNodalIso_of_equiv (ι.trans ι'.symm) (fun k => Or.inl ?_)
    fun i => by rw [hD.mark_eq, happ, hD'.mark_eq], happ⟩
  rw [hD'.node_eq, Equiv.trans_apply, Equiv.apply_symm_apply, hD.node_eq, happ, happ]

variable (F) (hN : ∃ f P r, F.Normalises f P r)

/-- At the origin the family has the curve itself, identified by the base homeomorphism. -/
theorem exists_iso_curveFamily_zero :
    ∃ e, IsNodalIso C (F.curveFamily hN 0) e ∧
      ∀ (h₀ : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw),
        (∀ x, h₀ 0 F.norm_zero_lt x = F.baseHomeomorph.symm x) →
          ∀ x, h₀ (F.familyParam 0) (F.norm_familyParam_lt 0) x = e.toEquiv x := by
  have h0 : F.familyParam 0 = 0 := by
    rw [F.familyParam_eq (by simp)]
    exact map_zero _
  have key : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), w = 0 →
      ∃ e, IsNodalIso C (F.curve w hN hw) e ∧
        ∀ (h₀ : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw),
          (∀ x, h₀ 0 F.norm_zero_lt x = F.baseHomeomorph.symm x) →
            ∀ x, h₀ w hw x = e.toEquiv x := by
    rintro w hw rfl
    obtain ⟨φ, hφ, happ⟩ := F.isModelCurve_base.exists_nodalIso
      (isModelCurve_curve hN hw)
    refine ⟨φ, hφ, fun h₀ hh x => ?_⟩
    have h₁ := happ (F.baseHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply] at h₁
    rw [hh]
    exact h₁.symm
  exact key _ _ h0

/-- The classes of the family depend continuously on the coordinates near the origin. -/
theorem continuousOn_mk_curveFamily :
    ContinuousOn (fun a => StableNodalCurve.Moduli.mk (F.curveFamily hN a))
      {a | ‖F.paramEquiv a‖ < 1 / 8} := by
  intro a ha
  have hopen : IsOpen {a : Fin F.paramDim → ℂ | ‖F.paramEquiv a‖ < 1 / 8} :=
    isOpen_lt (F.paramEquiv.continuous.norm) continuous_const
  refine ContinuousAt.continuousWithinAt ?_
  have h₁ : ContinuousAt (fun b => (⟨F.familyParam b, F.norm_familyParam_lt b⟩ :
      {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8})) a := by
    refine IsInducing.subtypeVal.continuousAt_iff.2
      (F.paramEquiv.continuous.continuousAt.congr ?_)
    filter_upwards [hopen.eventually_mem ha] with b hb
    exact (F.familyParam_eq hb).symm
  exact (continuousAt_mk_curve hN _).comp
    (f := fun b => (⟨F.familyParam b, F.norm_familyParam_lt b⟩ :
      {w : Param F.crit C.nodes n // ‖w‖ < 1 / 8})) h₁

end StableMappingClass.Moduli.CoverDiscs
