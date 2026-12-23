/-
Systems of orientations of diagrams that are carried along tamed paths.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Ratio
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.AgreeingSystems

/-!
# Carried systems of orientations of diagrams

A path that stays among the paths of a system of orientations carries the system to itself.  On a
diagram of positive genus a system for the complex structure alone extends to all nearly symmetric
paths.

## Main results

* `StatementNotions.carriesSigns_of_continuousOn`: a system is carried to itself.
* `StatementNotions.exists_system_of_complexStructure`: the extension.
-/

open scoped Manifold ContDiff
open FarFloer.ContactIndependence FurtherTheory.OrientationSystems FloerAnalysis HeegaardFloer Set
open FloerAnalysis.Orientation HeegaardFloer.ModuliTransport FurtherProofs.ContactClass
open FarFloer.Signs (exists_extension restrictPaths)

noncomputable section

namespace StatementNotions

section Paths

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {Tα Tβ : Set M}
  {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

omit [T2Space M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The identity does not move a representative. -/
theorem pushRep_refl (r : StripRep d M) :
    FarFloer.Sutured.pushRep (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) M ∞) r = r := by
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
  · show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id (r.map p)).comp (r.frame p) = _
    rw [mfderiv_id]
    rfl
  · show (r.coframe p).comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id (r.map p)) = _
    rw [mfderiv_id]
    rfl

omit [T2Space M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The identity intertwines a path with itself. -/
theorem intertwines_refl (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    Intertwines (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) M ∞) J J := fun s m v => by
  show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id m _ =
    J s m (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id m v)
  rw [mfderiv_id]
  rfl

/-- The identity carries a system to itself along a path of its paths. -/
theorem carriesSigns_of_continuousOn (o : CoherentOrientation 𝒥 Tα Tβ)
    (hT : HasTransports 𝒥 Tα Tβ) (hL : ∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ 𝒥)
    (hc : ContinuousOn L (Icc 0 1)) :
    CarriesSigns (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) M ∞) L (L 1) o o := by
  refine carriesSigns_of_end (image_id _) (image_id _) hT hL hc (hL 1 ⟨zero_le_one, le_rfl⟩)
    (intertwines_refl _) fun x y x' y' φ φ' r b hr hr' hb => ?_
  rw [pushRep_refl] at hr' ⊢
  obtain ⟨hx, hy⟩ := points_eq_of_isOver hr hr'
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  obtain rfl := class_eq_of_map_eq hr hr' fun _ _ => rfl
  rfl

end Paths

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {or : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram or}

/-- **A system for the complex structure alone** is, with its signs, the restriction of a system of
the diagram. -/
theorem exists_system_of_complexStructure (hg : 0 < D.genus)
    (q : CoherentOrientation {complexStructurePath D.SymProduct} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) :
    ∃ o : D.Orientations, ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y) r b, r.IsOver φ →
      b.IsFraming (r.operator (complexStructurePath D.SymProduct)) (stripSections _)
        (stripTargets _) (stripForms _) →
      CoherentOrientation.sign o φ (complexStructurePath D.SymProduct) r b =
        q.sign φ (complexStructurePath D.SymProduct) r b := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have := NeZero.mk hd.ne'
  have : CompactSpace D.SymProduct := compactSpace_symmetricProduct (AnalyticBridge.pointed D hd)
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hJ := D.isTamedPath (AnalyticBridge.data D hd).isPath_complexStructurePath
  obtain ⟨p, hp⟩ := exists_extension (hasFlatCharts_of_analyticDiagram D) hF
    (fun J h => (mem_singleton_iff.1 h) ▸ hJ) (fun J₀ h₀ J₁ h₁ => ⟨fun _ => J₀, fun _ _ => h₀,
      continuousOn_const, rfl, h₀.trans h₁.symm⟩) (mem_singleton _) (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε => hasSignRatio_one_of_const F (mem_singleton _) (fun _ _ _ => rfl)
      ⟨w, hw, rfl, hwx⟩ hε) q
  exact ⟨restrictPaths p fun _ h => D.isTamedPath h,
    fun x y φ r b hr hb => hp φ _ r b (mem_singleton _) hr hb⟩

end Diagram

end StatementNotions

end
