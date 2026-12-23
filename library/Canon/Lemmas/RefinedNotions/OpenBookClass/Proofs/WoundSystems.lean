/-
Canonical systems of orientations on wound diagrams.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CanonicalOfLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CarriedLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.TwistedSystems
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignChange
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty

/-!
# Canonical systems on diagrams with lines

When the signed twisted discs of a diagram have one line for each system of orientations, a change
of one system by signs makes the variables act trivially on its line, so that it is canonical
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 10).

## Main result

* `RefinedNotions.OpenBookClass.exists_isCanonicalOrientation_of_lines`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration Manifold3
open FloerTheory.TwistedInfinity
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.AnalyticBridge (pointed data)
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {P : PointedDiagram} {D : AnalyticDiagram o}

/-- **A canonical system on a diagram with lines**, for a class of fields that has a generator with
torsion at the basepoint of the diagram `P` with the same circles. -/
theorem exists_isCanonicalOrientation_of_lines (hk : P.k = 1) (hadm : P.IsAdmissible)
    (hd : 0 < D.genus + 1 - 1) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (he : IsOrientationPreservingOn e univ)
    (hl : range (fun i => range (e ∘ P.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (e ∘ P.upper i)) = range (range ∘ D.upper)) {x : P.Generator}
    (hx : IsTorsionAt P x) {y : D.Generator} {r : Fin P.d → P.Surface}
    {hdd : D.genus + 1 - 1 = P.d} (hxr : x.1 = SymmetricProductSpace.mk r)
    (hyr : y.1 = SymmetricProductSpace.mk fun i => e (r (Fin.cast hdd i)))
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hy : y ∈ D.spinGenerators s)
    (hs : D.IsAdmissibleFor .infinity s) {b : ℕ} {p q : Fin b → P.Surface}
    (hp : ∀ i, p i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper))
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper))
    (hpq : ArePeriodicCoordinates (circleSet P.lower) (circleSet P.upper) p q)
    {Δ : AnalyticData P}
    (h : Δ.HoldsForGenericPath (HasLinesAt P (Fin.append p q) (laurentTurns b))) :
    ∃ or : D.Orientations, D.IsCanonicalOrientation or s := by
  obtain ⟨_, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
  obtain ⟨os⟩ : Nonempty (TamedSystem (pointed D hd)) :=
    Orientation.nonempty_coherentOrientation hF fun _ h => h
  have hoff := mem_offCurves_iff e hl hu
  obtain ⟨χ, hχ⟩ := exists_forall_hasOneLine (P' := pointed D hd) hk rfl hadm e he hl hu
    (q := Fin.append p q) (Fin.addCases (fun i => (Fin.append_left p q i).symm ▸ hp i)
      fun i => (Fin.append_right p q i).symm ▸ hq i) _ h hx
    (isImageSet_spinGenerators hk hd e he hl hu hxr hyr hy) (data D hd) os
  let ε (i : Fin b) : ℤˣ := Units.map (χ : Laurent b →* ℤ) (laurentUnit i)
  obtain ⟨os', hos'⟩ := exists_twistedSystem os (p := e ∘ p) (q := e ∘ q)
    (fun i => (hoff _).2 (hp i)) (fun i => (hoff _).2 (hq i)) ε
  obtain ⟨v, hv, hyv⟩ := exists_isTorsionAt_atPoint hk hd e he hl hu hxr hyr hx
  have hT : {J | (data D hd).IsPath J} ⊆ {J | FloerAnalysis.Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
    fun _ h => FarFloer.Signs.isTamedPath_of_isPath h
  have happ : e ∘ Fin.append p q = Fin.append (e ∘ p) (e ∘ q) := funext <| Fin.addCases
    (fun i => (congrArg e (Fin.append_left p q i)).trans (Fin.append_left (e ∘ p) (e ∘ q) i).symm)
    fun i => (congrArg e (Fin.append_right p q i)).trans (Fin.append_right (e ∘ p) (e ∘ q) i).symm
  rw [happ] at hχ
  refine ⟨restrictPaths os' hT, isCanonicalOrientation_of_hasOneLine hd hs hy hv hyv
    (p := e ∘ p) (q := e ∘ q) (fun i => (hoff _).2 (hp i)) (fun i => (hoff _).2 (hq i))
    (Transport.circleSet_eq_image hl ▸ Transport.circleSet_eq_image hu ▸ hpq.image e.toHomeomorph)
    hT (comp_signChange_symm_laurentUnit (χ := χ) (ε := ε) fun _ => rfl)
    (AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
      (AnalyticBridge.holdsForGenericPath_of_data D hd hχ)
      (AnalyticBridge.holdsForGenericPath_isRegular D hd)) fun J ⟨hJ, hr⟩ _ => ?_)⟩
  have hnn (x y : D.Generator) (t : Disc D.lower D.upper J x y) (r)
      (hr' : r ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
      0 ≤ classMultiplicity t.1.1 r := by
    obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := t
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hr.1 hu hr'
      ((isDomain_classMultiplicity φ _ hr' _).2 rfl)
  rw [signedTwistedMatrix_eq_map_signChange (p := e ∘ p) (q := e ∘ q) (ε := ε)
    (fun i => (hoff _).2 (hp i)) (fun i => (hoff _).2 (hq i)) hnn fun x y t => hos' J x y t _ _
      (fun i => (isDomain_classMultiplicity t.1.1 _ ((hoff _).2 (hp i)) _).2 rfl)
      fun i => (isDomain_classMultiplicity t.1.1 _ ((hoff _).2 (hq i)) _).2 rfl]
  exact hJ.map (signChange ε)

end RefinedNotions.OpenBookClass
