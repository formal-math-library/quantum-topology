/-
Canonical systems of orientations on triples that pass through the basepoint.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BasedTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple

/-!
# Canonical systems on triples through the basepoint

A diffeomorphism carries a diagram to one with the same surface and circles, so a canonical system
of orientations stays canonical for the carried class of fields.  An isotopy that moves a triple
of the turned two-handle to the basepoint keeps all classes.  So both diagrams of the moved triple
have canonical systems if those of the triple have.

## Main results

* `RefinedNotions.OpenBookClass.isCanonicalOrientation_pushforwardDiagram`: carried diagrams.
* `RefinedNotions.OpenBookClass.exists_basedTriple`: the moved triple.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed IsDualCore)
open FurtherProofs.FloerNaturality (markedMulti)

noncomputable section

namespace RefinedNotions.OpenBookClass

section Pushforward

variable {Y Y' : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y']
  [T2Space Y'] [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

/-- A canonical system of a diagram is canonical on the carried diagram for the carried class. -/
theorem isCanonicalOrientation_pushforwardDiagram {D : AnalyticDiagram o} {or : D.Orientations}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (h : D.IsCanonicalOrientation or s) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : IsCarriedBy Φ s s') : (pushforwardDiagram D Φ hΦ).IsCanonicalOrientation or s' := by
  have e := spinGenerators_pushforwardDiagram D Φ hΦ hs
  exact ⟨isAdmissibleFor_pushforwardDiagram h.1 Φ hΦ hs, e ▸ h.2⟩

/-- The bodies and the inclusion of a diagram can be replaced by equal ones. -/
theorem exists_isCanonicalOrientation_mk {D : AnalyticDiagram o}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hD : ∃ or, D.IsCanonicalOrientation or s) {A B : Set Y}
    {ι : D.Surface → Y} (hA : A = D.lowerBody) (hB : B = D.upperBody) (hι : ι = D.inclusion) (h) :
    ∃ or, ({ D with lowerBody := A, upperBody := B, inclusion := ι, isDiagram := h } :
      AnalyticDiagram o).IsCanonicalOrientation or s := by
  subst hA hB hι
  exact hD

end Pushforward

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- **Canonical systems through the basepoint**: if both diagrams of a triple of the turned
two-handle have canonical systems for given classes, so have those of a triple that passes through
the basepoint with the same circles. -/
theorem exists_basedTriple (hb : X.basepoint ∉ T.closedTube) (hD : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hK : IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0)))
    {s₀ : X₀.SpinClass} {s : X.SpinClass}
    (H : ∀ {Y} (hY : IsGeneric D Y) (Δ : MultiAnalyticData (markedMulti D Y)),
      (∃ or, (surgeredDiagram hD hU hY Δ).IsCanonicalOrientation or s₀) ∧
        ∃ or, (baseDiagram hD hX hY Δ).IsCanonicalOrientation or s) :
    ∃ (U' : Set X₀.carrier) (e' : D.Surface → X₀.carrier) (hD' : IsTurnedTriple E D U' e')
      (hU' : MOV.IsSide (M := (reversed X₀).toClosed) U')
      (hX' : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U')),
      IsDualCore (E.toBase '' U')ᶜ (fun i => E.toBase ∘ e' ∘ D.curve 2 i) (range (K 0)) ∧
      (∀ m, e' (D.w m) = X₀.basepoint) ∧
      ∀ {Y} (hY : IsGeneric D Y) (Δ : MultiAnalyticData (markedMulti D Y)),
        (∃ or, (surgeredDiagram hD' hU' hY Δ).IsCanonicalOrientation or s₀) ∧
          ∃ or, (baseDiagram hD' hX' hY Δ).IsCanonicalOrientation or s := by
  obtain ⟨Φ, hΦ, h0, hD', hU', hX', hK', hx, G, hG, hG0, hbase, himg⟩ :=
    exists_isTurnedTriple_image hb hD hU hX hK (D.w (Fin.cast hD.one.symm 0))
  have : Subsingleton (Fin D.k) := by rw [hD.one]; infer_instance
  refine ⟨Φ 1 '' U, Φ 1 ∘ e, hD', hU', hX', hK', fun m => ?_, fun {Y} hY Δ => ⟨?_, ?_⟩⟩
  · rw [Subsingleton.elim m (Fin.cast hD.one.symm 0)]
    exact hx
  · have h1 := (-X₀.orientation).preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext h0) 1
    exact exists_isCanonicalOrientation_mk (D := pushforwardDiagram (surgeredDiagram hD hU hY Δ)
      (Φ 1) h1) ((H hY Δ).1.imp fun _ h => isCanonicalOrientation_pushforwardDiagram h _ h1
        (isCarriedBy_of_family hΦ (isCarriedBy_self_of_forall_eq h0 s₀)))
      ((Φ 1).toHomeomorph.image_closure U).symm (image_compl_eq (Φ 1).bijective).symm rfl
      (surgeredDiagram hD' hU' hY Δ).isDiagram
  · have h1 := (-X.orientation).preserves_of_diffeomorph_family G hG (Diffeomorph.ext hG0) 1
    exact exists_isCanonicalOrientation_mk (D := pushforwardDiagram (baseDiagram hD hX hY Δ)
      (G 1) h1) ((H hY Δ).2.imp fun _ h => isCanonicalOrientation_pushforwardDiagram h _ h1
        (isCarriedBy_of_family hG (isCarriedBy_self_of_forall_eq hG0 s)))
      ((congrArg closure himg).trans ((G 1).toHomeomorph.image_closure _).symm)
      ((congrArg compl himg).trans (image_compl_eq (G 1).bijective).symm)
      (funext fun y => hbase _) (baseDiagram hD' hX' hY Δ).isDiagram

end RefinedNotions.OpenBookClass

end
