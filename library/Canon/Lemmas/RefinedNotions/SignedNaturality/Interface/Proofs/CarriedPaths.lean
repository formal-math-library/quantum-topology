/-
Paths of families of circles that a diffeomorphism carries to each other.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SurfaceTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CopiedVertices

/-!
# Carried paths

A diffeomorphism between the surfaces of two diagrams carries each path for the images of some
circles back to a path for the circles.  The carried paths are the same, or paths over biholomorphic
surfaces.

## Main results

* `RefinedNotions.SignedNaturality.isCarried_datum`: the same path for the circles and their images.
* `RefinedNotions.SignedNaturality.exists_isCarried_of_mdifferentiable`: paths over biholomorphic
  surfaces.
* `RefinedNotions.SignedNaturality.IsCarried.exists_isCarried`: paths for other circles.
* `RefinedNotions.SignedNaturality.AgreeOn.of_areEquivalentFamilies`: related circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {P Q R : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  {Ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R.Surface}

/-- The images of the images of some circles. -/
private theorem range_range_comp {k l : ℕ} {a : Fin k → Circle → P.Surface}
    {b : Fin l → Circle → Q.Surface} (h : (range fun i => range (Φ ∘ a i)) = range (range ∘ b)) :
    (range fun i => range (Φ.trans Ψ ∘ a i)) = range fun i => range (Ψ ∘ b i) := by
  have e := congrArg (image (image Ψ)) h
  rw [← range_comp, ← range_comp] at e
  refine Eq.trans ?_ (e.trans ?_) <;> refine congrArg range (funext fun i => ?_)
  · exact range_comp Ψ (Φ ∘ a i)
  · exact (range_comp Ψ (b i)).symm

/-- One carried diagram after another. -/
theorem IsCarriedDiagram.trans (h : IsCarriedDiagram P Q Φ) (h' : IsCarriedDiagram Q R Ψ) :
    IsCarriedDiagram P R (Φ.trans Ψ) where
  one := h.one
  one' := h'.one'
  orientation := (markedThrough h.surface h'.surface).isOrientationPreservingOn
  basepoint m m' :=
    have m₁ : Fin Q.k := ⟨0, by rw [h.one']; exact one_pos⟩
    (congrArg Ψ (h.basepoint m m₁)).trans (h'.basepoint m₁ m')
  lower := (range_range_comp h.lower).trans h'.lower
  upper := (range_range_comp h.upper).trans h'.upper

/-- The generators of one carried diagram after another. -/
theorem IsCarriedDiagram.generatorEquiv_trans (h : IsCarriedDiagram P Q Φ)
    (h' : IsCarriedDiagram Q R Ψ) (h'' : IsCarriedDiagram P R (Φ.trans Ψ)) (x : P.Generator) :
    h''.generatorEquiv x = h'.generatorEquiv (h.generatorEquiv x) :=
  h''.carries_iff.1 ((h.carries_iff.2 rfl).comp (h'.carries_iff.2 rfl))

/-- Classes that have the same values on the windings that two families have in common, have the
same values on those for related families. -/
theorem AgreeOn.of_areEquivalentFamilies {κ : H1 P.Surface} {κ' : H1 Q.Surface} {m : Fin P.k}
    {a₀ b₀ a b : CircleFamily P} (h : AgreeOn Φ (circleSpan a₀ ⊓ circleSpan b₀) κ κ')
    (ha : AreEquivalentFamilies (P.w m) a₀ a) (hb : AreEquivalentFamilies (P.w m) b₀ b) :
    AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ' := by
  rwa [circleSpan, circleSpan, ← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies ha,
    ← FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies hb]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {S : TupleSystem P} {S' : TupleSystem Q} {a b c d : CircleFamily P}
  {a' b' c' d' : CircleFamily Q} {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b}
  {hc : IsDiagramFamily P c} {hd : IsDiagramFamily P d} {ha' : IsDiagramFamily Q a'}
  {hb' : IsDiagramFamily Q b'} {hc' : IsDiagramFamily Q c'} {hd' : IsDiagramFamily Q d'}
  {hab : CurveFamily.Crosses a b} {hcd : CurveFamily.Crosses c d}
  {hab' : CurveFamily.Crosses a' b'} {hcd' : CurveFamily.Crosses c' d'}
  {Z : MarkedSurface P.Surface} {Z' : MarkedSurface Q.Surface}

/-- A path for the images of the circles is carried from the same path for the circles. -/
theorem isCarried_datum (D : IsCarriedDiagram (withCircles ha hb hab) (withCircles ha' hb' hab') Φ)
    (hD : ∀ x ∈ {x | x.1 ∈ S a b}, D.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'})
    (hcl : IsClassClosed (withCircles ha hb hab) {x | x.1 ∈ S a b})
    (r' : CirclePath S' ha' hb' hab' Z') : IsCarried Φ (show CirclePath S ha hb hab
      (markedThrough D.surface Z') from D.datum hD r') r' :=
  ⟨D, hD, hcl, .refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl,
    D.intertwinesPaths r'.2.1⟩

/-- **Paths over biholomorphic surfaces.**  Each path over the marked surface `Z'` for the images of
some circles is carried from a path for these circles over every surface that is biholomorphic to
`Z'`. -/
theorem exists_isCarried_of_mdifferentiable {κ : Z.Carrier ≃ₜ Z'.Carrier}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Z'.map (Φ p))
    (D : IsCarriedDiagram (withCircles ha hb hab) (withCircles ha' hb' hab') Φ)
    (hD : ∀ x ∈ {x | x.1 ∈ S a b}, D.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'})
    (hcl : IsClassClosed (withCircles ha hb hab) {x | x.1 ∈ S a b})
    (r' : CirclePath S' ha' hb' hab' Z') : ∃ r : CirclePath S ha hb hab Z, IsCarried Φ r r' := by
  let W : MarkedSurface P.Surface := markedThrough D.surface Z'
  let σ : W.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z.Carrier :=
    ⟨κ.symm.toEquiv, (Transport.contMDiff_omega hκ.2).of_le le_top,
      (Transport.contMDiff_omega hκ.1).of_le le_top⟩
  have H : IsCopy (Z := W) (Z' := Z) (castPath (S := Z'.Carrier) D.d_eq r'.2.1)
      (NearlySymmetricTransport.transport (ModuliTransport.realDiffeomorph
        (Transport.symMap (d := P.d) σ)) (castPath (S := Z'.Carrier) D.d_eq r'.2.1)) :=
    ⟨σ, fun p => κ.symm_apply_eq.2 (hm p).symm, fun s _ x v =>
      NearlySymmetricTransport.intertwines_transport _ _ s x v⟩
  obtain ⟨r, hr⟩ := H.exists_pathDatum (D := withCircles ha hb hab) (D.datum hD r')
  refine ⟨r, D, hD, hcl, (copyMap W Z).symm, ⟨hr.holomorphic.2, hr.holomorphic.1⟩,
    fun p => (copyMap W Z).symm_apply_eq.2 (copyMap_map p).symm, ?_⟩
  exact (hr.intertwinesPaths.symm (exists_diffeomorph_carries_of_mdifferentiable hr.holomorphic.1
    hr.holomorphic.2 rfl)).comp (D.intertwinesPaths r'.2.1)
      (exists_diffeomorph_carries_of_mdifferentiable hr.holomorphic.2 hr.holomorphic.1 rfl)
      (exists_diffeomorph_carries_of_mdifferentiable (h := Homeomorph.refl Z'.Carrier)
        mdifferentiable_id mdifferentiable_id D.d_eq)

/-- **Paths for other circles.**  When one path is carried to a path over the marked surface `Z'`,
each path over `Z'` for the images of any circles is carried from a path for these circles. -/
theorem IsCarried.exists_isCarried {r : CirclePath S ha hb hab Z}
    {r' : CirclePath S' ha' hb' hab' Z'} (h : IsCarried Φ r r')
    (D : IsCarriedDiagram (withCircles hc hd hcd) (withCircles hc' hd' hcd') Φ)
    (hD : ∀ x ∈ {x | x.1 ∈ S c d}, D.generatorEquiv x ∈ {x | x.1 ∈ S' c' d'})
    (hcl : IsClassClosed (withCircles hc hd hcd) {x | x.1 ∈ S c d})
    (q' : CirclePath S' hc' hd' hcd' Z') : ∃ q : CirclePath S hc hd hcd Z, IsCarried Φ q q' :=
  have ⟨_, hκ, hm, _⟩ := h.path
  exists_isCarried_of_mdifferentiable hκ hm D hD hcl q'

/-- One carried path after another. -/
theorem IsCarried.trans {S'' : TupleSystem R} {a'' b'' : CircleFamily R}
    {ha'' : IsDiagramFamily R a''} {hb'' : IsDiagramFamily R b''}
    {hab'' : CurveFamily.Crosses a'' b''} {Z'' : MarkedSurface R.Surface}
    {r : CirclePath S ha hb hab Z} {r' : CirclePath S' ha' hb' hab' Z'}
    {r'' : CirclePath S'' ha'' hb'' hab'' Z''} (h : IsCarried Φ r r') (h' : IsCarried Ψ r' r'') :
    IsCarried (Φ.trans Ψ) r r'' where
  diagram := (IsCarriedDiagram.trans h.diagram h'.diagram :)
  mem x hx := by
    rw [IsCarriedDiagram.generatorEquiv_trans h.diagram h'.diagram]
    exact h'.mem _ (h.mem x hx)
  isClassClosed := h.isClassClosed
  path := by
    obtain ⟨κ, hκ, hm, hJ⟩ := h.path
    obtain ⟨κ', hκ', hm', hJ'⟩ := h'.path
    refine ⟨κ.trans κ', ⟨hκ'.1.comp hκ.1, hκ.2.comp hκ'.2⟩,
      fun p => (congrArg κ' (hm p)).trans (hm' _), ?_⟩
    exact hJ.comp hJ' (exists_diffeomorph_carries_of_mdifferentiable hκ.1 hκ.2 h.diagram.d_eq)
      (exists_diffeomorph_carries_of_mdifferentiable hκ'.1 hκ'.2 h'.diagram.d_eq)

end RefinedNotions.SignedNaturality
