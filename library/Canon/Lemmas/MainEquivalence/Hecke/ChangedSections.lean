import Canon.Lemmas.MainEquivalence.Hecke.LoopSections

/-!
# Sections of modified bundles on the disc

Let a bundle have a section on the disc at a moving point.  A modification of it with the class of a
loop has a section on the disc of power series, and on the punctured disc the loop moves this
section to that of the bundle.

## Main results

* `SatakeTheory.MainEquivalence.PointSection.exists_series_of_class`: the section.
* `SatakeTheory.MainEquivalence.PointSection.seriesOff_bandSection_fst`: that of the bundle, in power
  series.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture)
open SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence.PointSection

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {I : Type u} [Fintype I] [Nonempty I]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {P : BunPoint X (hopfGroup k H)}
  {x : testScheme P.algebra ⟶ X} (σ : PointSection P x) {y : I → (testScheme P.algebra ⟶ X)}
  (hy : ∀ i, y i = x) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {A : CommAlgCat.{u} k}

/-- The section of the bundle off the point comes from that on the disc. -/
theorem seriesOff_bandSection_fst (φ : P.algebra →ₐ[k] A) :
    seriesOff hV hs (D := pointDisc (movedPoint x φ)) (isDiscIn_pointDisc fun _ _ => hx trivial) ≫
        σ.bandSection hy φ ≫ P.torsor.pullbackFst (offToBase y φ) =
      puncturedDiscOverMap (CommAlgCat.ofHom φ) ≫ puncturedDiscInclusion k P.algebra ≫
        seriesOn hV hs (D := pointDisc x) (isDiscIn_pointDisc hx) ≫ σ.hom := by
  have hD : IsDiscIn V (pointDisc x) := isDiscIn_pointDisc hx
  have hE : IsDiscIn V (pointDisc (movedPoint x φ)) := isDiscIn_pointDisc fun _ _ => hx trivial
  rw [σ.bandSection_fst hy φ, ← Category.assoc, seriesOff_comp, Category.assoc,
    ← Category.assoc (seriesOn _ _ _), seriesOn_naturality hV hs hD hE, ← Category.assoc,
    ← Category.assoc, ← puncturedDiscOverMap_comp, Category.assoc, Category.assoc]
  rfl

variable [Algebra.FinitePresentation k H] {M : Modification A y P.torsor} {g : LoopGroup k H A}

/-- **A modification with the class of a loop** has a section on the disc of series, which the loop
moves to that of the bundle. -/
theorem exists_series_of_class
    (hc : σ.modificationClass hy hV hs hx M = loopTorsorClass k H A g) :
    ∃ r : discOver k A ⟶ M.source.tot,
      r ≫ M.source.proj = seriesOn hV hs (D := pointDisc (movedPoint x M.map))
        (isDiscIn_pointDisc fun _ _ => hx trivial) ≫ pointDiscι (movedPoint x M.map) ∧
      lift (puncturedDiscInclusion k A ≫ r) (loopSection k H A g⁻¹) ≫ M.source.act =
        seriesOff hV hs (D := pointDisc (movedPoint x M.map))
          (isDiscIn_pointDisc fun _ _ => hx trivial) ≫ σ.bandSection hy M.map ≫ M.off.hom := by
  have hD : IsDiscIn V (pointDisc (movedPoint x M.map)) := isDiscIn_pointDisc fun _ _ => hx trivial
  obtain ⟨τ, hτ⟩ := σ.exists_section_of_class hV hs hy hx hc
  refine ⟨seriesOn hV hs hD ≫ τ.hom, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (discToCurve_eq τ.isDiscToCurve (isDiscToCurve_pointDiscι _))), ?_⟩
  have h : seriesOff hV hs hD ≫ functionsTestHom X (puncture (pointDisc (movedPoint x M.map))) ≫
      τ.hom = puncturedDiscInclusion k A ≫ seriesOn hV hs hD ≫ τ.hom := by
    rw [← Category.assoc, seriesOff_comp, Category.assoc]
  rw [← hτ, comp_lift_assoc]
  exact congrArg₂ (fun a b => lift a b ≫ M.source.act) h.symm (IsIso.hom_inv_id_assoc _ _).symm

end SatakeTheory.MainEquivalence.PointSection

end
