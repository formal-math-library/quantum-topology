import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartConnection

/-!
# Maps of bundles that carry points along connections, on two charts

A connection on a bundle moves points along infinitesimally close points of the curve; over a chart
with a coordinate it moves a point by the values of a derivation. Hence a map of bundles that
intertwines the derivations of two charts that cover the curve carries points along the connections.

## Main results

* `MainEquivalence.pointAlong_comp_of_isOpenPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsSpectral
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst pointAlong
  comp_pointAlong pointAlong_congr)
open BeilinsonDrinfeldGrassmannian (IsOpenPair)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Krichever (exists_isDisplacement_away)
open scoped TensorProduct

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {X : Over (Spec (CommRingCat.of k))}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {A : Type u} [CommRing A] [Algebra k A] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {r : AffineRestriction P (prodChart j R)} {r' : AffineRestriction Q (prodChart j R')}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {φ : r.torsor.A →ₐ[k] r'.torsor.A} {w : Q.tot ⟶ P.tot} {T : Type u} [CommRing T] [Algebra k T]

/-- Maps that intertwine derivations carry displacements to displacements. -/
theorem LanglandsSpectral.IsDisplacement.map (hφ : ∀ a, φ (δ a) = δ' (φ a))
    (hw : algHomEquivSpec φ ≫ r.point = r'.point ≫ w)
    {p x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot} (h : IsDisplacement r' δ' p x) :
    IsDisplacement r δ (p ≫ w) (x ≫ w) := by
  obtain ⟨F, G, e, rfl, rfl, he, hG⟩ := h
  have h1 : ∀ f : r'.torsor.A →ₐ[k] T, algHomEquivSpec (f.comp φ) ≫ r.point =
      (algHomEquivSpec f ≫ r'.point) ≫ w := fun f => by
    rw [algHomEquivSpec_comp_assoc, hw, Category.assoc]
  exact ⟨F.comp φ, G.comp φ, e, h1 F, h1 G, he, fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hG, hφ]⟩

namespace MainEquivalence

variable [IsSeparated X.hom] {c : P.ConnectionAlongFst} {c' : Q.ConnectionAlongFst}

/-- A connection moves a point to its displacements. -/
theorem comp_pointAlong_eq_of_isDisplacement (hc : c.HasDerivation r δ)
    {Y : Over (Spec (CommRingCat.of k))} (l : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y)
    {p : Y ⟶ P.tot} {x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    (h : IsDisplacement r δ (l ≫ p) x)
    (a : Y ⟶ firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
    (hp : p ≫ P.proj = a ≫ firstSnd X ▷ _) (hx : x ≫ P.proj = l ≫ a ≫ firstFst X ▷ _) :
    l ≫ pointAlong c.iso a p hp = x := by
  rw [comp_pointAlong]
  obtain ⟨F, G, e, hF, rfl, he, hG⟩ := h
  refine (pointAlong_congr c.iso _ _ _ rfl hF.symm).trans (hc T F G e he hG _ _ ?_)
  rw [Category.assoc, hx]

variable {f : X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
  {g : firstOver X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶
    firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
  (hf : w ≫ P.proj = Q.proj ≫ f) (hg : g ≫ firstFst X ▷ _ = firstFst X ▷ _ ≫ f)
  (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ (Spec (.of R')).asOver (Spec (.of k)))
  (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) (hp : p ≫ Q.proj = a ≫ firstSnd X ▷ _)
  (hp' : (p ≫ w) ≫ P.proj = (a ≫ g) ≫ firstSnd X ▷ _)

include hf hg in
/-- Maps that intertwine the derivations of a chart carry points along the connections near the
primes of the values over the chart. -/
theorem exists_away_pointAlong_comp [IsOpenImmersion j.left] [Algebra (Polynomial k) A]
    [IsScalarTower k (Polynomial k) A] [Algebra.FormallyEtale (Polynomial k) A]
    {D : Derivation k A A} (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation R' D) δ') (hc : c.HasDerivation r δ)
    (hc' : c'.HasDerivation r' δ') (hφ : ∀ a, φ (δ a) = δ' (φ a))
    (hw : algHomEquivSpec φ ≫ r.point = r'.point ≫ w) (q : PrimeSpectrum T)
    (hq : (p ≫ Q.proj ≫ fst _ _).left q ∈ Set.range j.left) :
    ∃ s : T, s ∉ q.asIdeal ∧
      algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫
          pointAlong c'.iso a p hp ≫ w =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫
          pointAlong c.iso (a ≫ g) (p ≫ w) hp' := by
  obtain ⟨s, hs, z, hz, h⟩ := exists_isDisplacement_away hD hδ' a p hp q hq
  have h' := h.map hφ hw
  rw [Category.assoc] at h'
  have e₁ := comp_pointAlong_eq_of_isDisplacement hc' _ h a hp hz
  have e₂ := comp_pointAlong_eq_of_isDisplacement hc _ h' (a ≫ g) hp'
      (by rw [Category.assoc, Category.assoc, hg, hf, reassoc_of% hz])
  exact ⟨s, hs, by rw [e₂, ← Category.assoc, e₁]⟩

variable {A₀ A₁ : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A₁] [Algebra k A₁]
  [Algebra (Polynomial k) A₀] [IsScalarTower k (Polynomial k) A₀]
  [Algebra.FormallyEtale (Polynomial k) A₀] [Algebra (Polynomial k) A₁]
  [IsScalarTower k (Polynomial k) A₁] [Algebra.FormallyEtale (Polynomial k) A₁]
  {j₀ : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X} {j₁ : (Spec (.of A₁)).asOver (Spec (.of k)) ⟶ X}
  {r₀ : AffineRestriction P (prodChart j₀ R)} {r₁ : AffineRestriction P (prodChart j₁ R)}
  {r₀' : AffineRestriction Q (prodChart j₀ R')} {r₁' : AffineRestriction Q (prodChart j₁ R')}

include hf hg in
/-- **Maps of bundles that intertwine the derivations of two charts carry points along the
connections.** -/
theorem pointAlong_comp_of_isOpenPair (hj : IsOpenPair j₀ j₁)
    {D₀ : Derivation k A₀ A₀} (hD₀ : D₀ (algebraMap (Polynomial k) A₀ Polynomial.X) = 1)
    {D₁ : Derivation k A₁ A₁} (hD₁ : D₁ (algebraMap (Polynomial k) A₁ Polynomial.X) = 1)
    {δ₀' : Derivation k r₀'.torsor.A r₀'.torsor.A}
    (hδ₀' : r₀'.torsor.IsConnectionOver (baseDerivation R' D₀) δ₀')
    {δ₁' : Derivation k r₁'.torsor.A r₁'.torsor.A}
    (hδ₁' : r₁'.torsor.IsConnectionOver (baseDerivation R' D₁) δ₁')
    {δ₀ : Derivation k r₀.torsor.A r₀.torsor.A} (hc₀ : c.HasDerivation r₀ δ₀)
    {δ₁ : Derivation k r₁.torsor.A r₁.torsor.A} (hc₁ : c.HasDerivation r₁ δ₁)
    (hc₀' : c'.HasDerivation r₀' δ₀') (hc₁' : c'.HasDerivation r₁' δ₁')
    {φ₀ : r₀.torsor.A →ₐ[k] r₀'.torsor.A} (hφ₀ : ∀ a, φ₀ (δ₀ a) = δ₀' (φ₀ a))
    {φ₁ : r₁.torsor.A →ₐ[k] r₁'.torsor.A} (hφ₁ : ∀ a, φ₁ (δ₁ a) = δ₁' (φ₁ a))
    (hw₀ : algHomEquivSpec φ₀ ≫ r₀.point = r₀'.point ≫ w)
    (hw₁ : algHomEquivSpec φ₁ ≫ r₁.point = r₁'.point ≫ w) :
    pointAlong c'.iso a p hp ≫ w = pointAlong c.iso (a ≫ g) (p ≫ w) hp' := by
  have hext : ∀ x y : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot,
      (∀ q : PrimeSpectrum T, ∃ s : T, s ∉ q.asIdeal ∧
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫ x =
          algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away s)) ≫ y) → x = y :=
    fun _ _ => hom_ext_away
  refine hext _ _ fun q => ?_
  rcases hj.covers ((p ≫ Q.proj ≫ fst _ _).left q) with hq | hq
  · have := hj.left
    exact exists_away_pointAlong_comp hf hg a p hp hp' hD₀ hδ₀' hc₀ hc₀' hφ₀ hw₀ q hq
  · have := hj.right
    exact exists_away_pointAlong_comp hf hg a p hp hp' hD₁ hδ₁' hc₁ hc₁' hφ₁ hw₁ q hq

end MainEquivalence

end
