import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Links.Proofs.TensorCat.Conformed
import Canon.Published3.QuantumInvariant.BrodaLink
import Canon.QuantumInvariant.Broda.Proofs.Value

/-!
# Broda's normalised value of a framed link

The framed links of `ℝ³` with a framing vector field and period one, `Canon.SpatialFramedLink`, give
framed links of the 3-sphere with integer framings.  The nullity of the linking matrix and Broda's
normalised value of the link are the same for both.

## Main results

* `Published3.Links.BrodaLink.linkingNullity_eq`: the nullity of the linking matrix.
* `Published3.Links.BrodaLink.isLinkValue_iff_eq_brodaFormula`: Broda's normalised value.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped Manifold

namespace Published3.Links.BrodaLink

variable {F : Canon.SpatialFramedLink} {n : ℕ} (e : Fin n ≃ Fin F.numComponents)

/-- **The nullity** of the linking matrix of a framed link is that of the framed link of the
3-sphere that it gives, with any numbering of its components. -/
theorem linkingNullity_eq :
    F.linkingNullity = Knot.linkingNullity (Knot.IntFramedLink.ofPeriodOne F e).toSphere := by
  rw [Knot.linkingNullity, Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne,
    ← Matrix.submatrix_map, Matrix.rank_submatrix, Canon.SpatialFramedLink.linkingNullity,
    Fin.equiv_iff_eq.1 ⟨e⟩]

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [Finite (Canon.SimpleClass C)]

open TensorCat in
/-- The sum over the colourings of the components of a closed braid word is the weighted sum of
every diagram, labelled by its components, of the framed link that is its closure. -/
theorem kirbySum_eq_colouringSum [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] {m l : ℕ} {w : List (Fin (l - 1) × Bool)}
    {f : Fin n → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w (Knot.IntFramedLink.ofPeriodOne F e).toSphere f)
    {d : Canon.SlicedTangle (Fin m) (Canon.SlicedTangle.NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) (hrep : d.linkDiagram.RepresentsFramed F) :
    ReshetikhinTuraev.braidClosureValue.kirbySum k (otherTwist C)
      (fun a : SimpleClass C => a.out) w = Canon.colouringSum k C d hd := by
  obtain ⟨L, v, hv, g, hiso, hg, -, hnum⟩ := hw.exists_isLabelledClosure
  let G : Canon.SpatialFramedLink := ⟨L.toPeriodOne, v, hv⟩
  have hG : Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) G :=
    Canon.BraidGroup.isFramedClosure_iff_exists_isLabelledClosure.2 ⟨g, hg⟩
  have hFG : F.IsIsotopicUnoriented G := by
    refine (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere (G := G) e
      (Equiv.refl (Fin n))).2 ?_
    refine Knot.IntFramedLink.isotopicB_of_toLink
      (L' := (Knot.IntFramedLink.ofPeriodOne G (Equiv.refl (Fin n))).toSphere) ?_ hnum
    rw [← Knot.Link.ofPeriodOne_toPeriodOne L] at hiso
    exact hiso
  obtain ⟨D, hD⟩ := G.exists_isNumberedDiagram
  refine (ReshetikhinTuraev.kirbySum_eq_colouringSum k (otherTwist C) (fun _ => rfl)
    (fun a : SimpleClass C => a.out) otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) w hG D
    hD.isComponentLabelled hD.representsFramed).trans ?_
  exact (Canon.colouringSum_eq_of_isIsotopicUnoriented k C hd hD.isComponentLabelled hFG hrep
    hD.representsFramed).symm

open TensorCat in
/-- **Broda's normalised value.**  A scalar is Broda's normalised value of a framed link for the
root `r` exactly when simple objects have only scalar endomorphisms, the category is 4-conformed,
`r` is a square root of the value of the Hopf link, and the scalar is the number that the formula
gives for a diagram of the link labelled by its components, whichever diagram is taken. -/
theorem isLinkValue_iff_eq_brodaFormula {r : k} {m : ℕ}
    {d : Canon.SlicedTangle (Fin m) (Canon.SlicedTangle.NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) (hrep : d.linkDiagram.RepresentsFramed F) (z : k) :
    Broda.IsLinkValue k (otherTwist C) r (Knot.IntFramedLink.ofPeriodOne F e).toSphere z ↔
      ((∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep) ∧ Canon.IsFourConformed k C) ∧
        r ^ 2 = Canon.kirbyHopfValue k C ∧ z = Canon.brodaFormula k C r F d hd := by
  have hC : IsPremodular k (otherTwist C) :=
    ⟨IsFusion.of_otherFusionCategory k C, isRibbon_otherTwist C⟩
  have hopf := otherKirbyHopfValue_eq k (isRibbon_otherTwist C) hC
  have hdim := otherSphericalDim_eq k (isRibbon_otherTwist C) hC
  rw [toOtherRibbonCategory_otherTwist] at hopf hdim
  obtain ⟨σ, -⟩ := hd.exists_isNumberedDiagram hrep
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨e.trans σ.symm⟩
  rw [Broda.IsLinkValue, ← hopf, Canon.brodaFormula, linkingNullity_eq e, hdim]
  refine and_congr (Published.Links.Conformed.isFourConformed_iff k C)
    (and_congr_right' ⟨?_, ?_⟩)
  · rintro ⟨_, _, s, ⟨-, l, w, f, hw, rfl⟩, rfl⟩
    rw [kirbySum_eq_colouringSum e k hw hd hrep]
  · rintro rfl
    obtain ⟨l, w, f, hw⟩ := (Knot.IntFramedLink.ofPeriodOne F e).toSphere.exists_isFramedClosure
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
    let _ : Fintype (SimpleClass C) := Fintype.ofEquiv _ otherSimpleClassEquiv
    exact ⟨inferInstance, inferInstance, _, ⟨hC.2, l, w, f, hw, rfl⟩, by
      rw [kirbySum_eq_colouringSum e k hw hd hrep]⟩

end Published3.Links.BrodaLink
