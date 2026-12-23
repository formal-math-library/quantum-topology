import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Classes of maps to discrete animated algebras

Maps from an animated algebra to a discrete one agree in the homotopy category as soon as they
agree on `π₀`.

## Main results

* `DerivedGeometry.edgeClass_eq_of_edgeMap_piZero_eq`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open SSet (edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Edges with the same class after a change of end. -/
theorem homMk_ofEq_of_homMk_eq {S : SSet.{u + 1}} [Quasicategory S] {x z z' : S _⦋0⦌} (hz : z = z')
    (f g : Edge x z) (e : Edge x z') (hg : g.edge = e.edge)
    (h : HomotopyCategory.homMk g.toTruncated = HomotopyCategory.homMk f.toTruncated) :
    edgeClass (f.ofEq rfl hz) = edgeClass e := by
  subst hz
  obtain rfl : g = e := Edge.ext hg
  exact h.symm

/-- The map of rings of an edge with other names for its ends. -/
theorem hom_ofEq_eq_eqToHom_comp {D : SSet.{u + 1}} (F : D ⟶ nerve (CommAlgCat.{u} k))
    {c z A B : D _⦋0⦌} (h₁ : c = A) (h₂ : z = B) (g : Edge c z) :
    NerveEdge.hom ((g.map F).ofEq rfl (congrArg (F.app _) h₂)) =
      eqToHom (congrArg (fun z ↦ pointRing F (𝟙 _) z) h₁) ≫ edgeMap F (g.ofEq h₁ h₂) := by
  subst h₁ h₂
  rw [eqToHom_refl, Category.id_comp]
  exact congrArg nerve.homEquiv (Edge.ext rfl)

/-- **Maps to discrete algebras are determined by `π₀`.** -/
theorem edgeClass_eq_of_edgeMap_piZero_eq {X : (animatedAlgebras k) _⦋0⦌} {R : CommAlgCat.{u} k}
    (e e' : Edge X (discreteVertex R))
    (h : edgeMap (animatedAlgebras.piZero k) e = edgeMap (animatedAlgebras.piZero k) e') :
    edgeClass e = edgeClass e' := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have := animatedAlgebras.quasicategory k
  let p : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const X
  have hq : leftFibrations (altSlice.forget p) := altSlice.leftFibrations_forget _
  have hc : IsStronglyInitial (sliceIdentity X) := HomInitial.isStronglyInitial_identity _
  have hcX : (altSlice.forget p).app _ (sliceIdentity X) = X := SSet.yonedaEquiv_const _
  obtain ⟨y, hy, hye⟩ := exists_slicePointEdge_eq e
  obtain ⟨y', hy', hye'⟩ := exists_slicePointEdge_eq e'
  obtain ⟨a⟩ := hc.nonempty_edge y
  obtain ⟨a'⟩ := hc.nonempty_edge y'
  have hcls : ∀ {y : (altSlice p) _⦋0⦌} (hy : (altSlice.forget p).app _ y = discreteVertex R)
      (e : Edge X (discreteVertex R)) (_ : (slicePointEdge y).edge = e.edge)
      (a : Edge (sliceIdentity X) y),
      edgeMap (animatedAlgebras.piZero k) ((a.map (altSlice.forget p)).ofEq hcX hy) =
        edgeMap (animatedAlgebras.piZero k) e := fun {y} hy e hye a => by
    refine edgeMap_eq_of_homMk_eq (animatedAlgebras.piZero k) ?_
    exact homMk_ofEq_of_homMk_eq hy ((a.map (altSlice.forget p)).ofEq hcX rfl) (slicePointEdge y)
      e hye (homMk_slicePointEdge a _ rfl)
  obtain ⟨w, hw⟩ := adj.exists_edge_of_pointHom_eq hq hc a a' (b := nerveEquiv.symm R) hy hy'
    (congrArg (· ≫ adj.counitHom _) ((hom_ofEq_eq_eqToHom_comp _ hcX hy (a.map _)).trans
      ((congrArg (_ ≫ ·) ((hcls hy e hye a).trans (h.trans (hcls hy' e' hye' a').symm))).trans
        (hom_ofEq_eq_eqToHom_comp _ hcX hy' (a'.map _)).symm)))
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge w
  have main : ∀ {z z' : (animatedAlgebras k) _⦋0⦌} (_ : z = discreteVertex R)
      (_ : z' = discreteVertex R) (f : Edge X z) (v : Edge z z') (f' : Edge X z'),
      Edge.CompStruct f v f' → f.edge = e.edge → f'.edge = e'.edge →
      v.edge = (Edge.id (discreteVertex R)).edge → edgeClass e = edgeClass e' := by
    intro z z' h₁ h₂ f v f' t hf hf' hv
    subst h₁ h₂
    obtain rfl : f = e := Edge.ext hf
    obtain rfl : f' = e' := Edge.ext hf'
    obtain rfl : v = Edge.id _ := Edge.ext hv
    have h := (TwoCells.nonempty_compStruct_iff f (Edge.id _) f').1 ⟨t⟩
    rw [show HomotopyCategory.homMk (Edge.id (discreteVertex R)).toTruncated = 𝟙 _ from
      HomotopyCategory.homMk_id _, Category.comp_id] at h
    exact h
  exact main hy hy' _ _ _ t hye hye' (hw.trans (Edge.id_edge _).symm)

end SatakeTheory.RankOne.DerivedGeometry

end
