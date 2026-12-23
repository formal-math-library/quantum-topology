import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.RootCover
import Canon.Lemmas.SatakeTheory.PointFibre.FrameMaps

/-!
# Maps of points with an isomorphism from the canonical root

On the double cover of the isomorphisms from a canonical root the maps of points of the Grassmannian
at a rational point are the maps of their classes in the affine Grassmannian.

## Main definitions and results

* `SatakeTheory.bijective_map_canonicalRoots`: maps on the double cover are maps of chains.
* `SatakeTheory.fibreRooted`: the chains with roots of the points at a rational point.
* `SatakeTheory.existsUnique_fibreHom`: their maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open SatakeTheory.OpenWindow (IsFramed)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Roots

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (η : κ ⋙ RootedChainPoint.toChain k H X ≅ G.ι) {Q : ClassicalPrestack k}
  (T : Q.obj ⥤ RootedChainPoint.{u, u + 1} k H X) (hT : ∀ a, G (T.obj a).chain)

/-- **Maps on the double cover of the canonical root** are what determines maps of chains. -/
theorem bijective_map_canonicalRoots
    {a b : (ClassicalPrestack.elementsPrestack Q (canonicalRoots hH η T hT)).obj} {Y : Sort*}
    (F : (a.1 ⟶ b.1) → Y) (hF : ∀ y, ∃ c : (T.obj a.1).chain ⟶ (T.obj b.1).chain,
      (∀ ψ : T.obj a.1 ⟶ T.obj b.1, (RootedChainPoint.toChain k H X).map ψ = c →
        ∃! φ : a.1 ⟶ b.1, T.map φ = ψ) ∧
      ∀ φ, F φ = y ↔ (RootedChainPoint.toChain k H X).map (T.map φ) = c) :
    Function.Bijective fun φ : a ⟶ b => F φ.1 :=
  Function.bijective_iff_existsUnique _ |>.2 fun y => by
    obtain ⟨c, hc, h⟩ := hF y
    simpa only [h] using existsUnique_map_of_canonicalRoots hH η T hT c hc

end Roots

variable (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The chains with roots of the points of the Grassmannian at a rational point. -/
abbrev fibreRooted : (grassmannianGerbeAt (H := H) x).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  (RootedGrassmannianPoint.IsAt x).ι ⋙ RootedGrassmannianPoint.toRooted k H X 0

variable {x} {a b : (grassmannianGerbeAt (H := H) x).obj}

omit [IsAlgClosed k] in
/-- **Maps of points are the maps of chains with roots that keep the trivialisations.** -/
theorem existsUnique_fibreHom (ψ : a.obj.obj.point ⟶ b.obj.obj.point)
    (hψ : IsFramed a.obj.obj b.obj.obj (RootedChainPoint.Hom.chain ψ)) :
    ∃! φ : a ⟶ b, (fibreRooted x).map φ = ψ :=
  ⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨ψ, hψ.operation_eq, hψ.frame_eq _⟩), rfl,
    fun _ h => ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
      RootedGrassmannianPoint.Hom.ext h⟩

end SatakeTheory

end
