import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointValues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedModifications

/-!
# Modifications with a given source

A map to the source of a modification of a bundle gives a modification with the source of this map.
If there is a square root of a line on the stack of bundles at this source, the modification has a
root.  Then crystals on the product of the parameters and a scheme of lattices with the values of a
crystal on bundles have them at this modification with a root.

## Main definitions and results

* `LanglandsStatement.Modification.along`: the modification with a given source.
* `SatakeTheory.HeckeSlices.typedRoot`: the modification with a root.
* `SatakeTheory.HeckeSlices.actionIso_typedRoot`: the values of crystals there.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.Transforms

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R A B : Type u}
  [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (M : Modification A x P)
  (g : A →ₐ[k] B) {S : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
  (n : MapOver (X ◁ algHomEquivSpec g) S M.source)

/-- **The modification with a given source**, along a map to the source of another one. -/
def along : Modification B x P where
  map := g.comp M.map
  source := S
  off := n.lift ((offMap x P rfl).compOver M.off (complementMap_ι x rfl)) _ rfl

/-- It is the inverse image of the other one. -/
theorem isPush_along : IsPush g M (M.along g n) :=
  ⟨rfl, n, MapOver.lift_hom_fst _ _ _ rfl⟩

end LanglandsStatement.Modification

namespace SatakeTheory.HeckeSlices

section Roots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {L : StackLine (bunStack X (hopfGroup k H))} {b : BunPoint X (hopfGroup k H)}
  {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor)
  {Q : CommAlgCat.{u} k} {M : Modification Q (oneTuple x) b.torsor} {w : (squareRootGerbe L).obj}
  (m : bunPoint Q M.source ⟶ w.point)

/-- The modification whose source has a given root. -/
abbrev atRoot : (Hecke.targetSlice b (oneTuple x)).obj :=
  Hecke.sliceOf (M.along (BunPoint.Hom.map m).hom (BunPoint.Hom.torsor m))

/-- The class of the modification whose source has a given root. -/
theorem map_modificationClass_atRoot :
    (torsorGrassmannian (hopfGroup k H)).map (BunPoint.Hom.map m) (modificationClass σ M) =
      (sliceClass σ).cls (atRoot m) :=
  (map_modificationClass σ _ (M.isPush_along _ _)).trans (sliceClass_cls_sliceOf σ _).symm

variable [Algebra.FinitePresentation k H] {σ} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} {U : Γ.left.Opens}
  {y : testScheme Q ⟶ openPart U} {h : IsLoopClass ρ N (modificationClass σ M)}
  (hy : y ≫ openPartι U ≫ i = classWindow h)

include hy in
/-- The lattice of the modification whose source has a given root. -/
theorem exists_classWindow_atRoot : ∃ h' : IsLoopClass ρ N ((sliceClass σ).cls (atRoot m)),
    (testHom (BunPoint.Hom.map m) ≫ y) ≫ openPartι U ≫ i = classWindow h' := by
  have e := map_modificationClass_atRoot σ m
  exact ⟨e ▸ h.map _, (Category.assoc _ _ _).trans ((congrArg (testHom _ ≫ ·) hy).trans
    ((map_classWindow h _).trans ((classWindow_eq_iff _ _).2 e)))⟩

include hy in
theorem isTypeIn_atRoot : IsTypeIn σ i U (atRoot m) :=
  let ⟨h', e⟩ := exists_classWindow_atRoot m hy
  ⟨h', _, e⟩

/-- **The modification with the root at its source.** -/
def typedRoot : (typedRoots σ i U L).obj :=
  (⟨⟨atRoot m, isTypeIn_atRoot m hy⟩, w.root, w.invertible, w.square, w.square_surjective⟩ :
    SquareRootPoint (L.pullback (typedSource σ i U)))

variable [IsClosedImmersion i.left]

/-- The lattice of the modification with the root at its source. -/
theorem latticePoint_typedRoot : latticePoint σ i U ⟨atRoot m, isTypeIn_atRoot m hy⟩ =
    testHom (BunPoint.Hom.map m) ≫ y := by
  obtain ⟨h', e⟩ := exists_classWindow_atRoot m hy
  have : Mono i := Over.mono_of_mono_left _
  have : Mono (openPartι U) := Over.mono_of_mono_left _
  exact (cancel_mono (openPartι U)).1 ((cancel_mono i).1 ((Category.assoc _ _ _).trans
    ((latticePoint_comp σ i U _).trans (e.symm.trans (Category.assoc _ _ _).symm))))

/-- The parameters and the lattice of the modification with the root at its source. -/
theorem typedRootForget_typedRoot : ((typedRootForget σ i U L).obj (typedRoot m hy)).2 =
    testHom (BunPoint.Hom.map m) ≫ prod.lift (testHom (CommAlgCat.ofHom M.map)) y := by
  refine Eq.trans ?_ (prod.comp_lift _ _ _).symm
  exact congrArg₂ prod.lift (testHom_comp (CommAlgCat.ofHom M.map) (BunPoint.Hom.map m))
    (latticePoint_typedRoot m hy)

end Roots

/-- Inverse images under maps to a product with a changed second component. -/
theorem pull_lift_map {k : Type u} [Field k] [CharZero k] {S S' B C D : Over (Spec (.of k))}
    (g : S' ⟶ S) (a : S ⟶ B) (y : S ⟶ C) (j : C ⟶ D) :
    Crystals.pull (schemeMap (prod.map (𝟙 B) j)) ⋙ Crystals.pull (schemeMap (g ≫ prod.lift a y)) =
      Crystals.pull (schemeMap (g ≫ prod.lift a (y ≫ j))) := by
  rw [← Crystals.pull_comp, schemeMap_comp, Category.assoc, prod.lift_map, Category.comp_id]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {σ : DiscFrame hV hs hx b.torsor} {Q : CommAlgCat.{u} k}
  {M : Modification Q (oneTuple x) b.torsor} {w : (squareRootGerbe L).obj}
  (m : bunPoint Q M.source ⟶ w.point) {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left]
  {U : Γ.left.Opens} {y : testScheme Q ⟶ openPart U} {h : IsLoopClass ρ N (modificationClass σ M)}
  (hy : y ≫ openPartι U ≫ i = classWindow h) {A : Type u} [CommRing A] [Algebra k A]
  {F : Transforms.Crystals (squareRootGerbe L)} {ν : A →ₐ[k] End F}
  {P : Transforms.Crystals (schemePoints (testScheme b.algebra ⨯ Γ))} {π : A →ₐ[k] End P}

/-- **Values at the source of a modification** are values at the modification with the root at its
source. -/
theorem actionIso_typedRoot (e : ActionIso (mapAction (Crystals.pull (schemeMap (S := pointSpec w)
      (testHom (BunPoint.Hom.map m) ≫ prod.lift (testHom (CommAlgCat.ofHom M.map))
        (y ≫ openPartι U)))) π) (mapAction (atPoint (BasedFunctor.id _) w) ν)) :
    ActionIso (mapAction (atPoint (typedRootForget σ i U L) (typedRoot m hy))
      (mapAction (Crystals.pull (typedInclusion b.algebra U)) π))
      (tensorAction ((atPoint ((typedRootForget σ i U L).comp (schemeMap prod.snd))
        (typedRoot m hy)).obj (𝟙_ _)) (mapAction (atPoint (typedResult σ i U L) (typedRoot m hy))
          ν)) := by
  obtain ⟨n, hn⟩ := exists_hom_atPoint (BasedFunctor.id _) w
  have h₁ := actionIso_atPoint (W := typedRoots σ i U L) (w := typedRoot m hy)
    ((pointPrestack w).comp (BasedFunctor.id _)) (typedResult σ i U L) n hn ν
  obtain ⟨κ⟩ := nonempty_schemeMap_iso_atPoint (W := typedRoots σ i U L) (w := typedRoot m hy)
    (typedRootForget σ i U L) (t := testHom (BunPoint.Hom.map m) ≫
      prod.lift (testHom (CommAlgCat.ofHom M.map)) y)
    ((congrArg (· ≫ _) ((algSpec (.of k)).map_id _)).trans
      ((Category.id_comp _).trans (typedRootForget_typedRoot m hy)))
  exact (actionIso_of_iso _ κ.symm).trans ((actionIso_of_comp_iso π
    (eqToIso (pull_lift_map (S' := pointSpec w) _ _ _ _))).trans
      (e.trans (h₁.trans (actionIso_tensor_unit _ _))))

end SatakeTheory.HeckeSlices

end
