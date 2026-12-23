import Canon.Lemmas.MainEquivalence.Hecke.ModificationClass

/-!
# Modifications by a loop

The punctured disc at a point of an affine open with a coordinate is that of Laurent series, so a
loop is a point of the group on it.  If the class of a modification is that of a loop, then the
modified bundle has a section on the disc which the loop moves to that of the given bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.discLoop`: a loop as a point of the group on the punctured disc.
* `SatakeTheory.MainEquivalence.pointMap_discLoop`: its naturality.
* `SatakeTheory.MainEquivalence.PointSection.exists_section_of_class`: the section.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

/-- The punctured disc at a point maps to that of every disc at base changes of the point. -/
def pointOffHom {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {D : PuncturedDiscData X}
    (φ : R ⟶ D.algebra) (h : ∀ q ∈ D.points, q = testHom φ ≫ x) (h' : testHom φ ≫ x ∈ D.points) :
    allPunctured (pointDisc x) ⟶ allPunctured D where
  map := φ
  exists_eq := (pointDiscHom φ h).exists_eq
  mem_punctured _ hp := Or.inl ((Finset.mem_singleton.1 hp) ▸ h')

/-- Loops are determined by their points of the group. -/
theorem loopSection_injective {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {R : CommAlgCat.{u} k} {g g' : LoopGroup k H R}
    (h : loopSection k H R g = loopSection k H R g') : g = g' :=
  Units.ext (congrArg WithConv.toConv (algHomEquivSpec.injective h))

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

section Loop

variable {D E : PuncturedDiscData X} (hD : IsDiscIn V D) (hE : IsDiscIn V E)

/-- **A loop as a point of the group** on the punctured disc. -/
def discLoop (g : LoopGroup k H D.algebra) :
    testScheme (functionsFunctor.obj (allPunctured D)) ⟶ hopfGroup k H :=
  inv (seriesOff hV hs hD) ≫ loopSection k H D.algebra g

/-- The trivial torsor with a loop has the class of the loop. -/
theorem seriesClass_discLoop (g : LoopGroup k H D.algebra) :
    seriesClass hV hs hD (TrivialisedTorsor.ofSection (functionsTestHom X (puncture D))
      (discLoop hV hs hD g⁻¹)).toClass = loopTorsorClass k H D.algebra g := by
  refine (TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _).trans ?_
  exact congrArg (fun c => (TrivialisedTorsor.ofSection _ c).toClass)
    (IsIso.hom_inv_id_assoc _ _)

omit [Algebra.FinitePresentation k H] in
/-- **Loops on discs are natural.** -/
theorem pointMap_discLoop (f : D ⟶ E) (f' : allPunctured D ⟶ allPunctured E)
    (hf : f'.map = f.map) (g : LoopGroup k H D.algebra) :
    LanglandsTheory.ChainMoves.pointMap (openLaurent hE hV hs).toAlgHom
      (functionsTestHom X f' ≫ discLoop hV hs hD g) = (loopGroupPresheaf k H).map f.map g := by
  refine loopSection_injective ((PointFibre.loopSection_pointMap _ _).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ discLoop hV hs hD g)
    (seriesOff_naturality hV hs hD hE f f' hf)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (puncturedDiscOverMap f.map ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans
    (puncturedDiscOverMap_loopSection k H f.map g)

end Loop

namespace PointSection

variable {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} (σ : PointSection P x)
  {I : Type u} [Fintype I] [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)} (hy : ∀ i, y i = x)
  {A : CommAlgCat.{u} k} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- The bundle of a modification. -/
abbrev sourceBundle (M : Modification A y P.torsor) : BunPoint X (hopfGroup k H) := ⟨A, M.source⟩

/-- **The section of the modified bundle** which the loop moves to that of the given one. -/
theorem exists_section_of_class {M : Modification A y P.torsor} {g : LoopGroup k H A}
    (hM : σ.modificationClass hy hV hs hx M = loopTorsorClass k H A g) :
    ∃ τ : PointSection (sourceBundle M) (movedPoint x M.map),
      lift (functionsTestHom X (puncture (pointDisc (movedPoint x M.map))) ≫ τ.hom)
          (discLoop hV hs (D := pointDisc (movedPoint x M.map))
            (isDiscIn_pointDisc fun _ _ => hx trivial) g⁻¹) ≫ M.source.act =
        σ.bandSection hy M.map ≫ M.off.hom := by
  have hD : IsDiscIn V (pointDisc (movedPoint x M.map)) := isDiscIn_pointDisc fun _ _ => hx trivial
  have e := (bijective_seriesClass hV hs hD).1 (hM.trans (seriesClass_discLoop hV hs hD g).symm)
  obtain ⟨t, ht, h⟩ := TrivialisedTorsor.exists_section_of_toClass_eq e
  let i := pointDiscι (movedPoint x M.map)
  have hp : (t ≫ M.source.pullbackFst i) ≫ M.source.proj = i := (Category.assoc _ _ _).trans
    ((congrArg (t ≫ ·) (M.source.isPullback_pullbackFst i).w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) ht).trans (Category.id_comp i))))
  refine ⟨⟨t ≫ M.source.pullbackFst i, hp.symm ▸ isDiscToCurve_pointDiscι _⟩, ?_⟩
  have h₁ := (congrArg (· ≫ M.source.pullbackFst i) h).trans (IsPullback.lift_fst _ _ _ _)
  exact (congrArg (lift · _ ≫ M.source.act) (Category.assoc _ _ _).symm).trans
    ((SatakeTheory.Tori.lift_act_mapOver (MapOver.ofPullback M.source i) _ _).trans h₁)

end PointSection

end SatakeTheory.MainEquivalence

end
