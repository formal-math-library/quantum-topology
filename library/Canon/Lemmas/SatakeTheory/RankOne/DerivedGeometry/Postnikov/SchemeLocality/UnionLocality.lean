import Canon.Lemmas.DerivedGeometry.Postnikov.MemberLocality
import Canon.Lemmas.InfinityCat.UnionRestricts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.LevelEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.Partition

/-!
# Sets detected along homeomorphisms on spectra and the members of a family of cones

Let `D` be a member of a family of cones over a connected shape all whose levels receive an algebra
by maps with retractions with nilpotent kernels on `H₀`.  All edges of `D` are homeomorphisms on
spectra, so a set of points detected along such edges contains a diagram on `D` as soon as it
contains one of its points.  So the union of two such sets is local along `D` when both are.

## Main results

* `DerivedGeometry.HasNilpotentRetractions`: the hypothesis on the levels.
* `DerivedGeometry.forall_mem_of_mem`: diagrams in a detected set.
* `DerivedGeometry.isLocalAlong_union`: the locality of the union.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {J : Type} [SmallCategory J]

/-- The levels of a member of a family of cones receive the algebra, on `H₀`, by maps with
retractions with nilpotent kernels. -/
abbrev HasNilpotentRetractions {S₀ : StrictSemifree k}
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))
    (η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star) : Prop :=
  ∀ (S : Under S₀) (l : WithInitial J),
    ∃ π : ((C.flip.obj l).obj S).homologyZero →+* S.right.obj.homologyZero,
      π.comp (homologyZeroMap ((levelUnit η l).app S)) = RingHom.id _ ∧
        IsNilpotent (RingHom.ker π)

/-- A set of points is detected along edges that are homeomorphisms on spectra. -/
abbrev IsDetectedBySpectra (W : Over (animatedAlgebras k : SSet.{u + 1}))
    (Q : Set (W.left _⦋0⦌)) : Prop :=
  ∀ (x y : W.left _⦋0⦌) (e : Edge x y), IsHomeomorph (PrimeSpectrum.comap
    (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) → (x ∈ Q ↔ y ∈ Q)

variable {S₀ : StrictSemifree k} {C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)}
  {η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star}

omit [Algebra ℚ k] in
/-- **The maps of a member are homeomorphisms on spectra.** -/
theorem isHomeomorph_comap_map (hl : HasNilpotentRetractions C η) (S : Under S₀)
    {l l' : WithInitial J} (g : l ⟶ l') :
    IsHomeomorph (PrimeSpectrum.comap (homologyZeroMap ((C.obj S).map g))) := by
  obtain ⟨π, hπ, hk⟩ := hl S l
  obtain ⟨π', hπ', hk'⟩ := hl S l'
  have h := isHomeomorph_comap_of_retraction _ π hπ hk
  have h' := isHomeomorph_comap_of_retraction _ π' hπ' hk'
  have w : (levelUnit η l).app S ≫ (C.obj S).map g = (levelUnit η l').app S := by
    refine (Category.assoc _ _ _).trans (congrArg (η.app S ≫ ·) ?_)
    exact (((C.obj S).map_comp _ g).symm.trans
      (congrArg (C.obj S).map (WithInitial.starInitial.hom_ext _ _)) :)
  have e : PrimeSpectrum.comap (homologyZeroMap ((C.obj S).map g)) =
      h.homeomorph.symm ∘ PrimeSpectrum.comap (homologyZeroMap ((levelUnit η l').app S)) :=
    funext fun q => by
      refine (h.homeomorph.symm_apply_eq.2 ?_).symm
      exact (congrArg (fun F => PrimeSpectrum.comap F q)
        ((congrArg homologyZeroMap w).symm.trans (homologyZeroMap_comp _ _))).trans
          (PrimeSpectrum.comap_comp_apply _ _ q)
  exact e ▸ h.homeomorph.symm.isHomeomorph.comp h'

variable (hl : HasNilpotentRetractions C η)
  (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
  {W : Over (animatedAlgebras k : SSet.{u + 1})} {Q : Set (W.left _⦋0⦌)}
  (hQ : IsDetectedBySpectra W Q) {S : Under S₀}

include hl hconn hQ

/-- The two ends of a map of the shape lie in a detected set together. -/
theorem mem_iff_of_map {i j : J} (g : i ⟶ j)
    (y : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶ W) :
    y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj i) :
        (nerve (AsSmall.{u + 1} J)) _⦋0⦌) ∈ Q ↔
      y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j) :
        (nerve (AsSmall.{u + 1} J)) _⦋0⦌) ∈ Q := by
  let d := (nerve.edgeMk (AsSmall.up.map g)).map y.left
  refine hQ _ _ d (isHomeomorph_comap_pointMap ((C.obj S).map (WithInitial.incl.map g)) d ?_
    (hconn (WithInitial.of i) S) (hconn (WithInitial.of j) S) (isHomeomorph_comap_map hl S _))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans ?_
  refine Eq.trans ?_ (resolvedDiagram_edge (C.obj S) (WithInitial.incl.map g))
  exact congrArg ((resolvedDiagram (C.obj S)).app (op ⦋1⦌)) (nerveMap_app_mk₁ (shapeIncl.{u} J)
    (AsSmall.up.map g))

/-- **A diagram with a point in a detected set lies in it.** -/
theorem forall_mem_of_mem [CategoryTheory.IsPreconnected J]
    (y : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶ W) (c : J)
    (hy : y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c) :
      (nerve (AsSmall.{u + 1} J)) _⦋0⦌) ∈ Q)
    (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌) : y.left.app (op ⦋0⦌) v ∈ Q := by
  obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
  exact (constant_of_preserves_morphisms
    (fun i : J => y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj i) :
      (nerve (AsSmall.{u + 1} J)) _⦋0⦌) ∈ Q)
    (fun _ _ g => propext (mem_iff_of_map hl hconn hQ g y)) j c).mpr hy

/-- A cone with a point of its diagram in a detected set lies in it. -/
theorem forall_mem_cone_of_forall_mem (c : J)
    (b : Over.mk (resolvedDiagram (C.obj S)) ⟶ W)
    (hb : ∀ v, (nerveMap (shapeIncl.{u} J) ≫ b.left).app (op ⦋0⦌) v ∈ Q)
    (v : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌) : b.left.app (op ⦋0⦌) v ∈ Q := by
  have hof : ∀ j : J, b.left.app (op ⦋0⦌) (ComposableArrows.mk₀
      (AsSmall.up.obj (WithInitial.of j)) : (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌) ∈ Q :=
    fun j => by
      have e : (nerveMap (shapeIncl.{u} J)).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (AsSmall.up.obj j) : (nerve (AsSmall.{u + 1} J)) _⦋0⦌) =
            ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of j)) :=
        ComposableArrows.ext₀ rfl
      exact e ▸ hb _
  obtain ⟨⟨l⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
  match l with
  | WithInitial.of j => exact hof j
  | WithInitial.star =>
    let g : WithInitial.star ⟶ WithInitial.of c := WithInitial.starInitial.to _
    let d := (nerve.edgeMk (AsSmall.up.map g)).map b.left
    refine (hQ _ _ d (isHomeomorph_comap_pointMap ((C.obj S).map g) d ?_
      (hconn WithInitial.star S) (hconn (WithInitial.of c) S)
      (isHomeomorph_comap_map hl S _))).2 (hof c)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) _) _).trans
      (resolvedDiagram_edge (C.obj S) g)

omit hQ

/-- **The union of two detected sets is local when both are.** -/
theorem isLocalAlong_union [CategoryTheory.IsPreconnected J] (c : J) (hW : leftFibrations W.hom)
    (T₁ T₂ : Set (W.left _⦋0⦌)) (hT₁ : ∀ x y, Edge x y → x ∈ T₁ → y ∈ T₁)
    (hT₂ : ∀ x y, Edge x y → x ∈ T₂ → y ∈ T₂)
    (hd₁ : IsDetectedBySpectra W T₁) (hd₂ : IsDetectedBySpectra W T₂)
    (h₁ : SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left T₁).ι ≫ W.hom)))
    (h₂ : SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left T₂).ι ≫ W.hom))) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk ((InfinityCat.fullSubcomplex W.left (T₁ ∪ T₂)).ι ≫ W.hom)) := by
  let i : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
      Over.mk (resolvedDiagram (C.obj S)) := Over.homMk (nerveMap (shapeIncl.{u} J)) rfl
  have : Mono i.left := mono_nerveMap_shapeIncl.{u} J
  have hfib : ∀ T : Set (W.left _⦋0⦌), (∀ x y, Edge x y → x ∈ T → y ∈ T) →
      leftFibrations ((InfinityCat.fullSubcomplex W.left T).ι ≫ W.hom) := fun T hT =>
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι T hT) hW
  refine SSet.isLocalAlong_of_restricts
    (hfib _ fun x y d hx => hx.imp (hT₁ x y d) (hT₂ x y d)) ?_
  refine restricts_fullSubcomplex_union i hW T₁ T₂ hT₁ hT₂
    ((SSet.isLocalAlong_iff_restricts _ (hfib T₁ hT₁)).1 h₁)
    ((SSet.isLocalAlong_iff_restricts _ (hfib T₂ hT₂)).1 h₂)
    (fun b hb => forall_mem_cone_of_forall_mem hl hconn hd₁ c b hb)
    (fun b hb => forall_mem_cone_of_forall_mem hl hconn hd₂ c b hb) fun y hy => ?_
  exact (hy (ComposableArrows.mk₀ (AsSmall.up.obj c))).imp
    (forall_mem_of_mem hl hconn hd₁ y c) (forall_mem_of_mem hl hconn hd₂ y c)

end SatakeTheory.RankOne.DerivedGeometry

end
