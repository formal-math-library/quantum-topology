import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.StackificationPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.CoverBaseChange
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.InvertingLocusStack

/-!
# The locus of invertibility of a function on a derived stack

A function on a simplicial set over animated algebras is a compatible family of elements of `π₀`
of the algebras of its points.  The points of a derived stack at which a function is invertible
span a derived stack: an element of a finite product is a unit once its components are, and
units are reflected along étale coverings.

## Main results

* `DerivedGeometry.mem_unitLocus_of_descentCone`: invertibility is local along descent cones.
* `DerivedGeometry.isDerivedStack_unitLocus`: the locus is a derived stack.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An element of a finite product is a unit once its components are. -/
theorem isUnit_of_bijective_components {ι : Type*} {A : CommAlgCat.{u} k}
    {B : ι → CommAlgCat.{u} k} (g : ∀ i, A ⟶ B i)
    (hb : Function.Bijective fun (a : A) i => (g i).hom a) {a : A}
    (h : ∀ i, IsUnit ((g i).hom a)) : IsUnit a := by
  obtain ⟨b, hb'⟩ := hb.2 fun i => ((h i).unit⁻¹ : _ˣ).val
  refine IsUnit.of_mul_eq_one b (hb.1 (funext fun i => ?_))
  have hbi := congrFun hb' i
  dsimp only at hbi ⊢
  rw [map_mul, map_one, hbi]
  exact IsUnit.mul_val_inv (h i)

/-- A function is invertible at the source of a faithfully flat edge once it is at the target. -/
theorem IsNaturalElement.isUnit_of_isFaithfullyFlat {X : SSet.{u + 1}}
    {p : X ⟶ animatedAlgebras k} {r : ∀ x, pointRing (animatedAlgebras.piZero k) p x}
    (hr : IsNaturalElement (animatedAlgebras.piZero k) p r) {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (he : animatedAlgebras.IsFaithfullyFlat (e.map p).edge) (hy : IsUnit (r y)) :
    IsUnit (r x) := by
  refine isUnit_of_isUnit_map_of_faithfullyFlat (f := (pointMap _ p e).hom.toRingHom) ?_ ?_
  · have key : ∀ (π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)),
        (nerve.homEquiv ((e.map p).map π)).hom.toRingHom.FaithfullyFlat →
          (pointMap π p e).hom.toRingHom.FaithfullyFlat := fun _ h => h
    exact key _ ((animatedAlgebras.homEquiv_map_piZero_iff RingHom.FaithfullyFlat.respectsIso
      (e.map p)).2 he.2)
  · change IsUnit ((pointMap (animatedAlgebras.piZero k) p e).hom (r x))
    rw [hr e]
    exact hy

/-- A function on the cone of a product diagram is invertible once it is so at the factors. -/
private theorem isUnit_of_bijective_productLeg {n : ℕ}
    {π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} {hF : IsProductDiagram F}
    (hb : Function.Bijective fun (a : (nerveEquiv (π.app (op ⦋0⦌)
        (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))))) :
          CommAlgCat.{u} k)) (i : Fin n) => (nerve.homEquiv ((productLeg F ⟨i⟩).map π)).hom a)
    {r : ∀ t : (DescentCone.cone (.inl ⟨n, F, hF⟩)).left _⦋0⦌,
      pointRing π (DescentCone.cone (.inl ⟨n, F, hF⟩)).hom t}
    (hr : IsNaturalElement π (DescentCone.cone (.inl ⟨n, F, hF⟩)).hom r)
    (h : ∀ i : ULift.{u + 1} (Fin n), IsUnit (r (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n))))) :
    IsUnit (r (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))) :=
  isUnit_of_bijective_components (fun i : Fin n => nerve.homEquiv ((productLeg F ⟨i⟩).map π)) hb
    fun i => (congrArg IsUnit (hr (nerve.edgeMk
      (Quiver.Hom.op ((productShapeCofan.{u} n).inj ⟨i⟩))))).mpr (h ⟨i⟩)

/-- A function on the cone of a descent cone is invertible once it is so on the diagram. -/
theorem isUnit_of_descentCone (c : DescentCone k)
    {r : ∀ t : c.cone.left _⦋0⦌, pointRing (animatedAlgebras.piZero k) c.cone.hom t}
    (hr : IsNaturalElement (animatedAlgebras.piZero k) c.cone.hom r)
    (h : ∀ t, IsUnit (r (c.inclusion.left.app _ t))) (t : c.cone.left _⦋0⦌) : IsUnit (r t) := by
  rcases c with ⟨n, F, hF⟩ | ⟨A, B, f, X, hX⟩
  · have hleg : ∀ i : ULift.{u + 1} (Fin n), IsUnit (r (nerveEquiv.symm
        (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)))) := fun i => by
      have e : (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app
          (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i))) = nerveEquiv.symm
            (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => IsUnit (r z)) e).mp (h _)
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of i => exact hleg i.as
    | star =>
      exact isUnit_of_bijective_productLeg (animatedAlgebras.bijective_piZero_productLeg hF) hr
        hleg
  · have hcos : ∀ m : SimplexCategory, IsUnit (r (nerveEquiv.symm
        (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)))) := fun m => by
      have e : cosimplicialInclusion.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj m)) =
          nerveEquiv.symm (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => IsUnit (r z)) e).mp (h _)
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of m => exact hcos m
    | star =>
      exact hr.isUnit_of_isFaithfullyFlat (DerivedGeometry.augmentationEdge
        (AsSmall.up.obj (WithInitial.of ⦋0⦌)))
        (augmentationEdge_mem_etaleCoverings f.1 ⟨f.2.1, f.2.2⟩ X hX).2 (hcos ⦋0⦌)

variable {W : Over (animatedAlgebras k)}
  {r : ∀ x : W.left _⦋0⦌, pointRing (animatedAlgebras.piZero k) W.hom x}

/-- Invertibility of a function is local along descent cones. -/
theorem mem_unitLocus_of_descentCone (hr : IsNaturalElement (animatedAlgebras.piZero k) W.hom r)
    (c : DescentCone k) (f : c.cone ⟶ W)
    (h : ∀ t, f.left.app _ (c.inclusion.left.app _ t) ∈
      unitLocus (animatedAlgebras.piZero k) W.hom r)
    (t : c.cone.left _⦋0⦌) :
    f.left.app _ t ∈ unitLocus (animatedAlgebras.piZero k) W.hom r := by
  have main : ∀ (g : c.cone.left ⟶ animatedAlgebras k) (_ : g = c.cone.hom)
      (r' : ∀ t : c.cone.left _⦋0⦌, pointRing (animatedAlgebras.piZero k) g t),
      IsNaturalElement (animatedAlgebras.piZero k) g r' →
      (∀ t, IsUnit (r' (c.inclusion.left.app _ t))) → ∀ t, IsUnit (r' t) := by
    rintro g rfl r' hr' h'
    exact isUnit_of_descentCone c hr' h'
  exact main (f.left ≫ W.hom) (Over.w f) (fun t => r (f.left.app _ t))
    (fun e => hr (e.map f.left)) h t

/-- **The points of a derived stack at which a function is invertible form a derived stack.** -/
theorem isDerivedStack_unitLocus (hW : IsDerivedStack W)
    (hr : IsNaturalElement (animatedAlgebras.piZero k) W.hom r) :
    IsDerivedStack (Over.mk ((InfinityCat.fullSubcomplex W.left
      (unitLocus (animatedAlgebras.piZero k) W.hom r)).ι ≫ W.hom)) :=
  isDerivedStack_fullSubcomplex hW _ (fun _ _ e h => hr.mem_unitLocus_of_edge e h)
    (mem_unitLocus_of_descentCone hr)

end SatakeTheory.RankOne.DerivedGeometry
