import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.DisjointUnion
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.IdempotentProduct

/-!
# Descent to a disjoint union of localisations

Maps into a prestack that keeps finite products descend from the arrows out of a point to a full
part of them that is a disjoint union, each piece having as initial arrow the localisation at one of
a complete family of orthogonal idempotents.

## Main results

* `SatakeTheory.restricts_of_disjoint`: the descent.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
  DerivedGeometry HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace SatakeTheory

/-- The vertex of an object of a discrete category. -/
abbrev discreteVertex {I : Type u} (i : I) : (nerve (Discrete I)ᵒᵖ : SSet.{u}) _⦋0⦌ :=
  nerveEquiv.symm (op (Discrete.mk i))

/-- Maps out of the nerve of the opposite of a discrete category are determined on vertices. -/
theorem hom_ext_nerve_discrete {I : Type u} {E : SSet.{u}} {f g : nerve (Discrete I)ᵒᵖ ⟶ E}
    (h : ∀ i : I, f.app _ (discreteVertex i) = g.app _ (discreteVertex i)) : f = g := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let v := discreteVertex (x.obj 0).unop.as
  have e : x = (nerve (Discrete I)ᵒᵖ : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op v := by
    refine CategoryTheory.Functor.ext (fun j => Opposite.unop_injective (Discrete.ext ?_))
      fun _ _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact Discrete.eq_of_hom (x.map (homOfLE (Fin.zero_le j))).unop
  rw [e, NatTrans.naturality_apply, NatTrans.naturality_apply, h]

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Over (animatedAlgebras k)}

/-- **Descent to a disjoint union of localisations.** -/
theorem restricts_of_disjoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : SSet.leftFibrations W.hom) (hP : PreservesFiniteProductsOfPoints W)
    {s : (animatedAlgebras k) _⦋0⦌} {L : SSet.{u + 1}} (φ : L ⟶ slice s) {c : L _⦋0⦌}
    (hc : IsStronglyInitial c) (hcφ : InfinityCat.IsInvertibleEdge (sliceEdge (φ.app _ c))) {n : ℕ}
    {e : ULift.{u + 1} (Fin n) → pointRing (animatedAlgebras.piZero k) (𝟙 _) s}
    (he : CompleteOrthogonalIdempotents e) (P : Set (L _⦋0⦌))
    (a : ULift.{u + 1} (Fin n) → (fullSubcomplex L P : SSet.{u + 1}) _⦋0⦌)
    (ha : ∀ i, animatedAlgebras.IsEtale (sliceEdge (φ.app _ (a i).1)).edge ∧
      SplitsOff (edgeMap (animatedAlgebras.piZero k)
        (sliceEdge (φ.app _ (a i).1))).hom.toRingHom (e i))
    (idx : (fullSubcomplex L P : SSet.{u + 1}) _⦋0⦌ → ULift.{u + 1} (Fin n))
    (hidx : ∀ ε : (fullSubcomplex L P : SSet.{u + 1}) _⦋1⦌,
      idx ((fullSubcomplex L P : SSet.{u + 1}).δ 1 ε) =
        idx ((fullSubcomplex L P : SSet.{u + 1}).δ 0 ε))
    (hai : ∀ i, idx (a i) = i)
    (hi : ∀ i, IsStronglyInitial
      (X := (fullSubcomplex (fullSubcomplex L P : SSet.{u + 1}) {v | idx v = i} : SSet.{u + 1}))
      ⟨a i, (vertex_mem_fullSubcomplex_iff _).2 (hai i)⟩) :
    Restricts (subι (φ ≫ sliceEnd s) (fullSubcomplex L P)) W := by
  have := fun {A : SSet.{u + 1}} (g : A ⟶ animatedAlgebras k) ↦ hW.kanComplex_mapOver g
  obtain ⟨σ, hσc, hσa⟩ := exists_coneDiagram hc fun i => (a i).1
  have hF : IsProductDiagram (σ ≫ φ ≫ sliceEnd s) := by
    rw [← Category.assoc]
    exact isProductDiagram_sliceEnd hT (σ ≫ φ) he (congrArg (φ.app _) hσc) hcφ
      (fun i => congrArg (φ.app _) (hσa i)) ha
  let incl := nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op
  have hincl : Mono incl := by
    obtain ⟨j, hj, hjι⟩ := exists_iso_factors
      (P := {v : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ | ∃ i, v = factorVertex i})
      fun _ => Iff.rfl
    rw [show incl = j ≫ _ from hjι.symm]
    infer_instance
  have : Mono (Over.homMk incl rfl : Over.mk (incl ≫ σ ≫ φ ≫ sliceEnd s) ⟶
      Over.mk (σ ≫ φ ≫ sliceEnd s)).left := hincl
  have hv : ∀ i, (incl ≫ σ).app _ (discreteVertex i) = (a i).1 := fun i =>
    (congrArg (σ.app _) (ComposableArrows.ext₀ rfl : incl.app _ (discreteVertex i) =
      factorVertex i)).trans (hσa i)
  let κ : nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ ⟶ (fullSubcomplex L P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (incl ≫ σ) (range_le_fullSubcomplex _ fun y => by
      obtain ⟨⟨⟨i⟩⟩, rfl⟩ := nerveEquiv.symm.surjective y
      exact (congrArg (· ∈ P) (hv i)).mpr ((vertex_mem_fullSubcomplex_iff _).1 (a i).2))
  have hκv : ∀ i, κ.app _ (discreteVertex i) = a i := fun i => Subtype.ext (hv i)
  have hκ : SSet.leftAnodyne κ := leftAnodyne_of_disjoint κ idx hidx discreteVertex
    (fun _ _ => hom_ext_nerve_discrete) hκv hai hi
  have : Fibration (restr (subι (φ ≫ sliceEnd s) (fullSubcomplex L P)) W) :=
    hW.fibration_precomp _ rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := restr (subι (φ ≫ sliceEnd s) (fullSubcomplex L P)) W) ?_
  -- the whole and the pieces, compared with the diagram
  have h₁ : HigherCat.IsWeakEquivalence
      (mapOver.precomp σ (show σ ≫ φ ≫ sliceEnd s = _ from rfl) W.hom) := by
    refine isWeakEquivalence_precomp_of_isStronglyInitial hW σ rfl (v := coneVertex n) ?_
      (hσc.symm ▸ hc)
    exact fun n τ hτ => nerve_boundary_extension_of_isInitial
      (WithTerminal.starTerminal.op : IsInitial (op (WithTerminal.star : ProductShape.{u} _)))
      n τ hτ
  have h₂ : HigherCat.IsWeakEquivalence
      (mapOver.precomp incl (show incl ≫ σ ≫ φ ≫ sliceEnd s = _ from rfl) W.hom) :=
    CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      ((SSet.isLocalAlong_iff_restricts _ hW).1 (hP n _ hF)) a
        (MorphismProperty.monomorphisms.infer_property a)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (g := mapOver.precomp κ (show κ ≫ (fullSubcomplex L P).ι ≫ φ ≫ sliceEnd s =
      incl ≫ σ ≫ φ ≫ sliceEnd s from rfl) W.hom)
    (isWeakEquivalence_precomp_leftAnodyne hW κ hκ _) ?_
  have e : restr (subι (φ ≫ sliceEnd s) (fullSubcomplex L P)) W ≫ mapOver.precomp κ
        (show κ ≫ (fullSubcomplex L P).ι ≫ φ ≫ sliceEnd s = incl ≫ σ ≫ φ ≫ sliceEnd s from rfl)
        W.hom =
      mapOver.precomp σ (show σ ≫ φ ≫ sliceEnd s = _ from rfl) W.hom ≫
        mapOver.precomp incl (show incl ≫ σ ≫ φ ≫ sliceEnd s = _ from rfl) W.hom := by
    simp only [SSet.ArrowRetraction.precomp_comp]
    apply precomp_congr
    rfl
  rw [e]
  exact h₁.comp h₂

end SatakeTheory
