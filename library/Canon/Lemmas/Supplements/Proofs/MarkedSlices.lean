/-
Slices of marked cubes are the pairs among the framed disks and pairs.
-/
import Canon.ChainFactorization.CollarAlgebra.Sanity
import Canon.ChainFactorization.DefectTriple.Proofs.CubePartRestriction
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.ChainFactorization.FramedDisks
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyHomEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SliceDeformation
import Canon.Models.FurtherTheorems.FramedDisks

/-!
# Pairs inside the framed disks and pairs

The symmetric monoidal ∞-category `Disk^fr_{d⊂n}` of disjoint unions of framed disks `ℝ^n` and of
pairs `ℝ^d ⊂ ℝ^n` contains the unions of pairs as a full part.  Up to homotopy a framed embedding
of unions of pairs is the product of a rectilinear embedding of their slices with the identity of
the normal coordinates.  So the map `markedSlices`, from the unions of `d`-cubes with rectilinear
embeddings to `Disk^fr_{d⊂n}`, is an equivalence onto this part, and so is restriction of algebras
along it.

## Main results

* `Supplements.MarkedSlices.isFullyFaithful_operadicNerveMap`: a functor that preserves disjoint
  unions and is a homotopy equivalence on spaces of maps is fully faithful on operadic nerves.
* `Supplements.MarkedSlices.exists_isEquivalenceOver_markedSlices`: `markedSlices` is an
  equivalence onto the full part of `Disk^fr_{d⊂n}` on the unions of pairs.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*,
Proposition 4.8.
-/

universe u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory CoherentNerve InfinityCat
open FactorizationHomology ChainFactorization RefinedNotions FieldTheoryResults.DefectTriple
open InfinityCat.OperadicNerve

noncomputable section

namespace Supplements.MarkedSlices

section

variable {C C' : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'}

/-- A functor that preserves disjoint unions and is a homotopy equivalence on spaces of maps is
fully faithful on operadic nerves. -/
theorem isFullyFaithful_operadicNerveMap (hG : KeepsDisjoint U U' G)
    (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)
    (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
    (hinj' : ∀ {a b : C'} (f : a ⟶ b), Function.Injective (U'.map f))
    (hU : ∀ (ι : Type) [Finite ι] (M : ι → C), ∃ (S : C) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion U M S inc ∧
        IsDisjointUnion U' (fun i => G.obj (M i)) (G.obj S) fun i => G.map (inc i))
    (he : ∀ a b : C, ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b) (G.obj a ⟶ G.obj b),
      ∀ f, e.toFun f = G.map f) :
    InfinityCat.IsFullyFaithful (operadicNerveMap (hC := hC) (hC' := hC') hG hcont) := by
  have : ∀ a b : Fam U hC, KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : ∀ a b : Fam U' hC', KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  first
    | refine FurtherTheorems.FramedDisks.isFullyFaithful_mapOfEnriched _ fun X Y => ?_
    | refine FramedDisks.isFullyFaithful_mapOfEnriched _ fun X Y => ?_
    | refine Models.FurtherTheorems.FramedDisks.isFullyFaithful_mapOfEnriched _ fun X Y => ?_
    | refine Models.FurtherTheorems.isFullyFaithful_mapOfEnriched _ fun X Y => ?_
    | refine Canon.FurtherTheorems.isFullyFaithful_mapOfEnriched _ fun X Y => ?_
    | refine FurtherTheorems.isFullyFaithful_mapOfEnriched _ fun X Y => ?_
  obtain ⟨e, he⟩ := exists_homotopyEquiv_familyFunctor (hC' := hC') hG hinj hinj' hU he X Y
  have h := CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv
    (S := TopCat.of (X ⟶ Y))
    (T := TopCat.of (familyObj (U' := U') (hC' := hC') G X ⟶ familyObj G Y))
    (TopCat.ofHom e.toFun) ⟨e.invFun, e.left_inv, e.right_inv⟩
  rwa [show TopCat.ofHom e.toFun = TopCat.ofHom ⟨fun F => (familyFunctor hG).map F,
    continuous_familyFunctor_map hG hcont X Y⟩ from TopCat.hom_ext (ContinuousMap.ext he)] at h

end

variable {d n : ℕ}

/-- The slices of a disjoint union of cubes are that of the pairs. -/
theorem exists_union_sliceEmbedding (h : d ≤ n) (ι : Type) [Finite ι] (M : ι → CubeObj d) :
    ∃ (S : CubeObj d) (inc : ∀ i, M i ⟶ S), IsDisjointUnion (CubeObj.points d) M S inc ∧
      IsDisjointUnion (MarkedCubes.points d n) (fun i => (sliceEmbedding h).obj (M i))
        ((sliceEmbedding h).obj S) fun i => (sliceEmbedding h).map (inc i) := by
  obtain ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
  refine ⟨S, _, isDisjointUnion_cubeObj M S e, ?_⟩
  have hu := MarkedCubes.isDisjointUnion_inclOf (M := fun i => (sliceEmbedding h).obj (M i))
    (S := (sliceEmbedding h).obj S) e fun _ _ => rfl
  refine Eq.mp (congrArg (IsDisjointUnion _ _ _) (funext fun i => ?_)) hu
  exact Subtype.ext (extendEmb_inclCubes h M S e i).symm

/-- The map of the little cubes to the framed disks and pairs is fully faithful. -/
theorem isFullyFaithful_markedSlices (h : d ≤ n) :
    InfinityCat.IsFullyFaithful (markedSlices h) := by
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (markedDiskOp d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  exact isFullyFaithful_comp_of_quasicategory
    (isEquivalence_of_isIso (cubesAsNerve d).toIso.hom).isFullyFaithful_mapSpace
    (isFullyFaithful_operadicNerveMap (hC := CubeObj.continuous_comp)
      (hC' := MarkedCubes.continuous_comp) (keepsDisjoint_sliceEmbedding h)
      (continuous_sliceEmbedding_map h) (fun f => f.1.injective_map) (fun f => f.1.injective_map)
      (exists_union_sliceEmbedding h) fun a b => exists_homotopyEquiv_sliceEmbedding h)

variable (d n) in
/-- The disjoint unions of pairs `ℝ^d ⊂ ℝ^n`, with all their framed embeddings. -/
abbrev pairFamilies : (markedDiskOp d n).Subcomplex :=
  InfinityCat.fullSubcomplex (markedDiskOp d n)
    {v | ∀ i c, ((OperadicNerve.family v).2 i).marked c = true}

/-- The unions of `d`-cubes with rectilinear embeddings as unions of pairs. -/
def slicesToPairs (h : d ≤ n) : (cubeFamilies.{1} d : SSet.{1}) ⟶ (pairFamilies d n : SSet.{1}) :=
  Subcomplex.lift (markedSlices h) <| by
    rintro m _ ⟨S, rfl⟩ v i c
    rfl

/-- A union of slices lies over the same pointed set as the union of cubes. -/
theorem slicesToPairs_comp_proj (h : d ≤ n) :
    slicesToPairs h ≫ (pairFamilies d n).ι ≫ markedDiskOp.proj d n = cubeFamilies.proj d :=
  (isSymMonFunctor_markedSlices h).1

/-- The unions of slices are the unions of pairs. -/
theorem exists_slicesToPairs_app_eq (h : d ≤ n) (v : (pairFamilies d n : SSet.{1}) _⦋0⦌) :
    ∃ w, (slicesToPairs h).app _ w = v := by
  have hv : ∀ i c, ((OperadicNerve.family v.1).2 i).marked c = true :=
    (vertex_mem_fullSubcomplex_iff _).1 v.2
  refine ⟨(cubesAsNerve d).inv.app _ (OperadicNerve.vertex
    ⟨(OperadicNerve.family v.1).1, fun i => ⟨((OperadicNerve.family v.1).2 i).card⟩⟩),
      Subtype.ext ?_⟩
  change (operadicNerveMap _ _).app _
    ((cubesAsNerve d).hom.app _ ((cubesAsNerve d).inv.app _ _)) = _
  rw [Iso.inv_hom_id_app_apply]
  exact CoherentNerve.vertex_ext (Sigma.ext rfl (heq_of_eq (funext fun i =>
    congrArg (MarkedCubes.mk _) (funext fun c => (hv i c).symm))))

/-- **Little `d`-cubes are the pairs `ℝ^d ⊂ ℝ^n`**: their rectilinear embeddings are all framed
embeddings of the pairs up to homotopy. -/
theorem isEquivalence_slicesToPairs (h : d ≤ n) : IsEquivalence (slicesToPairs h) := by
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (markedDiskOp d n) := inferInstanceAs (Quasicategory (OperadicNerve _ _))
  refine isEquivalence_of_isFullyFaithful (isFullyFaithful_of_comp_fullInclusion
    (isFullInclusion_infinityCat_fullSubcomplex _)
      (isFullyFaithful_markedSlices h).toQuasicategory) fun v => ?_
  obtain ⟨w, rfl⟩ := exists_slicesToPairs_app_eq h v
  exact ⟨w, Edge.id _, isInvertibleEdge_id _⟩

/-- The unions of pairs have disjoint unions. -/
theorem isCoCartesianFibration_pairFamilies (h : d ≤ n) :
    IsCoCartesianFibration ((pairFamilies d n).ι ≫ markedDiskOp.proj d n) := by
  have : Quasicategory (markedDiskOp d n) := inferInstanceAs (Quasicategory (OperadicNerve _ _))
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _, fun x f hf => ?_⟩
  obtain ⟨w, rfl⟩ := exists_slicesToPairs_app_eq h x
  have hs := slicesToPairs_comp_proj h
  rw [← NatTrans.comp_app_apply, hs] at hf
  obtain ⟨e, rfl, he, hc⟩ := (isCoCartesianFibration_cubeFamilies.{1} d).2 w f hf
  refine ⟨(slicesToPairs h).app _ e, (NatTrans.naturality_apply (slicesToPairs h) _ e).symm, ?_,
    (FieldTheoryResults.DefectTriple.isSymMonFunctor_of_isEquivalence
      (isEquivalence_slicesToPairs h) hs).2 e hc⟩
  rw [← NatTrans.comp_app_apply, hs, he]

/-- **The map `markedSlices` is an equivalence onto the full part `D` of `Disk^fr_{d⊂n}` on the
disjoint unions of pairs `ℝ^d ⊂ ℝ^n`**, with all their framed embeddings: it is the inclusion of
`D` after an equivalence `u` over the pointed finite sets, and restriction along `u` is an
equivalence from the algebras over `D` in any symmetric monoidal `V` to those over the little
cubes. -/
theorem exists_isEquivalenceOver_markedSlices (h : d ≤ n) :
    ∃ (D : (markedDiskOp d n).Subcomplex) (u : (cubeFamilies.{1} d : SSet.{1}) ⟶ (D : SSet.{1})),
      u ≫ D.ι = markedSlices h ∧
      D = InfinityCat.fullSubcomplex (markedDiskOp d n)
        {v | ∀ i c, ((OperadicNerve.family v).2 i).marked c = true} ∧
      IsEquivalenceOver (cubeFamilies.proj d) (D.ι ≫ markedDiskOp.proj d n) u ∧
      ∀ {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q], ∃ R,
        IsRestrictionAlong (cubeFamilies.proj d) (D.ι ≫ markedDiskOp.proj d n) q u R ∧
          IsEquivalence R := by
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have he := isEquivalence_slicesToPairs h
  have hp := isCoCartesianFibration_cubeFamilies.{1} d
  have hD := isCoCartesianFibration_pairFamilies h
  have hs := slicesToPairs_comp_proj h
  refine ⟨pairFamilies d n, slicesToPairs h, rfl, rfl, he.isEquivalenceOver hp hD hs,
    fun {V} q _ => ?_⟩
  have := hD.1
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨R, hR⟩ := exists_isRestrictionAlong (q := q)
    (FieldTheoryResults.DefectTriple.isSymMonFunctor_of_isEquivalence he hs)
  exact ⟨R, hR, isEquivalence_restriction_of_isEquivalence hp he hs hR⟩

end Supplements.MarkedSlices

end
