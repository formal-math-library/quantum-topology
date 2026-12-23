/-
Framings of embeddings of disks and pairs may be asked to split along the submanifold.
-/
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveFiniteUnions
import Canon.Lemmas.Supplements.Proofs.MarkedSlices
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Split framings along the submanifold

A morphism of `Disk^fr_{d⊂n}` is an embedding with a homotopy of framings that carries `ℝ^d × 0`
into itself along the submanifold.  The framing of the normal directions is then the induced one on
the quotient.  One may also ask for a splitting, which means that the homotopy carries `0 × ℝ^(n-d)`
into itself as well.  Up to homotopy this is no condition: an embedding deforms to its linearisation
at the centres, which is split, and the deformation keeps the embeddings that are split.

## Main definitions and results

* `Supplements.SplitFramings.splitFramings d n`: the embeddings with split framings.
* `Supplements.SplitFramings.exists_homotopyEquiv_splitFramings`: on each space of embeddings
  their inclusion is a homotopy equivalence.
* `Supplements.SplitFramings.exists_isEquivalenceOver_splitFramings`: the disks and pairs with
  these embeddings are equivalent to `Disk^fr_{d⊂n}`.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*, Section 4.3.
-/

universe v u

open CategoryTheory Topology SSet Simplicial InfinityCat FactorizationHomology ChainFactorization
open FactorizationHomology.CubeDeformation FieldTheoryResults.DefectTriple FurtherTheorems.FramedDisks
open scoped unitInterval

noncomputable section

namespace Supplements.SplitFramings

section Wide

variable {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (P : MorphismProperty C) [P.IsMultiplicative]

/-- A wide subcategory of a topological category has the subspace topologies. -/
local instance topologicalSpaceWide (X Y : WideSubcategory P) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f => f.hom) inferInstance

/-- The morphisms of a wide subcategory are a subspace. -/
theorem isEmbedding_hom (X Y : WideSubcategory P) :
    IsEmbedding fun f : X ⟶ Y => (f.hom : X.obj ⟶ Y.obj) :=
  ⟨⟨rfl⟩, fun _ _ h => WideSubcategory.hom_ext P h⟩

/-- Composition in a wide subcategory is continuous. -/
theorem continuous_comp_wide
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (X Y Z : WideSubcategory P) : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  (isEmbedding_hom P X Z).continuous_iff.2 ((hC _ _ _).comp
    (((isEmbedding_hom P X Y).continuous.comp continuous_fst).prodMk
      ((isEmbedding_hom P Y Z).continuous.comp continuous_snd)))

variable {P} {U : C ⥤ Type v} {ι : Type}

/-- A disjoint union is one in a wide subcategory that contains its inclusions and every morphism
whose restrictions it contains. -/
theorem isDisjointUnion_wide (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion U M S inc) (hi : ∀ i, P (inc i))
    (hP : ∀ {Z : C} (f : S ⟶ Z), (∀ i, P (inc i ≫ f)) → P f) :
    IsDisjointUnion (wideSubcategoryInclusion P ⋙ U) (fun i => ⟨M i⟩) ⟨S⟩
      fun i => ⟨inc i, hi i⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun Z => ?_, fun Z f hf hd => ?_⟩
  · refine IsEmbedding.of_comp (g := fun (f : ∀ i, (⟨M i⟩ : WideSubcategory P) ⟶ Z) i => (f i).hom)
      ?_ ?_ ?_
    · exact continuous_pi fun i => (continuous_comp_wide P hC _ _ _).comp
        (continuous_const.prodMk continuous_id)
    · exact continuous_pi fun i => (isEmbedding_hom P _ _).continuous.comp (continuous_apply i)
    · exact (h.2.2.2.1 Z.obj).comp (isEmbedding_hom P ⟨S⟩ Z)
  · obtain ⟨g, hg⟩ := h.2.2.2.2 Z.obj (fun i => (f i).hom) hf hd
    exact ⟨⟨g, hP g fun i => (hg i).symm ▸ (f i).property⟩,
      fun i => WideSubcategory.hom_ext P (hg i)⟩

end Wide

attribute [local instance] topologicalSpaceWide

variable {d n : ℕ}

/-- The framings of an embedding of disks and pairs split along the submanifold: there every stage
of the homotopy of framings carries the subspace `0 × ℝ^(n-d)` into itself. -/
def splitFramings (d n : ℕ) : MorphismProperty (MarkedCubes d n) := fun a _ f =>
  ∀ p ∈ a.submanifold, ∀ t : I,
    Set.MapsTo ((f.1.path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      {x | ∀ i : Fin n, (i : ℕ) < d → x i = 0} {x | ∀ i : Fin n, (i : ℕ) < d → x i = 0}

instance : (splitFramings d n).IsMultiplicative where
  id_mem _ _ _ _ _ hv := hv
  comp_mem f g hf hg p hp t v hv := by
    change (((g.1.comp f.1).path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v ∈ _
    rw [Emb1.comp_path_apply]
    exact hg (f.1.map p) ((f.2.1 p).2 hp) t (hf p hp t hv)

/-- The matrices of the path of a rectilinear map keep the normal coordinates. -/
theorem twist_mapsTo (ρ : RectMap n) (t : ℝ) :
    Set.MapsTo ((ρ.twist t : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      {x | ∀ i : Fin n, (i : ℕ) < d → x i = 0} {x | ∀ i : Fin n, (i : ℕ) < d → x i = 0} :=
  fun v hv i hi => by
    change RectMap.diagCLM _ v i = 0
    rw [RectMap.diagCLM_apply, hv i hi, mul_zero]

variable {a b : MarkedCubes d n}

/-- Shrinking cubes keeps split framings. -/
theorem splitFramings_shrunkMarked {e : a ⟶ b} (he : splitFramings d n e) (τ : I) :
    splitFramings d n (shrunkMarked e τ) := by
  intro p hp t v hv
  change (((e.1.comp (shrink (small e) τ)).path (p, t) : GLn n) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v ∈ _
  rw [Emb1.comp_path_apply]
  exact he _ (((isMarkedEmbedding_shrink e τ).1 p).2 hp) t (twist_mapsTo _ _ hv)

/-- Linearising keeps split framings. -/
theorem splitFramings_linearisedMarked {e : a ⟶ b} (he : splitFramings d n e) (p : Stage) :
    splitFramings d n (linearisedMarked e p) := by
  rintro ⟨c, y⟩ ⟨hc, hy⟩ t v hv
  change ((linPath (small e) p ((c, y), t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v ∈ _
  rw [linPath, Units.val_mul]
  exact he (c, half _) ⟨hc, half_mem_axis (by
    simpa [radial] using add_smul_mem_axis (x := 0) (fun _ _ => rfl)
      ((smul_mem_axis_iff ((small e).2 c).1.1.ne' y.1).2 hy) (p.1.1 : ℝ))⟩ _
    (twist_mapsTo (scaling (small e) 1 c) (t : ℝ) hv)

/-- The framings of a linearisation at the centres split. -/
theorem splitFramings_linearisedLast (e : a ⟶ b) : splitFramings d n (linearisedLast a b e) := by
  rintro ⟨c, y⟩ - t v hv
  change ((linPath (small e) lastStage ((c, y), t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v ∈ _
  have h₀ : ∀ q, (small e).1.1.path (q, 0) = 1 := (isEmb1_inl_iff.1 e.1.2).2.1
  rw [linPath, show lastStage.1.2 * t = 0 from zero_mul t, h₀, one_mul]
  exact twist_mapsTo _ _ hv

/-- **Split framings are no condition up to homotopy**: the inclusion of the embeddings with split
framings is a homotopy equivalence. -/
theorem exists_homotopyEquiv_splitFramings (X Y : WideSubcategory (splitFramings d n)) :
    ∃ e : ContinuousMap.HomotopyEquiv (X ⟶ Y) (X.obj ⟶ Y.obj), ∀ f, e.toFun f = f.hom := by
  have hX := isEmbedding_hom (splitFramings d n) X Y
  let i : C(X ⟶ Y, X.obj ⟶ Y.obj) := ⟨fun f => f.hom, hX.continuous⟩
  let r : C(X.obj ⟶ Y.obj, X ⟶ Y) :=
    ⟨fun e => ⟨linearisedLast X.obj Y.obj e, splitFramings_linearisedLast e⟩,
      hX.continuous_iff.2 (linearisedLast X.obj Y.obj).continuous⟩
  have hs : Continuous fun q : I × (X ⟶ Y) => small q.2.hom :=
    continuous_small.comp (hX.continuous.comp continuous_snd)
  have h₀ : stageAt 0 = ⟨(1, 1), Or.inl rfl⟩ := stageAt_zero
  have h₁ : stageAt 1 = lastStage := Subtype.ext (Prod.ext
    (Set.projIcc_of_le_left zero_le_one (by simp)) (Set.projIcc_of_le_left zero_le_one (by simp)))
  let m : C(X ⟶ Y, X ⟶ Y) :=
    ⟨fun e => ⟨shrunkMarked e.hom 1, splitFramings_shrunkMarked e.property 1⟩,
      hX.continuous_iff.2 ((continuous_shrunk.comp ((continuous_small.comp hX.continuous).prodMk
        continuous_const)).subtype_mk _)⟩
  let A : ContinuousMap.Homotopy (ContinuousMap.id (X ⟶ Y)) m :=
    { toFun := fun q => ⟨shrunkMarked q.2.hom q.1, splitFramings_shrunkMarked q.2.property q.1⟩
      continuous_toFun := hX.continuous_iff.2
        ((continuous_shrunk.comp (hs.prodMk continuous_fst)).subtype_mk _)
      map_zero_left := fun e => WideSubcategory.hom_ext _ (Subtype.ext (shrunk_zero (small e.hom)))
      map_one_left := fun _ => rfl }
  let B : ContinuousMap.Homotopy m (r.comp i) :=
    { toFun := fun q => ⟨linearisedMarked q.2.hom (stageAt q.1),
        splitFramings_linearisedMarked q.2.property _⟩
      continuous_toFun := hX.continuous_iff.2 ((continuous_linearised.comp
        (hs.prodMk (continuous_stageAt.comp continuous_fst))).subtype_mk _)
      map_zero_left := fun e => WideSubcategory.hom_ext _ (Subtype.ext (by
        change linearised (small e.hom) (stageAt 0) = shrunk (small e.hom) 1
        rw [h₀, shrunk_one]))
      map_one_left := fun e => WideSubcategory.hom_ext _ (Subtype.ext
        (congrArg (linearised (small e.hom)) h₁)) }
  exact ⟨⟨i, r, ⟨(A.trans B).symm⟩,
    (exists_homotopy_linearised X.obj Y.obj).map ContinuousMap.Homotopy.symm⟩, fun _ => rfl⟩

section Unions

variable {ι : Type} {M : ι → MarkedCubes d n} {S : MarkedCubes d n}
  (e : (Σ i, Fin (M i).card) ≃ Fin S.card) (hS : ∀ i c, S.marked (e ⟨i, c⟩) = (M i).marked c)

/-- The framings of the inclusions in a union split. -/
theorem splitFramings_inclOf (i : ι) : splitFramings d n (MarkedCubes.inclOf e hS i) :=
  fun _ _ _ _ hv => hv

/-- The framings of an embedding of a union split when those of its restrictions do. -/
theorem splitFramings_of_inclOf_comp {Z : MarkedCubes d n} (f : S ⟶ Z)
    (h : ∀ i, splitFramings d n (MarkedCubes.inclOf e hS i ≫ f)) : splitFramings d n f := by
  rintro ⟨c', y⟩ hp t
  obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective c'
  have h' := h i (c, y) (((MarkedCubes.inclOf e hS i).2.1 _).1 hp) t
  change Set.MapsTo ((f.1.path ((e ⟨i, c⟩, y), t) * (1 : GLn n) : GLn n) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) _ _ at h'
  rwa [mul_one] at h'

/-- A union of disks and pairs is one for the embeddings with split framings. -/
theorem isDisjointUnion_splitFramings [Finite ι] :
    IsDisjointUnion (wideSubcategoryInclusion (splitFramings d n) ⋙ MarkedCubes.points d n)
      (fun i => ⟨M i⟩) ⟨S⟩ fun i => ⟨MarkedCubes.inclOf e hS i, splitFramings_inclOf e hS i⟩ :=
  isDisjointUnion_wide MarkedCubes.continuous_comp (MarkedCubes.isDisjointUnion_inclOf e hS) _
    (splitFramings_of_inclOf_comp e hS)

end Unions

/-- There are finite unions for the embeddings with split framings. -/
theorem exists_union_splitFramings (ι : Type) [Finite ι]
    (M : ι → WideSubcategory (splitFramings d n)) :
    ∃ (S : WideSubcategory (splitFramings d n)) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion (wideSubcategoryInclusion (splitFramings d n) ⋙ MarkedCubes.points d n)
          M S inc ∧ IsDisjointUnion (MarkedCubes.points d n) (fun i => (M i).obj) S.obj
            fun i => (inc i).hom := by
  obtain ⟨e⟩ : Nonempty ((Σ i, Fin (M i).obj.card) ≃ Fin (Nat.card (Σ i, Fin (M i).obj.card))) :=
    ⟨Finite.equivFin _⟩
  have hm (i c) : (M (e.symm (e ⟨i, c⟩)).1).obj.marked (e.symm (e ⟨i, c⟩)).2 =
      (M i).obj.marked c := by
    rw [e.symm_apply_apply]
  let S : MarkedCubes d n := ⟨_, fun c => (M (e.symm c).1).obj.marked (e.symm c).2⟩
  exact ⟨⟨S⟩, _, isDisjointUnion_splitFramings e hm,
    MarkedCubes.isDisjointUnion_inclOf (M := fun i => (M i).obj) (S := S) e hm⟩

/-- **Disks and pairs with split framings**: the embeddings whose homotopies of framings carry,
along the submanifold, the subspace `0 × ℝ^(n-d)` into itself as well as `ℝ^d × 0` give a symmetric
monoidal ∞-category that is equivalent to `Disk^fr_{d⊂n}`. -/
theorem exists_isEquivalenceOver_splitFramings (d n : ℕ) :
    ∃ (P : MorphismProperty (MarkedCubes d n)) (_ : P.IsMultiplicative)
      (u : OperadicNerve (wideSubcategoryInclusion P ⋙ MarkedCubes.points d n)
        (continuous_comp_wide P MarkedCubes.continuous_comp) ⟶ markedDiskOp d n),
      (∀ {a b : MarkedCubes d n} (f : a ⟶ b), P f ↔ ∀ p ∈ a.submanifold, ∀ t : I,
        Set.MapsTo ((f.1.path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
          {x | ∀ i : Fin n, (i : ℕ) < d → x i = 0} {x | ∀ i : Fin n, (i : ℕ) < d → x i = 0}) ∧
        IsEquivalenceOver (OperadicNerve.proj _ _) (markedDiskOp.proj d n) u := by
  have hU := exists_union_splitFramings (d := d) (n := n)
  have hC := continuous_comp_wide (splitFramings d n) MarkedCubes.continuous_comp
  have hG : KeepsDisjoint (wideSubcategoryInclusion (splitFramings d n) ⋙ MarkedCubes.points d n)
    (MarkedCubes.points d n) (wideSubcategoryInclusion (splitFramings d n)) :=
    ⟨fun _ h => h, fun _ _ h => h⟩
  have hc := fun X Y : WideSubcategory (splitFramings d n) =>
    (isEmbedding_hom (splitFramings d n) X Y).continuous
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have he : IsEquivalence
      (operadicNerveMap (hC := hC) (hC' := MarkedCubes.continuous_comp) hG hc) := by
    refine isEquivalence_of_isFullyFaithful (MarkedSlices.isFullyFaithful_operadicNerveMap hG hc
      (fun f => f.hom.1.injective_map) (fun f => f.1.injective_map) hU
        exists_homotopyEquiv_splitFramings).toQuasicategory fun v => ?_
    obtain ⟨w, rfl⟩ : ∃ w, (operadicNerveMap (hC := hC) hG hc).app _ w = v :=
      ⟨OperadicNerve.vertex ⟨(OperadicNerve.family v).1, fun i => ⟨(OperadicNerve.family v).2 i⟩⟩,
        CoherentNerve.vertex_ext rfl⟩
    exact ⟨w, Edge.id _, isInvertibleEdge_id _⟩
  exact ⟨splitFramings d n, inferInstance, _, fun _ => Iff.rfl, he.isEquivalenceOver
    (OperadicNerve.isSymmetricMonoidal_of_exists_isDisjointUnion fun ι _ M =>
      let ⟨S, inc, h, _⟩ := hU ι M; ⟨S, inc, h⟩).isCoCartesianFibration
    (isSymmetricMonoidal_markedDiskOp d n).isCoCartesianFibration
    (operadicNerveMap_comp_proj hG hc)⟩

end Supplements.SplitFramings

end
