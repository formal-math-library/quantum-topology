/-
CoCartesian lifts among finite families of singular manifolds.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily
import Canon.Lemmas.Topology.Conical.FamilyVertices

/-!
# Disjoint unions give coCartesian lifts of families of singular manifolds

Let a map of pointed index sets be given out of a family of singular manifolds.  The family of
the disjoint unions of the members over each index, with the inclusions, is a strictly
coCartesian lift, provided that families of open embeddings of the summands with disjoint images
assemble to one of the disjoint union.  If, moreover, the mapping spaces of families are Kan
complexes, the map from families to pointed finite sets is a coCartesian fibration.

## Main results

* `Topology.SnglrFam.pushHom`: the morphism to the family of disjoint unions.
* `Topology.SnglrFam.isStrictlyCoCartesian_pushHom`: it is strictly coCartesian.
* `Topology.SnglrFam.isCoCartesianFibration_proj`: the fibration.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

open ConicallySmoothStratifiedSpace

/-- Families of open embeddings of the summands of a finite disjoint union with disjoint images
at every parameter assemble to a family of open embeddings of the union. -/
def HasCopairs : Prop :=
  ∀ {ι : Type} [Fintype ι] (X : ι → ConicallySmoothStratifiedSpace)
    (Y : ConicallySmoothStratifiedSpace) (p : ℕ)
    (f : ∀ i, (Fin p → ℝ) × (X i).carrier → Y.carrier),
    (∀ i, IsOpenEmbeddingFamily (Fin p → ℝ) (f i)) →
    (∀ i j, i ≠ j → ∀ t, Disjoint (range fun x => f i (t, x)) (range fun x => f j (t, x))) →
      IsOpenEmbeddingFamily (X := ConicallySmoothStratifiedSpace.disjointUnion X) (Fin p → ℝ)
        (copair X f)

variable (X : SnglrFam) {l : ℕ} (α : Fin X.card → Option (Fin l))

/-- The members over an index. -/
abbrev fibreMem (j : Fin l) (i : {i : Fin X.card // α i = some j}) :
    ConicallySmoothStratifiedSpace :=
  (X.mem i.1).space

/-- The family of the disjoint unions over the indices of the target. -/
def push : SnglrFam :=
  ⟨l, fun j => ConicallySmoothStratifiedSpace.disjointUnion (fibreMem X α j)⟩

/-- The morphism to the family of disjoint unions: the inclusions. -/
def pushHom : X ⟶ push X α :=
  ⟨⟨α, fun i j h => ⟨fun z => pointMk (fibreMem X α j) ⟨i, h⟩ z.2,
      isOpenEmbeddingFamily_pointMk (fibreMem X α j) ⟨i, h⟩⟩⟩,
    fun i i' j h h' hne _ => disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ => hne (congrArg Subtype.val
      (congrArg Sigma.fst (hx.trans hy.symm) :
        (⟨i, h⟩ : {i : Fin X.card // α i = some j}) = ⟨i', h'⟩))⟩

@[simp] theorem index_pushHom : (pushHom X α).index = α := rfl

/-- Lying over a morphism of index sets is having this map of indices. -/
theorem over_iff {Y Z : SnglrFam} (γ : indexFunctor.obj Y ⟶ indexFunctor.obj Z)
    {d : SimplexCategoryᵒᵖ} (x : (sHom Y Z).obj d) :
    CoherentNerve.Over indexFunctor γ x ↔ HomSimplex.index x = γ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- A constant simplex of morphisms of families is the morphism pulled back to the simplex. -/
theorem constSimplex_eq {Y Z : SnglrFam} (e : Y ⟶ Z) (d : SimplexCategoryᵒᵖ) :
    CoherentNerve.constSimplex e d = (homSpace Y Z).map (d.unop.const ⦋0⦌ 0).op e :=
  congrArg ((homSpace Y Z).map (d.unop.const ⦋0⦌ 0).op) ((SSet.unitHomEquiv _).apply_symm_apply e)

/-- The inclusions exhibit the family of disjoint unions as a strictly coCartesian lift. -/
theorem isStrictlyCoCartesian_pushHom (hcop : HasCopairs) :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor (pushHom X α) := by
  intro Z β d x hx
  rw [over_iff] at hx
  have hxi : ∀ i, HomSimplex.index x i = (α i).bind β := fun i => congrFun hx i
  have hmem : ∀ (j : Fin l) (k : Fin Z.card) (_ : β j = some k)
      (i : {i : Fin X.card // α i = some j}), HomSimplex.index x i.1 = some k :=
    fun j k h i => (hxi i.1).trans (by rw [i.2]; exact h)
  let part : ∀ (j : Fin l) (k : Fin Z.card), β j = some k →
      ∀ i : {i : Fin X.card // α i = some j},
        (Fin d.unop.len → ℝ) × (fibreMem X α j i).carrier → (Z.mem k).space.carrier :=
    fun j k h i => (HomSimplex.map x i.1 k (hmem j k h i)).1
  have hdis : ∀ j k h, ∀ i i' : {i : Fin X.card // α i = some j}, i ≠ i' → ∀ t,
      Disjoint (range fun z => part j k h i (t, z)) (range fun z => part j k h i' (t, z)) :=
    fun j k h i i' hne t => HomSimplex.disjoint x i.1 i'.1 k (hmem j k h i) (hmem j k h i')
      (fun e => hne (Subtype.ext e)) t
  let y : HomSimplex (push X α) Z d :=
    ⟨⟨β, fun j k h => ⟨copair (fibreMem X α j) (part j k h),
      hcop _ _ _ _ (fun i => (HomSimplex.map x i.1 k (hmem j k h i)).2) (hdis j k h)⟩⟩,
      fun j j' k h h' hne t => disjoint_left.2 fun p ⟨a, ha⟩ ⟨b, hb⟩ => by
        obtain ⟨i, u⟩ := a
        obtain ⟨i', u'⟩ := b
        refine disjoint_left.1 (HomSimplex.disjoint x i.1 i'.1 k (hmem j k h i) (hmem j' k h' i')
          (fun e => hne (Option.some_injective _ (i.2.symm.trans (e ▸ i'.2)))) t)
          ⟨u, ha⟩ ⟨u', hb⟩⟩
  refine ⟨y, ⟨(over_iff β _).2 rfl, ?_⟩, fun y' ⟨hy', hxy⟩ => ?_⟩
  · change compSimplex (CoherentNerve.constSimplex (pushHom X α) d) y = x
    rw [constSimplex_eq]
    refine HomSimplex.ext' (funext fun i => (hxi i).symm) fun i k e e' => Subtype.ext ?_
    obtain ⟨j, hj, hk⟩ := exists_of_bind_eq
      (f := (homSpace X (push X α)).map (d.unop.const ⦋0⦌ 0).op (pushHom X α)) (g := y) e
    change (compMap _ y i k e).1 = _
    rw [compMap_eq _ y e hj hk]
    rfl
  · rw [over_iff] at hy'
    refine HomSimplex.ext' hy' fun j k e e' => Subtype.ext (funext fun z => ?_)
    obtain ⟨t, i, u⟩ := z
    have hxy' : compSimplex (CoherentNerve.constSimplex (pushHom X α) d) y' = x := hxy
    rw [constSimplex_eq] at hxy'
    subst hxy'
    show (HomSimplex.map y' j k e).1 (t, pointMk (fibreMem X α j) i u) =
      (compMap ((homSpace X (push X α)).map (d.unop.const ⦋0⦌ 0).op (pushHom X α)) y' i.1 k
        (hmem j k e' i)).1 (t, u)
    rw [compMap_eq _ y' (hmem j k e' i) (show α i.1 = some j from i.2) e]
    rfl

/-- Families of singular manifolds are a coCartesian fibration over pointed finite sets, when
their mapping spaces are Kan complexes and disjointly embedded families assemble. -/
theorem isCoCartesianFibration_proj [∀ X Y : SnglrFam, KanComplex (sHom X Y)]
    (hcop : HasCopairs) : IsCoCartesianFibration snglrTensorNerve.proj := by
  have : Quasicategory snglrTensorNerve :=
    inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _, fun x f hf => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : SnglrFam, x = famVertex X := ⟨_, eq_ofNerve_mk₀ x⟩
  have hf' : NFin.δ 1 f = NFin.pt X.card := hf.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  refine ⟨(CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (pushHom X α)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)),
    CoherentNerve.toNerveApp_ofNerve_mk₁ _ (pushHom X α), ?_⟩
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor
    isConstantOnEdges_indexFunctor snglrTensorNerve.proj (fun _ _ => rfl) _
    (isStrictlyCoCartesian_pushHom X α hcop)

end Topology.SnglrFam
