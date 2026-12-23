/-
The spaces of morphisms of families of singular manifolds are Kan complexes.
-/
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily
import Canon.Topology.Stratified.Conical.Families

/-!
# Families of singular manifolds: spaces of morphisms

Morphisms of families with a given map of index sets are, member of the target by member, open
embeddings of the disjoint unions of the members over it.  So they form Kan complexes when the
spaces of open embeddings do, and then the coherent nerves of singular manifolds and of their
families are quasicategories.

## Main results

* `Topology.SnglrFam.kanComplex_sHom_of_embeddingSpace`.
* `Topology.quasicategory_snglrNerve_of_embeddingSpace`,
  `Topology.quasicategory_snglrTensorNerve_of_embeddingSpace`.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory Set

noncomputable section

namespace Topology

namespace SnglrFam

open ConicallySmoothStratifiedSpace

variable {X Y : SnglrFam} {d : SimplexCategoryᵒᵖ} (ι : Fin X.card → Option (Fin Y.card))
  (l : Fin Y.card)

/-- The union of the members of `X` which an index map sends to `l`. -/
def fibreUnion : ConicallySmoothStratifiedSpace :=
  disjointUnion fun m : {m // ι m = some l} => (X.mem m).space

/-- The embedding of the union of the members over `l` that a simplex of morphisms is. -/
def fibreSimplex (a : HomSimplex X Y d) (h : a.index = ι) :
    (embeddingSpace (fibreUnion ι l) (Y.mem l).space).obj d :=
  ⟨copair _ fun m : {m // ι m = some l} => (a.map m.1 l ((congrFun h m.1).trans m.2)).1,
    isOpenEmbeddingFamily_copair (fun m => (a.map m.1 l ((congrFun h m.1).trans m.2)).2)
      fun m m' hne t => a.disjoint m.1 m'.1 l _ _ (fun e => hne (Subtype.ext e)) t⟩

theorem map_fibreSimplex {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : HomSimplex X Y d)
    (h : a.index = ι) :
    (embeddingSpace _ _).map θ (fibreSimplex ι l a h) =
      fibreSimplex ι l ((homSpace X Y).map θ a) h :=
  rfl

theorem fibreSimplex_congr {a a' : HomSimplex X Y d} (e : a = a') (h : a.index = ι)
    (h' : a'.index = ι) : fibreSimplex ι l a h = fibreSimplex ι l a' h' := by
  subst e; rfl

/-- The morphism given by embeddings of the unions of the members over each target. -/
def ofFibres (g : ∀ l, (embeddingSpace (fibreUnion ι l) (Y.mem l).space).obj d) :
    HomSimplex X Y d :=
  ⟨⟨ι, fun i j h => (embeddingSpace.comp _ _ _).app d
      (⟨_, isOpenEmbeddingFamily_pointMk (E := Fin d.unop.len → ℝ)
        (fun m : {m // ι m = some j} => (X.mem m).space) ⟨i, h⟩⟩, g j)⟩,
    fun i i' j h h' hne t => disjoint_left.2 fun y ⟨x, hx⟩ ⟨x', hx'⟩ => by
      have e := congrArg Prod.snd ((g j).2.1.injective
        (a₁ := (t, pointMk (fun m : {m // ι m = some j} => (X.mem m).space) ⟨i, h⟩ x))
        (a₂ := (t, pointMk (fun m : {m // ι m = some j} => (X.mem m).space) ⟨i', h'⟩ x'))
        (Prod.ext rfl (hx.trans hx'.symm)))
      exact hne (congrArg Subtype.val (congrArg Sigma.fst e))⟩

theorem ofFibres_fibreSimplex (a : HomSimplex X Y d) (h : a.index = ι) :
    ofFibres ι (fun l => fibreSimplex ι l a h) = a :=
  HomSimplex.ext' h.symm fun _ _ _ _ => rfl

theorem map_ofFibres {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (g : ∀ l, (embeddingSpace (fibreUnion ι l) (Y.mem l).space).obj d) :
    (homSpace X Y).map θ (ofFibres ι g) =
      ofFibres ι fun l => (embeddingSpace _ _).map θ (g l) :=
  rfl

/-- The simplex of a face of a map from a standard simplex. -/
theorem yonedaEquiv_δ_comp {Z : SSet.{0}} {n : ℕ} (j : Fin (n + 2)) (φ : Δ[n + 1] ⟶ Z) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ φ) =
      Z.map (SimplexCategory.δ j).op (SSet.yonedaEquiv φ) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective φ
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- **Morphisms of families form a Kan complex** if open embeddings do. -/
theorem kanComplex_sHom_of_embeddingSpace
    (hK : ∀ W Z : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace W Z))
    (X Y : SnglrFam) : SSet.KanComplex (sHom X Y) := by
  change SSet.KanComplex (homSpace X Y)
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  let a : ∀ j, j ≠ i → HomSimplex X Y (op ⦋n⦌) := fun j hj => SSet.yonedaEquiv (f j hj)
  let ι := (a j₀ hj₀).index
  have hι : ∀ j hj, (a j hj).index = ι := by
    intro j hj
    obtain _ | n := n
    · obtain rfl : j = j₀ := by omega
      rfl
    rcases lt_trichotomy j j₀ with h | rfl | h
    · have e := congrArg SSet.yonedaEquiv ((SSet.horn.isCompatible_iff f).1 hf j j₀ hj hj₀ h)
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at e
      exact congrArg (fun z : HomSimplex X Y (op ⦋n⦌) => z.index) e
    · rfl
    · have e := congrArg SSet.yonedaEquiv ((SSet.horn.isCompatible_iff f).1 hf j₀ j hj₀ hj h)
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at e
      exact (congrArg (fun z : HomSimplex X Y (op ⦋n⦌) => z.index) e).symm
  have hfill : ∀ l, ∃ φ : Δ[n + 1] ⟶ embeddingSpace (fibreUnion ι l) (Y.mem l).space,
      ∀ j hj, SSet.stdSimplex.δ j ≫ φ =
        SSet.yonedaEquiv.symm (fibreSimplex ι l (a j hj) (hι j hj)) := by
    intro l
    have := hK (fibreUnion ι l) (Y.mem l).space
    refine SSet.KanComplex.iff.1 inferInstance _ ?_
    obtain _ | n := n
    · trivial
    refine (SSet.horn.isCompatible_iff _).2 fun j k hj hk hjk => SSet.yonedaEquiv.injective ?_
    have e := congrArg SSet.yonedaEquiv ((SSet.horn.isCompatible_iff f).1 hf j k hj hk hjk)
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at e
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      map_fibreSimplex, map_fibreSimplex]
    exact fibreSimplex_congr ι l e _ _
  choose φ hφ using hfill
  refine ⟨SSet.yonedaEquiv.symm (ofFibres ι fun l => SSet.yonedaEquiv (φ l)),
    fun j hj => SSet.yonedaEquiv.injective ?_⟩
  erw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, map_ofFibres]
  have e : (fun l => (embeddingSpace _ _).map (SimplexCategory.δ j).op (SSet.yonedaEquiv (φ l))) =
      fun l => fibreSimplex ι l (a j hj) (hι j hj) := funext fun l => by
    rw [← yonedaEquiv_δ_comp, hφ, Equiv.apply_symm_apply]
  exact (congrArg (ofFibres ι) e).trans (ofFibres_fibreSimplex ι (a j hj) (hι j hj))

end SnglrFam

/-- Singular manifolds form a quasicategory if open embeddings form Kan complexes. -/
theorem quasicategory_snglrNerve_of_embeddingSpace
    (hK : ∀ W Z : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace W Z)) :
    SSet.Quasicategory snglrNerve :=
  have : ∀ X Y : SnglrInfty, SSet.KanComplex (sHom X Y) := fun X Y => hK X.space Y.space
  CoherentNerve.quasicategory_simplicialNerve

/-- Families of singular manifolds form a quasicategory if open embeddings form Kan complexes. -/
theorem quasicategory_snglrTensorNerve_of_embeddingSpace
    (hK : ∀ W Z : ConicallySmoothStratifiedSpace, SSet.KanComplex (embeddingSpace W Z)) :
    SSet.Quasicategory snglrTensorNerve :=
  have := SnglrFam.kanComplex_sHom_of_embeddingSpace hK
  CoherentNerve.quasicategory_simplicialNerve

end Topology
