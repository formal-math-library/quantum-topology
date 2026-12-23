/-
Vertices of the families of manifolds with structures.
-/
import Canon.Lemmas.StratifiedFactorization.DiskUnion

/-!
# Vertices of the families of manifolds with structures

A vertex is the vertex of a family of singular manifolds with a structure on each member.  It is
one of disks when the singular manifolds decompose into finitely many basics.

## Main definitions and results

* `BManifold.famOf`: the family of singular manifolds of a vertex.
* `BManifold.mem_diskFamilies_of_forall`: families of disks.
* `BManifold.exists_basics`: the decomposition of a family of disks into basics.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology Set
open Topology.SnglrFam (HomSimplex famVertex IsExhaustive indexMap)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics}

/-- The family of singular manifolds of a vertex. -/
abbrev famOf (x : (mfldTensor B ⊤) _⦋0⦌) : SnglrFam :=
  x.base.obj ⟨⟨0⟩⟩

/-- The vertex beneath is the one of its family. -/
theorem base_eq_famVertex (x : (mfldTensor B ⊤) _⦋0⦌) : x.base = famVertex (famOf x) :=
  Topology.SnglrFam.eq_ofNerve_mk₀ _

/-- Forgetting the structure is bijective on the manifolds of which no property is asked. -/
theorem bijective_forgetOn_top (hB : ∀ d, Function.Bijective ((forget B).app d))
    (d : SimplexCategoryᵒᵖ) : Function.Bijective ((forgetOn B ⊤).app d) :=
  (hB d).comp ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ => trivial⟩, rfl⟩⟩

/-- The morphism of the edge of a morphism is that morphism. -/
theorem edgeHom_ofNerve {X Y : SnglrFam} (g : X ⟶ Y) :
    edgeHom ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = g :=
  CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ g) _ _ (Fin.zero_le _)

/-- The index map of the edge of a morphism is that of the morphism. -/
theorem indexMap_ofNerve {X Y : SnglrFam} (g : X ⟶ Y) :
    indexMap ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) (a := ⟨0⟩)
      (b := ⟨1⟩) (Fin.zero_le _) = HomSimplex.index g :=
  congrArg HomSimplex.index (edgeHom_ofNerve g)

/-! ### Families of disks -/

/-- A family is one of disks when the manifolds with the spaces of its members are. -/
theorem mem_diskFamilies_of_forall {x : (mfldTensor B ⊤) _⦋0⦌}
    (h : ∀ i, ∀ N : BManifold B, N.space = ((famOf x).mem i).space → N ∈ IsDisk B) :
    x ∈ diskFamilies B ⊤ := by
  intro m hm
  have hv : snglrMarkedNerve.forget.app _ m = famVertex (famOf x) := by
    rw [hm, Functor.map_id_apply, ← base_eq_famVertex]
  obtain ⟨i, rfl⟩ := SnglrFam.exists_ptVertex _ m hv
  exact h i _ ((congrArg snglrNerve.space ((x.over _ _ hm).trans
    (SnglrFam.member_ptVertex _ i))).trans (snglrNerve.space_vertex _))

/-- A manifold whose space is a basic is a disk. -/
theorem mem_isDisk_of_space_isBasic {N : BManifold B} (h : N.space.IsBasic) : N ∈ IsDisk B :=
  ⟨PUnit, inferInstance, fun _ => Snglr.of N.space, fun _ => 𝟙 _, fun _ => h,
    fun i j hij => (hij (Subsingleton.elim i j)).elim,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨⟩, x, rfl⟩⟩

/-- The members of a family of disks decompose into basics. -/
theorem exists_basics {d : (mfldTensor B ⊤) _⦋0⦌} (hd : d ∈ diskFamilies B ⊤) :
    ∃ (Z : SnglrFam) (g : Z ⟶ famOf d), IsExhaustive g ∧ (∀ j, HomSimplex.index g j ≠ none) ∧
      ∀ i, (Z.mem i).space.IsBasic := by
  have key (i : Fin (famOf d).card) : ∃ (κ : Type) (_ : Finite κ) (U : κ → Snglr)
      (f : ∀ k, U k ⟶ Snglr.of ((famOf d).mem i).space), (∀ k, (U k).toSpace.IsBasic) ∧
        Pairwise (fun k l => Disjoint (range (f k).1) (range (f l).1)) ∧
          ⋃ k, range (f k).1 = univ := by
    obtain ⟨M, hM, hs⟩ := exists_isDisk_of_mem_diskFamilies (base_eq_famVertex d) hd i
    unfold IsDisk at hM
    rw [Set.mem_ofPred_eq, hs] at hM
    exact hM
  choose κ hκ U f hU hdisj hcov using key
  let _ := fun i => Fintype.ofFinite (κ i)
  let E := (Fintype.equivFin (Σ i, κ i)).symm
  let Z : SnglrFam := ⟨Fintype.card (Σ i, κ i), fun n => (U (E n).1 (E n).2).toSpace⟩
  let F (p : Σ i, κ i) (i) (h : some p.1 = some i) :
      (embeddingSpace (U p.1 p.2).toSpace ((famOf d).mem i).space) _⦋0⦌ :=
    Option.some_injective _ h ▸ ⟨fun z => (f p.1 p.2).1 z.2,
      IsConicallySmoothOpenEmbedding.isOpenEmbeddingFamily (f p.1 p.2).2 _⟩
  have hF {p p' : Σ i, κ i} (hne : p ≠ p') (i h h' t) :
      Disjoint (range fun x => (F p i h).1 (t, x)) (range fun x => (F p' i h').1 (t, x)) := by
    obtain ⟨i', k'⟩ := p'
    obtain rfl : i' = i := Option.some_injective _ h'
    obtain ⟨i, k⟩ := p
    obtain rfl : i = i' := Option.some_injective _ h
    exact hdisj i fun hk => hne (congrArg (Sigma.mk i) hk)
  refine ⟨Z, ⟨⟨fun n => some (E n).1, fun n b hn => F (E n) b hn⟩,
    fun n n' b hn hn' hne t => hF (E.injective.ne hne) b hn hn' t⟩, ?_,
      fun n => Option.some_ne_none _, fun n => hU _ _⟩
  rintro ⟨i, x⟩
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 ((hcov i).symm ▸ mem_univ x)
  obtain ⟨n, hn⟩ := E.surjective ⟨i, k⟩
  obtain ⟨z', h, hz'⟩ : ∃ (z' : (U (E n).1 (E n).2).toSpace.carrier) (h : some (E n).1 = some i),
      (F (E n) i h).1 (0, z') = x := hn.symm ▸ ⟨z, rfl, hz⟩
  exact ⟨⟨n, z'⟩, h, hz'⟩

end BManifold

end
