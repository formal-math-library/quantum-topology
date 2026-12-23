import Canon.Lemmas.Supergeometry.OpenUnion

/-!
# Examples of open embeddings of supermanifolds

## Main results

* `Supermanifold.isOpenEmbeddingOn_incl`: the inclusion of an open subset is an open embedding.
* `Supermanifold.Hom.isOpenEmbeddingOn_of_inverse`: an isomorphism is an open embedding.
* `Supermanifold.Hom.IsOpenEmbeddingOn.of_comp`: a morphism is an open embedding on the image of an
  open embedding if the composite is one.
-/

open TopologicalSpace Set Topology

universe u

namespace Supermanifold

variable {A M N : Supermanifold.{u}}

/-- An isomorphism is an open embedding. -/
theorem Hom.isOpenEmbeddingOn_of_inverse {g : Hom A M} {k : Hom M A} (h : g.comp k = .id M)
    (h' : k.comp g = .id A) : g.IsOpenEmbeddingOn ⊤ := by
  let e : A.space ≃ₜ M.space :=
    { toFun := g
      invFun := k
      left_inv := fun x => congrArg (fun f : Hom A A => f x) h'
      right_inv := fun x => congrArg (fun f : Hom M M => f x) h
      continuous_toFun := g.toContinuousMap.continuous
      continuous_invFun := k.toContinuousMap.continuous }
  refine .of_existsUnique e.isOpenEmbedding fun T f _ => ⟨k.comp f, ?_, ?_⟩
  · exact congrArg (Hom.comp · f) h
  · rintro f' rfl
    exact (congrArg (Hom.comp · f') h').symm

theorem isOpenEmbeddingOn_incl (U : Opens M.space) : (M.incl U).IsOpenEmbeddingOn ⊤ :=
  .of_existsUnique U.isOpenEmbedding' fun T k hk =>
    have h (t : T.space) : k t ∈ U := by
      obtain ⟨x, hx⟩ := hk t
      exact hx ▸ x.2
    ⟨k.lift h, incl_comp_lift k h, fun _ h' =>
      incl_comp_injective (h'.trans (incl_comp_lift k h).symm)⟩

/-- A morphism is an open embedding on the image of an open embedding if the composite is one. -/
theorem Hom.IsOpenEmbeddingOn.of_comp {a : Hom A M} (ha : a.IsOpenEmbeddingOn ⊤) {f : Hom M N}
    (h : (f.comp a).IsOpenEmbeddingOn ⊤) :
    f.IsOpenEmbeddingOn ⟨range a, ha.isOpenEmbedding.isOpen_range⟩ := by
  refine ⟨?_, fun T k hk => ?_⟩
  · let e := ha.isOpenEmbedding.isEmbedding.toHomeomorph
    refine (congrArg IsOpenEmbedding (funext fun x => ?_)).mp
      (h.isOpenEmbedding.comp e.symm.isOpenEmbedding)
    exact congrArg (fun x : range a => f x.1) (e.apply_symm_apply x)
  · obtain ⟨l, rfl, -⟩ := h.existsUnique k fun t => by
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hk t
      exact ⟨x, hx⟩
    refine ⟨a.comp l, ⟨fun t => ⟨l t, rfl⟩, rfl⟩, fun g hg => ?_⟩
    obtain ⟨m, rfl, -⟩ := ha.existsUnique g hg.1
    exact congrArg a.comp (h.cancel hg.2)

end Supermanifold
