import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass

/-!
# Spaces that classify a class of families

When a topological space `T` classifies the families of a class, the families over `P` being the
continuous maps `P → T`, the singular set of `T` is the space of families, and that of the iterated
loop space of `T` is the space of families of loops.
-/

open CategoryTheory Set
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace Links5.SubmanifoldSpace

open CobordismProgram.Submanifolds

variable {M T : Type} [TopologicalSpace T] (F : FamilyClass M)

/-- The points of `T` name members, by `h`, so that the families over a space `P` are exactly the
maps `h ∘ f` for continuous `f : P → T`, each for one `f`. -/
structure Classifies (h : T → M) : Prop where
  /-- Different points have different members. -/
  injective : Function.Injective h
  /-- Continuous maps give families. -/
  isMember {P : Type} [TopologicalSpace P] (f : C(P, T)) : F.IsMember (h ∘ f)
  /-- Families come from continuous maps. -/
  exists_eq {P : Type} [TopologicalSpace P] (v : P → M) : F.IsMember v → ∃ f : C(P, T), h ∘ f = v

variable {F} {h : T → M} (hh : Classifies F h)

include hh

/-- The singular set of a classifying space is isomorphic to the space of families, by `h`. -/
theorem Classifies.isIso_singularHom : IsIso (F.singularHom h hh.isMember) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun L => (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun v => ?_⟩
  · refine ((TopCat.of T).toSSetObjEquiv L).injective (ContinuousMap.ext fun s => hh.injective ?_)
    exact congrFun (congrArg Subtype.val hxy) s
  · obtain ⟨f, hf⟩ := hh.exists_eq v.1 v.2
    exact ⟨((TopCat.of T).toSSetObjEquiv L).symm f, Subtype.ext hf⟩

/-- The loops of a classifying space, with a change `φ` of the times, classify the families of
loops. -/
theorem Classifies.loops {q : ℕ} {e : M} {t₀ : T} (he : h t₀ = e) (φ : (Fin q → I) ≃ₜ (Fin q → I))
    (hφ : ∀ t, φ t ∈ Cube.boundary (Fin q) ↔ t ∈ Cube.boundary (Fin q)) :
    Classifies (F.loops q e) fun (γ : Ω^ (Fin q) T t₀) t => h (γ (φ t)) where
  injective γ γ' hγ := GenLoop.ext _ _ fun y => hh.injective (by simpa using congrFun hγ (φ.symm y))
  isMember {P} _ f :=
    ⟨hh.isMember ⟨fun p : P × (Fin q → I) => f p.1 (φ p.2), (f.continuous.comp continuous_fst).eval
      (φ.continuous.comp continuous_snd)⟩,
      fun x t ht => (congrArg h ((f x).2 _ ((hφ t).2 ht))).trans he⟩
  exists_eq {P} _ v hv := by
    obtain ⟨f, hf⟩ := hh.exists_eq _ hv.1
    have hfv : ∀ x t, h (f (x, t)) = v x t := fun x t => congrFun hf (x, t)
    let g : C(P × (Fin q → I), T) := f.comp ((ContinuousMap.id P).prodMap φ.symm)
    refine ⟨⟨fun x => ⟨⟨fun t => g (x, t), by fun_prop⟩, fun t ht => hh.injective ?_⟩,
      g.curry.continuous.subtype_mk _⟩, funext fun x => funext fun t => ?_⟩
    · exact (hfv x _).trans ((hv.2 x _ ((hφ _).1 (by simpa using ht))).trans he.symm)
    · exact (hfv x _).trans (congrArg (v x) (φ.symm_apply_apply t))

end Links5.SubmanifoldSpace
