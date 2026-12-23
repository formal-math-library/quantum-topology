import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.StringNet.SphereEvaluation

/-!
# A loop on the sphere evaluates to the dimension of its colour

## Main results

* `StringNet.graphEvaluation_loop`: a loop coloured `A` around a vertex, in the empty graph,
  evaluates to the dimension of `A`.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

/-- The empty graph evaluates to one. -/
theorem graphEvaluation_empty (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    graphEvaluation k M hM o base (fun _ => 𝟙_ C)
      (fun f => (unitWordIso o.1 (walk M (base.1 f))).inv) = 1 :=
  (existsUnique_sphereFunctional k hM
    (isTrivialNet_emptyNet k (C := C) M o base.1)).exists.choose_spec

/-- A loop coloured `A` around a vertex evaluates to the dimension of `A`. -/
theorem graphEvaluation_loop (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (p : V) (A : C) :
    let G : Graph C M o base.1 :=
      ⟨fun _ => 𝟙_ C, fun f => (unitWordIso o.1 (walk M (base.1 f))).inv⟩
    graphEvaluation k M hM o base (graphWithLoops C o base.1 (loopAt p A) G).1
        (graphWithLoops C o base.1 (loopAt p A) G).2 =
      PivotalCategoryB.scalarDim k A := by
  intro G
  have h : mk k M o base.1 (graphWithLoops C o base.1 (loopAt p A) G).1
        (graphWithLoops C o base.1 (loopAt p A) G).2 -
      PivotalCategoryB.scalarDim k A • mk k M o base.1 G.1 G.2 ∈
      crossRelations k C M o base.1 := by
    rw [crossRelations_eq_loopRelations k C M o base.1 base.2]
    exact Submodule.subset_span ⟨p, A, G, rfl⟩
  rw [← ker_toClosed, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h
  refine (congrArg (sphereEvaluation k M hM o base) h).trans ?_
  rw [map_smul, smul_eq_mul]
  exact (congrArg _ (graphEvaluation_empty k M hM o base)).trans (mul_one _)

end StringNet
