/-
v-small expansions and primitive arrow diagrams without short arrows.
-/
import Canon.Lemmas.WFoam.Structure.Primitive
import Canon.Lemmas.WFoam.Weight.Detect
import Canon.WFoam.Expansion

/-!
# v-small expansions

An expansion of w-tangled foams is v-small if its value on the vertex is the exponential of a series
of primitive arrow diagrams on two strands which has no short arrows in degree one
(Bar-Natan–Dancso II, Section 4.4).  The definition writes this series with wheels and trees.

## Main results

* `WFoamB.ArrowSpace.isVSmall_iff_exists_primitive`.
-/

open GradedCompletion (component)
open scoped TensorProduct

namespace WFoamB

namespace StrandWords

variable {K : Type*} [Field K]

private theorem sum_fun_one {M : Type*} [AddCommMonoid M] (g : (Fin 1 → Fin 2) → M) :
    ∑ v, g v = g (fun _ => 0) + g fun _ => 1 := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  rfl

/-- A tree of degree one: a combination of the two arrows into its strand. -/
private theorem treeMap_component_one (j : Fin 2) (a : KV.Ass K (Fin 2)) :
    treeMap K j (component (FreeAlgebra.gradedPart K (Fin 2)) 1 a) =
      KV.Ass.coeff [0] a • ArrowAlgebra.of K (StrandDiagram.tree j [0]) +
        KV.Ass.coeff [1] a • ArrowAlgebra.of K (StrandDiagram.tree j [1]) := by
  rw [map_eq_sum_repr _ (KV.Ass.component_mem 1 a), sum_fun_one]
  simp only [KV.Ass.coeff_eq_repr_component, List.length_singleton]
  congr 2
  · exact treeMap_basis j [0]
  · exact treeMap_basis j [1]

/-- The wheels with one spoke vanish. -/
private theorem wheelMap_component_one (a : KV.Ass K (Fin 2)) :
    wheelMap K (component (FreeAlgebra.gradedPart K (Fin 2)) 1 a) = 0 := by
  have h (i : Fin 2) : wheelClass K [i] = 0 := by
    have h' := congrArg (Submodule.subtype _) (ArrowAlgebra.sum_wheelTerms_singleton (K := K) i)
    rw [map_list_sum, List.map_map, map_zero] at h'
    rw [wheelClass, ← h']
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [Function.comp_apply, map_smul, Submodule.coe_subtype,
      coe_homogeneous (by simpa using degree_wheelTerms _ t ht)]
  rw [map_eq_sum_repr _ (KV.Ass.component_mem 1 a), sum_fun_one]
  refine (congrArg₂ (· + ·) (congrArg _ ((wheelMap_basis [0]).trans (h 0)))
    (congrArg _ ((wheelMap_basis [1]).trans (h 1)))).trans ?_
  rw [smul_zero, smul_zero, add_zero]

private theorem coeff_tder (D : KV.tder K 2) (α : Fin 2 → K) (i j : Fin 2) :
    KV.Ass.coeff [i] ((D : Fin 2 → KV.Ass K (Fin 2)) j + α j • KV.Ass.gen j) =
      if i = j then α j else KV.Ass.coeff [i] ((D : Fin 2 → KV.Ass K (Fin 2)) j) := by
  rw [map_add, map_smul, KV.Ass.coeff_gen]
  split_ifs with h h' h'
  · rw [h', (mem_tder_iff.1 D.2 j).2, zero_add, smul_eq_mul, mul_one]
  · simp_all
  · simp_all
  · rw [smul_zero, add_zero]

variable [CharZero K]

/-- The term of degree one of a series of primitive arrow diagrams on two strands. -/
private theorem component_one_eq (D : KV.tder K 2) (α : Fin 2 → K) (b : KV.tr K (Fin 2)) :
    component (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.upper D α + ArrowAlgebra.wheelsOfTr b) =
      (α 0 • ArrowAlgebra.of K (StrandDiagram.tree 0 [0]) +
        KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 0) •
          ArrowAlgebra.of K (StrandDiagram.tree 0 [1])) +
      (KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 1) •
          ArrowAlgebra.of K (StrandDiagram.tree 1 [0]) +
        α 1 • ArrowAlgebra.of K (StrandDiagram.tree 1 [1])) := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
  rw [map_add, component_upper, component_wheelSum, wheelMap_component_one, add_zero,
    Fin.sum_univ_two, treeMap_component_one, treeMap_component_one]
  simp only [coeff_tder, if_true, if_neg (zero_ne_one' (Fin 2)), if_neg (one_ne_zero' (Fin 2))]

/-- A series of primitive arrow diagrams on two strands has no short arrows if and only if the
scalars of the short arrows vanish. -/
private theorem component_one_mem_iff (D : KV.tder K 2) (α : Fin 2 → K) (b : KV.tr K (Fin 2)) :
    component (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.upper D α + ArrowAlgebra.wheelsOfTr b) ∈
      Submodule.span K {ArrowAlgebra.of K (StrandDiagram.arrow (0 : Fin 2) 1),
        ArrowAlgebra.of K (StrandDiagram.arrow (1 : Fin 2) 0)} ↔ α = 0 := by
  have h01 : StrandDiagram.tree (1 : Fin 2) [0] = StrandDiagram.arrow 0 1 := by decide
  have h10 : StrandDiagram.tree (0 : Fin 2) [1] = StrandDiagram.arrow 1 0 := by decide
  rw [Submodule.mem_span_pair, component_one_eq, ← h01, ← h10]
  constructor
  · rintro ⟨c, c', h⟩
    let e (i : Fin 2) := FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [i])
    have he (i j : Fin 2) : treeMap K j (e i) = ArrowAlgebra.of K (StrandDiagram.tree j [i]) :=
      treeMap_basis j [i]
    have hr (i : Fin 2) (l : List (Fin 2)) :
        (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr (e i) (FreeMonoid.ofList l) =
          if l = [i] then 1 else 0 := by
      classical
      rw [Module.Basis.repr_self]
      exact Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)
    have key := ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero (K := K)
      (a := ![α 0 • e 0 + (KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 0) - c') • e 1,
        (KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 1) - c) • e 0 + α 1 • e 1])
      (f := 0) (fun j => by fin_cases j <;> simp [← FreeMonoid.ofList_nil, hr]) (by simp) (by
        rw [Fin.sum_univ_two, map_zero, add_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_smul, he,
          sub_smul]
        rw [← sub_eq_zero.2 h.symm]
        abel)
    have hr' (i j : Fin 2) : (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr (e i)
        (FreeMonoid.of j) = if j = i then 1 else 0 :=
      (hr i [j]).trans (by simp)
    funext j
    have hj := congrArg (fun x => (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr x
      (FreeMonoid.of j)) (key j)
    fin_cases j <;> simpa [hr'] using hj
  · rintro rfl
    exact ⟨_, _, by simp only [Pi.zero_apply, zero_smul, zero_add, add_zero]; exact add_comm _ _⟩

end StrandWords

namespace ArrowSpace

variable (K : Type*) [Field K] [CharZero K] (o : Bool)

/-- **v-small expansions.**  A family of maps `Z` is v-small if and only if its value on the vertex
is `e ^ v` for a series `v` of primitive arrow diagrams on two strands, `Δ v = v ⊗ 1 + 1 ⊗ v`,
without short arrows in degree one: there `v` is a combination of the two arrows between the
strands. -/
theorem isVSmall_iff_exists_primitive
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) :
    IsVSmall K o Z ↔ ∃ v : GradedCompletion (ArrowAlgebra.degreePart K 2),
      (∀ d, StrandWords.comul K 2 (component _ d v) =
        (component _ d v : ArrowAlgebra K 2) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] component _ d v) ∧
      component _ 1 v ∈ Submodule.span K {ArrowAlgebra.of K (StrandDiagram.arrow (0 : Fin 2) 1),
        ArrowAlgebra.of K (StrandDiagram.arrow (1 : Fin 2) 0)} ∧
      IsVertexValue K o Z (GradedCompletion.exp v) := by
  constructor
  · rintro ⟨b, D, h⟩
    refine ⟨_, fun d => ?_, ?_, h⟩
    · rw [ArrowAlgebra.wheelSum_mk, add_comm]
      exact StrandWords.comul_of_mem_connected
        (StrandWords.component_upper_add_wheelSum_mem_connected D 0 b d)
    · rw [ArrowAlgebra.wheelSum_mk, add_comm]
      exact (StrandWords.component_one_mem_iff D 0 b).2 rfl
  · rintro ⟨v, hv, hs, h⟩
    obtain ⟨D, α, b, rfl⟩ := StrandWords.exists_upper_add_wheelSum fun d =>
      StrandWords.mem_connected_iff_comul.2 ⟨GradedCompletion.component_mem d v, hv d⟩
    obtain rfl := (StrandWords.component_one_mem_iff D α b).1 hs
    exact ⟨b, D, by rwa [ArrowAlgebra.wheelSum_mk, add_comm]⟩

end ArrowSpace

end WFoamB
