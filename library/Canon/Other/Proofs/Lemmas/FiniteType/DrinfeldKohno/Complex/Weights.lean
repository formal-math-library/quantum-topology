import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.ClassicalTensor

/-!
# Weight vectors and morphisms through the action of Serre's Lie algebra

At parameter one over a field of characteristic zero a vector on which every `h i` acts by an
integer has that weight, and morphisms commute with Serre's Lie algebra.

## Main results

* `Canon.WeightRepresentation.mem_weightSpace_of_genH`
* `Canon.WeightRepresentation.map_serreAction`
-/

noncomputable section

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open SerreAlgebra

universe u

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {k : Type u} [Field k]
  {V W : WeightRepresentation D.weightLattice (1 : kˣ)}

/-- A vector on which the `h i` act by the integers `μ i` has weight `μ`. -/
theorem mem_weightSpace_of_genH [CharZero k] {μ : I → ℤ} {x : V.space}
    (h : ∀ i, serreAction V (genH k (Matrix.of D.a) i) x = (μ i : k) • x) :
    x ∈ V.weightSpace μ := by
  classical
  obtain ⟨s, hs⟩ := V.exists_weights
  have hx := LinearMap.congr_fun (V.sum_weightProj hs) x
  rw [LinearMap.sum_apply, Module.End.one_apply] at hx
  have hν : ∀ ν, ν ≠ μ → V.weightProj ν x = 0 := fun ν hne => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hc : V.weightProj ν ∘ₗ V.weightScalar (fun l => (l i : k)) =
        (ν i : k) • V.weightProj ν := V.ext_weight fun ρ z hz => by
      rcases eq_or_ne ρ ν with rfl | h'
      · simp [V.weightScalar_apply _ hz, V.weightProj_self hz]
      · simp [V.weightScalar_apply _ hz, V.weightProj_ne h' hz]
    have e := LinearMap.congr_fun hc x
    rw [LinearMap.comp_apply, ← (serreAction_gen V i).1, h, map_smul, LinearMap.smul_apply] at e
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    exact e.resolve_left fun e' => hi (Int.cast_injective (sub_eq_zero.1 e')).symm
  rw [← hx]
  refine Submodule.sum_mem _ fun ν _ => ?_
  rcases eq_or_ne ν μ with rfl | hne
  · exact V.weightProj_mem _ x
  · rw [hν ν hne]
    exact zero_mem _

/-- A morphism commutes with the action. -/
theorem map_serreAction (f : V ⟶ W) (z : D.lieAlgebra k) (x : V.space) :
    f.toLinearMap (serreAction V z x) = serreAction W z (f.toLinearMap x) := by
  have key := serreAction_mem ((LinearMap.prodMapAlgHom k V.space W.space).toLieHom.comp
      ((serreAction V).prod (serreAction W)))
    (N := f.toLinearMap.graph) (fun i n hn => ?_) (fun i n hn => ?_) z (x, f.toLinearMap x)
    ((LinearMap.mem_graph_iff _ _).2 rfl)
  · exact ((LinearMap.mem_graph_iff _ _).1 key).symm
  all_goals rw [LinearMap.mem_graph_iff] at hn ⊢
  · change serreAction W _ n.2 = f.toLinearMap (serreAction V _ n.1)
    rw [(serreAction_gen V i).2.1, (serreAction_gen W i).2.1, hn, f.comm_E]
  · change serreAction W _ n.2 = f.toLinearMap (serreAction V _ n.1)
    rw [(serreAction_gen V i).2.2, (serreAction_gen W i).2.2, hn, f.comm_F]

end Canon.WeightRepresentation

end
