import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.TensorFamily

/-!
# Rigidity of a global datum

A vector of the lattice `M_A'` of a global datum that is fixed by the bar map `Ψ` and lies in
`q L` is zero; hence one that is congruent to a member of the basis modulo `q L` is that member.

* `Crystal.linearIndependent_mk_of_linearIndependent`: the classes modulo `q L` of a family that
  is linearly independent over `ℚ(q)`, `L` its span over the functions regular at `q = 0`, are
  linearly independent over `ℚ`.
* `Tilting.GlobalDatum.eq_of_sub_mem`: the rigidity statement.
-/

open scoped Pointwise

namespace Crystal

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The classes modulo `q L` of a family that is linearly independent over `ℚ(q)`, where `L` is
the span of the family over the functions regular at `q = 0`, are linearly independent over
`ℚ`. -/
theorem linearIndependent_mk_of_linearIndependent [Module ℚ V] {β : Type*} {g : β → V}
    (hg : LinearIndependent (RatFunc ℚ) g) :
    LinearIndependent ℚ (fun b => (Submodule.Quotient.mk (g b) :
      V ⧸ (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (Set.range g))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc b hb
  have h1 : ∑ j ∈ s, algebraMap ℚ (RatFunc ℚ) (c j) • g j ∈
      (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (Set.range g) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← hc, ← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [algebraMap_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  obtain ⟨y, hy, hXy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have key : Finsupp.linearCombination (RatFunc ℚ) g
      ((∑ j ∈ s, Finsupp.single j (algebraMap ℚ (RatFunc ℚ) (c j))) -
        a.mapRange (fun r : regularAtZero => RatFunc.X * (r : RatFunc ℚ)) (by simp)) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [Finsupp.linearCombination_single]
    rw [← hXy, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp),
      Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (RatFunc.X : RatFunc ℚ) • a j • g j = (RatFunc.X * (a j : RatFunc ℚ)) • g j
    rw [mul_smul, Subalgebra.smul_def]
  have h0 := DFunLike.congr_fun (linearIndependent_iff.mp hg _ key) b
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.mapRange_apply, Finsupp.zero_apply,
    sub_eq_zero] at h0
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', hb, if_true] at h0
  exact rat_eq_zero_of_eq_X_mul (a b).2 h0

end Crystal

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

namespace GlobalDatum

/-- Rigidity: a vector of `M_A'` fixed by `Ψ` that lies in `q L` is `0`, and one that is
congruent to `G b` modulo `q L` is `G b`. -/
theorem eq_of_sub_mem (D : GlobalDatum C M) {x : M}
    (h1 : x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D.G)) (h2 : D.Ψ x = x) :
    (x ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) →
        x = 0) ∧
      ∀ b, x - D.G b ∈
        (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) →
          x = D.G b := by
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ (RatFunc ℚ))
  have key : ∀ y : M, y ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range D.G) → D.Ψ y = y →
      y ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span Crystal.regularAtZero (Set.range D.G) →
        y = 0 := by
    intro y hy1 hy2 hy3
    refine Crystal.eq_zero_of_mem_span (Submodule.span Crystal.regularAtZero (Set.range D.G))
      D.Ψ D.Ψ_smul D.G (fun j => Submodule.subset_span ⟨j, rfl⟩) D.Ψ_G
      (Crystal.linearIndependent_mk_of_linearIndependent D.linearIndependent) hy1 hy3 ?_
    rw [hy2]
    exact Crystal.X_smul_le _ hy3
  refine ⟨key x h1 h2, fun b hb => sub_eq_zero.mp (key _
    (Submodule.sub_mem _ h1 (Submodule.subset_span ⟨b, rfl⟩)) ?_ hb)⟩
  rw [map_sub, h2, D.Ψ_G]

end GlobalDatum

end Tilting
