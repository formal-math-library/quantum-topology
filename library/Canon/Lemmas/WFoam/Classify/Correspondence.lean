import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Lemmas.WFoam.Classify.CappedStrand
import Canon.Lemmas.WFoam.Classify.FromSolution
import Canon.Lemmas.WFoam.Classify.Generators
import Canon.Lemmas.WFoam.Structure.VertexAutUnique
import Canon.Lemmas.WFoam.Translate.Solution

/-!
# The correspondence of expansions with solutions of the Kashiwara–Vergne problem

An expansion and a pair of a derivation and a power series correspond when the derivation is
attached to the value on the vertex and the power series is twice the series of the value on
the cap. Each v-small group-like expansion of Bar-Natan–Dancso II, Theorem 4.23, corresponds to
exactly one solution with Duflo function, and conversely.

## Main results

* `WFoamB.Corresponds`: the relation.
* `WFoamB.Corresponds.right_unique`, `WFoamB.Corresponds.left_unique`.
* `WFoamB.exists_corresponds_solution`: every expansion corresponds to a solution.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- The expansion `Z` of w-tangled foams (`o = false`) or of orientable ones (`o = true`)
corresponds to the pair `p` of a derivation and a power series: `p.1` is attached to the value of
`Z` on the vertex and `p.2` is twice the series of its value on the cap. -/
def Corresponds (o : Bool) (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (p : tder K 2 × PowerSeries K) : Prop :=
  ∃ (V : Series K 2) (c : Ass K (Fin 1)),
    IsVertexValue K o Z V ∧ IsVertexTangentialAut V p.1 ∧
      IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
        (exp (wheelsOfTr (tr.mk c))) (capValue K o Z) ∧
      ∀ k, PowerSeries.coeff k p.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
        (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k c

variable {Z Z' : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
  {p p' : tder K 2 × PowerSeries K}

/-- A derivation has at most one Duflo function. -/
theorem eq_of_isDufloFunction {u : tder K 2} {a a' : PowerSeries K}
    (h : IsDufloFunction u a) (h' : IsDufloFunction u a') : a = a' := by
  have e : ∀ f : Ass K (Fin 2), evalSeries (a - a') f = evalSeries a f - evalSeries a' f :=
    fun f => by
      rw [sub_eq_add_neg, evalSeries_add, ← neg_one_smul K a', evalSeries_smul, neg_one_smul,
        ← sub_eq_add_neg]
  ext k
  by_cases hk : 2 ≤ k
  · rw [← sub_eq_zero, ← map_sub]
    refine coeff_eq_zero_of_mk_duflo_eq_zero ?_ hk
    have := h.2.symm.trans h'.2
    rw [← sub_eq_zero, ← map_sub] at this
    rw [e, e, e, ← this]
    congr 1
    abel
  · rw [PowerSeries.X_pow_dvd_iff.1 h.1 k (by omega),
      PowerSeries.X_pow_dvd_iff.1 h'.1 k (by omega)]

/-- An expansion corresponds to at most one solution with Duflo function. -/
theorem Corresponds.right_unique (h : Corresponds K true Z p) (h' : Corresponds K true Z p')
    (hp : IsDufloFunction p.1 p.2) (hp' : IsDufloFunction p'.1 p'.2) : p = p' := by
  obtain ⟨V, c, hV, hL, -⟩ := h
  obtain ⟨V', c', hV', hL', -⟩ := h'
  obtain rfl := ArrowSpace.eq_of_isVertexValue hV hV'
  have e := StrandWords.isVertexTangentialAut_unique hL hL'
  exact Prod.ext e (eq_of_isDufloFunction hp (e ▸ hp'))

/-- A derivation attached to a v-small vertex series has it as the swap of the derivation of
that series. -/
theorem eq_ins_swap_of_isVertexTangentialAut {b : tr K (Fin 2)} {D L : tder K 2}
    (h : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) L) :
    tanExp (L : Fin 2 → Ass K (Fin 2)) =
      tanExp (ins ![some 1, some 0] (D : Fin 2 → Ass K (Fin 2))) := by
  obtain ⟨b', D', hV, hF⟩ := h
  obtain ⟨b₁, hb₁⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
  obtain ⟨f, rfl⟩ := tr.mk_surjective b'
  obtain ⟨f₁, rfl⟩ := tr.mk_surjective b₁
  obtain ⟨rfl, -⟩ := StrandWords.eq_of_exp_wheelSum_mul_exp_upper_eq (hV.symm.trans hb₁)
  exact hF

/-- The series with twice-components `a` is determined. -/
theorem eq_of_two_smul_component_eq {c c' : Ass K (Fin 1)}
    (h : ∀ k, (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k c =
      (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k c') : c = c' :=
  GradedCompletion.ext fun k =>
    smul_right_injective _ (two_ne_zero : (2 : K) ≠ 0) (h k)

/-- A solution corresponds to at most one of the expansions, whose vertex series satisfy R4 and
unitarity. -/
theorem Corresponds.left_unique (h : Corresponds K true Z p) (h' : Corresponds K true Z' p)
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    (hZ' : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z')
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    (hg' : ∀ α x, ArrowSpace.IsGroupLike K true (Z' α x))
    {b b' : tr K (Fin 2)} {D D' : tder K 2}
    (hb : IsVertexValue K true Z (exp (wheelsOfTr b + upper D 0)))
    (hb' : IsVertexValue K true Z' (exp (wheelsOfTr b' + upper D' 0)))
    (hV : IsVertexSeries (exp (wheelsOfTr b + upper D 0)))
    (hV' : IsVertexSeries (exp (wheelsOfTr b' + upper D' 0))) : Z = Z' := by
  obtain ⟨V, c, hcV, hL, hC, ha⟩ := h
  obtain ⟨V', c', hcV', hL', hC', ha'⟩ := h'
  obtain rfl := ArrowSpace.eq_of_isVertexValue hb hcV
  obtain rfl := ArrowSpace.eq_of_isVertexValue hb' hcV'
  have e := (eq_ins_swap_of_isVertexTangentialAut hL).symm.trans
    (eq_ins_swap_of_isVertexTangentialAut hL')
  have eD : D = D' := by
    refine Subtype.ext (tanExp_injOn_tder D.2 D'.2 ?_)
    rw [← tanExp_ins_swap_ins_swap (D : Fin 2 → Ass K (Fin 2)), tanExp_ins_swap, e,
      ← tanExp_ins_swap, tanExp_ins_swap_ins_swap]
  subst eD
  rw [eq_of_isVertexSeries hV' hV] at hb'
  obtain rfl := eq_of_two_smul_component_eq fun k => (ha k).symm.trans (ha' k)
  exact hZ.eq_of_isVertexValue_of_isPlacedOnStrands hZ' hg hg' hb hb' hC hC'

/-- **From expansions to solutions.** An expansion with v-small vertex value and the exponential
of wheels on the cap corresponds to a solution with Duflo function, if its vertex and cap series
satisfy the equations R4, unitarity and the cap equation. -/
theorem exists_corresponds_solution {o : Bool}
    {Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m}
    (hcap : ∃ g : Ass K (Fin 1), IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
      (exp (wheelsOfTr (tr.mk g))) (capValue K o Z))
    (hv : IsVSmall K o Z)
    (hseries : ∀ (b : tr K (Fin 2)) (D : tder K 2) (g : Ass K (Fin 1)),
      IsVertexValue K o Z (exp (wheelsOfTr b + upper D 0)) →
      IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
        (exp (wheelsOfTr (tr.mk g))) (capValue K o Z) →
      IsVertexSeries (exp (wheelsOfTr b + upper D 0)) ∧
        IsCapSeries (exp (wheelsOfTr b + upper D 0)) (exp (wheelsOfTr (tr.mk g)))) :
    ∃ p : tder K 2 × PowerSeries K, Corresponds K o Z p ∧ IsSolution p.1 ∧
      IsDufloFunction p.1 p.2 := by
  obtain ⟨b, D, hb⟩ := hv
  obtain ⟨g, hgC⟩ := hcap
  obtain ⟨hV, hC⟩ := hseries b D g hb hgC
  obtain ⟨L, a, hD, hL, ha, hk⟩ := exists_isSolution_of_isVertexSeries hV hC
  obtain ⟨b', e⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
  refine ⟨(L, a), ⟨_, evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)), hb,
    ⟨b', D, e, ?_⟩, ?_, fun k => ?_⟩, hL, ha⟩
  · rw [hD, tanExp_ins_swap_ins_swap]
  · have hw : (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • a) (Ass.gen (0 : Fin 1)))) :
        Series K 1) = wheelsOfTr (tr.mk g) :=
      wheelSum_mk_congr fun k hk2 => by
        rw [component_evalSeries_gen, map_smul, smul_eq_mul, mul_smul, hk k hk2,
          inv_smul_smul₀ (two_ne_zero' K)]
    rw [hw]
    exact hgC
  · rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)]

end WFoamB
