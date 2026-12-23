import Canon.Other.Proofs.TQFT.FiniteGauge.Action
import Mathlib.Data.Fin.VecNotation

/-!
# Composing the prisms of three labellings of a triangle

For a closed function of tuples the prisms between three labellings of a triangle add up to the
coboundary of the double prism on its edges, so on a two-cycle the homotopies between labellings
compose.
-/

noncomputable section

namespace Canon.FiniteGauge

/-- The value of a function of tuples on the double prism over an edge with three labellings. -/
def doublePrism {G A : Type*} [AddCommGroup A] (F : (Fin 4 → G) → A) (a b c : Fin 2 → G) : A :=
  F ![a 0, b 0, c 0, c 1] - F ![a 0, b 0, b 1, c 1] + F ![a 0, a 1, b 1, c 1]

theorem tupleCoboundary_five {G A : Type*} [AddCommGroup A] (F : (Fin 4 → G) → A)
    (v w x y z : G) :
    tupleCoboundary F ![v, w, x, y, z] =
      F ![w, x, y, z] - F ![v, x, y, z] + F ![v, w, y, z] - F ![v, w, x, z] +
        F ![v, w, x, y] := by
  have h : ∀ (j : Fin 5) (t : Fin 4 → G), (∀ k, ![v, w, x, y, z] (j.succAbove k) = t k) →
      ![v, w, x, y, z] ∘ j.succAbove = t := fun j t h ↦ funext h
  rw [tupleCoboundary, Fin.sum_univ_five,
    h 0 ![w, x, y, z] (fun k ↦ by fin_cases k <;> rfl),
    h 1 ![v, x, y, z] (fun k ↦ by fin_cases k <;> rfl),
    h 2 ![v, w, y, z] (fun k ↦ by fin_cases k <;> rfl),
    h 3 ![v, w, x, z] (fun k ↦ by fin_cases k <;> rfl),
    h 4 ![v, w, x, y] (fun k ↦ by fin_cases k <;> rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, pow_succ, pow_zero, mul_neg_one, neg_neg,
    one_smul, neg_smul]
  abel

theorem prismSum_three {G A : Type*} [AddCommGroup A] (F : (Fin 4 → G) → A) (a b : Fin 3 → G) :
    prismSum F a b = F ![a 0, b 0, b 1, b 2] - F ![a 0, a 1, b 1, b 2] +
      F ![a 0, a 1, a 2, b 2] := by
  have h : ∀ (i : Fin 3) (t : Fin 4 → G), (∀ k, prismVertices a b i k = t k) →
      prismVertices a b i = t := fun i t h ↦ funext h
  rw [prismSum, Fin.sum_univ_three,
    h 0 ![a 0, b 0, b 1, b 2] (fun k ↦ by fin_cases k <;> rfl),
    h 1 ![a 0, a 1, b 1, b 2] (fun k ↦ by fin_cases k <;> rfl),
    h 2 ![a 0, a 1, a 2, b 2] (fun k ↦ by fin_cases k <;> rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_succ, pow_zero, mul_neg_one,
    neg_neg, one_smul, neg_smul]
  abel

/-- The prisms of three labellings of a triangle compose up to the double prism on its edges. -/
theorem prismSum_compose {G A : Type*} [AddCommGroup A] {F : (Fin 4 → G) → A}
    (hF : tupleCoboundary F = 0) (a b c : Fin 3 → G) :
    prismSum F a b + prismSum F b c - prismSum F a c =
      -∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
        doublePrism F (a ∘ j.succAbove) (b ∘ j.succAbove) (c ∘ j.succAbove) := by
  have h : ∀ v w x y z : G, F ![w, x, y, z] - F ![v, x, y, z] + F ![v, w, y, z] -
      F ![v, w, x, z] + F ![v, w, x, y] = 0 := fun v w x y z ↦ by
    rw [← tupleCoboundary_five, hF]
    rfl
  simp only [prismSum_three, doublePrism, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_succ, pow_zero, mul_neg_one, neg_neg, one_smul, neg_smul,
    Function.comp_apply, show (0 : Fin 3).succAbove 0 = 1 from rfl,
    show (0 : Fin 3).succAbove 1 = 2 from rfl, show (1 : Fin 3).succAbove 0 = 0 from rfl,
    show (1 : Fin 3).succAbove 1 = 2 from rfl, show (2 : Fin 3).succAbove 0 = 0 from rfl,
    show (2 : Fin 3).succAbove 1 = 1 from rfl]
  linear_combination (norm := abel) h (a 0) (b 0) (c 0) (c 1) (c 2)
    - h (a 0) (b 0) (b 1) (c 1) (c 2) + h (a 0) (b 0) (b 1) (b 2) (c 2)
    + h (a 0) (a 1) (b 1) (c 1) (c 2) - h (a 0) (a 1) (b 1) (b 2) (c 2)
    + h (a 0) (a 1) (a 2) (b 2) (c 2)

namespace PrincipalBundle

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] (P : PrincipalBundle G X)

/-- On a two-cycle the homotopies between three labellings compose. -/
theorem labellingPrism_add {f : CircleCochain G 3} (hf : IsCircleCocycle f)
    {ψ ψ' ψ'' : P.TotalSpace → G} (hψ : P.IsLabelling ψ) (hψ' : P.IsLabelling ψ')
    (hψ'' : P.IsLabelling ψ'') {c : singularChains X 2} (hc : IsSingularCycle c) :
    evalChain (P.labellingPrism f ψ ψ') c + evalChain (P.labellingPrism f ψ' ψ'') c =
      evalChain (P.labellingPrism f ψ ψ'') c := by
  let F : (Fin 4 → G) → Additive Circle := fun y ↦ f (edgeLabels y)
  let S : SingularSimplex X 1 → Additive Circle := fun σ ↦
    doublePrism F (P.vertexLabels ψ σ) (P.vertexLabels ψ' σ) (P.vertexLabels ψ'' σ)
  have hinv : ∀ (a b c : Fin 2 → G) (g : G),
      doublePrism F (fun i ↦ a i * g) (fun i ↦ b i * g) (fun i ↦ c i * g) =
        doublePrism F a b c := by
    intro a b c g
    have : ∀ v w x y : G, F ![v * g, w * g, x * g, y * g] = F ![v, w, x, y] := fun v w x y ↦ by
      show f _ = f _
      rw [← edgeLabels_mul_right ![v, w, x, y] g]
      refine congrArg f (congrArg edgeLabels (funext fun i ↦ ?_))
      fin_cases i <;> rfl
    simp only [doublePrism, this]
  have key : evalChain (P.labellingPrism (n := 2) f ψ ψ') +
        evalChain (P.labellingPrism f ψ' ψ'') - evalChain (P.labellingPrism f ψ ψ'') =
      -(evalChain S).comp (singularBoundary X 1) := by
    refine singularChains_addHom_ext fun σ ↦ ?_
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.neg_apply,
      AddMonoidHom.comp_apply, evalChain_toChain, singularBoundary_toChain, map_sum, map_zsmul,
      labellingPrism]
    refine (prismSum_compose hf.tupleCoboundary_eq_zero _ _ _).trans
      (congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_))
    obtain ⟨g, hg⟩ := P.exists_vertexLabels_face σ j
    rw [hg ψ hψ, hg ψ' hψ', hg ψ'' hψ'', hinv]
  have := DFunLike.congr_fun key c
  rw [AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, isSingularCycle_succ.mp hc, map_zero,
    neg_zero] at this
  exact sub_eq_zero.mp this

end PrincipalBundle

end Canon.FiniteGauge

end
