/-
The boundary operator of BF theory quantises the boundary action.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.Supplements.BVBFV.BFVertex
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamField
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator

/-!
# The boundary operator of BF theory

In first order in the number of vertices the boundary operator of BF theory of a Lie algebra
quantises the boundary action `∫ ½ ⟨B, [A, A]⟩` in the standard way: on `∂₁M` the fields `𝔸`
multiply and `B` is `(-1) ^ d i ħ` times the derivative by `𝔸`, on `∂₂M` it is the other way round.
On linear functionals of `𝔸` there are no further terms, and the operator is the curvature.

## Main results

* `Supplements.BVBFV.collapseTerm_bf_A`, `Supplements.BVBFV.collapseTerm_bf_B`: the part with
  one vertex.
* `Supplements.BVBFV.boundaryOperator_bf`: `Ω F(𝔸) = (-1) ^ d i ħ F(d𝔸 + ½ [𝔸, 𝔸])` for linear
  `F`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV BFLikeTheory

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

variable (ι deg) in
/-- The composite field `[𝔸^I]` for `inA = true`, and `[𝔹_I]` otherwise, with the form `α`. -/
abbrev field (inA : Bool) (I : List ι) {p : ℕ}
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) p)
    (hI : I ≠ [] := by exact List.cons_ne_nil _ _) :
    (compositeSpace n P.N ι ρ P.aPart deg).Point :=
  ⟨Sum.inr (inA, ⟨I, hI⟩, p), α⟩

variable [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
  (W : ResidualSpace P) {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}

/-- The factor of one vertex with one derivative. -/
theorem weight_vertexA (w : Fin 2 → ι) (a : ι) (s : Bool) :
    (vertexA n P.M b w a s).weight = hbarPower ((-1) ^ (n + 1) * Complex.I) 1 := by
  have h : (vertexA n P.M b w a s).loops = 0 := rfl
  have h' : (vertexA n P.M b w a s).derivatives = 1 := rfl
  rw [CollapsingGraph.weight, h, h']
  simp

/-- That of one vertex with two. -/
theorem weight_vertexB (a j k : ι) :
    (vertexB n P.M b a j k).weight = hbarPower (((-1) ^ (n + 1) * Complex.I) ^ 2) 2 := by
  have h : (vertexB n P.M b a j k).loops = 0 := rfl
  have h' : (vertexB n P.M b a j k).derivatives = 2 := rfl
  rw [CollapsingGraph.weight, h, h']
  simp

/-- A subgraph needs two letters where `A` is given. -/
theorem isEmpty_field {k p : ℕ} (i : ι) (α : sideForms n P.N P.aPart p) : IsEmpty
    (CollapsingGraph (bf n P.M b) true k fun c : Fin 1 =>
      fieldWord ([field ι deg true [i] α].get c)) :=
  isEmpty_of_subsingleton b ⟨fun ⟨c, x⟩ ⟨d, y⟩ => by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain rfl : d = 0 := Subsingleton.elim _ _
    exact congrArg _ (Subsingleton.elim (α := Fin 1) x y)⟩

/-- **One vertex on `∂₁M`** takes `𝔸^i` and `𝔸^j` to `(-1) ^ d i ħ` times the derivative by
`[b_i, b_j]` at `𝔸^i ∧ 𝔸^j`. -/
theorem collapseTerm_bf_A (hn : n ≠ 0)
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) (i j : ι) {p q : ℕ}
    (α : sideForms n P.N P.aPart p) (β : sideForms n P.N P.aPart q) :
    W.collapseTerm (bf n P.M b) 0 F [field ι deg true [i] α, field ι deg true [j] β] =
      hbarPower ((-1) ^ (n + 1) * Complex.I) 1 * (koszulSign StateRing p (1 - q) *
        ∑ a, b.repr ⁅b i, b j⁆ a •
          F [field ι deg true [a] ⟨_, wedgeForms_mem_sideForms α β.2.1⟩]) := by
  have hI : (fun c : Fin 2 => fieldWord ([field ι deg true [i] α, field ι deg true [j] β].get c)) =
      fun c => [(![i, j] : Fin 2 → ι) c] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h1 := isEmpty_field (deg := deg) b (k := 0) i α
  have h2 := isEmpty_field (deg := deg) b (k := 0) j β
  simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
  simp [-List.get_eq_getElem]
  refine (sum_vertexA b hI fun I Γ => Γ.weight * valueAtField P.boundaryOrientation true
    Γ.word (timesField (timesField (1, W.sideForm Γ) (field ι deg true [i] α))
      (field ι deg true [j] β)) F []).trans ?_
  have h3 : ∀ a s, valueAtField P.boundaryOrientation true (vertexA n P.M b ![i, j] a s).word
      (timesField (timesField (1, W.sideForm (vertexA n P.M b ![i, j] a s))
        (field ι deg true [i] α)) (field ι deg true [j] β)) F [] =
      (2⁻¹ * b.repr ⁅b i, b j⁆ a) • (koszulSign StateRing p (1 - q) *
        F [field ι deg true [a] ⟨_, wedgeForms_mem_sideForms α β.2.1⟩]) := fun a s => by
    have hσ : timesField (1, W.sideForm (vertexA n P.M b ![i, j] a s)) (field ι deg true [i] α) =
        ((1 : StateRing), ⟨p, (2⁻¹ * b.repr ⁅b i, b j⁆ a) • α⟩) := timesField_of_const (inA := true)
      (formDegree_vertexA b _ a s) (fun y hy => collapseForm_vertexA b _ a s W hn hy) _ _ α
    rw [hσ]
    refine (congrArg (_ * ·) (dif_neg (List.cons_ne_nil _ _))).trans ?_
    have h4 : (⟨_, wedgeForms_mem_sideForms ((2⁻¹ * b.repr ⁅b i, b j⁆ a) • α) β.2.1⟩ :
        sideForms n P.N P.aPart (p + q)) = (2⁻¹ * b.repr ⁅b i, b j⁆ a) •
          ⟨_, wedgeForms_mem_sideForms α β.2.1⟩ := Subtype.ext (funext fun y =>
      Manifold.WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) _ (α.1 y) (β.1 y))
    have h5 := hF.2.1 [] [] (Sum.inr (true, ⟨[a], List.cons_ne_nil _ _⟩, p + q))
      (2⁻¹ * b.repr ⁅b i, b j⁆ a) ⟨_, wedgeForms_mem_sideForms α β.2.1⟩
    rw [← mul_smul_comm]
    refine congrArg₂ (· * ·) ?_ ((congrArg (fun γ => F [field ι deg true [a] γ]) h4).trans h5)
    refine (one_mul _).trans ?_
    simp [compositeDegree]
  simp only [weight_vertexA, h3, Fintype.sum_bool, Finset.mul_sum, ← mul_add, ← add_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero, mul_smul_comm, mul_smul_comm, mul_smul_comm]

/-- **One vertex on `∂₂M`** takes `𝔹_a` to `(i ħ)²` times the sum of the derivatives by the
composite fields `[𝔹_j 𝔹_k]` at `-½ f^a_{jk} 𝔹_a`. -/
theorem collapseTerm_bf_B
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) (a : ι) {q : ℕ}
    (β : sideForms n P.N P.aPartᶜ q) :
    W.collapseTerm (bf n P.M b) 0 F [field ι deg false [a] β] =
      hbarPower (((-1) ^ (n + 1) * Complex.I) ^ 2) 2 *
        ∑ j, ∑ k, -(2⁻¹ * b.repr ⁅b j, b k⁆ a) • F [field ι deg false [j, k] β] := by
  have hI : (fun c : Fin 1 => fieldWord ([field ι deg false [a] β].get c)) = fun _ => [a] :=
    funext fun c => by rw [Subsingleton.elim c 0]; rfl
  simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
  simp [-List.get_eq_getElem]
  refine (sum_vertexB b hI fun I Γ => Γ.weight * valueAtField P.boundaryOrientation false
    Γ.word (timesField (1, W.sideForm Γ) (field ι deg false [a] β)) F []).trans ?_
  have h : ∀ j k, valueAtField P.boundaryOrientation false (vertexB n P.M b a j k).word
      (timesField (1, W.sideForm (vertexB n P.M b a j k)) (field ι deg false [a] β)) F [] =
      -(2⁻¹ * b.repr ⁅b j, b k⁆ a) • F [field ι deg false [j, k] β] := fun j k => by
    have hσ : timesField (1, W.sideForm (vertexB n P.M b a j k)) (field ι deg false [a] β) =
        ((1 : StateRing), ⟨q, -(2⁻¹ * b.repr ⁅b j, b k⁆ a) • β⟩) :=
      timesField_of_const (inA := false) (formDegree_vertexB b a j k)
        (fun y hy => collapseForm_vertexB b a j k W hy) _ _ β
    rw [hσ]
    exact (congrArg (_ * ·) (dif_neg (List.cons_ne_nil _ _))).trans ((one_mul _).trans
      (hF.2.1 [] [] (Sum.inr (false, ⟨[j, k], List.cons_ne_nil _ _⟩, q)) _ β))
  simp [weight_vertexB, h, Finset.mul_sum]

/-- The entries of the first part of a division are entries of the list. -/
theorem mem_of_mem_splits {W : GradedSpace} {R : Type} [Ring R] {l : List W.Point}
    {s : List W.Point × List W.Point × R} (hs : s ∈ splits R l) {x : W.Point} (hx : x ∈ s.1) :
    x ∈ l := by
  induction l generalizing s with
  | nil =>
    obtain rfl := List.mem_singleton.1 hs
    exact hx
  | cons y l ih =>
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    rcases List.mem_cons.1 hst with rfl | hst
    · exact (List.mem_cons.1 hx).elim (fun h => h ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (ih ht h)
    · obtain rfl := List.mem_singleton.1 hst
      exact List.mem_cons_of_mem _ (ih ht hx)

section Linear

variable (hn : n ≠ 0) (hF₁ : ∀ l, l.length ≠ 1 → F l = 0)

include hn hF₁

omit [Fintype ι] in
/-- The values of a linear functional after a collapse. -/
theorem valueAtField_eq_zero (inA : Bool) {J : List ι}
    (σ : StateRing × SideForm n P.N (bif inA then P.aPart else P.aPartᶜ))
    {rest : List (compositeSpace n P.N ι ρ P.aPart deg).Point} (h : J = [] → rest.length ≠ 1)
    (h' : J ≠ [] → rest ≠ []) : valueAtField P.boundaryOrientation inA J σ F rest = 0 := by
  rw [valueAtField]
  split_ifs with hJ
  · rw [hF₁ _ (h hJ), smul_zero, mul_zero]
  · refine mul_eq_zero_of_right _ (hF₁ _ fun e => h' hJ ?_)
    exact List.length_eq_zero_iff.1 (Nat.succ.inj e)

/-- On a linear functional only a single vertex with two fields `𝔸` contributes. -/
theorem collapseTerm_bf_eq_zero {k : ℕ} {l : List (compositeSpace n P.N ι ρ P.aPart deg).Point}
    (hA : ∀ x ∈ l, ∃ i q α, x = field ι deg true [i] (p := q) α) (hl : l ≠ [])
    (hk : l.length ≤ if k = 0 then 1 else 2) : W.collapseTerm (bf n P.M b) k F l = 0 := by
  refine Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun z hz => ?_
  obtain ⟨⟨S, rest, ε⟩, hs, rfl⟩ := List.mem_map.1 hz
  split_ifs with hS
  swap
  · rfl
  refine Finset.sum_eq_zero fun Γ _ => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  have hlen : S.length + rest.length = l.length := (length_and_degree_of_mem_splits hs).1
  have hS' : ∀ x ∈ S, ∃ i q α, x = field ι deg true [i] (p := q) α := fun x hx =>
    hA x (mem_of_mem_splits hs hx)
  cases inA
  · obtain rfl : S = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      obtain ⟨i, q, α, rfl⟩ := hS' x hx
      obtain ⟨c, hc, hc'⟩ := hS _ hx
      exact absurd ((congrArg Prod.fst (Sum.inr.inj hc)).trans hc') Bool.false_ne_true.symm
    exact valueAtField_eq_zero hn hF₁ _ _ (fun e => absurd e (word_ne_nil b Γ)) fun _ e => hl
      (List.length_eq_zero_iff.1 (hlen.symm.trans (by simp [show rest = [] from e])))
  · have hcard : Fintype.card (Σ c : Fin S.length, Fin (fieldWord (S.get c)).length) =
        S.length := by
      rw [Fintype.card_sigma, Finset.sum_congr (g := fun _ => 1) rfl fun c _ => ?_]
      · simp
      · obtain ⟨i, q, α, h⟩ := hS' _ (List.get_mem S c)
        rw [h, Fintype.card_fin]
        rfl
    have h₁ : k + 1 + Fintype.card {h // Γ.partner h = none} ≤ S.length :=
      (card_add_leaves_le b Γ).trans_eq hcard
    have h₂ : 2 ≤ S.length := by
      by_contra h
      exact (isEmpty_of_subsingleton (n := n) (M := P.M) b (k := k)
        (I := fun c : Fin S.length => fieldWord (S.get c))
          (Fintype.card_le_one_iff_subsingleton.1 (hcard.trans_le (by omega)))).false Γ
    have h₃ : S.length = 2 ∧ rest.length = 0 ∧ k ≠ 0 := by split_ifs at hk <;> omega
    refine valueAtField_eq_zero hn hF₁ _ _ (fun _ => ne_of_eq_of_ne h₃.2.1 zero_ne_one) fun hw => ?_
    obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ (List.map_eq_nil_iff.not.1 hw)
    have h₄ : 0 < Fintype.card {h // Γ.partner h = none} := Fintype.card_pos_iff.2
      ⟨⟨h, Option.isNone_iff_eq_none.1 (List.mem_filter.1 hh).2⟩⟩
    omega

/-- **On a linear functional `Ω` is the curvature**: `Ω F(𝔸)` is `(-1) ^ d i ħ` times
`F(d𝔸 + ½ [𝔸, 𝔸])`, the parameters of the fields on the left and the bracket with the variable that
counts the vertices. -/
theorem boundaryOperator_bf
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    (∀ (i : ι) {q : ℕ} (α : sideForms n P.N P.aPart q),
      W.boundaryOperator (bf n P.M b) F [field ι deg true [i] α] =
        hbarPower ((-1) ^ (n + 1) * Complex.I) 1 *
          F [field ι deg true [i] (signedDeriv P.isClopen_aPart.1 (1 - q) q α)]) ∧
    ∀ (i j : ι) {p q : ℕ} (α : sideForms n P.N P.aPart p) (β : sideForms n P.N P.aPart q),
      W.boundaryOperator (bf n P.M b) F [field ι deg true [i] α, field ι deg true [j] β] =
        PowerSeries.X * (hbarPower ((-1) ^ (n + 1) * Complex.I) 1 *
          (koszulSign StateRing p (1 - q) * ∑ a, b.repr ⁅b i, b j⁆ a •
            F [field ι deg true [a] ⟨_, wedgeForms_mem_sideForms α β.2.1⟩])) := by
  refine ⟨fun i q α => ?_, fun i j p q α β => ?_⟩
  · have h : ∀ k, W.collapseTerm (bf n P.M b) k F [field ι deg true [i] α] = 0 := fun k =>
      collapseTerm_bf_eq_zero b W hn hF₁ (fun x hx => ⟨i, q, α, List.mem_singleton.1 hx⟩)
        (List.cons_ne_nil _ _) (by split_ifs <;> simp)
    have h₁ : W.perturbationOperator (bf n P.M b) F [field ι deg true [i] α] = 0 :=
      PowerSeries.ext fun K => by simp [ResidualSpace.perturbationOperator, h]
    rw [ResidualSpace.boundaryOperator, Pi.add_apply, h₁, add_zero]
    have h₀ : F [field ι deg true [i] (0 : sideForms n P.N P.aPart (q + 1))] = 0 := by
      have h₂ := hF.2.1 [] [] (Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, q + 1)) 0
        (0 : sideForms n P.N P.aPart (q + 1))
      exact (congrArg (fun γ => F [field ι deg true [i] γ]) (zero_smul ℝ _).symm).trans
        (h₂.trans (zero_smul ℝ _))
    exact congrArg (_ * ·) ((derivation_singleton true h₀ α).trans (congrArg (fun r : ℤ =>
      F [field ι deg true [i] (signedDeriv P.isClopen_aPart.1 (r - q) q α)])
        (by simp [compositeDegree] : compositeDegree n true 1 = 1)))
  · have h : ∀ k, W.collapseTerm (bf n P.M b) (k + 1) F
        [field ι deg true [i] α, field ι deg true [j] β] = 0 := fun k =>
      collapseTerm_bf_eq_zero b W hn hF₁ (by
        rintro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨i, p, α, rfl⟩
        · exact ⟨j, q, β, List.mem_singleton.1 hx⟩) (List.cons_ne_nil _ _) (by simp)
    have h₁ : W.perturbationOperator (bf n P.M b) F
        [field ι deg true [i] α, field ι deg true [j] β] =
          PowerSeries.X * W.collapseTerm (bf n P.M b) 0 F
            [field ι deg true [i] α, field ι deg true [j] β] := by
      refine PowerSeries.ext fun K => ?_
      rw [ResidualSpace.perturbationOperator, PowerSeries.coeff_mk]
      cases K with
      | zero => simp
      | succ K =>
        rw [PowerSeries.coeff_succ_X_mul, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
          rw [h, map_zero], zero_add]
        rfl
    rw [ResidualSpace.boundaryOperator, Pi.add_apply, derivation_of_length _ 1 hF₁ _ (by simp),
      mul_zero, zero_add, h₁, collapseTerm_bf_A b W hn hF]

end Linear

end Supplements.BVBFV
