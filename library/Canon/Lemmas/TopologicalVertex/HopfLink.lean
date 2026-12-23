/-
The topological vertex through the invariants of the Hopf link, from cyclic symmetry.
-/
import Canon.Lemmas.TopologicalVertex.Evaluation
import Canon.Lemmas.TopologicalVertex.Expansion
import Canon.Lemmas.TopologicalVertex.SkewExpansion

/-!
# The invariants of the Hopf link in the topological vertex

Vertices with an empty partition are values of Schur functions or sums of products of two skew
ones.  Cyclic symmetry compares them: this gives the transposition rule `s_λ = q^(κ_λ/2) s_(λ')`
at `q^ρ` and the sum formula for the invariant of the Hopf link.  In `C_(νλμ)` the skew functions
expand with Littlewood–Richardson coefficients, which gives the vertex.

Throughout, cyclic symmetry is a hypothesis on `vertex`.

## Main results

* `TopologicalVertex.shiftedEval_schur_ne_zero`: the values of Schur functions are not zero.
* `TopologicalVertex.hopfLinkW_eq_finsum_of_cyclic`: the sum formula for the Hopf link.
* `TopologicalVertex.vertex_eq_finsum_of_cyclic`: the vertex through the Hopf link.
-/

noncomputable section

open Finset SymmetricFunction

namespace TopologicalVertex

/-- The values of Schur functions at `q^(ν+ρ)` in `ℚ(q^(1/2))` are not zero. -/
theorem shiftedEval_schur_ne_zero (ν μ : YoungDiagram) : shiftedEval ν (schur ℚ μ) ≠ 0 := fun h =>
  shiftedEvalSeries_schur_ne_zero ν μ (by rw [← expansion_shiftedEval, h, map_zero])

/-- The Schur function of the empty diagram is `1`. -/
theorem schur_empty : schur ℚ (⊥ : YoungDiagram) = 1 := by
  have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) :=
    ⟨fun i => YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)⟩
  exact Matrix.det_isEmpty

/-- The number `κ` of the empty diagram is `0`. -/
theorem kappa_empty : (⊥ : YoungDiagram).kappa = 0 := by
  have h : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra hne
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
  rw [YoungDiagram.kappa, h, Finset.sum_range_zero]

/-- The transpose of the empty diagram is empty. -/
theorem transpose_empty : (⊥ : YoungDiagram).transpose = ⊥ :=
  YoungDiagram.ext (Finset.ext fun c => by simp [YoungDiagram.transpose])

/-- The skew functions of the empty diagram. -/
theorem skewSchur_empty_of_ne {η : YoungDiagram} (h : η ≠ ⊥) :
    skewSchur ℚ (⊥ : YoungDiagram) η = 0 :=
  if_neg fun hle => h (eq_bot_iff.2 hle)

/-- The vertex with an empty first partition. -/
theorem vertex_empty_left (μ ν : YoungDiagram) :
    vertex ⊥ μ ν = RatFunc.X ^ ν.kappa * shiftedEval ⊥ (schur ℚ ν.transpose) *
      shiftedEval ν.transpose (schur ℚ μ) := by
  rw [vertex, kappa_empty, zero_add, transpose_empty, finsum_eq_single _ ⊥ fun η hη => by
    rw [skewSchur_empty_of_ne hη, map_zero, zero_mul], skewSchur_bot, skewSchur_bot, schur_empty,
    map_one, one_mul]

/-- The vertex with an empty second partition. -/
theorem vertex_empty_middle (lam ν : YoungDiagram) :
    vertex lam ⊥ ν = RatFunc.X ^ (lam.kappa + ν.kappa) *
      shiftedEval ⊥ (schur ℚ ν.transpose) * shiftedEval ν (schur ℚ lam.transpose) := by
  rw [vertex, finsum_eq_single _ ⊥ fun η hη => by
    rw [skewSchur_empty_of_ne hη, map_zero, mul_zero], skewSchur_bot, skewSchur_bot, schur_empty,
    map_one, mul_one]

/-- The vertex with an empty third partition. -/
theorem vertex_empty_right (lam μ : YoungDiagram) :
    vertex lam μ ⊥ = RatFunc.X ^ lam.kappa * ∑ᶠ η : YoungDiagram,
      shiftedEval ⊥ (skewSchur ℚ lam.transpose η) * shiftedEval ⊥ (skewSchur ℚ μ η) := by
  rw [vertex, transpose_empty, schur_empty, map_one, mul_one, kappa_empty, add_zero]

/-- At `q^ρ` transposition costs the power `q^(κ/2)`. -/
theorem shiftedEval_schur_transpose
    (hcyc : ∀ lam μ ν : YoungDiagram, vertex lam μ ν = vertex μ ν lam) (lam : YoungDiagram) :
    shiftedEval ⊥ (schur ℚ lam) =
      RatFunc.X ^ lam.kappa * shiftedEval ⊥ (schur ℚ lam.transpose) := by
  have h := hcyc ⊥ lam ⊥
  rwa [vertex_empty_left, vertex_empty_middle, kappa_empty, add_zero, transpose_empty, schur_empty,
    map_one, mul_one, zpow_zero, one_mul, mul_one] at h

/-- **The invariant of the Hopf link as a sum over skew functions.** -/
theorem hopfLinkW_eq_finsum_of_cyclic
    (hcyc : ∀ lam μ ν : YoungDiagram, vertex lam μ ν = vertex μ ν lam) (lam μ : YoungDiagram) :
    hopfLinkW lam μ = RatFunc.X ^ (lam.kappa + μ.kappa) *
      ∑ᶠ η : YoungDiagram,
        shiftedEval ⊥ (skewSchur ℚ lam.transpose η) *
          shiftedEval ⊥ (skewSchur ℚ μ.transpose η) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hinv : RatFunc.X ^ μ.kappa * RatFunc.X ^ μ.transpose.kappa = (1 : RatFunc ℚ) := by
    refine mul_right_cancel₀ (shiftedEval_schur_ne_zero ⊥ μ) ?_
    rw [one_mul, mul_assoc]
    conv_rhs => rw [shiftedEval_schur_transpose hcyc μ]
    rw [shiftedEval_schur_transpose hcyc μ.transpose, YoungDiagram.transpose_transpose]
  set S := ∑ᶠ η : YoungDiagram, shiftedEval ⊥ (skewSchur ℚ lam.transpose η) *
    shiftedEval ⊥ (skewSchur ℚ μ.transpose η) with hS
  have h : RatFunc.X ^ lam.kappa * S = RatFunc.X ^ μ.transpose.kappa * RatFunc.X ^ lam.kappa *
      shiftedEval ⊥ (schur ℚ lam.transpose) * shiftedEval lam (schur ℚ μ) := by
    rw [hS, ← vertex_empty_right, hcyc, vertex_empty_middle, YoungDiagram.transpose_transpose,
      zpow_add₀ hX]
  rw [hopfLinkW, shiftedEval_schur_transpose hcyc lam, zpow_add₀ hX,
    mul_comm (RatFunc.X ^ lam.kappa) (RatFunc.X ^ μ.kappa), mul_assoc (RatFunc.X ^ μ.kappa) _ S,
    h, ← mul_assoc, ← mul_assoc, ← mul_assoc, hinv, one_mul]

/-- The value of a skew Schur function, as a sum over any finite set that contains the diagrams
that are not larger than the outer one. -/
theorem shiftedEval_skewSchur_eq_sum (ρ μ η : YoungDiagram) {S : Finset YoungDiagram}
    (hS : ∀ α : YoungDiagram, α.card ≤ μ.card → α ∈ S) :
    shiftedEval ρ (skewSchur ℚ μ η) =
      ∑ α ∈ S, (lrCoeff η α μ : RatFunc ℚ) * shiftedEval ρ (schur ℚ α) := by
  rw [skewSchur_eq_finsum_lrCoeff, finsum_eq_finsetSum_of_support_subset _ (s := S) fun α hα => ?_,
    map_sum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast]
  · have hne : lrCoeff η α μ ≠ 0 := fun h => hα (by simp only [h, zero_smul])
    have := card_add_card_of_lrCoeff_ne_zero (b := η) (α := α) (a := μ) hne
    exact Finset.mem_coe.2 (hS α (by omega))

/-- The triples with two non-zero coefficients have boxes bounded by the two outer diagrams. -/
theorem card_le_of_lrCoeff_mul_ne_zero {η α β lam ρ : YoungDiagram}
    (h : lrCoeff η α lam * lrCoeff η β ρ ≠ 0) :
    η.card ≤ lam.card + ρ.card ∧ α.card ≤ lam.card + ρ.card ∧ β.card ≤ lam.card + ρ.card := by
  have h1 := card_add_card_of_lrCoeff_ne_zero (b := η) (α := α) (a := lam) (left_ne_zero_of_mul h)
  have h2 := card_add_card_of_lrCoeff_ne_zero (b := η) (α := β) (a := ρ) (right_ne_zero_of_mul h)
  omega

/-- Finitely many triples have two non-zero coefficients. -/
theorem finite_setOf_lrCoeff_mul_ne_zero (lam ρ : YoungDiagram) :
    {x : YoungDiagram × YoungDiagram × YoungDiagram |
      lrCoeff x.1 x.2.1 lam * lrCoeff x.1 x.2.2 ρ ≠ 0}.Finite :=
  ((finite_setOf_card_le (lam.card + ρ.card)).prod
    ((finite_setOf_card_le (lam.card + ρ.card)).prod
      (finite_setOf_card_le (lam.card + ρ.card)))).subset fun x hx => by
    obtain ⟨h1, h2, h3⟩ := card_le_of_lrCoeff_mul_ne_zero (η := x.1) (α := x.2.1) (β := x.2.2) hx
    exact ⟨h1, h2, h3⟩

/-- The product of two invariants of the Hopf link over that of the unknot. -/
theorem hopfLinkW_mul_hopfLinkW_div (μ α β : YoungDiagram) :
    hopfLinkW μ.transpose α * hopfLinkW μ β / unknotW μ =
      shiftedEval ⊥ (schur ℚ μ.transpose) * shiftedEval μ (schur ℚ β) *
        shiftedEval μ.transpose (schur ℚ α) := by
  rw [hopfLinkW, hopfLinkW, unknotW, div_eq_iff (shiftedEval_schur_ne_zero ⊥ μ)]
  ring

/-- **The vertex through the invariants of the Hopf link.** -/
theorem vertex_eq_finsum_of_cyclic
    (hcyc : ∀ lam μ ν : YoungDiagram, vertex lam μ ν = vertex μ ν lam) (lam μ ν : YoungDiagram) :
    vertex lam μ ν = RatFunc.X ^ (μ.kappa + ν.kappa) *
      ∑ᶠ x : YoungDiagram × YoungDiagram × YoungDiagram,
        ((lrCoeff x.1 x.2.1 lam * lrCoeff x.1 x.2.2 ν.transpose : ℤ) : RatFunc ℚ) *
          hopfLinkW μ.transpose x.2.1 * hopfLinkW μ x.2.2 / unknotW μ := by
  classical
  set m := lam.card + ν.transpose.card with hm
  set S := (finite_setOf_card_le m).toFinset with hSdef
  have hmem : ∀ α : YoungDiagram, α ∈ S ↔ α.card ≤ m := fun α => by simp [hSdef]
  have hS : ∀ κ : YoungDiagram, κ.card ≤ m → ∀ α : YoungDiagram, α.card ≤ κ.card → α ∈ S :=
    fun κ hκ α hα => (hmem α).2 (hα.trans hκ)
  rw [← hcyc ν lam μ, vertex, add_comm ν.kappa μ.kappa,
    finsum_eq_finsetSum_of_support_subset (s := S) _ fun η hη => ?_,
    finsum_eq_finsetSum_of_support_subset (s := S ×ˢ (S ×ˢ S)) _ fun x hx => ?_]
  · rw [Finset.sum_product]
    simp only [Finset.sum_product]
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => congrArg _ ?_
    rw [shiftedEval_skewSchur_eq_sum μ ν.transpose η (hS _ (by omega)),
      shiftedEval_skewSchur_eq_sum μ.transpose lam η (hS _ (by omega)), mul_comm (∑ β ∈ S, _),
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc ((lrCoeff η α lam * lrCoeff η β ν.transpose : ℤ) : RatFunc ℚ), mul_div_assoc,
      hopfLinkW_mul_hopfLinkW_div, Int.cast_mul]
    ring
  · have hne : lrCoeff x.1 x.2.1 lam * lrCoeff x.1 x.2.2 ν.transpose ≠ 0 := fun h0 =>
      hx (by simp only [h0, Int.cast_zero, zero_mul, zero_div])
    obtain ⟨h1, h2, h3⟩ := card_le_of_lrCoeff_mul_ne_zero hne
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hmem]
    exact ⟨h1, h2, h3⟩
  · refine Finset.mem_coe.2 ((hmem η).2 (le_trans ?_ (Nat.le_add_right lam.card _)))
    have hle : η ≤ lam := by
      by_contra hle
      exact hη (by simp only [skewSchur, if_neg hle, map_zero, mul_zero])
    exact Finset.card_le_card (YoungDiagram.cells_subset_iff.2 hle)

end TopologicalVertex
