/-
The fusion graph of a module category over the Verlinde category is a simply laced diagram.
-/
import Canon.Lemmas.Graph.DynkinEigenvector
import Canon.Lemmas.Graph.EdgePotential
import Canon.Lemmas.Ostrik.LevelGraph

/-!
# The fusion graph at level `K` is a diagram of Coxeter number `K + 2`

* `TensorCat.Ostrik.exists_levelEigenvector`: the fusion graph of an indecomposable semisimple
  module category over the Verlinde category at level `K` has no multiple edges and no loops, is
  a tree, and has a nowhere-zero vector with eigenvalue `-2 cos (π / (K + 2))`.
* `TensorCat.Ostrik.isADEDiagram_levelGraph`: it is a simply laced diagram of Coxeter number
  `K + 2`.

The loops are excluded through the sign of the loop value: the numbers on the edges come from a
vector with the negated eigenvalue, which a graph with a loop does not have.
-/

universe v₂ u₂ t

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonoidalLeftAction QuantumSl2
  SmallNormGraph

namespace TensorCat.Ostrik

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction (VerlindeCat s) M] [ActionLinear ℂ (VerlindeCat s) M]
  [IsLocallyFinite ℂ M] [IsSemisimple M]
  {I : Type t} [Fintype I] {L : I → M} (oL : HomOrthogonal L)
  (sL : ∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i)) (nL : ∀ i, 𝟙 (L i) ≠ 0)
  (dL : ∀ Z : M, Nonempty (Decomposition L Z))
  (hind : IsIndecomposableModuleCategory (VerlindeCat s) M)

/-- The angle of level `K` has cosine below `1`. -/
theorem two_mul_cos_level_lt_two (K : ℕ) : 2 * Real.cos (Real.pi / (K + 2)) < 2 := by
  have hpos : 0 < Real.pi / (K + 2) := by positivity
  have hle : Real.pi / (K + 2) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hpos
  rw [Real.cos_zero] at this
  linarith

include hs oL sL nL dL hind in
/-- **The fusion graph at level `K`**: no multiple edges, no loops, a connected tree, and a
nowhere-zero vector of eigenvalue `-2 cos (π / (K + 2))` whose ratios are the numbers on the
edges. -/
theorem exists_levelEigenvector :
    (∀ i j, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) ≤ 1) ∧
      (∀ i, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L i) = 0) ∧
      (support fun i j => Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j)).IsTree ∧
      ∃ μ : I → ℂ, (∀ i, μ i ≠ 0) ∧ ∀ i,
        ∑ j, (Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) : ℂ) * μ j =
          -((2 * Real.cos (Real.pi / (K + 2)) : ℝ) : ℂ) * μ i := by
  obtain ⟨symm, hconn, hne, v, hv, hGv⟩ := exists_levelGraph hs oL sL nL dL hind
  set G : I → I → ℕ := fun i j =>
    Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) with hG
  have conn : (support G).Connected := by
    refine (SimpleGraph.connected_iff _).2 ⟨fun i j => ?_, hne⟩
    induction hconn i j with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      by_cases h : b = c
      · exact h ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          (by simp [support, SimpleGraph.fromRel_adj, hG, h, hbc]))
  have hd2 := two_mul_cos_level_lt_two K
  have hle := PositiveEigenvector.adj_le_one (G := G) symm conn hv hGv hd2
  have htree := PositiveEigenvector.support_isTree (G := G) symm conn hv hGv hd2
  obtain ⟨r, hr, hloop, hsum⟩ := exists_levelRatio hs oL sL nL dL hle
  have hadj : ∀ i j, i ≠ j → G i j ≠ 0 → (support G).Adj i j := fun i j h h' => by
    simp [support, SimpleGraph.fromRel_adj, h, h']
  have hone : ∀ i j, (support G).Adj i j → G i j = 1 := fun i j h => by
    have h' : i ≠ j ∧ (G i j ≠ 0 ∨ G j i ≠ 0) := by
      simpa [support, SimpleGraph.fromRel_adj] using h
    have h1 := hle i j
    have h2 : G i j = G j i := symm i j
    rcases h'.2 with h3 | h3 <;> omega
  obtain ⟨μ, hμ0, hμ⟩ := htree.exists_potential r fun i j h => hr i j (hone i j h)
  -- a loop carries the number `1`, so `μ` is an eigenvector with the negated eigenvalue
  have hμe : ∀ i, ∑ j, (G i j : ℂ) * μ j =
      -((2 * Real.cos (Real.pi / (K + 2)) : ℝ) : ℂ) * μ i := fun i => by
    rw [← Complex.ofReal_neg, ← hsum i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : G i j = 0
    · simp only [hG] at h
      simp [hG, h]
    · by_cases hij : i = j
      · subst hij
        rw [hloop i (Nat.le_antisymm (hle i i) (Nat.one_le_iff_ne_zero.2 h)), mul_one]
      · rw [hμ i j (hadj i j hij h), mul_assoc, div_mul_cancel₀ _ (hμ0 i)]
  obtain ⟨i₀⟩ := hne
  have hμne : μ ≠ 0 := fun h => hμ0 i₀ (congrFun h i₀)
  exact ⟨hle, PositiveEigenvector.loopless_of_neg_eigenvector (G := G) symm conn hv hGv hμe hμne,
    htree, μ, hμ0, hμe⟩

include hs oL sL nL dL hind in
/-- **The fusion graph at level `K` is a simply laced diagram of Coxeter number `K + 2`.** -/
theorem isADEDiagram_levelGraph (Γ : PointedGraph I)
    (hΓ : ∀ i j, Γ.adj i j = Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j)) :
    Γ.IsADEDiagram (K + 2) := by
  obtain ⟨-, hloop, htree, -⟩ := exists_levelEigenvector hs oL sL nL dL hind
  obtain ⟨-, -, -, v, hv, hGv⟩ := exists_levelGraph hs oL sL nL dL hind
  have hadj : Γ.adj = fun i j =>
      Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) :=
    funext fun i => funext (hΓ i)
  refine PointedGraph.isADEDiagram_of_pos_eigenvector (fun i => (hΓ i i).trans (hloop i)) ?_ hv
    (by omega) fun i => ?_
  · have := htree.connected
    rw [← hadj] at this
    exact this
  · simp only [hΓ]
    exact_mod_cast hGv i

end TensorCat.Ostrik
