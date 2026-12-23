/-
Short loops drop out of the Laplacian on the state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Loop
import Canon.Lemmas.QuantisationTheory.BVBFV.ShortLoops.Vertex

/-!
# Short loops without a unimodular target

Assume that at every point the contraction of the coefficients of degree zero at a short loop
times the top form `∑ (-1)^(n + (n+1) deg r) χ_r ∧ χ^r` of such a loop is zero.  This holds for a
unimodular interaction, and for every interaction if this top form vanishes identically.  Then the
graphs with a short loop, weighted by the coefficients of the Laplacian, sum to zero.

* `QuantisationTheory.BVBFV.sum_laplacianSign_loopRemainder_eq_zero`: short loops drop out.
* `QuantisationTheory.BVBFV.sum_laplacianSign_loopRemainder_eq_zero_of_topForm`: they do so for every
  interaction if their top form vanishes identically.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : GaugeData n M N}
  {V : Interaction n M ι} {l : List (G.variables ι).Point}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

open Classical in
/-- **Short loops drop out**: with the coefficients of the Laplacian, the graphs with two
coordinates at one vertex sum to zero over the elements of the basis. -/
theorem sum_laplacianSign_loopRemainder_eq_zero
    (hloop : ∀ (w : List (ι ⊕ ι)) (x : M) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      V.loopCoefficient w x (fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin (n + 1)))) *
        ∑ r : G.Res, (-1) ^ (n + (n + 1) * G.deg r) *
          crossValue (G.chi r x) (G.chiDual r x) (fun i => (u i, u i)) = 0)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (hconv : FeynmanStateConverges V G oM oN) (K : ℕ) (e : ℤ) :
    ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) e * loopRemainder V l oM oN K r = 0 := by
  have hrem : ∀ r : G.Res, loopRemainder V l oM oN K r =
      ∑ v : Fin K, ∑ x : LoopConfiguration V l v,
        graphWeight V G oM oN x.monomial (cutList l x.component r) (x.cut r) := fun r =>
    sum_cuttableEdges_loop (fun τ j t =>
      graphWeight V G oM oN τ (cutList l j r) (cutGraph t.1 t.2.1 t.2.2 j r))
  simp only [hrem, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finset.sum_comm]
  refine LoopConfiguration.sum_eq_zero _ fun y => ?_
  set Φ : G.Res → LoopConfiguration V l v → (Fin K → M) → (Fin (boundaryCount G l) → N) →
      (Fin (K * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n K (boundaryCount G l)) → ℂ :=
    fun r x z yb w => ((laplacianSign G r : ℤ) : ℂ) * loopIntegrand x r z yb w
  have hint : ∀ r x, IsConfigurationIntegrable oM oN (Φ r x) := fun r x =>
    ((isConfigurationIntegrable_cast oM oN
      (boundaryCount_relabel (boundaryPositions_cutList (j := x.component) (r := r))).symm _).mpr
      (hconv K x.monomial (cutList l x.component r) (x.cut r) (x.isGraph_cut r))).mul_left _
  obtain ⟨Cy, Ey, hweight⟩ : ∃ Cy : ℂ, ∃ Ey : ℤ, ∀ (r : G.Res) (t : Σ x, VertexChange x y),
      hbarMonomial ((laplacianSign G r : ℤ) : ℂ) e *
        graphWeight V G oM oN t.1.monomial (cutList l t.1.component r) (t.1.cut r) =
          hbarMonomial (Cy * configurationIntegral oM oN (Φ r t.1)) Ey := by
    refine ⟨Complex.I ^ K * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ (edgeCount V G y.monomial l y.joins - 1),
      e + (((edgeCount V G y.monomial l y.joins - 1 : ℕ) : ℤ) - K -
        ∑ b, ((blockAt G l b).2.length : ℤ)), ?_⟩
    rintro r ⟨x, c⟩
    have hE : edgeCount V G x.monomial (cutList l x.component r) (x.cut r) =
        edgeCount V G y.monomial l y.joins - 1 := by
      have hx := edgeCount_cutGraph x.cuttable r
      have : edgeCount V G x.monomial l x.joins = edgeCount V G y.monomial l y.joins := by
        unfold edgeCount
        congr 1
        refine Finset.card_equiv (vertexwiseInsertion c.equiv) fun h => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c.joins_eq]
        rcases x.joins h with u | u <;> rfl
      simp only [LoopConfiguration.cut]
      omega
    obtain ⟨hpx, hsx⟩ := prod_blockConstant_relabel
      (boundaryPositions_cutList (j := x.component) (r := r))
      (block_cutList (l := l) (j := x.component) (r := r))
    rw [graphWeight_eq, ← configurationIntegral_cast oM oN
      (boundaryCount_relabel (boundaryPositions_cutList (j := x.component) (r := r))).symm
      (graphIntegrand V G x.monomial (cutList l x.component r) (x.cut r)), hbarMonomial_mul]
    simp only [Φ, graphConstant, graphExponent, hE, hpx, hsx, configurationIntegral_mul_left]
    refine congrArg₂ hbarMonomial ?_ rfl
    rw [mul_left_comm]
    rfl
  rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => hweight r t]
  simp only [← hbarMonomial_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∑ r, ∑ t : Σ x, VertexChange x y, configurationIntegral oM oN (Φ r t.1) = 0 := by
    rw [← Finset.sum_product']
    obtain ⟨-, h⟩ := configurationIntegral_finsetSum (oM := oM) (oN := oN)
      (Finset.univ ×ˢ Finset.univ)
      (fun p : G.Res × Σ x, VertexChange x y => Φ p.1 p.2.1) fun p _ => hint p.1 p.2.1
    rw [← h]
    have hz : (fun z yb w => ∑ p ∈ (Finset.univ : Finset G.Res) ×ˢ
        (Finset.univ : Finset (Σ x, VertexChange x y)), Φ p.1 p.2.1 z yb w) =
          fun _ _ _ => (0 : ℂ) * 0 := funext fun z => funext fun yb => funext fun w => by
      rw [Finset.sum_product, Finset.sum_comm, zero_mul]
      exact sum_laplacianSign_loopIntegrand_eq_zero hloop hdeg y z yb w
    rw [hz, configurationIntegral_mul_left, zero_mul]
  rw [hsum, mul_zero, hbarMonomial_zero]

/-- **The way out by the Euler characteristic**: if the top form of a short loop vanishes
identically, short loops drop out for every interaction. -/
theorem sum_laplacianSign_loopRemainder_eq_zero_of_topForm
    (htop : ∀ (x : M) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ r : G.Res, (-1) ^ (n + (n + 1) * G.deg r) *
        crossValue (G.chi r x) (G.chiDual r x) (fun i => (u i, u i)) = 0)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (hconv : FeynmanStateConverges V G oM oN) (K : ℕ) (e : ℤ) :
    ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) e * loopRemainder V l oM oN K r = 0 :=
  sum_laplacianSign_loopRemainder_eq_zero (fun _ x u => mul_eq_zero_of_right _ (htop x u)) hdeg
    hconv K e

end QuantisationTheory.BVBFV
