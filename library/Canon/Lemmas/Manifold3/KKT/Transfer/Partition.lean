/-
Integrals over configurations as sums over pieces.
-/
import Canon.Lemmas.Manifold3.KKT.Transfer.OnePiece
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Integrals over configurations as sums over pieces

Finitely many arbitrarily small pieces cover the families of points of a compact manifold, with
smooth weights, supported in compact subsets of the pieces, which add up to one.  The integral of
a form of top degree is then the sum of its weighted integrals in the coordinates of the pieces.

## Main results

* `Manifold3.KKT.exists_pieces`: the pieces and their weights;
* `Manifold3.KKT.isIntegralOverConfigurations_iff_sum_pieces`: the sum of the piece integrals.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartDomain weightedIntegrand)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r : ℝ}

/-- A function of families of points which is smooth on smooth families. -/
def IsSmoothOnTuples (φ : (Fin m → M) → ℝ) : Prop :=
  ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (g : Q → Fin m → M) (q : Q),
    (∀ v, ContMDiffAt 𝓘(ℝ, Q) (𝓡 3) ∞ (fun q => g q v) q) →
      ContDiffAt ℝ ∞ (fun q => φ (g q)) q

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A weighted form of top degree is one. -/
theorem isTopForm_weight {F : (Fin m → M) → (Fin m × Fin 3 → E3) → ℝ}
    (hF : Diagram.IsLinearTopForm F) (φ : (Fin m → M) → ℝ) :
    Diagram.IsLinearTopForm fun x u => φ x * F x u := fun x u G => by
  simp only [hF x u G]
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- Smaller radii are radii. -/
theorem isRadius_mono {z : Fin m → M} {ε ε' : ℝ} (hε : IsRadius e r z ε) (h0 : 0 < ε')
    (hle : ε' ≤ ε) : IsRadius e r z ε' :=
  ⟨h0, hle.trans_lt hε.lt_radius,
    fun a ha u hu => hε.mem_target a ha u (Metric.closedBall_subset_closedBall hle hu),
    fun a b hab u hu w hw => hε.ne_of_place_ne a b hab u
      (Metric.closedBall_subset_closedBall hle hu) w
      (Metric.closedBall_subset_closedBall hle hw)⟩

/-- The coordinates of a piece are a smooth family of configurations. -/
theorem IsSmoothOnTuples.contDiffAt_pieceMap (he : IsEndParametrisation o e) (hr : r ≤ 1)
    {φ : (Fin m → M) → ℝ} (hφ : IsSmoothOnTuples φ) {z : Fin m → M} {ε : ℝ}
    (hε : IsRadius e r z ε) {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) :
    ContDiffAt ℝ ∞ (fun w => φ (pieceMap e z w)) w :=
  hφ (pieceMap e z) w fun v => (contMDiffAt_placeMap_ball he hr hε v
    (mem_closedBall_of_mem_pieceBox hw v)).comp w
      (contDiff_apply ℝ E3 v).contMDiff.contMDiffAt

variable [T2Space M] [CompactSpace M]

variable (m) in
/-- **Small pieces with weights.**  Finitely many pieces of radius at most `δ` carry continuous
weights, smooth on smooth families, each supported in a compact subset of its piece, which add up
to one. -/
theorem exists_pieces (he : IsEndParametrisation o e) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (z : Fin N → Fin m → M) (ε : Fin N → ℝ) (ρ : Fin N → (Fin m → M) → ℝ),
      (∀ k, IsRadius e r (z k) (ε k) ∧ ε k ≤ δ) ∧ (∀ k x, 0 ≤ ρ k x) ∧
        (∀ x, ∑ k, ρ k x = 1) ∧ (∀ k, IsSmoothOnTuples (ρ k) ∧ Continuous (ρ k)) ∧
          ∀ k, ∃ K, IsCompact K ∧ K ⊆ pieceBox e (z k) (ε k) ∧
            ∀ x, x ∉ pieceMap e (z k) '' K → ρ k x = 0 := by
  classical
  have hloc : ∀ p : Fin m → M, ∃ (ε : ℝ) (f : ∀ v, SmoothBumpFunction (𝓡 3) (p v)),
      IsRadius e r p ε ∧ ε ≤ δ ∧
        ∀ v, tsupport (f v) ⊆ placeMap e (p v) '' Metric.ball (placeCentre e (p v)) (ε / 2) := by
    intro p
    obtain ⟨ε₀, hε₀, -, -⟩ := exists_isRadius (z := p) he hr (fun _ => univ)
      fun _ => univ_mem
    have hpos : 0 < min ε₀ δ := lt_min hε₀.pos hδ
    have hn : ∀ v, placeMap e (p v) '' Metric.ball (placeCentre e (p v)) (min ε₀ δ / 2) ∈ 𝓝 (p v) :=
      fun v => (placeMap_nhds he (p v)).2.2 _ (Metric.ball_mem_nhds _ (half_pos hpos))
    choose f hf using fun v =>
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (p v)).mem_iff.1 (hn v)
    exact ⟨min ε₀ δ, f, isRadius_mono hε₀ hpos (min_le_left _ _), min_le_right _ _,
      fun v => (hf v).2⟩
  choose ε f hε hεδ hf using hloc
  let ψ : (Fin m → M) → (Fin m → M) → ℝ := fun p x => ∏ v, f p v (x v)
  have hψc : ∀ p, Continuous (ψ p) := fun p =>
    continuous_finsetProd _ fun v _ => (f p v).continuous.comp (continuous_apply v)
  have hψ0 : ∀ p x, 0 ≤ ψ p x := fun p x => Finset.prod_nonneg fun v _ => (f p v).nonneg
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => {x | 0 < ψ p x})
    (fun p => isOpen_lt continuous_const (hψc p)) fun x _ => mem_iUnion.2 ⟨x, by
      show 0 < ∏ v, f x v (x v)
      exact Finset.prod_pos fun v _ => by rw [(f x v).eq_one]; exact one_pos⟩
  let p : Fin t.card → Fin m → M := fun k => (t.equivFin.symm k).1
  let S : (Fin m → M) → ℝ := fun x => ∑ k, ψ (p k) x
  have hS : ∀ x, 0 < S x := fun x => by
    obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine Finset.sum_pos' (fun k _ => hψ0 _ _) ⟨t.equivFin ⟨q, hq⟩, Finset.mem_univ _, ?_⟩
    simpa [p] using hqx
  refine ⟨t.card, p, fun k => ε (p k), fun k x => ψ (p k) x / S x,
    fun k => ⟨hε _, hεδ _⟩, fun k x => div_nonneg (hψ0 _ _) (hS x).le, fun x => ?_,
    fun k => ⟨fun {Q} _ _ g q hg => ?_, ?_⟩, fun k => ?_⟩
  · rw [← Finset.sum_div, div_self (hS x).ne']
  · have hsm : ∀ k, ContDiffAt ℝ ∞ (fun q => ψ (p k) (g q)) q := fun k =>
      contDiffAt_prod fun v _ => contMDiffAt_iff_contDiffAt.1
        ((f (p k) v).contMDiff.contMDiffAt.comp q (hg v))
    exact (hsm k).div (ContDiffAt.sum fun j _ => hsm j) (hS _).ne'
  · exact (hψc _).div (continuous_finsetSum _ fun j _ => hψc _) fun x => (hS x).ne'
  · refine ⟨univ.pi fun v => Metric.closedBall (placeCentre e (p k v)) (ε (p k) / 2),
      isCompact_univ_pi fun v => isCompact_closedBall _ _,
      Set.pi_mono fun v _ => Metric.closedBall_subset_ball (half_lt_self (hε _).pos),
      fun x hx => ?_⟩
    dsimp only
    rw [show ψ (p k) x = 0 from ?_, zero_div]
    by_contra hne
    have hv : ∀ v, x v ∈ placeMap e (p k v) ''
        Metric.ball (placeCentre e (p k v)) (ε (p k) / 2) := fun v =>
      hf _ v (subset_tsupport _ fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ v) h0))
    choose w hw hwx using hv
    exact hx ⟨w, fun v _ => Metric.ball_subset_closedBall (hw v), funext hwx⟩

section

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) {ι : Type*} [Fintype ι]
  {z : ι → Fin m → M} {ε : ι → ℝ} (hε : ∀ k, IsRadius e r (z k) (ε k))
  {F : (Fin m → M) → (Fin m × Fin 3 → E3) → ℝ} (hF : Diagram.IsLinearTopForm F)
  {ρ : ι → (Fin m → M) → ℝ} (hρ : ∀ x, Injective x → ∑ k, ρ k x = 1)
  (hsupp : ∀ k x, Injective x → x ∉ pieceMap e (z k) '' pieceBox e (z k) (ε k) → ρ k x = 0)
  (hint : ∀ k, IntegrableOn
    (fun w => ρ k (pieceMap e (z k) w) * F (pieceMap e (z k) w) (pieceFrame e (z k) w))
    (pieceBox e (z k) (ε k)))
include he hr hε hF hρ hsupp hint

/-- The sum of the weighted integrals over the pieces is the integral over configurations. -/
theorem isIntegralOverConfigurations_sum_pieces :
    IsIntegralOverConfigurations o F
      (∑ k, pieceIntegral o e (z k) (ε k) fun x u => ρ k x * F x u) := by
  classical
  intro σ hσ
  have h := fun k => isIntegralOverConfigurations_pieceIntegral he hr (hε k)
    (isTopForm_weight hF (ρ k)) (hint k)
    (fun x hx hn u => by rw [hsupp k x hx hn, zero_mul]) σ hσ
  have hCm : ∀ c : Fin m → M, MeasurableSet (configurationChartDomain c) := fun c =>
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet
  have heq : ∀ c : Fin m → M, EqOn (weightedIntegrand o F (fun a b => σ a b) c)
      (fun y => ∑ k, weightedIntegrand o (fun x u => ρ k x * F x u) (fun a b => σ a b) c y)
      (configurationChartDomain c) := fun c y hy => by
    simp only [weightedIntegrand]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hρ _ hy.2, one_mul]
  refine ⟨fun c => IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (h k).1 c)
    (heq c).symm (hCm c), ?_⟩
  have hc : ∀ c : Fin m → M,
      ∫ y in configurationChartDomain c, weightedIntegrand o F (fun a b => σ a b) c y =
        ∑ k, ∫ y in configurationChartDomain c,
          weightedIntegrand o (fun x u => ρ k x * F x u) (fun a b => σ a b) c y := fun c => by
    rw [setIntegral_congr_fun (hCm c) (heq c)]
    exact integral_finsetSum _ fun k _ => (h k).1 c
  have hfin : {a : M | (Function.support (σ a)).Nonempty}.Finite :=
    σ.locallyFinite.finite_nonempty_of_compact
  simp only [hc]
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl fun k _ => (h k).2
  · intro k _
    refine (Set.Finite.pi fun _ : Fin m => hfin).subset fun c hc v _ => ?_
    by_contra hv
    refine hc (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_))
    have h0 : ∀ x, σ (c v) x = 0 := fun x => by_contra fun h => hv ⟨x, h⟩
    show weightedIntegrand o _ (fun a b => σ a b) c y = 0
    rw [weightedIntegrand, Finset.prod_eq_zero (Finset.mem_univ v) (h0 _), zero_mul, zero_mul]

/-- **The integral over configurations is the sum of the weighted piece integrals.** -/
theorem isIntegralOverConfigurations_iff_sum_pieces (s : ℝ) :
    IsIntegralOverConfigurations o F s ↔
      s = ∑ k, pieceIntegral o e (z k) (ε k) fun x u => ρ k x * F x u := by
  have h := isIntegralOverConfigurations_sum_pieces he hr hε hF hρ hsupp hint
  refine ⟨fun hs => ?_, fun hs => hs ▸ h⟩
  obtain ⟨σ, hσ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  exact (hs σ hσ).2.symm.trans (h σ hσ).2

end

end Manifold3.KKT

end
