/-
Relative scales of the nodes of tree charts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ChartReading
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerForms
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ScaleFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.TreeFaces

/-!
# Relative scales of nodes

In a tree chart around a limit of configurations the relative scale of each node is one of the
coordinates.  It is the relative scale of the cluster up to a smooth positive factor, so it vanishes
at the limit.  So a form with logarithmic corners whose differential has them is, in the
coordinates, a sum of powers of the logarithms of the relative scales times smooth forms that
contain, for each logarithm that occurs, the relative scale or its differential.

## Main results

* `QuantisationTheory.BVBFV.TreeChart.exists_relScale_eq`: the relative scale of the cluster.
* `QuantisationTheory.BVBFV.TreeChart.exists_readingExpansion`: coefficients with factors.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- Points in the same position have no scale. -/
theorem clusterPairing_eq_zero {x : Fin m → EuclideanSpace ℝ (Fin D)} {S : Finset (Fin m)}
    (hx : ∀ i ∈ S, ∀ j ∈ S, x i = x j) (v : Fin m → EuclideanSpace ℝ (Fin D)) :
    clusterPairing x v S = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    rw [centredPositions, if_pos hi, Finset.sum_congr rfl fun j hj => hx j hj i hi,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul,
      sub_self, inner_zero_left]
  · simp [centredPositions, hi]

/-- Factors with exponent zero can be left out. -/
theorem prod_map_filter_pow {α : Type*} (p : α → ℕ) (L : α → ℝ) (s : List α) :
    ((s.filter fun i => p i ≠ 0).map fun i => L i ^ p i).prod =
      (s.map fun i => L i ^ p i).prod := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : p a = 0 <;> simp_all

namespace ClusterTree

variable (T : ClusterTree n m)

theorem scaleFunctional_axisVector (S S' : T.Node) :
    T.scaleFunctional S (T.axisVector S') = if S = S' then 1 else 0 := by
  change T.axisVector S' (T.axisPoint S) (T.axisComp S) = _
  rw [axisVector]
  split_ifs with h
  · subst h
    simp
  · rw [Pi.single_eq_of_ne fun e => h (axisPoint_injective e)]
    rfl

/-- Projecting to a face does not move points away from a point of the face. -/
theorem norm_toFace_sub_le {q₀ : PowerVector n m} {S : T.Node} (hq₀ : T.relScale q₀ S = 0)
    (q : PowerVector n m) : ‖T.toFace S q - q₀‖ ≤ ‖q - q₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine le_trans ?_ (norm_le_pi_norm (q - q₀) i)
  rw [Pi.sub_apply, toFace_apply]
  split_ifs with hi
  · subst hi
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => ?_)
    by_cases hc : c = T.axisComp S
    · subst hc
      have h0 : q₀ (T.axisPoint S) (T.axisComp S) = 0 := hq₀
      simpa [relScale, h0] using sq_nonneg _
    · simp [hc]
  · rfl

/-- The next larger node is larger. -/
theorem ssubset_next {S : T.Node} {U : Finset (Fin m)} (hU : U ∈ (T.next S).map Subtype.val) :
    S.1 ⊂ U := by
  obtain ⟨V, hV, rfl⟩ := Option.mem_map.1 hU
  obtain ⟨hn, -⟩ | ⟨V', hn, hSV, -⟩ := next_spec S
  · simp [hn] at hV
  · obtain rfl : V' = V := Option.some.inj (hn.symm.trans hV)
    exact hSV

end ClusterTree

namespace TreeChart

variable (C : TreeChart (n := n) ε m)

/-- **Relative scales of nodes** are those of the clusters up to smooth positive factors. -/
theorem exists_relScale_eq (h₂ : Injective ε) (S : C.tree.Node) :
    ∃ f : BlowupSpace D m → ℝ, ContDiffOn ℝ ∞ f C.domain ∧ ∀ y : Fin m → N, Injective y →
      blowupMap (ε ∘ y) ∈ C.domain →
      C.tree.relScale (C.toCoords (blowupMap (ε ∘ y))) S =
        ratioAt ε ((C.tree.next S).map Subtype.val) S.1 y * Real.exp (f (blowupMap (ε ∘ y))) := by
  obtain ⟨f, hf, hrel⟩ := C.log_relScale S
  refine ⟨f, hf, fun y hy hz => ?_⟩
  have hcard : ∀ U : C.tree.Node, 0 < clusterScale (ε ∘ y) U.1 := fun U =>
    clusterScale_pos (C.tree.one_lt_card U.1 U.2) (h₂.comp hy)
  have hsub : ∀ T ∈ (C.tree.next S).map Subtype.val, S.1 ⊆ T := fun T hT =>
    (C.tree.ssubset_next hT).subset
  rw [ratioAt, scaleRatio_blowupMap (C.tree.one_lt_card S.1 S.2) hsub (h₂.comp hy),
    ← Real.exp_log ((C.toCoords_spec hy hz).2.1 S), hrel y hy hz]
  rcases C.tree.next S with _ | U
  · simp [unitScale, Real.exp_add, Real.exp_log (hcard S)]
  · simp [unitScale, Real.exp_add, Real.exp_sub, Real.exp_log (hcard S), Real.exp_log (hcard U)]

/-- **Relative scales vanish at the limit.** -/
theorem relScale_toCoords_eq_zero (h₂ : Injective ε) {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    (hz : z₀ ∈ C.domain) {S : C.tree.Node} (hS : IsNodeAt z₀ S.1) :
    C.tree.relScale (C.toCoords z₀) S = 0 := by
  obtain ⟨f, hf, hrel⟩ := C.exists_relScale_eq h₂ S
  have h := eq_of_mem_closure_image (b := fun y : Fin m → N => blowupMap (ε ∘ y)) hz₀
    C.isOpen_domain hz (F := fun z => C.tree.relScale (C.toCoords z) S)
    (G := fun z => scaleRatio ((C.tree.next S).map Subtype.val) S.1 z * Real.exp (f z))
    ((C.tree.contDiff_relScale S).continuous.comp_continuousOn C.contDiffOn_toCoords.continuousOn)
    ((contDiff_scaleRatio _ _).continuous.continuousOn.mul hf.continuousOn.rexp) hrel
  refine h.trans (mul_eq_zero_of_left ?_ _)
  rcases hn : C.tree.next S with _ | U
  · exact clusterPairing_eq_zero hS.2.1 _
  · exact clusterPairing_eq_zero (hS.2.2 U.1 (C.tree.ssubset_next (by rw [hn]; rfl))) _

variable [IsManifold (𝓡 n) ∞ N] [T2Space N]

/-- **A form with logarithmic corners whose differential has them** is, near a point of the
coordinates where all relative scales vanish, a sum of powers of their logarithms times smooth forms
that contain, for each logarithm that occurs, the relative scale or its differential. -/
theorem exists_readingExpansion (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {K : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hK : IsLogForm K)
    (hdK : IsLogForm (kernelDifferential K)) {q₀ : PowerVector n m} (hq₀ : q₀ ∈ C.coords)
    (h₀ : ∀ S, C.tree.relScale q₀ S = 0) :
    ∃ (V : Set (PowerVector n m)) (J : ℕ) (p : Fin J → C.tree.Node → ℕ)
      (s : Fin J → List C.tree.Node)
      (w : Fin J → PowerVector n m → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ),
      IsOpen V ∧ q₀ ∈ V ∧ (∀ j, IsCornerForm C.tree.scaleFunctional (s j) (w j)) ∧
        ∀ q ∈ V, q ∈ C.tree.posCoords → C.reading K q =
          ∑ j, ((s j).map fun S => Real.log (C.tree.relScale q S) ^ p j S).prod • w j q := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 C.isOpen_coords q₀ hq₀
  let χ : ContDiffBump q₀ := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  have hχs : tsupport χ ⊆ C.coords := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show ρ / 2 < ρ; linarith)).trans hball
  have hlog : ∀ {a : ℕ} {κ : (Fin m → N) → PowerVector n m [⋀^Fin a]→L[ℝ] ℝ}, IsLogForm κ →
      IsLogSmoothOn (fun S q => Real.log (C.tree.scaleFunctional S q)) univ
        {q | q ∈ Metric.ball q₀ (ρ / 3) ∧ ∀ S, 0 < C.tree.scaleFunctional S q} (C.reading κ) := by
    intro a κ hκ
    obtain ⟨J, p, G, hG, he⟩ := C.isLogSmoothOn_reading h₁ h₂ h₃ hκ
    refine ⟨J, p, fun j q => χ q • G j q, fun j => ?_, fun q hq => ?_⟩
    · exact (contDiff_of_tsupport_subset C.isOpen_coords (χ.contDiff.contDiffOn.smul (hG j))
        ((tsupport_smul_subset_left _ _).trans hχs)).contDiffOn
    · have h1 : χ q = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.1)
      simp only [h1, one_smul]
      exact he q ⟨hball (Metric.ball_subset_ball (by linarith) hq.1), hq.2⟩
  have hface : ∀ S, MapsTo (C.tree.toFace S) (Metric.ball q₀ (ρ / 3)) (Metric.ball q₀ (ρ / 3)) :=
    fun S q hq => by
      rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
      exact (C.tree.norm_toFace_sub_le (h₀ S) q).trans_lt hq
  obtain ⟨J, p, w, hw, he⟩ := exists_cornerExpansion C.tree.scaleFunctional_axisVector
    Metric.isOpen_ball hface (hlog hK) ((hlog hdK).congr fun q hq =>
      (reading_kernelDifferential hK.1
        ⟨hball (Metric.ball_subset_ball (by linarith) hq.1), hq.2⟩).symm)
      (Finset.nodup_toList Finset.univ)
  refine ⟨_, J, p, _, w, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hw,
    fun q hq hp => (he q hq hp).trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [prod_map_filter_pow, Finset.prod_map_toList]
  rfl

end TreeChart

end QuantisationTheory.BVBFV

end
