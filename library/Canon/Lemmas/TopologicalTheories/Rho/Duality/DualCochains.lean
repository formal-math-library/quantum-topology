/-
Dual cochains of the tuples of a fine nerve.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.LocalAcyclicity
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology

/-!
# Dual cochains

On a closed manifold of dimension `d + 1` with a generating cycle every tuple of a fine nerve, of
dimension `l`, has a rational cochain of degree `d + 1 - l` supported near it, so that the
coboundary of the cochain of a tuple is the cochain of its boundary and a vertex gets a class of
value `-1`.  They are built degree by degree from the cohomology with supports in cells.

## Main definitions

* `FarTopology.Rho.Duality.IsDualFamily`: such cochains up to a degree.

## Main results

* `FarTopology.Rho.Duality.exists_dualFamily`: they exist.
-/

open Finsupp SingularSubdivision CategoryTheory Simplicial Opposite AlgebraicTopology
open TopologicalFour.LTwo TopologicalFour.Twisted

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X]

/-- The coboundary of a combination of cochains. -/
theorem singularCoboundary_linearCombination {ι : Type*} {k : ℕ} (f : ι → singularCochain X ℚ k)
    (c : ι →₀ ℤ) :
    singularCoboundary ℚ X ℚ k (linearCombination ℤ f c) =
      linearCombination ℤ (fun i => singularCoboundary ℚ X ℚ k (f i)) c := by
  rw [linearCombination_apply, linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun i _ => map_zsmul _ _ _

/-- A combination of cochains that all vanish on a set vanishes on it. -/
theorem isVanishingOn_linearCombination {ι : Type*} {k : ℕ} {S : Set X}
    (f : ι → singularCochain X ℚ k) (c : ι →₀ ℤ)
    (h : ∀ i ∈ c.support, IsVanishingOn (f i) S) :
    IsVanishingOn (linearCombination ℤ f c) S := fun σ hσ => by
  rw [linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [Pi.smul_apply, h i hi σ hσ, smul_zero]

/-- The coefficients of the boundary of an edge of a nerve cancel. -/
theorem linearCombination_one_tupleBdry {ε : ℝ} (N : Nerve X ε) (w : N.Tuple 1) :
    linearCombination ℤ (fun _ : N.Tuple 0 => (1 : ℤ)) (N.tupleBdry 0 (single w 1)) = 0 := by
  have key : ∀ c : N.Tuple 0 →₀ ℤ, linearCombination ℤ (fun _ : N.Tuple 0 => (1 : ℤ)) c =
      linearCombination ℤ (fun _ : Fin 1 → N.Vertex => (1 : ℤ)) (N.inclusion 0 c) := fun c => by
    rw [Nerve.inclusion, lmapDomain_apply, linearCombination_mapDomain]
    rfl
  rw [key, N.inclusion_tupleBdry, N.inclusion_single, TupleComplex.bdry_single]
  simp [Fin.sum_univ_two]

variable {d : ℕ}

/-- Cochains of the tuples, supported within `η` of them and compatible with boundaries up to
degree `L`. -/
structure IsDualFamily {ε : ℝ} (N : Nerve X ε) (z : singularChain X (d + 1)) (η : ℝ) (L : ℕ)
    (u : ∀ l k, N.Tuple l → singularCochain X ℚ k) : Prop where
  /-- The degrees are complementary. -/
  degree : ∀ l k w, l + k ≠ d + 1 → u l k w = 0
  /-- The cochain of a vertex is a cocycle. -/
  cocycle : ∀ w, singularCoboundary ℚ X ℚ (d + 1) (u 0 (d + 1) w) = 0
  /-- The cochain of a vertex has value `-1`. -/
  value : ∀ w, linearCombination ℤ (u 0 (d + 1) w) z = -1
  /-- The cochains are supported near their tuples. -/
  support : ∀ l ≤ L, ∀ k w, IsVanishingOn (u l k w) (Metric.ball (N.tuplePos w) η)ᶜ
  /-- The coboundary is that of the boundary of the tuple. -/
  coboundary : ∀ l < L, ∀ k w, singularCoboundary ℚ X ℚ k (u (l + 1) k w) =
    linearCombination ℤ (u l (k + 1)) (N.tupleBdry l (single w 1))

/-- The cochain of the boundary of a tuple is a cocycle supported near the tuple. -/
theorem IsDualFamily.boundary {ε η : ℝ} {N : Nerve X ε} {z : singularChain X (d + 1)} {L : ℕ}
    {u : ∀ l k, N.Tuple l → singularCochain X ℚ k} (h : IsDualFamily N z η L u)
    (j : ℕ) (hj : L + j = d + 1) (w : N.Tuple (L + 1)) :
    singularCoboundary ℚ X ℚ j (linearCombination ℤ (u L j) (N.tupleBdry L (single w 1))) = 0 ∧
      IsVanishingOn (linearCombination ℤ (u L j) (N.tupleBdry L (single w 1)))
        (Metric.ball (N.tuplePos w) (η + ε))ᶜ := by
  refine ⟨?_, isVanishingOn_linearCombination _ _ fun v hv => ?_⟩
  · rw [singularCoboundary_linearCombination]
    cases L with
    | zero =>
      obtain rfl : j = d + 1 := by omega
      simp [h.cocycle, linearCombination_apply]
    | succ L =>
      simp only [h.coboundary L L.lt_succ_self j]
      rw [show (fun v => linearCombination ℤ (u L (j + 1)) (N.tupleBdry L (single v 1))) =
        fun v => (linearCombination ℤ (u L (j + 1)) ∘ₗ N.tupleBdry L) (single v 1) from rfl]
      rw [linearCombination_apply,
        show (N.tupleBdry (L + 1) (single w 1)).sum (fun v a => a •
            (linearCombination ℤ (u L (j + 1)) ∘ₗ N.tupleBdry L) (single v 1)) =
          (linearCombination ℤ (u L (j + 1)) ∘ₗ N.tupleBdry L)
            (N.tupleBdry (L + 1) (single w 1)) from ?_,
        LinearMap.comp_apply, N.tupleBdry_tupleBdry, map_zero]
      exact (linearMap_apply_eq_sum _ _).symm
  · refine (h.support L le_rfl j v).mono (Set.compl_subset_compl.2 (Metric.ball_subset_ball' ?_))
    rw [dist_comm]
    linarith [N.dist_le_of_mem_tupleBdry hv]

variable [CompactSpace X]
  (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))), x ∈ Φ.source)
include hX

/-- Small balls lie in cells in balls. -/
theorem exists_cell_around {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : X, ∀ r ≤ δ, 0 < r →
      ∃ K, IsCell (d + 1) K ∧ Kᶜ ⊆ (Metric.ball x r)ᶜ ∧ (Metric.ball x η)ᶜ ⊆ Kᶜ := by
  obtain ⟨δ, hδ, h⟩ := exists_cell_superset hX hη
  refine ⟨δ / 2, by positivity, fun x r hr hr0 => ?_⟩
  obtain ⟨K, hK, hBK, hKd⟩ := h (Metric.ball x r) ⟨x, Metric.mem_ball_self hr0⟩
    fun a ha b hb => by
      linarith [dist_triangle_right a b x, Metric.mem_ball.1 ha, Metric.mem_ball.1 hb]
  exact ⟨K, hK, Set.compl_subset_compl.2 hBK, Set.compl_subset_compl.2 fun p hp =>
    Metric.mem_ball.2 (hKd p hp x (hBK (Metric.mem_ball_self hr0)))⟩

/-- Dual cochains exist up to the top degree. -/
theorem exists_dualFamily_aux {z : singularChain X (d + 1)} (hz : IsLocallyGenerating z) (L : ℕ)
    (hL : L ≤ d + 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ → ∃ u, IsDualFamily N z η L u := by
  induction L generalizing η with
  | zero =>
    obtain ⟨δ, hδ, hcell⟩ := exists_cell_around hX hη
    refine ⟨δ, hδ, fun ε N _ _ => ?_⟩
    choose K hK hKx hKη using fun w : N.Tuple 0 => hcell (N.tuplePos w) δ le_rfl hδ
    choose θ hθ hθv hθ1 using fun w => (hK w).exists_cocycle_value_eq_one hz
    refine ⟨fun l k w => if h : l = 0 ∧ k = d + 1 then fun σ => -θ (h.1 ▸ w) (h.2 ▸ σ) else 0,
      ⟨fun l k w h => dif_neg (by omega), fun w => ?_, fun w => ?_, fun l hl k w => ?_,
        fun l hl => absurd hl (Nat.not_lt_zero l)⟩⟩
    · rw [dif_pos ⟨rfl, rfl⟩]
      exact (map_neg (singularCoboundary ℚ X ℚ (d + 1)) (θ w)).trans (by rw [hθ, neg_zero])
    · rw [dif_pos ⟨rfl, rfl⟩]
      have := hθ1 w
      simp [linearCombination_apply, Finsupp.sum, Finset.sum_neg_distrib] at this ⊢
      exact this
    · obtain rfl := Nat.le_zero.1 hl
      by_cases hk : k = d + 1
      · subst hk
        intro σ hσ
        rw [dif_pos ⟨rfl, rfl⟩]
        exact neg_eq_zero.2 ((hθv w).mono (hKη w) σ hσ)
      · rw [dif_neg (by omega)]
        exact isVanishingOn_zero _ _
  | succ L ih =>
    obtain ⟨δ₁, hδ₁, hcell⟩ := exists_cell_around hX hη
    obtain ⟨δ₂, hδ₂, hu⟩ := ih (by omega) (lt_min hη (half_pos hδ₁))
    refine ⟨min δ₂ (δ₁ / 2), lt_min hδ₂ (half_pos hδ₁), fun ε N hε hεδ => ?_⟩
    obtain ⟨u, hu⟩ := hu ε N hε (hεδ.trans (min_le_left _ _))
    have hr : min η (δ₁ / 2) + ε ≤ δ₁ := by
      linarith [min_le_right η (δ₁ / 2), hεδ.trans (min_le_right δ₂ (δ₁ / 2))]
    have key : ∀ k (w : N.Tuple (L + 1)), ∃ β : singularCochain X ℚ k,
        IsVanishingOn β (Metric.ball (N.tuplePos w) η)ᶜ ∧
          (L + 1 + k ≠ d + 1 → β = 0) ∧
          singularCoboundary ℚ X ℚ k β =
            linearCombination ℤ (u L (k + 1)) (N.tupleBdry L (single w 1)) := by
      intro k w
      by_cases hk : L + (k + 1) = d + 1
      swap
      · refine ⟨0, isVanishingOn_zero _ _, fun _ => rfl, ?_⟩
        rw [map_zero, linearCombination_apply, Finsupp.sum]
        exact (Finset.sum_eq_zero fun v _ => by rw [hu.degree L (k + 1) v hk, smul_zero]).symm
      obtain ⟨hω, hωv⟩ := hu.boundary (k + 1) hk w
      obtain ⟨K, hK, hKx, hKη⟩ := hcell (N.tuplePos w) _ hr
        (add_pos (lt_min hη (half_pos hδ₁)) hε)
      have hωK := hωv.mono hKx
      by_cases htop : k + 1 = d + 1
      · obtain rfl : k = d := by omega
        obtain rfl : L = 0 := by omega
        obtain ⟨β, hβ, hβe⟩ := hK.exists_eq_coboundary_of_value_eq_zero hz hω hωK (by
          rw [show linearCombination ℤ (linearCombination ℤ (u 0 (k + 1))
              (N.tupleBdry 0 (single w 1))) z = linearCombination ℤ
                (fun v => linearCombination ℤ (u 0 (k + 1) v) z) (N.tupleBdry 0 (single w 1))
            from ?_]
          · simp only [hu.value]
            have h0 := congrArg (fun a : ℤ => -(a : ℚ)) (linearCombination_one_tupleBdry N w)
            simpa [linearCombination_apply, Finsupp.sum, Finset.sum_neg_distrib] using h0
          · simp only [linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
              Finset.smul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => smul_comm _ _ _)
        exact ⟨β, hβ.mono hKη, fun h => absurd (by omega) h, hβe⟩
      · obtain ⟨β, hβ, hβe⟩ := hK.exists_eq_coboundary htop hω hωK
        exact ⟨β, hβ.mono hKη, fun h => absurd (by omega) h, hβe⟩
    choose β hβv hβ0 hβe using key
    have hne : ∀ {l}, l < L + 1 → ∀ k w,
        Function.update u (L + 1) (fun k w => β k w) l k w = u l k w := fun hl k w => by
      rw [Function.update_of_ne hl.ne]
    refine ⟨Function.update u (L + 1) fun k w => β k w, ⟨fun l k w h => ?_, fun w => ?_,
      fun w => ?_, fun l hl k w => ?_, fun l hl k w => ?_⟩⟩
    · rcases eq_or_ne l (L + 1) with rfl | hne'
      · rw [Function.update_self]
        exact hβ0 k w h
      · rw [Function.update_of_ne hne']
        exact hu.degree l k w h
    · rw [hne (Nat.succ_pos L)]
      exact hu.cocycle w
    · rw [hne (Nat.succ_pos L)]
      exact hu.value w
    · rcases hl.lt_or_eq with hl' | rfl
      · rw [hne hl']
        exact (hu.support l (Nat.lt_succ_iff.1 hl') k w).mono (Set.compl_subset_compl.2
          (Metric.ball_subset_ball (min_le_left _ _)))
      · rw [Function.update_self]
        exact hβv k w
    · rw [Function.update_of_ne (show l ≠ L + 1 by omega)]
      rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with hl' | rfl
      · rw [Function.update_of_ne (show l + 1 ≠ L + 1 by omega)]
        exact hu.coboundary l hl' k w
      · rw [Function.update_self]
        exact hβe k w

/-- **Dual cochains.**  They exist in all degrees up to `d + 1`, and the cochain of the boundary
of a tuple of degree `d + 2` is zero. -/
theorem exists_dualFamily {z : singularChain X (d + 1)} (hz : IsLocallyGenerating z) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ → ∃ u, IsDualFamily N z η (d + 1) u ∧
      ∀ w : N.Tuple (d + 1 + 1),
        linearCombination ℤ (u (d + 1) 0) (N.tupleBdry (d + 1) (single w 1)) = 0 := by
  obtain ⟨δ₁, hδ₁, hcell⟩ := exists_cell_around hX hη
  obtain ⟨δ₂, hδ₂, hu⟩ := exists_dualFamily_aux hX hz (d + 1) le_rfl (lt_min hη (half_pos hδ₁))
  refine ⟨min δ₂ (δ₁ / 2), lt_min hδ₂ (half_pos hδ₁), fun ε N hε hεδ => ?_⟩
  obtain ⟨u, hu⟩ := hu ε N hε (hεδ.trans (min_le_left _ _))
  refine ⟨u, ⟨hu.degree, hu.cocycle, hu.value, fun l hl k w => (hu.support l hl k w).mono
    (Set.compl_subset_compl.2 (Metric.ball_subset_ball (min_le_left _ _))), hu.coboundary⟩,
    fun w => ?_⟩
  obtain ⟨hω, hωv⟩ := hu.boundary 0 (by omega) w
  obtain ⟨K, hK, hKx, -⟩ := hcell (N.tuplePos w) _
    (show min η (δ₁ / 2) + ε ≤ δ₁ by
      linarith [min_le_right η (δ₁ / 2), hεδ.trans (min_le_right δ₂ (δ₁ / 2))])
    (add_pos (lt_min hη (half_pos hδ₁)) hε)
  exact hK.eq_zero_of_cocycle hω (hωv.mono hKx)

end FarTopology.Rho.Duality

end
