/-
Moving finitely many points of a connected topological manifold by homeomorphisms.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Homogeneity of topological manifolds

In a connected topological manifold without boundary of dimension at least two, a finite set is
carried onto any other finite set with equally many points by a homeomorphism of the manifold, so
their complements are homeomorphic.  A point is moved to the points near it by a push in a chart,
`z ↦ z + max 0 (1 - ‖z - a‖ / r) • v` with `‖v‖ < r`, which differs from the identity by a
contraction and so is a homeomorphism of the model space.

## Main results

* `TopManifold.exists_homeomorph_apply_eq_of_finite`: moving one point past a finite set.
* `TopManifold.exists_homeomorph_image_eq_of_finite`: moving a finite set.
* `TopManifold.nonempty_homeomorph_compl_of_finite`: the complements are homeomorphic.
-/

open Set Metric Topology
open scoped Manifold NNReal

noncomputable section

namespace TopManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional normed space a point is moved to a point near it by a homeomorphism
that rests off a closed ball. -/
theorem exists_homeomorph_push_of_norm_lt (a : E) {r : ℝ} {v : E} (hv : ‖v‖ < r) :
    ∃ H : E ≃ₜ E, H a = a + v ∧ ∀ z ∉ closedBall a r, H z = z := by
  have hr : 0 < r := (norm_nonneg v).trans_lt hv
  set φ : E → E := fun z => max 0 (1 - ‖z - a‖ / r) • v with hφ
  have hL : LipschitzWith (‖v‖ / r).toNNReal φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), hφ]
    simp only [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - ‖x - a‖ / r - (1 - ‖y - a‖ / r) = (‖y - a‖ - ‖x - a‖) / r by ring, abs_div,
        abs_of_pos hr]
      refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans_eq ?_) hr.le
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans_eq (by ring)
  have hc : (‖v‖ / r).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]
    exact (div_lt_one hr).2 hv
  -- the inverse image of each point is the fixed point of a contraction
  have hK : ∀ w, ContractingWith (‖v‖ / r).toNNReal fun z => w - φ z := fun w =>
    ⟨hc, LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm x y]
      exact hL.dist_le_mul y x⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbij : Function.Bijective fun z => z + φ z := by
    refine ⟨fun x y hxy => (hK (x + φ x)).fixedPoint_unique' (add_sub_cancel_right x _) ?_,
      fun w => ?_⟩
    · show x + φ x - φ y = y
      rw [show x + φ x = y + φ y from hxy, add_sub_cancel_right]
    · obtain ⟨z, hz⟩ : ∃ z, w - φ z = z := ⟨_, (hK w).fixedPoint_isFixedPt⟩
      exact ⟨z, by
        show z + φ z = w
        nth_rw 1 [← hz]
        rw [sub_add_cancel]⟩
  have hcont : Continuous fun z => z + φ z := continuous_id.add hL.continuous
  have hinv : Continuous (Equiv.ofBijective _ hbij).symm := by
    set q := (Equiv.ofBijective _ hbij).symm
    have hq : ∀ w, q w = w - φ (q w) := fun w =>
      eq_sub_of_add_eq ((Equiv.ofBijective _ hbij).apply_symm_apply w)
    refine LipschitzWith.continuous (K := (1 - (‖v‖ / r).toNNReal)⁻¹)
      (LipschitzWith.of_dist_le_mul fun x y => ?_)
    have h := hL.dist_le_mul (q x) (q y)
    have h1 : dist (q x) (q y) ≤ dist x y + dist (φ (q x)) (φ (q y)) := by
      calc dist (q x) (q y) = dist (x - φ (q x)) (y - φ (q y)) := by rw [← hq, ← hq]
        _ ≤ dist x y + dist (φ (q x)) (φ (q y)) := dist_sub_sub_le _ _ _ _
    have h2 : ((‖v‖ / r).toNNReal : ℝ) < 1 := by exact_mod_cast hc
    rw [NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one, ← div_eq_inv_mul,
      le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨⟨Equiv.ofBijective _ hbij, hcont, hinv⟩, by simp [hφ], fun z hz => ?_⟩
  rw [mem_closedBall, dist_eq_norm, not_le, ← one_lt_div hr] at hz
  show z + φ z = z
  simp [hφ, max_eq_left (sub_nonpos.2 hz.le)]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

variable (E) in
include E in
/-- A point is moved to all the points near it by homeomorphisms that fix a finite set. -/
theorem eventually_exists_homeomorph_apply_eq {F : Set X} (hF : F.Finite) {u : X} (hu : u ∉ F) :
    ∀ᶠ w in 𝓝 u, ∃ h : X ≃ₜ X, h u = w ∧ ∀ q ∈ F, h q = q := by
  set ψ := chartAt E u
  have hus : u ∈ ψ.source := mem_chart_source E u
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (ψ.open_target.mem_nhds (ψ.map_source hus))
    ((ψ.continuousAt_symm (ψ.map_source hus)).preimage_mem_nhds
      (by rw [ψ.left_inv hus]; exact hF.isClosed.isOpen_compl.mem_nhds hu)))
  have hw : ∀ᶠ w in 𝓝 u, w ∈ ψ.source ∧ ψ w ∈ ball (ψ u) r :=
    Filter.inter_mem (ψ.open_source.mem_nhds hus)
      ((ψ.continuousAt hus).preimage_mem_nhds (ball_mem_nhds _ hr))
  filter_upwards [hw] with w ⟨hws, hwb⟩
  obtain ⟨H, hHu, hH⟩ := exists_homeomorph_push_of_norm_lt (ψ u) (v := ψ w - ψ u)
    (mem_ball_iff_norm.1 hwb)
  obtain ⟨h, -, hin, hout⟩ := ψ.exists_homeomorph_homotopic_id
    (isCompact_closedBall (ψ u) r) (convex_closedBall _ _) (fun z hz => (hball hz).1) H hH
  refine ⟨h, ψ.injOn (hin u hus).1 hws ?_, fun q hq => ?_⟩
  · rw [(hin u hus).2, hHu, add_sub_cancel]
  · by_cases hqs : q ∈ ψ.source
    · refine ψ.injOn (hin q hqs).1 hqs ?_
      rw [(hin q hqs).2, hH _ fun hm => (hball hm).2 (by rwa [ψ.left_inv hqs])]
    · exact hout q hqs

variable [PreconnectedSpace X]

/-- **Moving a point past a finite set.** -/
theorem exists_homeomorph_apply_eq_of_finite (hE : 1 < Module.finrank ℝ E) {F : Set X}
    (hF : F.Finite) {a b : X} (ha : a ∉ F) (hb : b ∉ F) :
    ∃ h : X ≃ₜ X, h a = b ∧ ∀ q ∈ F, h q = q := by
  have hconn : IsPreconnected (univ \ F) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, E))
      (by rw [← Module.finrank_eq_rank]; exact_mod_cast hE) isOpen_univ isPreconnected_univ
      (fun x _ => BoundarylessManifold.isInteriorPoint) hF
  set G : Set X := {v | ∃ h : X ≃ₜ X, h a = v ∧ ∀ q ∈ F, h q = q}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun v ⟨h, hv, hq⟩ => by
    have hvF : v ∉ F := fun hvF => ha (h.injective (hv.trans (hq v hvF).symm) ▸ hvF)
    filter_upwards [eventually_exists_homeomorph_apply_eq E hF hvF] with w ⟨h', hw, hq'⟩
    exact ⟨h.trans h', by rw [Homeomorph.trans_apply, hv, hw],
      fun q hqF => by rw [Homeomorph.trans_apply, hq q hqF, hq' q hqF]⟩
  have hG' : IsOpen ((univ \ F) \ G) := isOpen_iff_mem_nhds.2 fun v ⟨hvF, hv⟩ => by
    filter_upwards [eventually_exists_homeomorph_apply_eq E hF hvF.2,
      hF.isClosed.isOpen_compl.mem_nhds hvF.2] with w ⟨h', hw, hq'⟩ hwF
    refine ⟨⟨mem_univ w, hwF⟩, fun ⟨h, hv', hq⟩ => hv ⟨h.trans h'.symm, ?_, fun q hqF => ?_⟩⟩
    · rw [Homeomorph.trans_apply, hv', Homeomorph.symm_apply_eq, hw]
    · rw [Homeomorph.trans_apply, hq q hqF, Homeomorph.symm_apply_eq, hq' q hqF]
  exact hconn.subset_left_of_subset_union hG hG'
    (disjoint_left.2 fun v hv hv' => hv'.2 hv)
    (fun v hv => (em (v ∈ G)).imp id fun h => ⟨hv, h⟩)
    ⟨a, ⟨mem_univ a, ha⟩, Homeomorph.refl X, rfl, fun _ _ => rfl⟩ ⟨mem_univ b, hb⟩

/-- **Moving a finite set.**  A homeomorphism carries a finite set onto any other one with
equally many points. -/
theorem exists_homeomorph_image_eq_of_finite (hE : 1 < Module.finrank ℝ E) {A B : Set X}
    (hA : A.Finite) (hB : B.Finite) (h : A.ncard = B.ncard) : ∃ φ : X ≃ₜ X, φ '' A = B := by
  induction A, hA using Set.Finite.induction_on generalizing B with
  | empty =>
    refine ⟨Homeomorph.refl X, ?_⟩
    rw [image_empty, (Set.ncard_eq_zero hB).1 (h.symm.trans (ncard_empty X))]
  | @insert a A haA hA ih =>
    rw [ncard_insert_of_notMem haA hA] at h
    obtain ⟨b, hb⟩ := (Set.ncard_pos hB).1 (h ▸ Nat.succ_pos _)
    obtain ⟨φ, hφ⟩ := ih (B := B \ {b}) hB.sdiff (by
      rw [ncard_sdiff_singleton_of_mem hb]; omega)
    obtain ⟨ψ, hψ, hψq⟩ := exists_homeomorph_apply_eq_of_finite hE (F := B \ {b}) hB.sdiff
      (a := φ a) (by rw [← hφ]; exact fun hm => haA (φ.injective.mem_set_image.1 hm))
      (b := b) (by simp)
    refine ⟨φ.trans ψ, ?_⟩
    rw [image_insert_eq, show ⇑(φ.trans ψ) = ψ ∘ φ from rfl, image_comp, hφ,
      image_congr (g := id) fun q hq => hψq q hq, image_id, Function.comp_apply, hψ,
      insert_sdiff_singleton, insert_eq_of_mem hb]

/-- The complements of two finite sets with equally many points are homeomorphic. -/
theorem nonempty_homeomorph_compl_of_finite (hE : 1 < Module.finrank ℝ E) {A B : Set X}
    (hA : A.Finite) (hB : B.Finite) (h : A.ncard = B.ncard) :
    Nonempty (↥Aᶜ ≃ₜ ↥Bᶜ) := by
  obtain ⟨φ, rfl⟩ := exists_homeomorph_image_eq_of_finite hE hA hB h
  exact ⟨(φ.image Aᶜ).trans (Homeomorph.setCongr (image_compl_eq φ.bijective))⟩

end TopManifold
