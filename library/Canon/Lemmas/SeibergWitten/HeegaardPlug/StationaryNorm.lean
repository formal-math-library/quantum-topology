/-
The length of the spinors of stationary solutions off their zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryMass
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.Vacuum

/-!
# Stationary solutions off their zeros

For larger and larger multiples of one exact field we look at stationary solutions over an open set.
Near a point where the field has length one and the main parts `α` of the spinors are not small, the
length of `α` tends to one. The other parts tend to zero wherever the field has length one.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.eventually_le_norm_sq`: the length of `α`.
* `SeibergWitten.HeegaardPlug.PathSequence.IsStationary.eventually_norm_sq_le`: the whole spinor.
-/

open Filter Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  [MeasurableSpace M] [BorelSpace M] {P : PathSequence o} {G : ExactField o} {V : Set M}
  {x : ℕ → MonopoleFloer.Field M} {y : M}

/-- Where there are no zeros, the part `α` tends to length one. -/
theorem IsStationaryOn.eventually_le_norm_sq (h : P.IsStationaryOn G V x) (hyV : y ∈ V)
    (hy : ∀ᶠ z in 𝓝 y, G.field z ⬝ᵥ G.field z = 1)
    (h0 : ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝 y, (0, z.2) ∉ P.smallSet z.1) {c : ℝ} (hc : c < 1) :
    ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝 y, c ≤ ‖alphaPath G.isFrame
      (fun y => G.vector (P.direction y) y) G.field (fun _ => x z.1) 0 z.2‖ ^ 2 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hdir := P.contMDiff_direction_field 0
  have hn := P.direction_field_self 0
  rw [h.field_eq] at hdir hn
  obtain ⟨v, hv, hv1, hvG⟩ := exists_unit_field_eventuallyEq G.contMDiff hy
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h0
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 ((hvG.and hq).and (h.isOpen.mem_nhds hyV))
  obtain ⟨D, hD⟩ := exists_isFieldAt_const G.isFrame (l := fun _ => 1) contMDiff_const hv
    (fun _ => one_pos) hv1
  obtain ⟨B, hB, hyB, hBO⟩ := exists_compact_subset hOo hyO
  obtain ⟨A, hA, hyA, hAB⟩ := exists_compact_subset isOpen_interior hyB
  obtain ⟨κ, hκ, H⟩ := exists_vacuum_inside hdir hn D 0
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hB)
      ((isCompact_singleton (x := (0 : ℝ))).prod hA) (by
        rw [interior_prod_eq, interior_Icc]
        exact prod_mono (singleton_subset_iff.2 (by norm_num)) hAB)
  have hs : IsSameOn G.isFrame G.isFrame (fun y => G.vector (P.direction y) y)
      (fun y => G.vector (P.direction y) y) G.field v O :=
    ⟨hOo, fun _ _ _ => rfl, fun _ _ => rfl, fun z hz => (hO z hz).1.1.symm⟩
  have hlim : Tendsto (fun n => 1 - κ / P.strength n - (κ / P.strength n) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => κ / P.strength n) atTop (𝓝 0) :=
      P.tendsto_strength.const_div_atTop κ
    simpa using (h1.const_sub 1).sub (h1.pow 2)
  refine eventually_prod_iff.2 ⟨_, (hp.and (P.tendsto_strength.eventually_ge_atTop κ)).and
    (hlim.eventually_const_le hc), _, isOpen_interior.mem_nhds hyA, fun {n} hn' z hz => ?_⟩
  have hsmall (z : M) (hz : z ∈ B) : 4 * (1 - ‖(x n).2 z‖ ^ 2) ≤ 1 := by
    have h1 := hpq hn'.1.1 (hO z (hBO hz)).1.2
    simp only [PathSequence.smallSet, LargeField.smallSet, mem_ofPred_eq, not_lt, h.field_eq,
      h.path_eq] at h1
    rw [alphaPath, ← (hO z (hBO hz)).1.1] at h1
    rw [norm_sq_eq (φ := (x n).2 z) (hv1 z) (hn z)]
    linarith only [h1, sq_nonneg ‖betaPart (v z) (SeibergWitten.direction G.isFrame
      (fun y => G.vector (P.direction y) y) z) ((x n).2 z)‖]
  obtain ⟨-, h1, h2, -⟩ := H (fun _ _ => 1) (fun _ => v) (P.strength n) (fun _ => x n) hn'.1.2
    (fun b hb => ⟨hD _ _, isPathAt_const_iff.2 (hs.isPathAt (hBO hb.2)
      (h.isPathAt n _ _ (hO _ (hBO hb.2)).2)), hsmall _ hb.2⟩) (by simp) (0, z)
        ⟨rfl, interior_subset hz⟩
  have h3 := norm_sq_eq (φ := (x n).2 z) (hv1 z) (hn z)
  have h4 : 0 < P.strength n := by linarith [hn'.1.2]
  rw [mul_comm, ← le_div_iff₀ h4] at h1 h2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h6 := (abs_le.1 h1).2
  simp only [defect, betaField, alphaPath] at h5 h6 ⊢
  rw [← (hO z (hBO (interior_subset (hAB (interior_subset hz))))).1.1]
  linarith [hn'.2]

/-- Where there are no zeros, the part `α` tends to length one, for solutions over the whole
manifold. -/
theorem IsStationary.eventually_le_norm_sq (h : P.IsStationary G x)
    (hy : ∀ᶠ z in 𝓝 y, G.field z ⬝ᵥ G.field z = 1)
    (h0 : ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝 y, (0, z.2) ∉ P.smallSet z.1) {c : ℝ} (hc : c < 1) :
    ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝 y, c ≤ ‖alphaPath G.isFrame
      (fun y => G.vector (P.direction y) y) G.field (fun _ => x z.1) 0 z.2‖ ^ 2 :=
  (h.isStationaryOn isOpen_univ).eventually_le_norm_sq (mem_univ y) hy h0 hc

omit [T2Space M] in
/-- Where the field has length one, the part `α` is nearly the whole spinor. -/
theorem IsStationary.eventually_norm_sq_le (h : P.IsStationary G x) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ z, G.field z ⬝ᵥ G.field z = 1 → ‖(x n).2 z‖ ^ 2 ≤ ‖alphaPath G.isFrame
      (fun y => G.vector (P.direction y) y) G.field (fun _ => x n) 0 z‖ ^ 2 + c := by
  have hdir := P.contMDiff_direction_field 0
  have hn := P.direction_field_self 0
  rw [h.field_eq] at hdir hn
  obtain ⟨κ, hκ, H⟩ := exists_norm_sq_betaPart_le_of_le (b := 0) hdir hn G.contMDiff contMDiff_const
  have h1 : Tendsto (fun n => κ * P.strength n ^ (-(1 / 3) : ℝ)) atTop (𝓝 (κ * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).comp P.tendsto_strength).const_mul κ
  have h2 : Tendsto (fun n => κ * (1 + κ) / P.strength n) atTop (𝓝 0) :=
    P.tendsto_strength.const_div_atTop _
  filter_upwards [h1.eventually_le_const (show κ * 0 < 1 by norm_num), h2.eventually_le_const hc,
    P.tendsto_strength.eventually_ge_atTop 1] with n h1 h2 hr z hz
  have hr0 : 0 < P.strength n := by linarith
  obtain ⟨B, hB, -⟩ := exists_slice_le hdir (h.isPath n)
  have h3 := (H _ hr _ B (h.isPath n) (fun _ => hB) 0 z 1 (by rw [hz, Real.sqrt_one]) h1).2
  simp only [inv_one, one_smul, one_pow, mul_one] at h3
  rw [norm_sq_eq hz (hn z), alphaPath]
  gcongr
  refine le_trans ?_ h2
  rw [le_div_iff₀ hr0, mul_comm]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
  have h4 : κ / P.strength n ≤ κ := div_le_self hκ.le hr
  linarith [sq_nonneg ‖alphaPart (G.field z)
    (SeibergWitten.direction G.isFrame (fun y => G.vector (P.direction y) y) z) ((x n).2 z)‖]

end SeibergWitten.HeegaardPlug.PathSequence
