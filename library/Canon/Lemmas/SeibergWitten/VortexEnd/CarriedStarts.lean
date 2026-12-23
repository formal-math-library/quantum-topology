/-
Approximate solutions that are moved to other ones near the zeros of the field.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.SeibergWitten.VortexEnd.ChangedStarts

/-!
# Moved approximate solutions

Near the zeros of a large perturbation nothing moves, and approximate solutions near surfaces do not
see which surface it is. So the approximate solutions near one surface may be moved there to those
near another one. The surfaces may belong to two manifolds, of which open sets are identified.

## Main definition

* `SeibergWitten.VortexEnd.FlatChart.IsCarried`: flat coordinates that are identified.

## Main results

* `SeibergWitten.VortexEnd.FlatChart.IsCarried.exists_isNearSlices`: pairs near solutions on the
  planes.
* `SeibergWitten.VortexEnd.IsSurfaceStart.add_smul_sub`: the moved approximate solutions.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SeibergWitten.ZeroLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
  {F : Y → Fin 3 → ℝ} {F' : Y' → Fin 3 → ℝ}

/-- The flat coordinates `Z` are the flat coordinates `Z'`, carried by the identification `j`. -/
structure FlatChart.IsCarried (Z' : FlatChart he' u' F') (j : OpenPartialHomeomorph Y' Y)
    (Z : FlatChart he u F) : Prop where
  region_eq : Z'.region = Z.region
  rate_eq : Z'.rate = Z.rate
  length_eq : Z'.length = Z.length
  spinor_eq : Z'.spinor = Z.spinor
  toFun_eq (p : ℝ × ℂ) (hp : p ∈ Z.region) : Z'.toFun p ∈ j.source ∧ j (Z'.toFun p) = Z.toFun p

variable {Z : FlatChart he u F} {Z' : FlatChart he' u' F'} {j : OpenPartialHomeomorph Y' Y}

/-- The frames of the flat coordinates are the same. -/
private theorem FlatChart.IsCarried.frame_eq (h : Z'.IsCarried j Z)
    (hj : IsFrameIdentification e' e j)
    (hdir : ∀ y ∈ j.source, direction he' u' y = direction he u (j y)) {p : ℝ × ℂ}
    (hp : p ∈ Z.region) :
    Z'.line = Z.line ∧ Z'.side = Z.side ∧ Z'.spin = Z.spin ∧ Z'.turn = Z.turn := by
  have h1 : p ∈ Z.source := Z.closure_subset (subset_closure hp)
  have h2 : p ∈ Z'.source := Z'.closure_subset (subset_closure (h.region_eq ▸ hp))
  have hN := Z.isFlatLine
  have hN' := Z'.isFlatLine
  obtain ⟨hpj, hpZ⟩ := h.toFun_eq p hp
  have h3 : Z.toFun =ᶠ[𝓝 p] j ∘ Z'.toFun := by
    filter_upwards [Z.isOpen_region.mem_nhds hp] with q hq using (h.toFun_eq q hq).2.symm
  have h4 (q : ℝ × ℂ) : ∑ k, (q.1 • Z'.line + q.2.re • Z'.side + q.2.im • (Z'.line ⨯₃ Z'.side)) k •
      (e k (j (Z'.toFun p)) : EuclideanSpace ℝ (Fin 3)) =
      ∑ k, (q.1 • Z.line + q.2.re • Z.side + q.2.im • (Z.line ⨯₃ Z.side)) k •
        (e k (Z.toFun p) : EuclideanSpace ℝ (Fin 3)) := by
    refine Eq.trans ?_ (hN.isFlatRegion.mfderiv_apply p h1 q)
    have h5 := mfderiv_comp p (hj.mdifferentiableAt hpj)
      ((hN'.isFlatRegion.contMDiffOn.contMDiffAt (hN'.isFlatRegion.isOpen.mem_nhds h2)
        ).mdifferentiableAt (by simp))
    have h6 := congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L q)
      (h3.mfderiv_eq.trans h5)
    refine Eq.trans ?_ h6.symm
    refine Eq.trans ?_ (congrArg (mfderiv (𝓡 3) (𝓡 3) j (Z'.toFun p))
      (hN'.isFlatRegion.mfderiv_apply p h2 q)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hj.mfderiv_eq _ hpj]
  have h5 (q : ℝ × ℂ) : q.1 • Z'.line + q.2.re • Z'.side + q.2.im • (Z'.line ⨯₃ Z'.side) =
      q.1 • Z.line + q.2.re • Z.side + q.2.im • (Z.line ⨯₃ Z.side) := by
    have h6 := h4 q
    rw [hpZ] at h6
    refine sub_eq_zero.1 (funext (Fintype.linearIndependent_iff.1
      (he.linearIndependent (mem_univ (Z.toFun p))) (_ - _) ?_))
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h6
  have h6 : Z'.line = Z.line := by simpa using h5 (1, 0)
  have h7 : Z'.side = Z.side := by simpa using h5 (0, 1)
  have h8 : Z'.spin = Z.spin := by
    rw [← hN.direction_eq p h1, ← hN'.direction_eq p h2, hdir _ hpj, hpZ]
  refine ⟨h6, h7, h8, ?_⟩
  have h9 := h.spinor_eq
  rw [FlatChart.spinor, FlatChart.spinor, h7, h8, h.rate_eq, neg_inj] at h9
  have h10 : lineValue Z.spin (Z.rate / ‖Z.rate‖) ≠ 0 := by
    intro h0
    have h11 : Z.rate / ‖Z.rate‖ ≠ 0 := by simpa using hN.rate_ne_zero
    have h12 := lineValue_mul (a := Z.rate / ‖Z.rate‖) (b := (Z.rate / ‖Z.rate‖)⁻¹)
      hN.isFlatFrame.spinorDirection
    rw [mul_inv_cancel₀ h11, h0, zero_mul, lineValue_eq] at h12
    simp at h12
  have h11 : imQ Z.side ≠ 0 := fun h0 => by
    simpa [h0] using norm_imQ hN.isFlatRegion.dotProduct_plane
  exact mul_left_cancel₀ h11 (mul_right_cancel₀ h10 h9)

/-- **Pairs near solutions on the planes** are carried to such pairs. -/
theorem FlatChart.IsCarried.exists_isNearSlices (h : Z'.IsCarried j Z)
    (hj : IsFrameIdentification e' e j)
    (hdir : ∀ y ∈ j.source, direction he' u' y = direction he u (j y)) {κ ρ ε : ℝ}
    {A φ A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {A' φ' : ℝ → Y' → ℍ[ℝ]}
    (h1 : ∃ g, IsNearSlices he u Z.line Z.side Z.spin Z.turn Z.region Z.toFun κ ε (ρ ^ 2 * Z.rate)
      (fun t => ρ ^ 2 * Z.length t) g A φ)
    (h2 : ∃ g, IsNearSlices he' u' Z'.line Z'.side Z'.spin Z'.turn Z'.region Z'.toFun κ ε
      (ρ ^ 2 * Z'.rate) (fun t => ρ ^ 2 * Z'.length t) g A' φ')
    (h0 : ∀ t, ∀ p ∈ Z.region, A₀ t (Z.toFun p) = A' t (Z'.toFun p) ∧
      φ₀ t (Z.toFun p) = φ' t (Z'.toFun p)) :
    ∃ g, IsNearSlices he u Z.line Z.side Z.spin Z.turn Z.region Z.toFun κ ε (ρ ^ 2 * Z.rate)
      (fun t => ρ ^ 2 * Z.length t) g A₀ φ₀ := by
  obtain ⟨g, h1⟩ := h1
  obtain ⟨g', h2⟩ := h2
  obtain h3 | ⟨p, hp⟩ := Z.region.eq_empty_or_nonempty
  · exact ⟨g, { h1 with exists_pair := fun _ _ hp => (h3 ▸ hp : _ ∈ (∅ : Set (ℝ × ℂ))).elim }⟩
  obtain ⟨h3, h4, h5, h6⟩ := h.frame_eq hj hdir hp
  rw [h3, h4, h5, h6, h.region_eq, h.rate_eq, h.length_eq] at h2
  refine ⟨g', { h1 with isPotential := h2.isPotential, exists_pair := fun t p hp => ?_ }⟩
  rw [(h0 t p hp).1, (h0 t p hp).2]
  exact h2.exists_pair t p hp

/-- **Approximate solutions along a surface may be moved** to other pairs where these are close to
them. Near the zeros of the field the other pairs only have to be near the solutions on the
planes. -/
theorem IsSurfaceStart.add_smul_sub {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ}
    {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
    {κ ρ S l r δ δ' ε ε' K : ℝ} {f : ℂ → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    {A φ A' φ' : ℝ → Y → ℍ[ℝ]} (hκ : 0 < κ) (hδ' : 0 ≤ δ')
    (h : IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' K f σ P B a a' A φ)
    (hT : ∀ i, 2 * r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius)) {χ : Y → ℝ}
    (hχ : ∀ y, χ y ∈ Icc 0 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => χ p.2 • (A' p.1 p.2 - A p.1 p.2))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => χ p.2 • (φ' p.1 p.2 - φ p.1 p.2))
    (hδ : ∀ t y, χ y ≠ 0 → y ∉ interior N.carrier \ N.core →
      ‖A' t y - A t y‖ ≤ δ' ∧ ‖φ' t y - φ t y‖ ≤ δ')
    (hs : ∀ j, ∃ g, IsNearSlices he u (N.chart j).line (N.chart j).side (N.chart j).spin
      (N.chart j).turn (N.chart j).region (N.chart j).toFun κ ε (ρ ^ 2 * (N.chart j).rate)
      (fun t => ρ ^ 2 * (N.chart j).length t) g A' φ') :
    IsSurfaceStart N v μ T k m m' ν κ ρ S l r (δ + δ') ε ε' K f σ P B a a'
      (fun t y => A t y + χ y • (A' t y - A t y)) fun t y => φ t y + χ y • (φ' t y - φ t y) := by
  have h1 {a b : ℍ[ℝ]} (y : Y) (h1 : χ y ≠ 0 → ‖b - a‖ ≤ δ') : ‖a + χ y • (b - a) - a‖ ≤ δ' := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hχ y).1]
    obtain h0 | h0 := eq_or_ne (χ y) 0
    · rwa [h0, zero_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ y).2).trans (h1 h0)
  refine h.of_norm_sub_le hT (h.contMDiff_form.add hA) (h.contMDiff_spinor.add hφ)
    (fun t y hy => ⟨h1 y fun h0 => (hδ t y h0 hy).1, h1 y fun h0 => (hδ t y h0 hy).2⟩) fun j => ?_
  obtain ⟨g, h2⟩ := h.exists_isNearSlices j
  obtain ⟨g', h3⟩ := hs j
  exact ⟨g, h2.add_smul h3 hκ fun _ => hχ⟩

end SeibergWitten.VortexEnd
