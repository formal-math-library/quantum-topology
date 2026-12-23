/-
The ends of a surface that comes to rest after a finite time.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenEnds

/-!
# The ends of a surface that comes to rest

At late times the slices of a surface are one closed set. We show that the limits of the surface are
the surface over this set, for the limits of the fields.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isFilled_limit`
-/

open Filter Manifold SeibergWitten.HeegaardPlug SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V L : Set M} {v : ℝ → M → Fin 3 → ℝ}
  {h : ℝ → M → ℝ} {σ : ℝ → M → ℍ[ℝ]} {X : Set (ℝ × M)} {ς : ℤˣ}
  (hS : N.HasSurface v h T k k k ν V X (fun _ _ _ => 0) (fun _ _ _ => 0) σ)
  (hX : ∀ᶠ t : ℝ in atTop, ∀ y, ((ς : ℤ) * t, y) ∈ X ↔ y ∈ L) {σ' : M → ℍ[ℝ]}
  (hσ : ∀ y, Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y)))

include hS hX hσ

omit [T2Space M] [CompactSpace M] [Finite ι] in
/-- A surface that has come to rest does not meet the tubes. -/
private theorem disjoint_image (i : ι) : Disjoint L ((T i).image (T i).radius) := by
  refine disjoint_left.2 ?_
  rintro _ hy ⟨p, hp, rfl⟩
  have hV : T i p ∉ V := fun h => disjoint_left.1 (hS.disjoint_domain i) (.inl h) ⟨p, hp, rfl⟩
  have h0 : ∀ᶠ t : ℝ in atTop, σ ((ς : ℤ) * t) (T i p) = 0 := by
    filter_upwards [hX] with t ht
    exact (hS.isMovingSectionAt ((ς : ℤ) * t, T i p) hV).eventually_eq_zero_iff.self_of_nhds.2
      (.inl ((ht _).2 hy))
  have h1 : Tendsto (fun t : ℝ => σ ((ς : ℤ) * t) (T i p)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h0.mono fun t ht => ht.symm)
  have hb : IsSheetedEnd T ν ((ς : ℤ) : ℝ) (fun (i : ι) (_ : Fin (k i)) _ => 0) σ := by
    obtain rfl | rfl := Int.units_eq_one_or ς
    · simpa using hS.isSheetedEnd_right
    · simpa using hS.isSheetedEnd_left
  obtain h2 | h2 := lt_or_ge ‖p.2‖ ((T i).radius / 2)
  · obtain h3 | h3 := eq_or_ne p.2 0
    · obtain h4 | h4 := eq_or_ne (k i) 0
      · obtain ⟨d, hd⟩ := hb.exists_tendsto
        have h5 := congrArg norm (tendsto_nhds_unique h1 (hd i p h2))
        rw [norm_zero, norm_orbitSpinor, h4, pow_zero, mul_one] at h5
        exact (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) h5.symm
      · obtain ⟨t, ht⟩ := hX.exists
        exact hS.ne_core _ ((ht _).2 hy) i p.1 h4 (by rw [← h3])
    · exact hb.ne_zero h2 h3 h1 rfl
  · obtain ⟨c, S, hc, h3⟩ := hS.exists_le_norm i ‖p.2‖ hp
    obtain ⟨t, ht, ht', ht''⟩ :=
      (h0.and ((eventually_gt_atTop S).and (eventually_ge_atTop 0))).exists
    have h4 := h3 ((ς : ℤ) * t) p (by
      obtain rfl | rfl := Int.units_eq_one_or ς <;> simpa [abs_of_nonneg ht''] using ht') h2 le_rfl
    rw [ht, norm_zero] at h4
    exact hc.not_ge h4

/-- **The limits of a surface** that comes to rest: at late times its slices are the closed set `L`.
-/
theorem StillSet.HasSurface.exists_isFilled_limit
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hL : IsClosed L) {G : ℝ → ExactField o}
    {K : ExactField o} (hG : ∀ᶠ t : ℝ in atTop, G ((ς : ℤ) * t) = K)
    (hfill : ∀ t, (G t).IsFilled V (v t) (h t)) {v' : M → Fin 3 → ℝ}
    (hv : ∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y))) :
    ∃ h' : M → ℝ, K.IsFilled V v' h' ∧ N.HasSurface (fun _ => v') (fun _ => h') T k k k ν V
      (univ ×ˢ L) (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => σ' := by
  obtain ⟨h', hh', hh⟩ := hS.isSteady_length.exists_tendsto (he := he) ς
  have h2 := hS.limit_of_slices hn hn1 ς hL (disjoint_image hS hX hσ) (fun O hO => by
    filter_upwards [hX] with t ht
    exact ⟨fun y _ _ hy => ⟨y, (ht y).1 hy, subset_of_mem_nhdsSet hO (mem_diagonal y)⟩,
      fun y hy => ⟨y, (ht y).2 hy.1, subset_of_mem_nhdsSet hO (mem_diagonal y)⟩⟩) hv hh hσ
  dsimp only at h2
  rw [ite_self] at h2
  obtain ⟨c, hc, hc'⟩ := h2.exists_pos
  refine ⟨h', ⟨hS.isClosed, h2.isSteady_field.contMDiff.comp (f := fun y : M => ((0 : ℝ), y))
    (contMDiff_const.prodMk contMDiff_id), hh', h2.dotProduct_self 0,
    fun y => hc.trans_le (hc' 0 y), fun y hy => ?_⟩, h2⟩
  obtain ⟨t, ht⟩ := hG.exists
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ((hh y).smul (hv y))
  filter_upwards [hG] with t ht
  rw [← (hfill _).field_eq y hy, ht]

end SeibergWitten.VortexEnd
