/-
A neighbourhood of a zero of the perturbation in pieces of different size.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PieceSum
import Canon.Lemmas.SeibergWitten.ZeroLine.MassiveSquares
import Canon.Lemmas.SeibergWitten.ZeroLine.PieceCover
import Canon.Lemmas.SeibergWitten.ZeroLine.RaySquares

/-!
# A neighbourhood of a zero in pieces

Near a zero of the perturbation we cut a function into pieces on which the size of the perturbation
is constant up to a factor. Each of them is near the ray of vortices, or the linearised equations
have a mass there. So small variations satisfy the same estimates on all of them.

## Main result

* `SeibergWitten.ZeroLine.IsNearSlices.exists_hasPieces`: the pieces satisfy `HasPieces`.
-/

open Complex Function Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **A neighbourhood of a zero in pieces.** -/
theorem IsNearSlices.exists_hasPieces {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
    ∀ (K : ℝ) (N : ℕ), ∃ C : ℝ, ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
      {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {v' m' : ℝ → Y → Fin 3 → ℝ}
      {η η' : Y → ℝ} {Λ : ℝ → Y → ℝ} {τ ρ : ℝ}, IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      Continuous (fun p : ℝ × Y => v' p.1 p.2) → Continuous (fun p : ℝ × Y => m' p.1 p.2) →
      0 < τ → C ≤ ρ ^ τ → 1 ≤ ρ → ‖μ‖ ≤ K * ρ ^ 2 → ρ ^ 2 ≤ K * ‖μ‖ →
      IsZeroPiece e D f μ c K 1 (fun _ => η) Λ → IsZeroPiece e D f μ c K 1 (fun _ => η') Λ →
      (∀ y ∈ tsupport η, η' y = 1) →
      (∀ t, ∀ p ∈ D, f p ∈ tsupport η' → ‖μ‖ * |p.1| ^ N ≤ K * |c p.1| ∧
        ‖v' t (f p) - v‖ ≤ K * ‖p.2‖ ∧ ‖m' t (f p) + v‖ ≤ K * ‖p.2‖) →
        HasPieces he u v' m' C τ ρ (fun _ => η) Λ A φ := by
  obtain ⟨ε₁, hε₁, h1⟩ := IsNearSlices.exists_hasLocalSquares (Y := Y) hκ
  obtain ⟨ε₂, hε₂, h2⟩ := IsNearSlices.exists_hasLocalSquares_of_massive (Y := Y) hκ
  obtain ⟨ε₃, C₃, hε₃, hC₃, h3⟩ := exists_sum_meanOn_sq_le (Y := Y) hκ
  refine ⟨min (min ε₁ ε₂) (min ε₃ 1), by positivity, fun {e he u} hu hu0 K₀ N => ?_⟩
  obtain ⟨K, hK, hK₀⟩ : ∃ K : ℝ, 1 ≤ K ∧ K₀ ≤ K := ⟨max K₀ 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K', hK', h4⟩ := exists_zeroPieces (he := he) hK N
  obtain ⟨C₁, h1⟩ := h1 (he := he) hu hu0 K'
  obtain ⟨C₂, h2⟩ := h2 (he := he) hu hu0 K'
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨P, hP⟩ : ∃ P, P = C₃ * (K' * K) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = K ^ 3 * K' := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; nlinarith [pow_pos hK0 3]
  have hC₁ : |C₁| ≤ |C₁| * K := le_mul_of_one_le_right (abs_nonneg _) hK
  refine ⟨K' + P + Q + |C₁| * K + |C₂|, fun {v m n w D f μ c g A φ v' m' η η' Λ τ ρ} hN hA hφ hv'
    hm' hτ hCρ hρ hμρ hρμ hη hη' hηη' hD => ?_⟩
  have hμ := hN.rate_ne_zero
  have hμ0 := norm_pos_iff.2 hμ
  have hη := hη.mono hμ one_pos hK₀
  have hη' := hη'.mono hμ one_pos hK₀
  have hμρ : ‖μ‖ ≤ K * ρ ^ 2 := hμρ.trans (by gcongr)
  have hρμ : ρ ^ 2 ≤ K * ‖μ‖ := hρμ.trans (by gcongr)
  have hsupp {p : ℝ × ℂ} (hp : f p ∈ tsupport η) : f p ∈ tsupport η' :=
    subset_tsupport _ (by rw [mem_support, hηη' _ hp]; exact one_ne_zero)
  have hN₁ := hN.mono ((min_le_left _ _).trans (min_le_left _ _))
  have hN₂ := hN.mono ((min_le_left _ _).trans (min_le_right _ _))
  have hN₃ := hN.mono ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨ι, hι, ξ, l, h5, h6, h7, h8⟩ := h4 hN.isFlatRegion hN.injOn hN.contDiff
    (fun t => (hN.abs_deriv_le t).trans (mul_le_of_le_one_left hμ0.le
      ((min_le_right _ _).trans (min_le_right _ _)))) ((one_le_pow₀ hρ).trans hρμ) hη
        fun p hp hp' => ((hD 0 p hp (hsupp hp')).1).trans (by gcongr)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    have h9 := hN.isFlatRegion.sum_mul_eq k k
    rw [if_pos rfl] at h9
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hρ1 : ρ ^ τ ≤ ρ ^ (1 / 2 + τ) := Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hK'1 : 2 * K ^ 2 ≤ K' := by linarith
  have hC₁0 := abs_nonneg C₁
  have hC₂0 := abs_nonneg C₂
  have hC₁1 := le_abs_self C₁
  have hC₂1 := le_abs_self C₂
  have hC₂ρ : C₂ ≤ ρ ^ τ := by linarith
  refine ⟨ι, hι, fun i _ => ξ i, l, fun _ => h5, by linarith [abs_nonneg C₁, abs_nonneg C₂],
    fun q => ?_, fun V hV => ?_, fun i => ?_⟩
  · simp only [tsupport_comp_snd]
    have h9 : (({i | q.2 ∈ tsupport (ξ i)}.ncard : ℕ) : ℝ) ≤ 18 := by exact_mod_cast h7 q.2
    refine h9.trans ?_
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  · simp only [tsupport_comp_snd]
    refine (h3 hu hu0 hN₃ hA hφ hK hη' (K' := K') (fun i => ?_) h7 V hV).trans ?_
    · obtain ⟨h9, -, h10, h11, h12, -⟩ := h8 i
      exact ⟨h9, isClosed_tsupport _, fun y hy => h10.subset (tsupport_comp_snd.symm.subset
        (show (0, y) ∈ Prod.snd ⁻¹' tsupport (ξ i) from hy)), fun p hp hp' =>
          ⟨hηη' _ (h11 hp'), (h12 p hp hp').2⟩⟩
    · rw [← hP]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  · obtain ⟨h9, h10, h11, h12, h13, h14⟩ := h8 i
    obtain ⟨s, hs⟩ := h11.exists_near
    have hvm (t : ℝ) (p : ℝ × ℂ) (hp : p ∈ D) (hp' : f p ∈ tsupport (ξ i)) :
        ‖v' t (f p) - v‖ ≤ K * ‖p.2‖ ∧ ‖m' t (f p) + v‖ ≤ K * ‖p.2‖ ∧ ‖p.2‖ ≤ K := by
      obtain ⟨-, h15, h16⟩ := hD t p hp (hsupp (h12 hp'))
      obtain ⟨s, hs⟩ := hη.exists_near
      exact ⟨h15.trans (by gcongr), h16.trans (by gcongr),
        (hs t p hp (tsupport_comp_snd.symm.subset (h12 hp'))).2.1.trans_eq (mul_one K)⟩
    have h15 (h15 : ∀ p ∈ D, f p ∈ tsupport (ξ i) →
        c p.1 ≤ K' * (‖μ‖ * ‖p.2‖ + ‖μ‖ ^ (2 / 3 : ℝ))) :
        HasLocalSquares he u v' m' (|C₁| + |C₂|) (ρ ^ (1 / 2 + τ)) (ρ ^ τ) (l i)
          (fun _ _ => 1) (fun _ => ξ i) Λ A φ ∧
            HasLocalMeans he u (|C₁| + |C₂|) (l i) (fun _ => ξ i) Λ A φ := by
      obtain ⟨h16, h17⟩ := h2 hN₂ hA hφ hv' hm' h9 h10 h11 fun t p hp hp' => by
        obtain ⟨h16, h17, h18⟩ := hvm t p hp (tsupport_comp_snd.subset hp')
        have h19 := mul_le_mul_of_nonneg_left h18 hK0.le
        exact ⟨h15 p hp (tsupport_comp_snd.subset hp'),
          by linarith [norm_le_norm_sub_add (v' t (f p)) v],
          by linarith [norm_le_add_norm_add (m' t (f p)) v]⟩
      exact ⟨h16.mono h9 zero_le_one (fun t y => (one_mul _).ge) (by linarith)
        (hC₂ρ.trans hρ1) hC₂ρ, h17.mono h9 zero_le_one (fun t y => (one_mul _).ge) (by linarith)
          (by linarith)⟩
    have key : HasLocalSquares he u v' m' (|C₁| + |C₂|) (ρ ^ (1 / 2 + τ)) (ρ ^ τ) (l i)
        (fun _ _ => 1) (fun _ => ξ i) Λ A φ ∧
          HasLocalMeans he u (|C₁| + |C₂|) (l i) (fun _ => ξ i) Λ A φ := by
      rcases h14 with h14 | h14
      · rcases le_total 1 (‖μ‖ * l i ^ 3) with h16 | h16
        · obtain ⟨h17, h18⟩ := h1 hN₁ hA hφ hv' hm' h9 h10 h16 h11 fun t p hp hp' => by
            obtain ⟨h17, h18, -⟩ := hvm t p hp (tsupport_comp_snd.subset hp')
            have h19 := h14 p hp (tsupport_comp_snd.subset hp')
            have h20 : 0 < c p.1 := by linarith [mul_pos hμ0 h9]
            have h21 : 0 ≤ ‖μ‖ ^ (2 / 3 : ℝ) := by positivity
            have h22 : 3 ≤ K' := by linarith
            have h23 : K ≤ K' := by linarith [le_self_pow₀ hK two_ne_zero]
            exact ⟨h19.trans (mul_le_mul h22 (by linarith) h20.le (by linarith)),
              h17.trans (by gcongr), h18.trans (by gcongr)⟩
          refine ⟨h17.mono h9 zero_le_one (fun t y => (one_mul _).ge) (by linarith) ?_
            (by linarith), h18.mono h9 zero_le_one (fun t y => (one_mul _).ge) (by linarith)
              (by linarith)⟩
          have h19 : (‖μ‖ * l i ^ 3) ^ (1 / 4 : ℝ) ≤ K * ρ ^ (1 / 2 : ℝ) := by
            have h20 : ‖μ‖ * l i ^ 3 ≤ (K * ρ ^ (1 / 2 : ℝ)) ^ 4 := by
              have h21 : (ρ ^ (1 / 2 : ℝ)) ^ 4 = ρ ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast]
                norm_num
              rw [mul_pow, h21]
              exact (mul_le_of_le_one_right hμ0.le (pow_le_one₀ h9.le h10)).trans
                (hμρ.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK four_ne_zero)
                  (sq_nonneg ρ)))
            refine (Real.rpow_le_rpow (by positivity) h20 (by norm_num)).trans_eq ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [Real.rpow_add hρ0, mul_comm (ρ ^ _)]
          refine (mul_le_mul hC₁1 h19 (by positivity) hC₁0).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · refine h15 fun p hp hp' => ?_
          have h17 : ‖μ‖ * l i ≤ ‖μ‖ ^ (2 / 3 : ℝ) := by
            refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
            rw [← Real.rpow_natCast (‖μ‖ ^ (2 / 3 : ℝ)), ← Real.rpow_mul hμ0.le]
            norm_num
            refine le_trans (le_of_eq (by ring)) (mul_le_of_le_one_right (sq_nonneg ‖μ‖) h16)
          obtain ⟨-, -, h18, -⟩ := hs 0 p hp (tsupport_comp_snd.symm.subset hp')
          refine (le_abs_self _).trans (h18.trans ?_)
          refine mul_le_mul_of_nonneg_left (h17.trans (le_add_of_nonneg_left (by positivity))) ?_
          linarith
      · refine h15 fun p hp hp' => (h14 p hp hp').trans (le_mul_of_one_le_left (by positivity) ?_)
        linarith
    refine ⟨h9, h10, fun t y hy => ?_, h11.contMDiff, key.1.mono h9 zero_le_one
      (fun t y => (one_mul _).ge) ?_ le_rfl le_rfl, key.2.mono h9 zero_le_one
        (fun t y => (one_mul _).ge) ?_ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := h11.subset hy
      rw [tsupport_comp_snd] at hy
      obtain ⟨s', hs'⟩ := hη.exists_near
      obtain ⟨-, -, -, h16, h17⟩ := hs' t p hp (tsupport_comp_snd.symm.subset (h12 hy))
      obtain ⟨h18, h19⟩ := h13 p hp hy
      have h20 : 0 < fieldSize (c p.1) μ p.2 := (mul_pos hμ0 h9).trans_le h18
      have h21 : 0 < Λ t (f p) := pos_of_mul_pos_right ((Real.sqrt_pos.2 h20).trans_le h17) hK0.le
      have h22 := pow_le_pow_left₀ h21.le h16 2
      have h23 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h17 2
      rw [mul_pow, Real.sq_sqrt h20.le] at h22
      rw [mul_pow, Real.sq_sqrt h20.le] at h23
      have h24 := mul_le_mul_of_nonneg_right hμρ h9.le
      have h25 := mul_le_mul_of_nonneg_right hρμ h9.le
      have h26 : 0 ≤ ρ ^ 2 * l i := by positivity
      have hQ1 : Q ≤ K' + P + Q + |C₁| * K + |C₂| := by linarith
      constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right hQ1 h26)
        refine h22.trans ((mul_le_mul_of_nonneg_left (h19.trans (mul_le_mul_of_nonneg_left h24
          (by linarith))) (sq_nonneg K)).trans_eq ?_)
        rw [hQ]
        ring
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right hQ1 (sq_nonneg _))
        rw [mul_assoc K] at h25
        refine h25.trans ((mul_le_mul_of_nonneg_left (h18.trans h23) hK0.le).trans ?_)
        rw [hQ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← pow_succ']
        exact le_mul_of_one_le_right (by positivity) (by linarith)
    · linarith
    · linarith
    · linarith

end SeibergWitten.ZeroLine
