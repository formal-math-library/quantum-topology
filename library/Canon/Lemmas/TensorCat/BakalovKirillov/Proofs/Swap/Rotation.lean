/-
The rotation which exchanges the two holes of a sphere.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Plane
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.BlockMaps

/-!
# The rotation of the sphere with two holes

The half twist of the holes about `0` and `2` after the full turn of the first one is isotopic,
relative to the holes, to a homeomorphism of the Riemann sphere which exchanges the two holes and
keeps the two sides of the real axis.

## Main results

* `BordismPresentation.ModularFunctor.exists_rotation`: the isotopy.
-/

open Set Metric Filter Topology BordismB
open scoped unitInterval
open Surface.Planar (turn halfTwist)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The side of the real axis on which a point of the Riemann sphere lies. -/
def side (ξ : OnePoint ℂ) : SignType :=
  ξ.elim 0 fun z => SignType.sign z.im

theorem side_coe (z : ℂ) : side z = SignType.sign z.im := rfl

/-- A continuous family of homeomorphisms of the plane which moves far points by a bounded distance
towards the origin extends to the Riemann sphere. -/
theorem continuous_onePointCongr {F : I → ℂ ≃ₜ ℂ} (hF : Continuous fun p : I × ℂ => F p.1 p.2)
    {C : ℝ} (hC : ∀ t z, C ≤ ‖z‖ → ‖z‖ - C ≤ ‖F t z‖) :
    Continuous fun p : I × OnePoint ℂ => (F p.1).onePointCongr p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  induction x using OnePoint.rec with
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty (X := ℂ)).tendsto_right_iff.2 fun K ⟨hK, hKc⟩ => ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    have hN : {x : OnePoint ℂ | x ∉ ((↑) '' closedBall (0 : ℂ) (|R| + |C|) : Set (OnePoint ℂ))} ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall,
        isCompact_closedBall _ _⟩).mem_nhds OnePoint.infty_notMem_image_coe
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with p hp
    obtain ⟨t, y⟩ := p
    induction y using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      have hz : |R| + |C| < ‖z‖ := by
        by_contra h
        exact hp ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
      refine Or.inl ⟨F t z, fun hm => ?_, rfl⟩
      have h1 := hR _ hm
      have h2 := hC t z (by linarith [le_abs_self C, abs_nonneg R])
      linarith [le_abs_self C, le_abs_self R]
  | coe z =>
    have hopen : Topology.IsOpenEmbedding (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (hopen.continuousAt_iff (x := (s, z))).1 ?_
    exact (OnePoint.continuous_coe.comp hF).continuousAt.congr
      (Eventually.of_forall fun p => by simp)

/-- The sphere with holes about `0` and `2` as an annulus about the origin. -/
theorem exists_annulus : ∃ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
    (∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 / 2 → Ψ u = (-1 / u : ℂ)) ∧
    Ψ ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty ∧
    (∀ u : ℂ, ‖u‖ ≤ 1 / 2 → Ψ (2 + u : ℂ) = u) ∧ ∀ ξ, side (Ψ ξ) = side ξ := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ2, hΦim, ⟨x, hx⟩, -⟩ := exists_innerBlock 1
  have hrow : ∀ a : ℝ, |a - 3| < 3 / 2 → IsRow 3 2 ![a] ![1 / 2] := fun a ha => by
    rw [abs_lt] at ha
    refine ⟨two_pos, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩ <;> fin_cases i
    all_goals try fin_cases j
    all_goals first
      | exact absurd hij (by decide)
      | (norm_num; done)
      | (simp; linarith)
  obtain ⟨T, hT, hTout, hThole⟩ := exists_axial_map (hrow 2 (by norm_num [abs_lt]))
    (hrow 3 (by norm_num))
  let L : ℂ ≃ₜ ℂ := T.trans (Homeomorph.addRight (-3))
  have hL : ∀ z, L z = T z + -3 := fun z => rfl
  have hLs : ∀ z, SignType.sign (L z).im = SignType.sign z.im := fun z => by
    rw [hL, Complex.add_im, show (-3 : ℂ).im = 0 by simp, add_zero, hT.sign_im]
  refine ⟨Φ.trans L.onePointCongr, fun u hu0 hu => ?_, ?_, fun u hu => ?_, fun ξ => ?_⟩
  · show L.onePointCongr (Φ u) = _
    rw [hΦ u hu0 hu]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    rw [hL, hTout]
    · push_cast
      ring
    · push_cast
      rw [show (2 * 1 + 1 - 1 / u - 3 : ℂ) = -(1 / u) by ring, norm_neg, norm_div, norm_one,
        le_div_iff₀ (norm_pos_iff.2 hu0)]
      linarith
  · show L.onePointCongr (Φ _) = _
    rw [hΦ0]
    rfl
  · show L.onePointCongr (Φ _) = _
    rw [hΦ2 (2 + u) (Or.inl (by rwa [add_sub_cancel_left]))]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    have h := hThole 0 (2 + u) (by simpa using hu)
    rw [hL, show (2 + u + (2 * ((1 : ℕ) : ℂ) - 2) : ℂ) = 2 + u by push_cast; ring, h]
    simp
  · show side (L.onePointCongr (Φ ξ)) = _
    induction ξ using OnePoint.rec with
    | infty =>
      rw [hx]
      exact (hLs _).trans (by rw [Complex.ofReal_im, sign_zero]; rfl)
    | coe z =>
      cases h : Φ z with
      | infty =>
        obtain rfl : z = 0 := OnePoint.coe_injective (Φ.injective (h.trans hΦ0.symm))
        simp [side]
      | coe w => exact (hLs w).trans (hΦim z w h)

/-- The rotation of the Riemann sphere about `0` and `∞` by the angle `-π t`. -/
def spinRound (t : I) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (Complex.exp ((-(t * Real.pi) : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

theorem spinRound_apply (t : I) (z : ℂ) :
    spinRound t z = Complex.exp ((-(t * Real.pi) : ℝ) * Complex.I) * z := rfl

/-- The motion of the holes about `-1` and `1`, for the holes about `0` and `2`. -/
def holeShift (t : I) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.addRight (-1)).trans (FurtherTheory.SMoveTorus.holeMove t)).trans
    (Homeomorph.addLeft 1)

theorem holeShift_apply (t : I) (z : ℂ) :
    holeShift t z = 1 + FurtherTheory.SMoveTorus.holeMove t (z + -1) := rfl

/-- **The rotation of the sphere with two holes.** -/
theorem exists_rotation : ∃ K : I → OnePoint ℂ ≃ₜ OnePoint ℂ,
    Continuous (fun p : I × OnePoint ℂ => K p.1 p.2) ∧
    (∀ z : ℂ, K 0 z = (1 + halfTwist (turn 0 (2 * Real.pi) (1 / 2) (3 / 5) z - 1) : ℂ)) ∧
    K 0 OnePoint.infty = OnePoint.infty ∧
    (∀ t, ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → K t u = (2 + u : ℂ) ∧ K t (2 + u : ℂ) = u) ∧
    ∀ ξ, side (K 1 ξ) = side ξ := by
  obtain ⟨Ψ, h0, hz, h2, hs⟩ := exists_annulus
  have hsymm : ∀ ξ, side (Ψ.symm ξ) = side ξ := fun ξ => by
    rw [← hs, Ψ.apply_symm_apply]
  have hc : Continuous fun p : I × OnePoint ℂ => (spinRound p.1).onePointCongr p.2 := by
    refine continuous_onePointCongr (C := 0) ?_ fun t z _ => ?_
    · simp only [spinRound_apply]
      fun_prop
    · rw [spinRound_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, sub_zero]
  have hc' : Continuous fun p : I × OnePoint ℂ => (holeShift p.1).onePointCongr p.2 := by
    refine continuous_onePointCongr (C := 3) ?_ fun t z hz => ?_
    · have h : Continuous fun p : I × ℂ => ((p.1 : ℝ), p.2 + -1) := by fun_prop
      have h' := FurtherTheory.SMoveTorus.continuous_holeMove.comp h
      have h'' := h'.const_add 1
      exact h''
    · have h1 := norm_sub_norm_le z 1
      rw [norm_one, sub_eq_add_neg z] at h1
      have h3 := FurtherTheory.SMoveTorus.norm_holeMove t (z := z + -1) (by linarith)
      have h4 := norm_sub_le (1 + FurtherTheory.SMoveTorus.holeMove t (z + -1)) 1
      rw [add_sub_cancel_left, norm_one, h3] at h4
      rw [holeShift_apply]
      linarith
  let G (t : I) : OnePoint ℂ ≃ₜ OnePoint ℂ := (Ψ.trans (spinRound t).onePointCongr).trans Ψ.symm
  have hGe : ∀ t ξ η, (spinRound t).onePointCongr (Ψ ξ) = Ψ η → G t ξ = η := fun t ξ η h =>
    (congrArg Ψ.symm h).trans (Ψ.symm_apply_apply η)
  have hn : ∀ (t : ℝ) (u : ℂ), ‖u * Complex.exp (t * Complex.I)‖ = ‖u‖ := fun t u => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hG : ∀ (t : I) (u : ℂ), ‖u‖ ≤ 1 / 2 →
      G t u = (u * Complex.exp ((t * Real.pi : ℝ) * Complex.I) : ℂ) := fun t u hu => by
    refine hGe t _ _ ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [zero_mul, hz]
      rfl
    · rw [h0 u hu0 hu, h0 _ (mul_ne_zero hu0 (Complex.exp_ne_zero _)) (by rwa [hn])]
      refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
      rw [spinRound_apply, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      field_simp
  have hG' : ∀ (t : I) (u : ℂ), ‖u‖ ≤ 1 / 2 →
      G t (2 + u : ℂ) = (2 + u * Complex.exp ((-(t * Real.pi) : ℝ) * Complex.I) : ℂ) :=
    fun t u hu => by
      refine hGe t _ _ ?_
      rw [h2 u hu, h2 _ (by rwa [hn]), mul_comm u]
      rfl
  have hG0 : ∀ ξ, G 0 ξ = ξ := fun ξ => hGe 0 _ _ <| by
    induction Ψ ξ using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
      rw [spinRound_apply]
      simp
  have hneg : ∀ {F : ℂ ≃ₜ ℂ}, (∀ z, (F z).im = -z.im) → ∀ ξ, side (F.onePointCongr ξ) = -side ξ :=
    fun {F} hF ξ => by
      induction ξ using OnePoint.rec with
      | infty => rfl
      | coe z => exact (congrArg SignType.sign (hF z)).trans (Left.sign_neg _)
  refine ⟨fun t => (G t).trans (holeShift t).onePointCongr, ?_, fun z => ?_, ?_,
    fun t u hu => ⟨?_, ?_⟩, fun ξ => ?_⟩
  · exact hc'.comp (continuous_fst.prodMk (Ψ.symm.continuous.comp
      (hc.comp (continuous_fst.prodMk (Ψ.continuous.comp continuous_snd)))))
  · show (holeShift 0).onePointCongr (G 0 z) = _
    rw [hG0]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    rw [holeShift_apply]
    refine congrArg (1 + ·) ((FurtherTheory.SMoveTorus.holeMove_zero _).trans (congrArg _ ?_))
    simp only [turn]
    ring_nf
  · show (holeShift 0).onePointCongr (G 0 OnePoint.infty) = _
    rw [hG0]
    rfl
  · show (holeShift t).onePointCongr (G t u) = _
    rw [hG t u hu]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    rw [holeShift_apply, add_comm _ (-1 : ℂ),
      FurtherTheory.SMoveTorus.holeMove_left _ (by rwa [hn]), mul_assoc, ← Complex.exp_add,
      ← add_mul, ← Complex.ofReal_add,
      show (t * Real.pi + (1 - t) * Real.pi : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
    ring
  · show (holeShift t).onePointCongr (G t (2 + u : ℂ)) = _
    rw [hG' t u hu]
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    rw [holeShift_apply, show ∀ v : ℂ, 2 + v + -1 = 1 + v from fun v => by ring,
      FurtherTheory.SMoveTorus.holeMove_right _ (by rwa [hn]),
      mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show (-(t * Real.pi) + -((1 - t) * Real.pi) : ℝ) = -Real.pi by ring, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  · show side ((holeShift 1).onePointCongr (Ψ.symm ((spinRound 1).onePointCongr (Ψ ξ)))) = _
    rw [hneg, hsymm, hneg, hs, neg_neg]
    · intro z
      rw [spinRound_apply]
      simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    · intro z
      rw [holeShift_apply]
      simp [FurtherTheory.SMoveTorus.holeMove_one]

end BordismPresentation.ModularFunctor
