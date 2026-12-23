import Canon.Bridge.Proofs.Knot.CoreStraightening.Side
import Canon.Lemmas.Links3.Topology.ExtendHomeomorph
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold3.AxisGerm.Close
import Canon.Lemmas.Manifold3.AxisGerm.Thin
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TorusDual

/-!
# Tubes about the core of the solid torus

An open embedding of `S¹ × ℂ` into itself that keeps the core is near the core, up to a linear
motion, a homeomorphism of `S¹ × ℂ` that is the identity far from the core.

Route: the embedding becomes regular along the core after a motion of small support; the smooth
tube so obtained is straightened by `Canon.CoreStraightening.exists_straightening_tube`.

## Main results

* `Manifold3.AxisGerm.exists_homeomorph_eq_tube`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace Manifold3.AxisGerm

open Canon Canon.CoreStraightening

attribute [local instance] finrank_real_complex_fact'

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open embedding of the solid torus that keeps the core is near the core, up to a linear motion
and a thinning, a homeomorphism that is the identity from the radius one on. -/
theorem exists_homeomorph_eq_tube {β : Circle × ℂ → Circle × ℂ} (hβ : IsOpenEmbedding β)
    (hcore : range (fun z => β (z, 0)) = range fun z : Circle => (z, (0 : ℂ))) :
    ∃ (h : Circle × ℂ ≃ₜ Circle × ℂ) (ε : ℝ) (a b c : ℤ) (ha : a = 1 ∨ a = -1),
      ε ∈ Ioc (0 : ℝ) (1 / 2) ∧ (∀ p, 1 ≤ ‖p.2‖ → h p = p) ∧ ∀ p, ‖p.2‖ ≤ 1 / 2 →
        h p = β (Prod.map id (OpenPartialHomeomorph.univBall 0 ε)
          (turn ha b c (p.1, (2 : ℝ) • p.2))) := by
  have hA := isOpenEmbedding_axisTube
  let U : TopologicalSpace.Opens (Circle × ℂ) :=
    ⟨β ⁻¹' (univ ×ˢ ball 0 1), (isOpen_univ.prod isOpen_ball).preimage hβ.continuous⟩
  have hcoreU : ∀ z : Circle, ((z, 0) : Circle × ℂ) ∈ U := fun z => by
    obtain ⟨z', hz'⟩ := hcore.le ⟨z, rfl⟩
    show β (z, 0) ∈ (univ ×ˢ ball 0 1 : Set (Circle × ℂ))
    rw [← show (z', (0 : ℂ)) = β (z, 0) from hz']
    exact ⟨mem_univ _, mem_ball_self one_pos⟩
  -- the motion that makes it regular along the core
  obtain ⟨T', K', hK', hT', hreg'⟩ :=
    FurtherProofs.InstantonKnot.exists_isLocalDiffeomorphAt_comp
      (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (by simp [Complex.finrank_real_complex])
      (w := fun p : U => axisTube (β p))
      (hA.comp (hβ.comp U.2.isOpenEmbedding_subtypeVal))
      (R := range fun z : Circle => (⟨(z, 0), hcoreU z⟩ : U))
      (isCompact_range (by fun_prop))
  obtain ⟨T, hTT', hT⟩ := Published3.Links.exists_homeomorph_extend
    U.2.isOpenEmbedding_subtypeVal T' hK' hT'
  have hreg : ∀ z : Circle, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (fun p => axisTube (β (T p))) (z, 0) := fun z =>
    (Manifold.isLocalDiffeomorph_subtype_val U ⟨(z, 0), hcoreU z⟩).of_comp_right <| by
      rw [show (fun p => axisTube (β (T p))) ∘ (Subtype.val : U → _) =
        (fun p : U => axisTube (β p)) ∘ T' from funext fun p => by simp [hTT']]
      exact hreg' _ ⟨z, rfl⟩
  have hDc : IsCompact (Subtype.val '' K') := hK'.image continuous_subtype_val
  obtain ⟨ψ, hψβ, hψ⟩ := Published3.Links.exists_homeomorph_extend hβ T hDc hT
  have hDU : Subtype.val '' K' ⊆ (U : Set (Circle × ℂ)) := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  -- the radius of its support
  obtain ⟨ρ, hρ, hψρ⟩ : ∃ ρ < (1 : ℝ), ∀ p, ρ ≤ ‖p.2‖ → ψ p = p := by
    rcases (β '' (Subtype.val '' K')).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, one_pos, fun p _ => hψ p (h0 ▸ notMem_empty p)⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, hmax⟩ := (hDc.image hβ.continuous).exists_isMaxOn h0
        continuous_snd.norm.continuousOn
      have hlt := mem_ball_zero_iff.1 (hDU hq).2
      exact ⟨(‖(β q).2‖ + 1) / 2, by linarith, fun p hp => hψ p fun h => by
        have : ‖p.2‖ ≤ ‖(β q).2‖ := hmax h
        linarith⟩
  -- the thin tube that is regular
  have hopen : IsOpen {p : Circle × ℂ | IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (fun p => axisTube (β (T p))) p} := isOpen_iff_mem_nhds.2 fun p ⟨Φ, hp, h⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, h⟩
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hopen.inter U.2) (by
      rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
      exact ⟨hreg z, hcoreU z⟩)
  obtain ⟨ε', hε', hεv'⟩ := nhds_basis_ball.mem_iff.1 (hv.mem_nhds (hv0 rfl))
  obtain ⟨ε, hε, hε2, hεv⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ball 0 ε ⊆ v :=
    ⟨min ε' (1 / 2), lt_min hε' one_half_pos, min_le_right _ _,
      (ball_subset_ball (min_le_left _ _)).trans hεv'⟩
  let s := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have hssrc : s.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hs0 : s 0 = (0 : ℂ) := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hgood : ∀ p : Circle × ℂ, _ ∧ Prod.map id s p ∈ U := fun p => huv ⟨hu (mem_univ p.1), hεv (by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact s.map_source (hssrc ▸ mem_univ p.2))⟩
  have hsl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := fun w =>
    ⟨{ s.toPartialEquiv with
        open_source := s.open_source
        open_target := s.open_target
        contMDiffOn_toFun :=
          (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.symm s.target
          rw [OpenPartialHomeomorph.univBall_target _ hε]
          exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn },
      hssrc.symm ▸ mem_univ w, fun _ _ => rfl⟩
  -- its straightening
  let q : Circle × ℂ → E3 := fun p => axisTube (ψ (β (Prod.map id s p)))
  have hq : q = (fun p => axisTube (β (T p))) ∘ Prod.map id s := funext fun p =>
    congrArg axisTube (hψβ _)
  obtain ⟨φ, a, b, c, ha, hφ, hφq⟩ := exists_straightening_tube hρ hψρ (q := q)
    (hA.comp (ψ.isOpenEmbedding.comp (hβ.comp (IsOpenEmbedding.id.prodMap
      (s.isOpenEmbedding hssrc)))))
    (fun p => hq ▸ (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (hsl p.2)).comp (K := 𝓡 3) (P := E3) (hgood p).1)
    (range_subset_iff.2 fun p => mem_image_of_mem _ ⟨mem_univ _, mem_ball_zero_iff.2
      (norm_map_lt hψρ hρ.le (mem_ball_zero_iff.1 (hgood p).2.2))⟩) (by
      have h1 : ∀ z : Circle, q (z, 0) = axisTube (ψ (β (z, 0))) := fun z => by simp [q, hs0]
      rw [funext h1]
      exact (range_comp (axisTube ∘ ψ) fun z => β (z, 0)).trans (by rw [hcore, ← range_comp]; rfl))
  refine ⟨φ.symm.trans ψ.symm, ε, a, b, c, ha, ⟨hε, hε2⟩, fun p hp => ?_, fun p hp => ?_⟩
  · show ψ.symm (φ.symm p) = p
    rw [φ.symm_apply_eq.2 (hφ p hp).symm, ψ.symm_apply_eq, hψρ p (hρ.le.trans hp)]
  · exact ψ.symm_apply_eq.2 (hA.injective (hφq p hp))

/-- A linear motion of the solid torus commutes with the thinning. -/
theorem univBall_turn {ε : ℝ} (hε : 0 < ε) {a : ℤ} (ha : a = 1 ∨ a = -1) (b c : ℤ)
    (p : Circle × ℂ) : Prod.map id (OpenPartialHomeomorph.univBall 0 ε) (turn ha b c p) =
      turn ha b c (p.1, OpenPartialHomeomorph.univBall 0 ε p.2) := by
  refine Prod.ext rfl ?_
  show OpenPartialHomeomorph.univBall 0 ε (turn ha b c p).2 = _
  rw [univBall_zero_apply hε, norm_turn_snd, turn_apply, turn_apply, univBall_zero_apply hε,
    map_smul, mul_smul_comm]

/-- **The closed tube.**  A germ along the core of the solid torus that fixes the core is, up to a
linear motion, the germ of a homeomorphism that is the identity from the radius one on. -/
theorem exists_homeomorph_eventuallyEq {β : Circle × ℂ → Circle × ℂ}
    (hβ : IsLocalHomeomorphOn β (range fun z : Circle => (z, (0 : ℂ))))
    (h0 : ∀ z, β (z, 0) = (z, 0)) :
    ∃ (h : Circle × ℂ ≃ₜ Circle × ℂ) (a b c : ℤ) (ha : a = 1 ∨ a = -1),
      (∀ p, 1 ≤ ‖p.2‖ → h p = p) ∧ ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z, h (z, w) = β (turn ha b c (z, w)) := by
  obtain ⟨δ, hδ, hβδ⟩ := exists_isOpenEmbedding_thin hβ h0
  have hs0 : ∀ z : Circle, β (Prod.map id (OpenPartialHomeomorph.univBall (0 : ℂ) δ) (z, 0)) =
      (z, 0) := fun z => by
    rw [Prod.map_apply, OpenPartialHomeomorph.univBall_apply_zero, id, h0]
  obtain ⟨h, ε, a, b, c, ha, hε, hh, hhβ⟩ := exists_homeomorph_eq_tube hβδ
    (congrArg range (funext hs0))
  obtain ⟨K₁, hK₁, hK₁0⟩ := exists_homeomorph_eq_thin ℂ (c := 2 * ε) (d := 4) (by linarith [hε.1])
    (by linarith [hε.2]) (by norm_num)
  obtain ⟨K₂, hK₂, hK₂0⟩ := exists_homeomorph_eq_thin ℂ hδ.1 hδ.2 zero_le_one
  let K := K₁.trans K₂
  have hK0 : K.symm 0 = 0 := by
    rw [K.symm_apply_eq]
    show (0 : ℂ) = K₂ (K₁ 0)
    rw [hK₁0.self_of_nhds, smul_zero, hK₂0.self_of_nhds, smul_zero]
  have hK : ∀ᶠ v in 𝓝 (0 : ℂ), K v = OpenPartialHomeomorph.univBall 0 δ
      (OpenPartialHomeomorph.univBall (0 : ℂ) ε ((2 : ℝ) • v)) := by
    have h1 : Tendsto K₁ (𝓝 0) (𝓝 0) := by
      simpa [hK₁0.self_of_nhds] using K₁.continuous.tendsto 0
    filter_upwards [hK₁0, h1.eventually hK₂0] with v h2 h3
    have e : K₁ v = OpenPartialHomeomorph.univBall (0 : ℂ) ε ((2 : ℝ) • v) := by
      rw [h2, univBall_zero_apply hε.1, smul_smul, norm_smul, mul_pow, Real.norm_ofNat,
        div_mul_eq_mul_div, mul_comm ε]
      norm_num
    rw [← e, univBall_zero_apply hδ.1, ← one_mul (‖K₁ v‖ ^ 2)]
    exact h3
  refine ⟨((Homeomorph.refl Circle).prodCongr K.symm).trans h, a, b, c, ha, fun p hp => ?_, ?_⟩
  · have e : K.symm p.2 = p.2 := by
      rw [K.symm_apply_eq]
      show p.2 = K₂ (K₁ p.2)
      rw [hK₁ _ hp, hK₂ _ hp]
    show h (p.1, K.symm p.2) = p
    rw [e, hh p hp]
  · have h1 : Tendsto K.symm (𝓝 0) (𝓝 0) := by
      simpa [hK0] using K.symm.continuous.tendsto 0
    filter_upwards [h1.eventually hK, h1.eventually (closedBall_mem_nhds 0 one_half_pos)]
      with w hw hw' z
    rw [dist_zero_right] at hw'
    rw [K.apply_symm_apply] at hw
    show h (z, K.symm w) = _
    rw [hhβ _ hw', comp_apply, univBall_turn hε.1, univBall_turn hδ.1, ← hw]

end Manifold3.AxisGerm

end
