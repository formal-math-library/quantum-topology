import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Extrema
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Small discs next to an extremum whose carried rays avoid a height

A ray of the normal discs over an extremum of the height on the core of a tube, read in a second
tube with a power of its direction added to the parameter along the core, runs to a single point
of the second core. As a height is taken at finitely many points of that core, for each height
some ray serves for a small disc next to the extremum which avoids it, with a margin along the
second core that is uniform in the height.

## Main results

* `Canon.ThinPosition.eventually_exists_rayDisc`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition

/-- A non-zero power on the circle has finite fibres. -/
private theorem finite_zpow_eq {k : ℤ} (hk : k ≠ 0) (v : Circle) :
    {u : Circle | u ^ k = v}.Finite := by
  have hn : 0 < k.natAbs := Int.natAbs_pos.2 hk
  have hfin : ∀ w : Circle, {u : Circle | u ^ k.natAbs = w}.Finite := fun w =>
    ((Polynomial.nthRootsFinset k.natAbs (w : ℂ)).finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun u hu => by
        rw [mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset hn]
        exact (Circle.coe_pow u _).symm.trans (congrArg _ hu)
  refine ((hfin v).union (hfin v⁻¹)).subset fun u (hu : u ^ k = v) => ?_
  rcases k.natAbs_eq with e | e
  · exact Or.inl (by rw [mem_ofPred_eq, ← hu, ← zpow_natCast, ← e])
  · exact Or.inr (by rw [mem_ofPred_eq, ← hu, ← zpow_natCast, ← zpow_neg, e, neg_neg,
      Int.natAbs_neg, Int.natAbs_natCast])

variable {K : Knot} {f g : Circle × ℂ → SphereThree}

/-- Next to a non-degenerate extremum of the height on the core there is, for each height, a small
disc whose rays, read in the second tube, keep a distance from that height also when slid along
its core a little; the distance and the slide are independent of the height. -/
theorem eventually_exists_rayDisc (hfo : IsOpenEmbedding f)
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hK : coreCircle f = K.1.sphereImage) (hg : Continuous g) {k : ℤ} (hk : k ≠ 0)
    (hfin : ∀ b, {z : Circle | (g (z, 0)).1 3 = b}.Finite) {σ θ₀ : ℝ} (hσ : σ ^ 2 = 1)
    (hpole : (f (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight f (t, 0)) θ₀ = 0)
    (hdd : 0 < σ * deriv (deriv fun t => tubeHeight f (t, 0)) θ₀) :
    ∃ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : ℝ,
      ∃ D : LevelDisc K (tubeHeight f (θ₀, 0) + σ * ε),
        (∀ z ∈ halfCircle, 0 < z.im →
          σ * (D.thick (z, 0)).1 3 < σ * (tubeHeight f (θ₀, 0) + σ * ε)) ∧
        ∀ x ∈ D.disc, x ∉ coreCircle f → ∃ z, ∃ w : ℂ, w ≠ 0 ∧ x = f (z, w) ∧
          ∀ a : ℝ, |a| ≤ δ →
            δ ≤ |(g (z * Circle.exp a * Circle.exp w.arg ^ k, w)).1 3 - b| := by
  let P : ℝ → ℝ → ℝ → Prop := fun δ ε b => ∃ D : LevelDisc K (tubeHeight f (θ₀, 0) + σ * ε),
    (∀ z ∈ halfCircle, 0 < z.im →
      σ * (D.thick (z, 0)).1 3 < σ * (tubeHeight f (θ₀, 0) + σ * ε)) ∧
    ∀ x ∈ D.disc, x ∉ coreCircle f → ∃ z, ∃ w : ℂ, w ≠ 0 ∧ x = f (z, w) ∧
      ∀ a : ℝ, |a| ≤ δ → δ ≤ |(g (z * Circle.exp a * Circle.exp w.arg ^ k, w)).1 3 - b|
  let p : Set ℝ → Prop := fun s => ∃ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b ∈ s, P δ ε b
  have hmono : ∀ {δ δ' ε b}, δ' ≤ δ → P δ ε b → P δ' ε b := fun hle ⟨D, hD, h⟩ =>
    ⟨D, hD, fun x hx hxc =>
      let ⟨z, w, hw, hx', ha⟩ := h x hx hxc
      ⟨z, w, hw, hx', fun a ha' => hle.trans (ha a (ha'.trans hle))⟩⟩
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  -- a disc on a ray whose point on the second core misses a neighbourhood of the height
  have key : ∀ b₀ : ℝ, ∃ t ∈ 𝓝 b₀, p t := by
    intro b₀
    obtain ⟨u, hu, hpos⟩ := exists_direction_notMem hf (σ := σ) hσ0 hpole hd
      (B := (fun u : Circle => Circle.exp θ₀ * u ^ k) ⁻¹' {z | (g (z, 0)).1 3 = b₀})
      ((hfin b₀).preimage' fun v _ => (finite_zpow_eq hk ((Circle.exp θ₀)⁻¹ * v)).subset
        fun w hw => eq_inv_mul_of_mul_eq hw)
    let Ψ : (Circle × ℂ) × ℝ → ℝ := fun q => (g (q.1.1 * Circle.exp q.2 * u ^ k, q.1.2)).1 3
    have hΨ : Continuous Ψ := (EuclideanSpace.proj (3 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp (hg.comp (by fun_prop)))
    set η := |Ψ ((Circle.exp θ₀, 0), 0) - b₀| / 2
    have hne : Ψ ((Circle.exp θ₀, 0), 0) ≠ b₀ := by simpa [Ψ] using hu
    have hη : 0 < η := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨W, hW, V, hV, hWV⟩ := mem_nhds_prod_iff.1
      ((isOpen_lt continuous_const (hΨ.sub continuous_const).abs).mem_nhds
        (show η < |Ψ ((Circle.exp θ₀, 0), 0) - b₀| from half_lt_self (abs_pos.2
          (sub_ne_zero.2 hne))))
    obtain ⟨δ, hδ, hδV⟩ := nhds_basis_closedBall.mem_iff.1 hV
    refine ⟨ball b₀ (η / 2), ball_mem_nhds b₀ (half_pos hη), min δ (η / 2),
      lt_min hδ (half_pos hη), ?_⟩
    filter_upwards [eventually_exists_levelDisc hfo hf hK hσ hpole hd hdd hpos
      (hfo.isOpenMap.image_mem_nhds hW)] with ε ⟨D, hD, hsub⟩ b hb
    refine ⟨D, hD, fun x hx hxc => ?_⟩
    obtain ⟨⟨q, hqW, rfl⟩, ⟨z, w⟩, ⟨s, hs, rfl⟩, hqp⟩ := hsub hx
    obtain rfl := hfo.injective hqp
    rcases hs.eq_or_lt with rfl | hspos
    · exact absurd ⟨z, by simp⟩ hxc
    refine ⟨z, _, mul_ne_zero (mod_cast hspos.ne') (Circle.coe_ne_zero u), rfl, fun a ha => ?_⟩
    rw [Complex.arg_real_mul _ hspos, Circle.exp_arg]
    have hb' : |b - b₀| < η / 2 := by simpa [Real.dist_eq] using hb
    have : η < |Ψ ((z, (s : ℂ) * u), a) - b₀| :=
      hWV (mk_mem_prod hqW (hδV (mem_closedBall_zero_iff.2 (ha.trans (min_le_left _ _)))))
    refine (min_le_right _ _).trans ?_
    show _ ≤ |Ψ ((z, (s : ℂ) * u), a) - b|
    linarith [this.le, abs_sub_le (Ψ ((z, (s : ℂ) * u), a)) b b₀]
  obtain ⟨δ₁, hδ₁, hin⟩ : p (Icc (-2) 2) :=
    isCompact_Icc.induction_on (p := p) ⟨1, one_pos, .of_forall fun _ _ h => h.elim⟩
      (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, h.mono fun ε he b hb => he b (hst hb)⟩)
      (fun s t ⟨δ, hδ, hs⟩ ⟨δ', hδ', ht⟩ => ⟨min δ δ', lt_min hδ hδ',
        (hs.and ht).mono fun ε he b hb => hb.elim (fun hb => hmono (min_le_left _ _) (he.1 b hb))
          fun hb => hmono (min_le_right _ _) (he.2 b hb)⟩)
      fun b₀ _ =>
        let ⟨t, ht, h⟩ := key b₀
        ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨u₀, -, hpos₀⟩ := exists_direction_notMem hf (σ := σ) hσ0 hpole hd finite_empty
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, ?_⟩
  filter_upwards [hin, eventually_exists_levelDisc hfo hf hK hσ hpole hd hdd hpos₀ univ_mem]
    with ε hε ⟨D, hD, hsub⟩ b
  by_cases hb : b ∈ Icc (-2 : ℝ) 2
  · exact hmono (min_le_left _ _) (hε b hb)
  refine ⟨D, hD, fun x hx hxc => ?_⟩
  obtain ⟨-, ⟨z, w⟩, ⟨s, -, rfl⟩, rfl⟩ := hsub hx
  refine ⟨z, _, fun h => hxc ⟨z, by rw [h]⟩, rfl, fun a _ => (min_le_right _ _).trans ?_⟩
  set y := g (z * Circle.exp a * Circle.exp ((s : ℂ) * u₀).arg ^ k, (s : ℂ) * u₀)
  have hy : |y.1 3| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere y))
  rw [mem_Icc, ← abs_le, not_le] at hb
  linarith [abs_sub_abs_le_abs_sub b (y.1 3), abs_sub_comm b (y.1 3)]

end Canon.ThinPosition

end
