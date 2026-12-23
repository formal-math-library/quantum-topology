import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Exits
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.GreatCycle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.ReturnDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Nonneg

/-!
# The index of a level without low and high discs

Where the knot crosses a level transversally each filled suture is reached from the inner cap
along the level. So at a level of a taut piece without a bigon and without low and high discs on
the sphere of the filled edge the index is at least twice the points of the knot on the level.

## Main results

* `Canon.Sutured.Piece.IsFilledBy.mem_closure_inner`
* `Canon.Sutured.Piece.two_mul_levelCount_le_levelIndex`
* `Canon.Sutured.Piece.exists_return_of_levelIndex_lt`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.Piece

open PropertyR ThinPosition

variable {K : Knot} {S : SurgerySphere K} {P : Piece SphereThree} {r : ℝ}
  {pull : SphereThree → SphereThree} {rim : Circle → Circle → SphereThree}
  {inner outer : Set SphereThree}

/-- Where the core crosses the level transversally, the inner cap reaches the filled suture along
the level. -/
theorem IsFilledBy.mem_closure_inner (hfill : P.IsFilledBy S r pull rim inner outer)
    (hcore : ∀ θ, tubeHeight S.tube (θ, 0) = r →
      deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0)
    {x : SphereThree} (hx : x ∈ P.filled) (hr : x.1 3 = r) :
    x ∈ closure (inner ∩ (fun y : SphereThree => y.1 3) ⁻¹' {r}) := by
  obtain ⟨⟨u, ζ⟩, ⟨⟨hu, hsign⟩, -⟩, rfl⟩ := (hfill.filled_eq 1 (Or.inl rfl)).subset hx
  have hζ : (S.tube (ζ, 0)).1 3 = r := (hfill.height_rim u hu ζ).1 hr
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective ζ
  set F : ℝ × ℝ → ℝ := fun p => tubeHeight S.tube (p.1, (p.2 : ℂ) * u)
  have hF : Continuous F := by
    refine (continuous_apply (3 : Fin 4)).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp (S.seifert.1.isOpenEmbedding.continuous.comp ?_)))
    exact (Circle.exp.continuous.comp continuous_fst).prodMk
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hF0 : ∀ θ, F (θ, 0) = tubeHeight S.tube (θ, 0) := fun θ => by simp [F]
  have hd := hcore θ₀ hζ
  have hdiff : DifferentiableAt ℝ (fun t => tubeHeight S.tube (t, 0)) θ₀ := by
    by_contra h
    exact hd (deriv_zero_of_not_differentiableAt h)
  -- next to the core point the height takes the value `r` on every nearby parallel
  refine mem_closure_iff_frequently.2 ?_
  refine fun hev => ?_
  have hcont : ContinuousWithinAt (fun p : ℝ × ℝ =>
      if p.2 = 0 then rim u (Circle.exp p.1) else pull (S.tube (Circle.exp p.1, (p.2 : ℂ) * u)))
      (univ ×ˢ Icc 0 1) (θ₀, 0) :=
    (hfill.continuousOn_collar u hu (Circle.exp θ₀, 0)
      ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩).comp (f := fun p : ℝ × ℝ => (Circle.exp p.1, p.2))
      (x := (θ₀, 0)) ((Circle.exp.continuous.comp continuous_fst).prodMk
        continuous_snd).continuousWithinAt fun p hp => ⟨mem_univ _, hp.2⟩
  have hnear := hcont.tendsto.eventually (p := fun y => y ∉ inner ∩
    (fun y : SphereThree => y.1 3) ⁻¹' {r}) (by simpa using hev)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨δ, hδ, hnear⟩ := hnear
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ Ioo (θ₀ - δ) (θ₀ + δ) ∧ b ∈ Ioo (θ₀ - δ) (θ₀ + δ) ∧
      F (a, 0) < r ∧ r < F (b, 0) := by
    have hs := (hdiff.hasDerivAt.tendsto_slope)
    have hev' : ∀ᶠ t in 𝓝[≠] θ₀, t ∈ Ioo (θ₀ - δ) (θ₀ + δ) ∧
        0 < slope (fun t => tubeHeight S.tube (t, 0)) θ₀ t *
          deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ := by
      exact Eventually.and (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
        ((hs.mul_const _).eventually (eventually_gt_nhds (mul_self_pos.2 hd)))
    have hl : ∀ᶠ t in 𝓝[<] θ₀, t < θ₀ ∧ t ∈ Ioo (θ₀ - δ) (θ₀ + δ) ∧
        0 < slope (fun t => tubeHeight S.tube (t, 0)) θ₀ t *
          deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ :=
      (eventually_mem_nhdsWithin.mono fun t ht => ht).and
        (hev'.filter_mono (nhdsWithin_mono _ fun t (ht : t < θ₀) => ht.ne))
    have hg : ∀ᶠ t in 𝓝[>] θ₀, θ₀ < t ∧ t ∈ Ioo (θ₀ - δ) (θ₀ + δ) ∧
        0 < slope (fun t => tubeHeight S.tube (t, 0)) θ₀ t *
          deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ :=
      (eventually_mem_nhdsWithin.mono fun t ht => ht).and
        (hev'.filter_mono (nhdsWithin_mono _ fun t (ht : θ₀ < t) => ht.ne'))
    obtain ⟨t₁, h₁, m₁, s₁⟩ := hl.exists
    obtain ⟨t₂, h₂, m₂, s₂⟩ := hg.exists
    rw [slope_def_field, show tubeHeight S.tube (θ₀, 0) = r from hζ] at s₁ s₂
    rcases hd.lt_or_gt with hneg | hpos
    · refine ⟨t₂, t₁, m₂, m₁, ?_, ?_⟩ <;> rw [hF0]
      · by_contra! h
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sub_nonneg.2 h)
          (sub_nonneg.2 h₂.le)) hneg.le]
      · by_contra! h
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg_of_nonpos (sub_nonpos.2 h)
          (sub_nonpos.2 h₁.le)) hneg.le]
    · refine ⟨t₁, t₂, m₁, m₂, ?_, ?_⟩ <;> rw [hF0]
      · by_contra! h
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h)
          (sub_nonpos.2 h₁.le)) hpos.le]
      · by_contra! h
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
          (sub_nonneg.2 h₂.le)) hpos.le]
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < δ ∧ s < 1 ∧ F (a, s) < r ∧ r < F (b, s) :=
    nhdsWithin_le_nhds ((eventually_lt_nhds hδ).and ((eventually_lt_nhds one_pos).and
      (((hF.comp (Continuous.prodMk_right a)).continuousAt.eventually
        (eventually_lt_nhds hab.1)).and
        ((hF.comp (Continuous.prodMk_right b)).continuousAt.eventually
          (eventually_gt_nhds hab.2)))))
  obtain ⟨s, ⟨hsδ, hs1, hsa, hsb⟩, hs0⟩ :=
    (hsmall.and eventually_mem_nhdsWithin).exists
  obtain ⟨t, ht, hts⟩ := intermediate_value_uIcc
    (hF.comp (Continuous.prodMk_left s)).continuousOn
    (show r ∈ uIcc (F (a, s)) (F (b, s)) from mem_uIcc_of_le hsa.le hsb.le)
  have hta : t ∈ Ioo (θ₀ - δ) (θ₀ + δ) := (ordConnected_Ioo.uIcc_subset ha hb) ht
  have hplan : S.tube (Circle.exp t, (s : ℂ) * u) ∈ S.planar :=
    (S.tube_mem_planar_iff _ _ hs0).2 hu
  refine hnear (y := (t, s)) ?_ ⟨mem_univ _, hs0.le, hs1.le⟩ ?_
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hta.1], by linarith [hta.2]⟩,
      by linarith [show 0 < s from hs0], hsδ⟩
  · rw [if_neg (show s ≠ 0 from ne_of_gt hs0)]
    exact ⟨hfill.inner_half u hu (Units.ext hsign) _ s ⟨hs0, hs1.le⟩,
      (hfill.height_pull _ hplan).2 hts⟩

variable {band : Circle × ℝ → SphereThree} {j : ℕ}

/-- At a level of a taut piece without a bigon and without low and high discs on the sphere of the
filled edge the index is at least twice the points of the knot on the level. -/
theorem two_mul_levelCount_le_levelIndex (hr : r ∈ Ioo (-1 : ℝ) 1) (hP : P.IsTaut) (hj : 3 ≤ j)
    (hcap : P.IsConcentric j band inner outer) (hfill : P.IsFilledBy S r pull rim inner outer)
    (hl : P.IsRegularLevel (fun x => x.1 3) r)
    (hs : ∀ x : SphereThree, P.height x = 0 → P.sign x = 0 → x.1 3 = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, y.1 3)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled)
      (P.edge ∩ (fun x : SphereThree => x.1 3) ⁻¹' {r}))
    (hcore : ∀ θ, tubeHeight S.tube (θ, 0) = r →
      deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0)
    (hpiece : ∀ x : S.domain, S.paramHeight x = r → ¬ IsCriticalPoint (𝓡 2) S.paramHeight x)
    (B : S.Blowup) (hlevel : Canon.IsRegularLevel B.domain fun w => (B.toSphere w).1 3 - r)
    (hlow : ∀ D, ¬ IsLowDisc B.domain (fun w => (B.toSphere w).1 3 - r) D)
    (hhigh : ∀ D, ¬ IsLowDisc B.domain (fun w => r - (B.toSphere w).1 3) D) :
    2 * (levelCount K r : ℤ) ≤ P.levelIndex (fun x => x.1 3) r := by
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => x.1 3 :=
    SurgerySphere.contMDiff_sphereHeight
  obtain ⟨c, hc, -, hclev, -⟩ := exists_levelCollar hr
  have hsphere : Nonempty (((fun x : SphereThree => x.1 3) ⁻¹' {r} : Set SphereThree) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [show (fun x : SphereThree => x.1 3) ⁻¹' {r} = range fun y => c (y, (0 : ℝ)) from
      Set.ext fun x => hclev x]
    exact ⟨(hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.symm⟩
  obtain ⟨u, hu, hsign⟩ := hfill.exists_mark
  have hne : P.sutures.Nonempty :=
    ⟨rim u 1, P.filled_subset ((hfill.filled_eq 1 (Or.inl rfl)).superset
      ⟨(u, 1), ⟨⟨hu, by simp [hsign]⟩, mem_univ 1⟩, rfl⟩)⟩
  have hN : IsOrientableManifold 3 SphereThree := isOrientableManifold_sphere
  have h1 := levelCount_le_ncard_exitPoints hr hcap hfill hcore hpiece B hlevel hlow hhigh
  have h2 := hcap.two_mul_ncard_exitPoints_le_levelIndex hj hl hz hs hno
    (fun x hx hxr => hfill.mem_closure_inner hcore hx hxr)
    (hP.two_le_minCrossing_of_alone hN hne hz hsphere hl hs)
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) zero_le_two) h2

/-- A level of smaller index than twice the points of the knot on it has a return on the edge. -/
theorem exists_return_of_levelIndex_lt (hr : r ∈ Ioo (-1 : ℝ) 1) (hP : P.IsTaut) (hj : 3 ≤ j)
    (hcap : P.IsConcentric j band inner outer) (hfill : P.IsFilledBy S r pull rim inner outer)
    (hl : P.IsRegularLevel (fun x => x.1 3) r)
    (hs : ∀ x : SphereThree, P.height x = 0 → P.sign x = 0 → x.1 3 = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, y.1 3)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled)
      (P.edge ∩ (fun x : SphereThree => x.1 3) ⁻¹' {r}))
    (hcore : ∀ θ, tubeHeight S.tube (θ, 0) = r →
      deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0)
    (hpiece : ∀ x : S.domain, S.paramHeight x = r → ¬ IsCriticalPoint (𝓡 2) S.paramHeight x)
    (B : S.Blowup) (hlevel : Canon.IsRegularLevel B.domain fun w => (B.toSphere w).1 3 - r)
    (hlt : P.levelIndex (fun x => x.1 3) r < 2 * (levelCount K r : ℤ)) :
    ∃ g : ℂ → SphereThree,
      IsBigon (P.edge ∩ (fun x : SphereThree => x.1 3) ⁻¹' {r}) P.filled g ∧
      MapsTo g (closedBall 0 1) P.edge ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, g w ∈ P.filled → ‖w‖ = 1 ∧ w.im ≤ 0) ∧
      ∀ w : ℂ, ‖w‖ = 1 → w.im < 0 → (g w).1 3 ≠ r := by
  by_contra hnone
  refine hlt.not_ge (two_mul_levelCount_le_levelIndex hr hP hj hcap hfill hl hs hno hcore hpiece B
    hlevel (fun D hD => hnone ?_) fun D hD => hnone ?_)
  · exact hfill.exists_return_of_isLowDisc B (fun _ => sub_eq_zero) hD
  · exact hfill.exists_return_of_isLowDisc B (fun _ => sub_eq_zero.trans eq_comm) hD

end Canon.Sutured.Piece

end
