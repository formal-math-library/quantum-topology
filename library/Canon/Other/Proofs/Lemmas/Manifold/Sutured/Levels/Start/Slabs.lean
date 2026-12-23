import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Axis
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildSlab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.CollarSaddle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# The slabs of the first piece

The exterior moved into a window has the torus of radius `1 / √3` for edge. Over the middle levels
the height varies along the core there, and near the ends of the window, where it is critical along
the torus, it falls outwards at the top and rises at the bottom. So where the sheet is regular for
the height the cuts of small width are monotone slabs, of both signs in the middle, and at a Morse
level in the middle there is one on each side.

## Main definitions

* `Canon.Sutured.IsStartWindow`

## Main results

* `Canon.Sutured.IsSurfaceExterior.eventually_startSlab`
* `Canon.Sutured.IsSurfaceExterior.eventually_startSlab_critical`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

/-- With a vector along which a second function is kept, or a slope with the sign, a combination
raises the first at unit speed and moves along the other vector with the sign. -/
theorem exists_combination {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) {u r : V} (h : L u ≠ 0 ∨ 0 < σ * L r) :
    ∃ α β : ℝ, L (α • u + β • r) = 1 ∧ 0 < σ * β := by
  by_cases hu : L u = 0
  · have h' := h.resolve_left (not_not.2 hu)
    have hr : L r ≠ 0 := fun e => by rw [e, mul_zero] at h'; exact lt_irrefl _ h'
    refine ⟨0, (L r)⁻¹, by simp [inv_mul_cancel₀ hr], ?_⟩
    rw [show σ * (L r)⁻¹ = σ * L r * (L r)⁻¹ ^ 2 by field_simp]
    exact mul_pos h' (pow_two_pos_of_ne_zero (inv_ne_zero hr))
  · refine ⟨(1 - σ * L r) / L u, σ, ?_, mul_self_pos.2 hσ⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hu]
    ring

/-- Where vectors that raise `z` at unit speed move `g` both ways the two are jointly
regular. -/
theorem surjective_pair_of_signs {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {g z : N → ℝ} {x : N}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (hz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) z x)
    (h₁ : ∃ v, mvfderiv (𝓡 3) z x v = 1 ∧ 0 < 1 * mvfderiv (𝓡 3) g x v)
    (h₂ : ∃ u, mvfderiv (𝓡 3) z x u = 1 ∧ 0 < -1 * mvfderiv (𝓡 3) g x u) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, z y)) x) := by
  obtain ⟨v, hv1, hv2⟩ := h₁
  obtain ⟨u, hu1, hu2⟩ := h₂
  intro p
  set Av := mvfderiv (𝓡 3) g x v
  set Au := mvfderiv (𝓡 3) g x u
  have hne : Av - Au ≠ 0 := by linarith
  refine ⟨((p.1 - p.2 * Au) / (Av - Au)) • v + (p.2 - (p.1 - p.2 * Au) / (Av - Au)) • u,
    (mfderiv_pair_apply hg hz _).trans (Prod.ext ?_ ?_)⟩
  · show mvfderiv (𝓡 3) g x _ = p.1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · show mvfderiv (𝓡 3) z x _ = p.2
    rw [map_add, map_smul, map_smul, hv1, hu1, smul_eq_mul, smul_eq_mul]
    ring

/-- The height of the exterior in the tube rises with the radius. -/
theorem hasFDerivAt_exteriorHeight (w : ℂ) :
    HasFDerivAt (fun v : ℂ => (3 * ‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2))
      ((8 / (1 + ‖w‖ ^ 2) ^ 2) • innerSL ℝ w) w := by
  have hne : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun n : ℝ => (3 * n - 1) / (1 + n)) (4 / (1 + ‖w‖ ^ 2) ^ 2) (‖w‖ ^ 2) := by
    refine ((((hasDerivAt_id' (‖w‖ ^ 2)).const_mul 3).sub_const 1).div
      ((hasDerivAt_id' (‖w‖ ^ 2)).const_add 1) hne).congr_deriv ?_
    field_simp
    ring
  refine (h1.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S : SpanningMap K}
  {Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {W : Window K}

/-- The tube of the window is the moved tube of the spanning map, real directions at the radius of
the edge are tips, and near the ends the height moves radially as it should. -/
structure IsStartWindow (S : SpanningMap K) (Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (W : Window K) : Prop where
  tube_eq : ∀ p, W.tube p = Ψ (S.tube p)
  mem_tips : ∀ w : ℂ, 3 * ‖w‖ ^ 2 = 1 → w = (‖w‖ : ℂ) → w ∈ W.tips
  radial : ∀ s, ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 →
    deriv (fun u => tubeHeight W.tube (u, w)) s = 0 →
    fderiv ℝ (tubeHeight W.tube) (s, w) (0, Complex.I * w) = 0 →
      (tubeHeight W.tube (s, w) ∈ Icc W.top W.high →
        fderiv ℝ (tubeHeight W.tube) (s, w) (0, w) < 0) ∧
      (tubeHeight W.tube (s, w) ∈ Icc W.low W.bottom →
        0 < fderiv ℝ (tubeHeight W.tube) (s, w) (0, w))

/-- In the window the moved exterior is read in the tube: its height is a function of the radius,
its edge is the torus of radius `1 / √3`, and there its sheet is the direction. -/
theorem IsSurfaceExterior.coords_edge (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (htube : ∀ p, W.tube p = Ψ (S.tube p))
    {x : SphereThree} (hx : (E.comap Ψ.symm).height x = 0) :
    ∃ (s : ℝ) (w : ℂ), x = W.tube (Circle.exp s, w) ∧ 3 * ‖w‖ ^ 2 = 1 ∧
      (∀ v, fderiv ℝ (fun p : ℝ × ℂ => (E.comap Ψ.symm).height (W.tube (Circle.exp p.1, p.2)))
        (s, w) v = 8 / (1 + ‖w‖ ^ 2) ^ 2 * ⟪w, v.2⟫) ∧
      (φ (Ψ.symm x) = 1 → w = (‖w‖ : ℂ) ∧
        ∀ v, fderiv ℝ (fun p : ℝ × ℂ => (φ (Ψ.symm (W.tube (Circle.exp p.1, p.2)))).im)
          (s, w) v = v.2.im / ‖w‖) := by
  have hsymm : ∀ p, Ψ.symm (W.tube p) = S.tube p := fun p => by
    rw [htube, Ψ.symm_apply_apply]
  change E.height (Ψ.symm x) = 0 at hx
  obtain ⟨z, w, hw, e⟩ := hX.exists_spanningTube_of_height_nonpos hS hx.le
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  have hw1 : 3 * ‖w‖ ^ 2 = 1 := by
    rw [e, hX.height_spanningTube hS, div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · linarith
    · nlinarith [norm_nonneg w]
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  refine ⟨s, w, by rw [htube, ← e, Ψ.apply_symm_apply], hw1, fun v => ?_, fun h1 => ?_⟩
  · rw [show (fun p : ℝ × ℂ => (E.comap Ψ.symm).height (W.tube (Circle.exp p.1, p.2))) =
      (fun v : ℂ => (3 * ‖v‖ ^ 2 - 1) / (1 + ‖v‖ ^ 2)) ∘ Prod.snd from funext fun p => by
        show E.height (Ψ.symm _) = _
        rw [hsymm, hX.height_spanningTube hS]
        rfl,
      ((hasFDerivAt_exteriorHeight w).comp (s, w) hasFDerivAt_snd).fderiv]
    simp
  · have hside : S.tube (Circle.exp s, w) ∈ E.side :=
      (hX.mem_side_spanningTube_iff hS _ w).2 hw1.ge
    have hu : w = (‖w‖ : ℂ) := by
      rw [e, ← hA _ hside, S.angle_tube _ w hw0, div_eq_one_iff_eq (by simpa using hw0)] at h1
      exact h1
    refine ⟨hu, fun v => ?_⟩
    have hev : (fun p : ℝ × ℂ => (φ (Ψ.symm (W.tube (Circle.exp p.1, p.2)))).im) =ᶠ[𝓝 (s, w)]
        fun p => (S.angle (S.tube (Circle.exp p.1, p.2))).im := by
      have hc : Tendsto (fun p : ℝ × ℂ => S.tube (Circle.exp p.1, p.2)) (𝓝 (s, w))
          (𝓝 (S.tube (Circle.exp s, w))) :=
        (S.isOpenEmbedding.continuous.comp contMDiff_unrollTube.continuous).tendsto (s, w)
      filter_upwards [hc.eventually (hX.eventuallyEq_angle hS hA hside)] with p hp
      rw [hsymm, hp]
    rw [hev.fderiv_eq]
    conv_lhs => rw [hu]
    exact S.fderiv_im_angle_tube s (norm_pos_iff.2 hw0) v

variable {σ c a b : ℝ}

/-- On the edge some vector climbs with the sign allowed, on the rim along the sheet. -/
private theorem IsSurfaceExterior.exists_edge_vector (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (hW : IsStartWindow S Ψ W) (h : W.Allows σ a b)
    {x : SphereThree} (hx : (E.comap Ψ.symm).height x = 0) (hxI : levelHeight x ∈ Icc a b) :
    (∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) levelHeight x v = 1 ∧
      0 < σ * mvfderiv (𝓡 3) (E.comap Ψ.symm).height x v) ∧
    (φ (Ψ.symm x) = 1 → ∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) levelHeight x v = 1 ∧
      mvfderiv (𝓡 3) (fun y => (φ (Ψ.symm y)).im) x v = 0 ∧
      0 < σ * mvfderiv (𝓡 3) (E.comap Ψ.symm).height x v) := by
  obtain ⟨s, w, rfl, hw1, hdH, hdq⟩ := hX.coords_edge hS hA hW.tube_eq hx
  have hwlt : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hsq, hsub, htop, hbot⟩ := h
  have hσ : σ ≠ 0 := fun h => by simp [h] at hsq
  have hh : tubeHeight W.tube (s, w) ∈ Icc a b := hxI
  set L := fderiv ℝ (tubeHeight W.tube) (s, w)
  have hline := deriv_tubeHeight_line W.contMDiff_tube s w
  -- the height varies along the line, or is near the end that the sign allows
  have hcases : L (1, 0) ≠ 0 ∨ tubeHeight W.tube (s, w) ∈ Icc W.top W.high ∧ σ = -1 ∨
      tubeHeight W.tube (s, w) ∈ Icc W.low W.bottom ∧ σ = 1 := by
    by_cases hm : tubeHeight W.tube (s, w) ∈ Icc W.bottom W.top
    · exact .inl (W.deriv_line_ne_zero hwlt.le hm)
    rcases le_or_gt W.bottom (tubeHeight W.tube (s, w)) with h1 | h1
    · have h2 : W.top < tubeHeight W.tube (s, w) := not_le.1 fun h2 => hm ⟨h1, h2⟩
      exact .inr (.inl ⟨⟨h2.le, (hsub hh).2⟩,
        htop.resolve_left fun e => (h2.trans_le hh.2).not_ge e⟩)
    · exact .inr (.inr ⟨⟨(hsub hh).1, h1.le⟩,
        hbot.resolve_left fun e => (hh.1.trans_lt h1).not_ge e⟩)
  have hmdH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (E.comap Ψ.symm).height
      (W.tube (Circle.exp s, w)) :=
    ((E.comap Ψ.symm).isCompactSide.contMDiff _).mdifferentiableAt (by simp)
  have hmdz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) levelHeight (W.tube (Circle.exp s, w)) :=
    (PropertyR.SurgerySphere.contMDiff_sphereHeight _).mdifferentiableAt (by simp)
  have hpos : ∀ {α β : ℝ} {u : ℝ × ℂ}, ⟪w, u.2⟫ = 0 → 0 < σ * β →
      0 < σ * (8 / (1 + ‖w‖ ^ 2) ^ 2 * ⟪w, (α • u + β • ((0 : ℝ), w)).2⟫) := fun hu hβ => by
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, real_inner_smul_right, hu, mul_zero,
      zero_add, real_inner_self_eq_norm_sq]
    rw [mul_left_comm, ← mul_assoc σ]
    exact mul_pos (by positivity) (mul_pos hβ (pow_pos hn 2))
  refine ⟨?_, fun h1 => ?_⟩
  · obtain ⟨u, hu, hLu⟩ : ∃ u : ℝ × ℂ, ⟪w, u.2⟫ = 0 ∧ (L u ≠ 0 ∨ 0 < σ * L (0, w)) := by
      by_cases h0 : L (1, 0) = 0
      · refine ⟨(0, Complex.I * w), by rw [Complex.inner]; simp; ring, ?_⟩
        by_cases hI : L (0, Complex.I * w) = 0
        · obtain ⟨hr1, hr2⟩ := hW.radial s w hwlt hw0 (hline.trans h0) hI
          rcases hcases.resolve_left (not_not.2 h0) with ⟨hz, rfl⟩ | ⟨hz, rfl⟩
          · exact .inr (by linarith [hr1 hz])
          · exact .inr (by linarith [hr2 hz])
        · exact .inl hI
      · exact ⟨(1, 0), by simp, .inl h0⟩
    obtain ⟨α, β, hv, hβ⟩ := exists_combination L.toLinearMap hσ hLu
    obtain ⟨v, hv'⟩ := exists_tangent_tube W.contMDiff_tube (s, w) (α • u + β • (0, w))
    exact ⟨v, (hv' _ hmdz).trans hv, by rw [hv' _ hmdH, hdH]; exact hpos hu hβ⟩
  · obtain ⟨hu, hdq'⟩ := hdq h1
    have hLu : L (1, 0) ≠ 0 ∨ 0 < σ * L (0, w) := by
      refine or_iff_not_imp_left.2 fun h0 => ?_
      have h0' := hline.trans (not_not.1 h0)
      have ht := hW.mem_tips w hw1 hu
      rcases hcases.resolve_left h0 with ⟨hz, rfl⟩ | ⟨hz, rfl⟩
      · have := W.falling s w ht 1 (by norm_num) (by simpa using hz) (by simpa using h0')
        simp only [one_smul] at this
        linarith
      · have := W.rising s w ht 1 (by norm_num) (by simpa using hz) (by simpa using h0')
        simp only [one_smul] at this
        linarith
    obtain ⟨α, β, hv, hβ⟩ := exists_combination L.toLinearMap hσ hLu
    obtain ⟨v, hv'⟩ := exists_tangent_tube W.contMDiff_tube (s, w) (α • (1, 0) + β • (0, w))
    refine ⟨v, (hv' _ hmdz).trans hv, ?_, by rw [hv' _ hmdH, hdH]; exact hpos (by simp) hβ⟩
    have hmdq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ (Ψ.symm y)).im)
        (W.tube (Circle.exp s, w)) :=
      ((hX.isSheet.comap Ψ.symm).contMDiff_im _).mdifferentiableAt (by simp)
    rw [hv' _ hmdq, hdq']
    have him : w.im = 0 := by rw [hu]; exact Complex.ofReal_im _
    simp [him]

/-- Where the sheet is regular for the height the cuts of small width are monotone slabs. -/
theorem IsSurfaceExterior.eventually_startSlab (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (hW : IsStartWindow S Ψ W) (h : W.Allows σ a b)
    (hreg : ∀ x ∈ (E.comap Ψ.symm).sheet (φ ∘ Ψ.symm), levelHeight x ∈ Icc a b →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ (Ψ.symm y)).im, levelHeight y)) x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMonotoneSlab levelHeight ((E.comap Ψ.symm).cutHeight (φ ∘ Ψ.symm) ε) σ a b := by
  have hφ := hX.isSheet.comap Ψ.symm
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
    PropertyR.SurgerySphere.contMDiff_sphereHeight
  have hσ : σ ≠ 0 := fun e => by simpa [e] using h.1
  obtain ⟨ε₀, hε₀, hall⟩ := hφ.exists_isMonotoneSlab_cutHeight hz hσ
    (fun x hx hxI => (hX.exists_edge_vector hS hA hW h hx hxI).1)
    (fun x hx hxI => by
      by_cases h0 : (E.comap Ψ.symm).height x = 0
      · obtain ⟨v, h1, h2, h3⟩ := (hX.exists_edge_vector hS hA hW h h0 hxI).2 hx.2
        exact ⟨v, h1, h2, fun _ => h3⟩
      · obtain ⟨v, hv⟩ := hreg x hx hxI ((0 : ℝ), (1 : ℝ))
        have hp := (mfderiv_pair_apply ((hφ.contMDiff_im x).mdifferentiableAt (by simp))
          ((hz x).mdifferentiableAt (by simp)) v).symm.trans hv
        exact ⟨v, congrArg Prod.snd hp, congrArg Prod.fst hp, fun e => absurd e h0⟩)
  exact mem_of_superset (Ioc_mem_nhdsGT hε₀) hall

/-- The moved exterior meets the middle levels transversally, also on its rim. -/
theorem IsSurfaceExterior.startRegular (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (hW : IsStartWindow S Ψ W)
    (hc : c ∈ Icc W.bottom W.top) :
    (E.comap Ψ.symm).IsRegularLevel levelHeight c ∧
      ∀ x ∈ (E.comap Ψ.symm).rim (φ ∘ Ψ.symm), levelHeight x = c →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => ((E.comap Ψ.symm).height y, (φ (Ψ.symm y)).im, levelHeight y)) x) := by
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
    PropertyR.SurgerySphere.contMDiff_sphereHeight
  have hH := (E.comap Ψ.symm).isCompactSide.contMDiff
  have hallow : ∀ σ : ℝ, σ ^ 2 = 1 → W.Allows σ c c := fun σ hσ => ⟨hσ, fun y hy =>
    ⟨W.low_lt_bottom.le.trans (hc.1.trans hy.1), (hy.2.trans hc.2).trans W.top_lt_high.le⟩,
    .inl hc.2, .inl hc.1⟩
  refine ⟨⟨fun x hx => PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero fun e => ?_,
    fun x hx hxc => ?_⟩, fun x hx hxc => ?_⟩
  · have hI := W.straight.subset hc
    change x.1 3 = c at hx
    rw [hx] at e
    nlinarith [hI.1, hI.2]
  · exact surjective_pair_of_signs ((hH x).mdifferentiableAt (by simp))
      ((hz x).mdifferentiableAt (by simp))
      (hX.exists_edge_vector hS hA hW (hallow 1 (one_pow 2)) hx ⟨hxc.ge, hxc.le⟩).1
      (hX.exists_edge_vector hS hA hW (hallow (-1) neg_one_sq) hx ⟨hxc.ge, hxc.le⟩).1
  · obtain ⟨s, w, rfl, hw1, hdH, hdq⟩ := hX.coords_edge hS hA hW.tube_eq hx.1
    obtain ⟨hu, hdq'⟩ := hdq hx.2
    have hn : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
    have hL := W.deriv_line_ne_zero (s := s) (w := w) (by nlinarith)
      (by change levelHeight _ ∈ _; rw [hxc]; exact hc)
    set L := fderiv ℝ (tubeHeight W.tube) (s, w)
    rintro ⟨p₁, p₂, p₃⟩
    set k := 8 / (1 + ‖w‖ ^ 2) ^ 2 * ‖w‖ with hk'
    have hk : k ≠ 0 := by positivity
    set v₀ : ℝ × ℂ := (0, ⟨p₁ / k, p₂ * ‖w‖⟩) with hv₀
    obtain ⟨v, hv⟩ := exists_tangent_tube W.contMDiff_tube (s, w)
      (v₀ + ((p₃ - L v₀) / L (1, 0)) • ((1 : ℝ), (0 : ℂ)))
    have h1 := (hH (W.tube (Circle.exp s, w))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h2 := ((hX.isSheet.comap Ψ.symm).contMDiff_im
      (W.tube (Circle.exp s, w))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h3 := (hz (W.tube (Circle.exp s, w))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine ⟨v, (mfderiv_pair_apply h1 (h2.prodMk_space h3) v).trans (Prod.ext ?_
      ((mfderiv_pair_apply h2 h3 v).trans (Prod.ext ?_ ?_)))⟩
    · show mvfderiv (𝓡 3) (E.comap Ψ.symm).height _ v = p₁
      rw [hv _ h1, hdH]
      have hinner : ∀ u : ℂ, ⟪w, u⟫ = ‖w‖ * u.re := fun u => by
        conv_lhs => rw [hu]
        rw [Complex.inner]
        simp [mul_comm]
      simp only [hv₀, hinner, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
      rw [← mul_assoc, ← hk']
      exact mul_div_cancel₀ p₁ hk
    · show mvfderiv (𝓡 3) (fun y => (φ (Ψ.symm y)).im) _ v = p₂
      refine ((hv _ h2).trans (hdq' _)).trans ?_
      simp [hv₀, hn.ne']
    · show mvfderiv (𝓡 3) levelHeight _ v = p₃
      rw [hv _ h3]
      show L _ = p₃
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL]
      ring

/-- Beside a Morse level of the sheet in the middle the cuts of small width are monotone slabs,
of negative sign below it and of positive sign above it. -/
theorem IsSurfaceExterior.eventually_startSlab_critical (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (hW : IsStartWindow S Ψ W)
    (hc : c ∈ Icc W.bottom W.top)
    (hmorse : (E.comap Ψ.symm).IsMorseLevel (φ ∘ Ψ.symm) levelHeight c) :
    ∃ η > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMonotoneSlab levelHeight ((E.comap Ψ.symm).cutHeight (φ ∘ Ψ.symm) ε) (-1) (c - η) c ∧
      IsMonotoneSlab levelHeight ((E.comap Ψ.symm).cutHeight (φ ∘ Ψ.symm) ε) 1 c (c + η) := by
  obtain ⟨hedge, hrim⟩ := hX.startRegular hS hA hW hc
  obtain ⟨η, hη, ε₀, hε₀, hall⟩ := (hX.isSheet.comap Ψ.symm).exists_isMonotoneSlab_critical
    PropertyR.SurgerySphere.contMDiff_sphereHeight hedge hrim hmorse
  exact ⟨η, hη, mem_of_superset (Ioc_mem_nhdsGT hε₀) hall⟩

end Canon.Sutured

end
