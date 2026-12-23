import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.EndStraightening

/-!
# A structure with an exact end

At the end of a path of positive pairs the developing map is changed high in the cusp and its
translates to the straightened one: the result is a developing pair of the figure-eight group
which is the bent and sheared model above some height.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndPath.exists_developedEnd`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt LatticeCusp DeformedEnd
open scoped QuadraticAlgebra

/-- A point of small depth has a translate high in the cusp. -/
theorem exists_smul_mem_cuspSet {x : UpperHalfSpace3} (hx : depth x < sliceBound) :
    ∃ γ : figureEightGroup, γ • x ∈ cuspSet := by
  obtain ⟨⟨δ, i⟩, u, hu, hxu⟩ := exists_mem_tile x
  simp only at hxu
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin 4)) u
  have hd : depth x = 1 - u a := by rw [← hxu, depth_eq δ i hu, ha]
  refine ⟨cornerWord groupPairing i a * δ⁻¹, ?_, by rw [depth_smul]; exact hx⟩
  rw [mul_smul, ← hxu, inv_smul_smul]
  exact lt_height_cornerWord_smul zero_le_two i a hu (by
    rw [sliceBound] at hx
    norm_num
    linarith)

namespace IsEndPath

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ} (hQ : IsEndPath Q u w)
include hQ

/-- A path of positive pairs from the regular one gives at parameter one a developing pair which
high in the cusp is a bent and sheared model, the longitude's shift `T` having `u T = w`. -/
theorem exists_developedEnd :
    ∃ (D : HyperbolicDevelopingPair figureEightGroup) (k : SL(2, ℂ)) (T : ℂ) (H₀ : ℝ),
      T.im ≠ 0 ∧ u 1 * T = w 1 ∧ ∀ p : UpperHalfSpace3, H₀ < p.height →
        D.developingMap p = k • endModel (toComplex longitude) T (u 1) p := by
  obtain ⟨K, T, hK⟩ := hQ.exists_endCoordinate
  obtain ⟨Ψ, H₀, hΨc, hΨinj, hΨshift, hΨlow, hΨhigh⟩ := hK.exists_straightening hQ
  set P := Q 1 with hPdef
  have hpos : P.IsPositive := hQ.isPositive 1
  have hP : P.IsRiley := hpos.toIsRiley
  set c := endScale (u 1) with hcdef
  have hc0 : c ≠ 0 := hQ.endScale_ne_zero 1
  have hu0 : u 1 ≠ 0 := fun h => hQ.length_ne_zero 1 one_pos (by rw [h, Complex.exp_zero])
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have ha0 : a ≠ 0 := fun h => hc0 (by rw [← ha, h]; simp)
  set A := dilationMatrix (Units.mk0 a ha0) with hAdef
  have hA : ∀ y : UpperHalfSpace3, (A • y).base = c * y.base ∧ (A • y).height = ‖c‖ * y.height :=
    fun y => by
      rw [hAdef, dilationMatrix_smul_base, dilationMatrix_smul_height, Units.val_mk0,
        Complex.normSq_eq_norm_sq, ← norm_pow, ha]
      exact ⟨rfl, rfl⟩
  -- the two translations are bent translations in the scaled coordinates
  have hgen : ∀ (g : SL(2, ℂ)) (b : ℂ), g 1 0 = 0 → g 0 0 ^ 2 = Complex.exp (u 1 * b) →
      (∀ y : UpperHalfSpace3, P.endFactor (g • y).base = g 0 0 ^ 2 * P.endFactor y.base) →
      toIsometryEquiv g = toIsometryEquiv A⁻¹ * bendIso (u 1) b * (toIsometryEquiv A⁻¹)⁻¹ := by
    intro g b h10 hsq hfac
    refine IsometryEquiv.ext fun y => ?_
    rw [← map_inv, inv_inv]
    show g • y = A⁻¹ • bendIso (u 1) b (A • y)
    rw [eq_inv_smul_iff]
    obtain ⟨h1, h2⟩ := bendIso_apply (u 1) b (A • y)
    have hF : ∀ z, P.endFactor z = 1 + u 1 * (c * z) := fun z => by
      rw [endFactor, ← mul_assoc, hcdef, mul_endScale, hQ.eigen_eq, ← Complex.exp_neg, neg_div]
    refine UpperHalfSpace3.ext ?_ ?_
    · rw [h1, (hA _).1, (hA _).1]
      refine mul_left_cancel₀ hu0 ?_
      have hy := hfac y
      rw [hF, hF, hsq] at hy
      rw [mul_add (u 1) (Complex.exp _ * _), mul_bendBase]
      linear_combination hy
    · rw [h2, (hA _).2, (hA _).2, height_smul_of_sq_eq_exp h10 hsq]
      ring
  -- the representation on all cusp shifts
  have hhol : ∀ n j : ℤ, P.holonomy (toGroup (cuspShift n j)) =
      toIsometryEquiv A⁻¹ * bendIso (u 1) (n * 1 + j * T 1) * (toIsometryEquiv A⁻¹)⁻¹ := by
    obtain ⟨hm, hl⟩ := hP.holonomy_meridian_longitude
    let F : Multiplicative (ℤ × ℤ) →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
      MonoidHom.mk' (fun x => P.holonomy (toGroup (cuspShift x.toAdd.1 x.toAdd.2))) fun x y => by
        rw [← map_mul, ← map_mul, ← cuspShift_add]; rfl
    let F' : Multiplicative (ℤ × ℤ) →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
      MonoidHom.mk' (fun x => toIsometryEquiv A⁻¹ *
        bendIso (u 1) ((x.toAdd.1 : ℂ) * 1 + x.toAdd.2 * T 1) * (toIsometryEquiv A⁻¹)⁻¹)
      fun x y => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add, add_mul]
          rw [add_add_add_comm, bendIso_add]
          group
    have e1 : F (.ofAdd (1, 0)) = F' (.ofAdd (1, 0)) := by
      simp only [F, F', MonoidHom.mk'_apply, toAdd_ofAdd, Int.cast_one, Int.cast_zero, mul_one,
        zero_mul, add_zero]
      rw [hm]
      refine hgen _ 1 (by simp [hP.coe_meridianMatrix]) ?_ fun y => ?_
      · rw [hP.coe_meridianMatrix, hQ.eigen_eq, mul_one]
        simp [← Complex.exp_nat_mul]
        ring_nf
      · rw [(hP.endFactor_smul y).1]
        simp [hP.coe_meridianMatrix]
    have e2 : F (.ofAdd (0, 1)) = F' (.ofAdd (0, 1)) := by
      simp only [F, F', MonoidHom.mk'_apply, toAdd_ofAdd, Int.cast_one, Int.cast_zero, zero_mul,
        zero_add, one_mul]
      rw [hl]
      exact hgen _ _ hP.longitudeLift_triangular.1
        (by rw [hK.mul_modulus 1]; exact hQ.longitude_sq 1) fun y => (hP.endFactor_smul y).2
    intro n j
    have hx : Multiplicative.ofAdd ((n, j) : ℤ × ℤ) =
        Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ n *
          Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ j := by
      apply Multiplicative.toAdd.injective
      simp
    have h : F (.ofAdd (n, j)) = F' (.ofAdd (n, j)) := by
      rw [hx, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, e1, e2]
    exact h
  -- the straightened map high in the cusp
  set G : UpperHalfSpace3 → UpperHalfSpace3 := fun p => A⁻¹ • bend (u 1) (Ψ p) with hGdef
  have hGshift : ∀ p ∈ cuspSet, ∀ n j : ℤ, G (toGroup (cuspShift n j) • p) =
      P.holonomy (toGroup (cuspShift n j)) (G p) := fun p hp n j => by
    simp only [hGdef, hΨshift p hp n j, hhol]
    rw [bend_add (u 1) _ (Ψ p) _ (translationMatrix_smul_base (p := Ψ p) _)
      (translationMatrix_smul_height (p := Ψ p) _),
      IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← map_inv, inv_inv]
    show A⁻¹ • _ = A⁻¹ • bendIso _ _ (A • A⁻¹ • _)
    rw [smul_inv_smul]
  classical
  let dev : UpperHalfSpace3 → UpperHalfSpace3 := fun x =>
    if h : depth x < sliceBound then
      P.holonomy (exists_smul_mem_cuspSet h).choose⁻¹ (G ((exists_smul_mem_cuspSet h).choose • x))
    else P.developing x
  have hwell : ∀ {x} {γ : figureEightGroup}, γ • x ∈ cuspSet →
      dev x = P.holonomy γ⁻¹ (G (γ • x)) := by
    intro x γ hγ
    have h : depth x < sliceBound := by rw [← depth_smul γ]; exact hγ.2
    simp only [dev, dif_pos h]
    set δ := (exists_smul_mem_cuspSet h).choose
    have hδ : δ • x ∈ cuspSet := (exists_smul_mem_cuspSet h).choose_spec
    obtain ⟨n, j, hnj⟩ := eq_cuspShift_of_height (γ := δ * γ⁻¹) (one_lt_two.trans hγ.1)
      (by rw [mul_smul, inv_smul_smul]; exact one_lt_two.trans hδ.1)
    have hδx : δ • x = toGroup (cuspShift n j) • γ • x := by
      rw [← hnj, mul_smul, inv_smul_smul]
    rw [hδx, hGshift _ hγ, ← hnj, ← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel_left]
  have hlow : ∀ x, 3 * sliceBound / 4 < depth x → dev x = P.developing x := by
    intro x hx
    by_cases h : depth x < sliceBound
    · obtain ⟨γ, hγ⟩ := exists_smul_mem_cuspSet h
      obtain ⟨h1, h2⟩ := hΨlow _ hγ (by rwa [depth_smul])
      have hG : G (γ • x) = P.developing (γ • x) := by
        rw [hGdef]
        refine inv_smul_eq_iff.2 (UpperHalfSpace3.ext ?_ ?_)
        · rw [h1, (hA _).1]
        · rw [h2, (hA _).2]
      rw [hwell hγ, hG, ← developing_smul hP, inv_smul_smul]
    · simp only [dev, dif_neg h]
  have hequiv : ∀ (γ : figureEightGroup) (x : UpperHalfSpace3),
      dev (γ • x) = P.holonomy γ (dev x) := by
    intro γ x
    by_cases h : depth x < sliceBound
    · obtain ⟨δ, hδ⟩ := exists_smul_mem_cuspSet h
      rw [hwell hδ, hwell (γ := δ * γ⁻¹) (by rwa [mul_smul, inv_smul_smul]), mul_smul,
        inv_smul_smul, _root_.mul_inv_rev, inv_inv, map_mul]
      rfl
    · simp only [dev, dif_neg h, depth_smul, developing_smul hP]
  -- near each point the map is one of the two local models
  have hlocal : ∀ x, ∃ N ∈ 𝓝 x, ContinuousAt dev x ∧ InjOn dev N := by
    intro x
    by_cases h : depth x < sliceBound
    · obtain ⟨γ, hγ⟩ := exists_smul_mem_cuspSet h
      have hγc : Continuous fun y : UpperHalfSpace3 => γ • y := continuous_const_smul γ
      have hnhd : (fun y => γ • y) ⁻¹' cuspSet ∈ 𝓝 x := (isOpen_cuspSet.preimage hγc).mem_nhds hγ
      have hΨat : ContinuousAt (fun y => Ψ (γ • y)) x :=
        ContinuousAt.comp (g := Ψ) (hΨc.continuousAt (isOpen_cuspSet.mem_nhds hγ)) hγc.continuousAt
      obtain ⟨W, hW, hWinj⟩ : ∃ W ∈ 𝓝 (Ψ (γ • x)), InjOn (bend (u 1)) W := by
        obtain ⟨W, hWo, hxW, hWinj⟩ :=
          (isLocalHomeomorph_bend (u 1)).isLocallyInjective (Ψ (γ • x))
        exact ⟨W, hWo.mem_nhds hxW, hWinj⟩
      refine ⟨(fun y => γ • y) ⁻¹' cuspSet ∩ (fun y => Ψ (γ • y)) ⁻¹' W,
        Filter.inter_mem hnhd (hΨat hW), ?_, ?_⟩
      · have hcomp : ContinuousAt (fun y => P.holonomy γ⁻¹ (A⁻¹ • bend (u 1) (Ψ (γ • y)))) x :=
          (P.holonomy γ⁻¹).continuous.continuousAt.comp
            ((continuous_const_smul A⁻¹).continuousAt.comp
              ((isLocalHomeomorph_bend (u 1)).continuous.continuousAt.comp hΨat))
        refine hcomp.congr ?_
        filter_upwards [hnhd] with y hy using (hwell hy).symm
      · rintro y ⟨hy, hyW⟩ z ⟨hz, hzW⟩ hyz
        rw [hwell hy, hwell hz] at hyz
        exact MulAction.injective γ (hΨinj hy hz
          (hWinj hyW hzW (MulAction.injective A⁻¹ ((P.holonomy γ⁻¹).injective hyz))))
    · have hnhd : {y | 3 * sliceBound / 4 < depth y} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_depth).mem_nhds (by
          show 3 * sliceBound / 4 < depth x
          rw [sliceBound] at h ⊢
          linarith [not_lt.1 h])
      obtain ⟨W, hWo, hxW, hWinj⟩ := hpos.isLocalHomeomorph_developing.isLocallyInjective x
      refine ⟨_ ∩ W, Filter.inter_mem hnhd (hWo.mem_nhds hxW), ?_, fun y hy z hz hyz =>
        hWinj hy.2 hz.2 (by rwa [hlow y hy.1, hlow z hz.1] at hyz)⟩
      refine hpos.isLocalHomeomorph_developing.continuous.continuousAt.congr ?_
      filter_upwards [hnhd] with y hy using (hlow y hy).symm
  have hcont : Continuous dev := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨-, -, hc, -⟩ := hlocal x
    exact hc
  have hloc : IsLocalHomeomorph dev :=
    isLocalHomeomorph_of_locallyInjective isOpenEmbedding_toEuclidean isOpenEmbedding_toEuclidean
      hcont fun x => by
        obtain ⟨N, hN, -, hi⟩ := hlocal x
        exact ⟨N, hN, hi⟩
  refine ⟨⟨dev, P.holonomy, isUniformizingGroup_figureEightGroup, hloc, hequiv⟩, A⁻¹, T 1, H₀,
    hK.im_modulus_ne_zero hQ 1, hK.mul_modulus 1, fun p hp => ?_⟩
  obtain ⟨hmem, hΨp⟩ := hΨhigh p hp
  show dev p = _
  rw [hwell (γ := 1) (by rwa [one_smul]), inv_one, map_one, one_smul, endModel, ← hΨp]
  rfl

end IsEndPath

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
