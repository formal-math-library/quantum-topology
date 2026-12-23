import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelSteps
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleTube

/-!
# The untwisted longitudes of the model

The tube of the round circle, of a member of a chain and of a handle have longitudes which do not
link their cores: each of them shrinks to a point off its core.

## Main definitions

* `Canon.centreDisc`: the discs of the tube of the round circle.

## Main results

* `Canon.toSphereThree_tube`: the tube of the round circle in the sphere;
* `Canon.linkingNumber_centreTube`, `Canon.linkingNumber_chainTube`,
  `Canon.linkingNumber_handleTube`.
-/

noncomputable section

open Set Metric Complex Function Topology
open scoped ComplexConjugate Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- A loop which shrinks to a point off another loop does not link it. -/
private theorem linkingNumber_eq_zero_of_shrink {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : AreDisjointLoops γ δ) (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hH : Continuous (uncurry H)) (hp : ∀ u, H u 1 = H u 0) (h0 : ∀ t, H 0 t = δ t)
    (x : EuclideanSpace ℝ (Fin 3)) (h1 : ∀ t, H 1 t = x) (hne : ∀ u t s, γ s ≠ H u t) :
    linkingNumber h = 0 := by
  have h' : AreDisjointLoops γ fun _ => x :=
    ⟨h.contDiff_left, contDiff_const, h.periodic_left, fun _ => rfl,
      fun s t => h1 t ▸ hne 1 t s⟩
  rw [GridPolygon.linkingNumber_eq_of_deformation h h' hH hp h0 h1 hne]
  exact linkingNumber_eq_of_eq_intCast h' (by simp [gaussLinkingIntegral, Matrix.det_fin_three])

/-- The parameter of the first half of a deformation. -/
private def firstStage (u : ℝ) : ℝ := max 0 (min 1 (2 * u))

/-- The parameter of the second half of a deformation. -/
private def secondStage (u : ℝ) : ℝ := max 0 (min 1 (2 * u - 1))

private theorem continuous_firstStage : Continuous firstStage := by unfold firstStage; fun_prop

private theorem continuous_secondStage : Continuous secondStage := by unfold secondStage; fun_prop

private theorem firstStage_mem (u : ℝ) : firstStage u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem secondStage_mem (u : ℝ) : secondStage u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem secondStage_eq_zero_or (u : ℝ) : secondStage u = 0 ∨ firstStage u = 1 := by
  rcases le_total (2 * u) 1 with h | h
  · exact .inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
  · exact .inr (by simp [firstStage, min_eq_left h])

private theorem stages_zero : firstStage 0 = 0 ∧ secondStage 0 = 0 := by
  norm_num [firstStage, secondStage]

private theorem stages_one : firstStage 1 = 1 ∧ secondStage 1 = 1 := by
  norm_num [firstStage, secondStage]

/-- The point of the circle at the parameter `t`. -/
private def circlePoint (t : ℝ) : Circle := Circle.exp (2 * π * t)

private theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint; fun_prop

private theorem circlePoint_one : circlePoint 1 = circlePoint 0 := by simp [circlePoint]

/-! ### The round circle -/

/-- The discs of the tube of the round circle: of second coordinate `c w` in the sphere on the
unit disc. -/
def centreDisc (c : ℝ) (w : ℂ) : ℂ :=
  OpenPartialHomeomorph.univUnitBall.symm ((c : ℂ) * discSqueeze 2 w)

variable {c : ℝ}

private theorem norm_mul_discSqueeze_lt (hc : 0 < c) (hc' : 2 * c ≤ 1) (w : ℂ) :
    ‖(c : ℂ) * discSqueeze 2 w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  nlinarith [norm_discSqueeze_lt two_pos w (ε := 2)]

theorem centreDisc_eq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    centreDisc c w = ((√(1 - ‖(c : ℂ) * w‖ ^ 2))⁻¹ : ℝ) * ((c : ℂ) * w) := by
  rw [centreDisc, discSqueeze_eq_self two_pos (by simpa using hw),
    OpenPartialHomeomorph.univUnitBall_symm_apply]
  rfl

theorem centreDisc_zero : centreDisc c 0 = 0 := by
  simp [centreDisc_eq (c := c) (w := 0) (by simp)]

theorem injective_centreDisc (hc : 0 < c) (hc' : 2 * c ≤ 1) : Injective (centreDisc c) :=
  fun v w e => injective_discSqueeze two_pos (mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne')
    (OpenPartialHomeomorph.univUnitBall.symm.injOn
      (mem_ball_zero_iff.2 (norm_mul_discSqueeze_lt hc hc' v))
      (mem_ball_zero_iff.2 (norm_mul_discSqueeze_lt hc hc' w)) e))

theorem isLocalDiffeomorph_centreDisc (hc : 0 < c) (hc' : 2 * c ≤ 1) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (centreDisc c) := fun w =>
  ((isLocalDiffeomorph_discSqueeze two_pos w).comp _ _
    ((({ toEquiv := Equiv.mulLeft₀ (c : ℂ) (ofReal_ne_zero.2 hc.ne')
         contMDiff_toFun := (contDiff_const.mul contDiff_id :
           ContDiff ℝ ∞ fun v : ℂ => (c : ℂ) * v).contMDiff
         contMDiff_invFun := (contDiff_const.mul contDiff_id :
           ContDiff ℝ ∞ fun v : ℂ => (c : ℂ)⁻¹ * v).contMDiff } :
      ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)).isLocalDiffeomorph _)).comp _ _
    ⟨{ toPartialEquiv := OpenPartialHomeomorph.univUnitBall.symm.toPartialEquiv
       open_source := Metric.isOpen_ball
       open_target := isOpen_univ
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn
       contMDiffOn_invFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn },
      mem_ball_zero_iff.2 (norm_mul_discSqueeze_lt hc hc' w), fun _ _ => rfl⟩

/-- In the sphere the tube of the round circle is the standard tube. -/
theorem toSphereThree_tube (p : Circle × ℂ) :
    toSphereThree (UnknotTube.tube p) = standardTubeMap p := by
  have hd := UnknotTube.den_pos p.2
  have hz := sq_re_add_sq_im p.1
  have hn : √(1 + normSq p.2) ^ 2 = 1 + normSq p.2 :=
    Real.sq_sqrt (one_add_normSq_pos p.2).le
  have hn0 : √(1 + normSq p.2) ≠ 0 := (Real.sqrt_pos.2 (one_add_normSq_pos p.2)).ne'
  have hden : UnknotTube.den p.2 = √(1 + normSq p.2) - p.2.im := by
    rw [UnknotTube.den, Complex.normSq_eq_norm_sq]
  have hl : sqLength (UnknotTube.tube p) + 1 = 2 * √(1 + normSq p.2) / UnknotTube.den p.2 := by
    simp only [sqLength, UnknotTube.tube, UnknotTube.tubeMap, UnknotTube.point,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp
    rw [hden] at hd ⊢
    rw [normSq_apply] at hn ⊢
    linear_combination hz - hn
  refine SphereThree.ext_coord ?_ ?_ <;> apply Complex.ext <;>
    simp only [SphereThree.firstCoord, SphereThree.secondCoord, toSphereThree, standardTubeMap,
      SphereThree.mk', hl, Matrix.cons_val]
  all_goals try rw [show sqLength (UnknotTube.tube p) =
    2 * √(1 + normSq p.2) / UnknotTube.den p.2 - 1 by linarith]
  all_goals try simp only [UnknotTube.tube, UnknotTube.tubeMap, UnknotTube.point,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  all_goals try (field_simp; done)
  · rw [hden]
    rw [hden] at hd
    field_simp
    ring

/-- The longitude of the tube of the round circle does not link it. -/
theorem linkingNumber_centreTube (hc : 0 < c) (hc' : 2 * c ≤ 1)
    (h : AreDisjointLoops (fun t => UnknotTube.tube (Link.tubeCover (t, centreDisc c 0)))
      (fun t => UnknotTube.tube (Link.tubeCover (t, centreDisc c 1)))) :
    linkingNumber h = 0 := by
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 < m ∧ centreDisc c 1 = (m : ℂ) := by
    have h1 : ‖(c : ℂ) * 1‖ = c := by simp [abs_of_pos hc]
    refine ⟨(√(1 - c ^ 2))⁻¹ * c, mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by nlinarith))) hc, ?_⟩
    rw [centreDisc_eq (by simp), h1]
    push_cast
    ring
  simp only [centreDisc_zero, hm', ← CircleSurgery.circleTube_zero_eq_tube] at h ⊢
  obtain ⟨h', hl⟩ := CircleSurgery.linkingNumber_circleTube (f := 0) (.inl rfl)
  have hγ : (fun t => CircleSurgery.circleTube 0 (t, 0)) = HopfPair.horizontalCircle :=
    funext fun t => by rw [CircleSurgery.circleTube_zero, CircleSurgery.curve_unlink_one]
  rw [← hγ] at h'
  refine (GridPolygon.linkingNumber_eq_of_deformation h h'
    (H := fun u t => CircleSurgery.circleTube 0
      (t, (((1 - firstStage u) * m + firstStage u : ℝ) : ℂ)))
    ?_ (fun u => ?_) (fun t => by simp [stages_zero.1]) (fun t => by simp [stages_one.1])
    fun u t s e => ?_).trans ?_
  · exact (CircleSurgery.contDiff_circleTube 0).continuous.comp (continuous_snd.prodMk
      (continuous_ofReal.comp
        (((continuous_const.sub (continuous_firstStage.comp continuous_fst)).mul
        continuous_const).add (continuous_firstStage.comp continuous_fst))))
  · exact (CircleSurgery.circleTube_eq_iff 0 _ _).2 ⟨rfl, -1, by norm_num⟩
  · have h0 := ((CircleSurgery.circleTube_eq_iff 0 _ _).1 e).1
    obtain ⟨hs, hs'⟩ := firstStage_mem u
    have : 0 < (1 - firstStage u) * m + firstStage u := by
      rcases eq_or_lt_of_le hs' with e1 | e1
      · rw [e1]; norm_num
      · nlinarith
    exact this.ne (ofReal_eq_zero.1 h0.symm).symm
  · convert hl using 2

/-! ### Chains -/

/-- The chart of the exterior is continuous off the axis, the rim of the disc included. -/
private theorem continuousOn_exteriorChart :
    ContinuousOn exteriorChart {p : Circle × ℂ | p.2 ≠ 0} := by
  have hh : Continuous fun p : Circle × ℂ => fibreHeight p.2 := by unfold fibreHeight; fun_prop
  have hz : Continuous fun p : Circle × ℂ => (p.1 : ℂ) := by fun_prop
  have hpos : ∀ p ∈ {p : Circle × ℂ | p.2 ≠ 0}, 1 - fibreHeight p.2 * (p.1 : ℂ).re ≠ 0 := by
    intro p hp
    rcases lt_or_ge ‖p.2‖ 1 with h | h
    · exact (one_sub_fibreHeight_mul_pos ⟨hp, h⟩).ne'
    · rw [fibreHeight, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
      norm_num
  refine ((continuous_const.sub (hh.mul (continuous_re.comp hz))).continuousOn.inv₀ hpos).smul ?_
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
  fin_cases i <;> simp <;> fun_prop

variable {ι : Type*} {y : ι → ℂ} {ρ : ℝ}

/-- The longitude of the core of a block does not link it. -/
private theorem linkingNumber_coreTube (hy : IsBlockPlacing y ρ) (i : ι)
    (h : AreDisjointLoops (fun t => exteriorChart (circlePoint t, y i))
      (fun t => exteriorChart (circlePoint t, y i + ρ / 8))) :
    linkingNumber h = 0 := by
  have hy0 : y i ≠ 0 := fun e => hy.ne_zero i (e ▸ mem_closedBall_self (by linarith [hy.pos]))
  set R := ‖y i‖ with hR
  have hR0 : 0 < R := norm_pos_iff.2 hy0
  have hdir : cexp ((y i).arg * I) * R = y i := by
    rw [mul_comm]; exact norm_mul_exp_arg_mul_I _
  have hR1 : R + ρ / 8 < 1 := by
    have hm : y i + ρ * (cexp ((y i).arg * I) / 8) ∈ ball 0 1 :=
      hy.subset_ball i (hy.mem_closedBall i (by
        rw [norm_div, norm_exp_ofReal_mul_I, Complex.norm_ofNat]; norm_num))
    rw [mem_ball_zero_iff] at hm
    rwa [show y i + ρ * (cexp ((y i).arg * I) / 8) = cexp ((y i).arg * I) * ((R + ρ / 8 : ℝ) : ℂ) by
      push_cast; linear_combination -hdir, norm_mul, norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.pos])] at hm
  let a : ℝ → ℝ := fun u => ρ / 8 + secondStage u * (1 - R - ρ / 8)
  let w : ℝ → ℂ := fun u => y i + (a u : ℂ) * cexp (((firstStage u * (y i).arg : ℝ) : ℂ) * I)
  have ha : ∀ u, 0 < a u := fun u => by
    show 0 < ρ / 8 + secondStage u * (1 - R - ρ / 8)
    exact add_pos_of_pos_of_nonneg (by linarith [hy.pos])
      (mul_nonneg (secondStage_mem u).1 (by linarith))
  have hw : ∀ u, w u ≠ 0 ∧ ‖w u‖ ≤ 1 := fun u => by
    rcases secondStage_eq_zero_or u with hs | hs
    · have hm : w u ∈ closedBall (y i) (2 * ρ) := by
        rw [mem_closedBall_iff_norm]
        simp only [w, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real]
        simp [a, hs, abs_of_pos hy.pos]
        linarith [hy.pos]
      exact ⟨fun e => hy.ne_zero i (e ▸ hm), (mem_ball_zero_iff.1 (hy.subset_ball i hm)).le⟩
    · have e : w u = cexp ((y i).arg * I) * ((R + a u : ℝ) : ℂ) := by
        simp only [w, hs, one_mul]; push_cast; linear_combination -hdir
      refine ⟨e ▸ mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 (by linarith [ha u])), ?_⟩
      rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ha u])]
      have := secondStage_mem u
      simp only [a]
      nlinarith [mul_le_of_le_one_left (show 0 ≤ 1 - R - ρ / 8 by linarith) this.2]
  have hwy : ∀ u, w u ≠ y i := fun u e => by
    simp [w, (ha u).ne'] at e
  refine linkingNumber_eq_zero_of_shrink h (fun u t => exteriorChart (circlePoint t, w u)) ?_
    (fun u => by simp only [circlePoint_one]) (fun t => ?_) (exteriorChart (1, w 1)) (fun t => ?_)
    fun u t s e => ?_
  · refine continuousOn_exteriorChart.comp_continuous
      ((continuous_circlePoint.comp continuous_snd).prodMk ?_) fun p => (hw p.1).1
    refine continuous_const.add ((continuous_ofReal.comp ?_).mul (continuous_exp.comp
      ((continuous_ofReal.comp ?_).mul continuous_const)))
    · exact continuous_const.add ((continuous_secondStage.comp continuous_fst).mul continuous_const)
    · exact (continuous_firstStage.comp continuous_fst).mul continuous_const
  · simp [w, a, stages_zero]
  · have h1 : ‖w 1‖ = 1 := by
      have e : w 1 = cexp ((y i).arg * I) * ((1 : ℝ) : ℂ) := by
        simp [w, a, stages_one]; linear_combination -hdir
      simp [e, norm_exp_ofReal_mul_I]
    simp [exteriorChart, fibreHeight, h1]
  · rcases (hw u).2.lt_or_eq with hlt | heq
    · exact hwy u (congrArg Prod.snd (injOn_exteriorChart
        (by simpa using hy.mem_chartDomain i (circlePoint s) (x := 0) (by norm_num))
        ⟨(hw u).1, hlt⟩ e)).symm
    · have h1 :
          SphereThree.firstCoord (toSphereThree (exteriorChart (circlePoint t, w u))) = w u := by
        have hn : (w u).re ^ 2 + (w u).im ^ 2 = 1 := by
          have := congrArg (· ^ 2) heq
          simp only [Complex.sq_norm, normSq_apply, one_pow] at this
          linear_combination this
        apply Complex.ext <;>
          simp [SphereThree.firstCoord, toSphereThree, SphereThree.mk', exteriorChart, fibreHeight,
            heq, sqLength, hn] <;> ring
      have h2 : SphereThree.firstCoord (toSphereThree (exteriorChart (circlePoint s, y i))) = y i :=
        firstCoord_exteriorChart (by
          simpa using hy.mem_chartDomain i (circlePoint s) (x := 0) (by norm_num))
      exact hwy u (h1.symm.trans ((congrArg (fun x => SphereThree.firstCoord (toSphereThree x))
        e.symm).trans h2))

/-- The squeezes do nothing inside the open solid torus. -/
theorem iterate_meridianTube_squeezeTorus (k : ℕ) {q : Circle × ℂ} (hq : ‖q.2‖ < 1) :
    (meridianTube ∘ squeezeTorus)^[k] q = meridianTube^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, comp_apply,
      squeezeTorus_of_le (norm_meridianTube_iterate_snd_lt k hq).le]

/-- The longitude of a member of a chain in a block does not link it. -/
theorem linkingNumber_chainTube (hy : IsBlockPlacing y ρ) (i : ι) (k : ℕ)
    (h : AreDisjointLoops
      (fun t => blockTube (y i) ρ (chainTube k (squeezeTorus (Link.tubeCover (t, 0)))))
      (fun t => blockTube (y i) ρ (chainTube k (squeezeTorus (Link.tubeCover (t, 1)))))) :
    linkingNumber h = 0 := by
  have hs : ∀ (x : ℂ), ‖x‖ ≤ 1 → ∀ t : ℝ,
      squeezeTorus (Link.tubeCover (t, x)) = (circlePoint t, x) :=
    fun x hx t => squeezeTorus_of_le hx
  simp only [hs 0 (by simp), hs 1 (by simp)] at h ⊢
  cases k with
  | zero =>
    simp only [chainTube, iterate_zero, id_comp, coreTube, blockTube, zero_div, mul_zero, add_zero,
      mul_one_div] at h ⊢
    exact linkingNumber_coreTube hy i h
  | succ k =>
    set Ψ := (blockTube (y i) ρ ∘ squeezeTorus) ∘ (meridianTube ∘ squeezeTorus)^[k] with hΨ
    have hΨc : Continuous Ψ :=
      (hy.isLocalDiffeomorph_blockTube_squeezeTorus i).contMDiff.continuous.comp
        (isLocalDiffeomorph_meridianTube_squeezeTorus.contMDiff.continuous.iterate k)
    have hΨi : Injective Ψ := (hy.injective_blockTube_squeezeTorus i).comp
      (injective_meridianTube_squeezeTorus.iterate k)
    have hd : ∀ (t : ℝ) (x : ℝ), 0 ≤ x → x ≤ 1 →
        blockTube (y i) ρ (chainTube (k + 1) (circlePoint t, (x : ℂ))) =
          Ψ (1, ((1 / 2 + x / 64 : ℝ) : ℂ) * circlePoint t) := fun t x hx hx' => by
      have e : meridianTube (coreTube (circlePoint t, (x : ℂ))) =
          (1, ((1 / 2 + x / 64 : ℝ) : ℂ) * circlePoint t) := by
        have e' : (1 / 2 : ℂ) + conj ((x : ℂ) / 8) / 8 = ((1 / 2 + x / 64 : ℝ) : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]; push_cast; ring
        have h0 : 0 ≤ 1 / 2 + x / 64 := by linarith
        simp only [meridianTube, coreTube, exchangeCircles, e', Complex.arg_ofReal_of_nonneg h0,
          Complex.norm_real, Real.norm_of_nonneg h0, Circle.exp_zero]
      have hn : ‖((1 : Circle), ((1 / 2 + x / 64 : ℝ) : ℂ) * circlePoint t).2‖ < 1 := by
        simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [hΨ, comp_apply, comp_apply, iterate_meridianTube_squeezeTorus k hn,
        squeezeTorus_of_le (norm_meridianTube_iterate_snd_lt k hn).le]
      simp only [chainTube, comp_apply, iterate_succ_apply, e]
    refine linkingNumber_eq_zero_of_shrink h (fun u t => Ψ (Circle.exp (firstStage u),
      ((33 / 64 * (1 - secondStage u) : ℝ) : ℂ) * circlePoint t)) ?_
      (fun u => by simp only [circlePoint_one]) (fun t => ?_) (Ψ (Circle.exp 1, 0)) (fun t => ?_)
      fun u t s e => ?_
    · refine hΨc.comp
        ((Circle.exp.continuous.comp (continuous_firstStage.comp continuous_fst)).prodMk
        ((continuous_ofReal.comp ?_).mul (continuous_subtype_val.comp
          (continuous_circlePoint.comp continuous_snd))))
      exact continuous_const.mul (continuous_const.sub (continuous_secondStage.comp continuous_fst))
    · rw [← ofReal_one, hd t 1 zero_le_one le_rfl]
      norm_num [stages_zero]
    · simp [stages_one]
    · rw [← ofReal_zero, hd s 0 le_rfl zero_le_one] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hΨi e)
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e1.symm
      obtain ⟨hf, hf'⟩ := firstStage_mem u
      have hm0 : (m : ℝ) = 0 := by
        have h1 : -1 < (m : ℝ) := by nlinarith [Real.two_le_pi]
        have h2 : (m : ℝ) < 1 := by nlinarith [Real.two_le_pi]
        have : m = 0 := by
          have : (-1 : ℤ) < m := by exact_mod_cast h1
          have : m < 1 := by exact_mod_cast h2
          omega
        exact_mod_cast this
      rw [hm0, zero_mul] at hm
      have hs2 := (secondStage_eq_zero_or u).resolve_right (by rw [hm]; exact zero_ne_one)
      have := congrArg norm e2
      simp [hs2, Circle.norm_coe] at this
      norm_num at this

/-! ### Handles -/

/-- The longitude of a handle in a block does not link it. -/
theorem linkingNumber_handleTube (hy : IsBlockPlacing y ρ) (i : ι) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1 / 20) (a : Fin 2)
    (h : AreDisjointLoops
      (fun t => blockTube (y i) ρ
        (SeifertHandle.handleTube r a (squeezeTorus (Link.tubeCover (t, 0)))))
      (fun t => blockTube (y i) ρ
        (SeifertHandle.handleTube r a (squeezeTorus (Link.tubeCover (t, 1)))))) :
    linkingNumber h = 0 := by
  have hs : ∀ (x : ℂ), ‖x‖ ≤ 1 → ∀ t : ℝ,
      squeezeTorus (Link.tubeCover (t, x)) = (circlePoint t, x) :=
    fun x hx t => squeezeTorus_of_le hx
  simp only [hs 0 (by simp), hs 1 (by simp), SeifertHandle.handleTube, mul_zero, mul_one] at h ⊢
  set Ψ := blockTube (y i) ρ ∘ squeezeTorus with hΨ
  let w : ℝ → ℂ := fun u => ⟨r - secondStage u * (1 + r), r * firstStage u⟩
  have hw : ∀ u, ‖w u‖ ≤ 1 + r := fun u => by
    obtain ⟨h1, h1'⟩ := firstStage_mem u
    obtain ⟨h2, h2'⟩ := secondStage_mem u
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [show (w u).im = r * firstStage u from rfl, abs_of_nonneg (mul_nonneg hr.le h1),
      show (w u).re = r - secondStage u * (1 + r) from rfl]
    rcases secondStage_eq_zero_or u with e | e
    · rw [e, zero_mul, sub_zero, abs_of_pos hr]
      nlinarith
    · rw [e, mul_one]
      have : |r - secondStage u * (1 + r)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      linarith
  have hsq : ∀ (z : Circle) (x : ℂ), ‖x‖ ≤ 1 + r →
      ‖(SeifertHandle.placing (SeifertHandle.tube a (z, x))).2‖ ≤ 1 := fun z x hx => by
    rw [SeifertHandle.placing_apply, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [SeifertHandle.norm_tube_fst_le a (z, x)]
  have hP : ∀ (z : Circle) (x : ℂ), ‖x‖ ≤ 1 + r →
      blockTube (y i) ρ (SeifertHandle.placing (SeifertHandle.tube a (z, x))) =
        Ψ (SeifertHandle.placing (SeifertHandle.tube a (z, x))) := fun z x hx => by
    rw [hΨ, comp_apply, squeezeTorus_of_le (hsq z x hx)]
  have hend : ∀ z : Circle, SeifertHandle.tube a (z, w 1) = SeifertHandle.tube a (1, w 1) := by
    intro z
    have h1 : w 1 = ⟨-1, r⟩ := by apply Complex.ext <;> simp [w, stages_one]
    rw [h1]
    fin_cases a <;> simp [SeifertHandle.tube, SeifertHandle.firstTube, SeifertHandle.exchange]
  refine linkingNumber_eq_zero_of_shrink h
    (fun u t => Ψ (SeifertHandle.placing (SeifertHandle.tube a (circlePoint t, w u)))) ?_
    (fun u => by simp only [circlePoint_one]) (fun t => ?_)
    (Ψ (SeifertHandle.placing (SeifertHandle.tube a (1, w 1)))) (fun t => by simp only [hend])
    fun u t s e => ?_
  · refine (hy.isLocalDiffeomorph_blockTube_squeezeTorus i).contMDiff.continuous.comp
      (SeifertHandle.placing.continuous.comp ((SeifertHandle.continuous_tube a).comp
        ((continuous_circlePoint.comp continuous_snd).prodMk ?_)))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.sub
        ((continuous_secondStage.comp continuous_fst).mul continuous_const)).prodMk
        (continuous_const.mul (continuous_firstStage.comp continuous_fst)))
  · have h0 : w 0 = (r : ℂ) := by apply Complex.ext <;> simp [w, stages_zero]
    simp only [h0]
    exact (hP _ _ (h0 ▸ hw 0)).symm
  · rw [hP _ _ (by simp; linarith)] at e
    have e' := SeifertHandle.placing.injective (hy.injective_blockTube_squeezeTorus i e)
    have e0 : SeifertHandle.firstTube (circlePoint s, 0) =
        SeifertHandle.firstTube (circlePoint t, w u) := by
      fin_cases a
      · exact e'
      · simpa [SeifertHandle.tube, SeifertHandle.exchange_exchange] using
          congrArg SeifertHandle.exchange e'
    have him : r * firstStage u = 0 := by
      have := congrArg (fun p : ℂ × Circle => p.1.im) e0
      simpa [SeifertHandle.firstTube, w] using this.symm
    have h1 : firstStage u = 0 := (mul_eq_zero.1 him).resolve_left hr.ne'
    have h2 : secondStage u = 0 :=
      (secondStage_eq_zero_or u).resolve_right (by rw [h1]; exact zero_ne_one)
    have hwu : w u = (r : ℂ) := by apply Complex.ext <;> simp [w, h1, h2]
    rw [hwu] at e0
    have := SeifertHandle.injOn_tube 0 (x₁ := (circlePoint s, 0)) (x₂ := (circlePoint t, (r : ℂ)))
      ⟨mem_univ _, by simp⟩ ⟨mem_univ _, by simp [abs_of_pos hr]; linarith⟩ e0
    exact hr.ne' (ofReal_eq_zero.1 (congrArg Prod.snd this).symm)

end Canon

end
