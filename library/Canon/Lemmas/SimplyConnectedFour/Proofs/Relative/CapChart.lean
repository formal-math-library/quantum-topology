/-
A four-ball capping every filling of the three-sphere inside a chart.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundBalls
import Canon.Lemmas.Bordism.BentCylinderLoop
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Duality
import Canon.Lemmas.HandleCalculus.StandardBall

/-!
# A cap lying in a chart

The standard ball, its collar made radial, caps every filling of the three-sphere in such a way
that in the closed gluing it is the closed unit ball of a chart, with one parametrisation for all
fillings.  Each piece of a gluing is a domain of it.

## Main results

* `SimplyConnectedFour.exists_capChart`: the cap and its charts.
* `SimplyConnectedFour.isDomain_glueInl`: the first piece of a gluing is a domain.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology
open BordismB (IsDomain glue glueInl glueInr bicollar)
open HandleCalculus.Wall (H₂)
open scoped Manifold ContDiff

noncomputable section

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.empty 3

/-- The three-sphere as a closed oriented manifold. -/
private abbrev B3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.sphere 3

namespace SimplyConnectedFour

/-- The exponential polar coordinates of four-space. -/
private def expRadial (p : ℝ × S3) : R4 := Real.exp p.1 • (p.2 : R4)

/-- The norm in exponential polar coordinates. -/
private theorem norm_expRadial (p : ℝ × S3) : ‖expRadial p‖ = Real.exp p.1 := by
  rw [expRadial, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The exponential polar coordinates are radial coordinates. -/
private theorem expRadial_eq :
    (expRadial : ℝ × S3 → R4) = Manifold.radial ∘ Prod.map (fun s => Real.exp s - 1) id :=
  funext fun p => by simp [expRadial, Manifold.radial]

/-- Exponential polar coordinates at a point away from the origin. -/
private theorem expRadial_log_retraction {v : R4} (hv : v ≠ 0) :
    expRadial (Real.log ‖v‖, Schoenflies.sphereRetraction 3 v) = v := by
  rw [expRadial, Real.exp_log (norm_pos_iff.2 hv), Schoenflies.coe_sphereRetraction hv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- The direction in exponential polar coordinates. -/
private theorem retraction_expRadial (p : ℝ × S3) :
    Schoenflies.sphereRetraction 3 (expRadial p) = p.2 := by
  have hne : expRadial p ≠ 0 := fun h => by
    simpa [h, (Real.exp_pos p.1).ne'] using (norm_expRadial p).symm
  refine Subtype.ext ?_
  rw [Schoenflies.coe_sphereRetraction hne, norm_expRadial, expRadial, smul_smul,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- Exponential polar coordinates are injective. -/
private theorem injective_expRadial : Injective expRadial := fun p q h =>
  Prod.ext (Real.exp_injective (by rw [← norm_expRadial, ← norm_expRadial, h]))
    (by rw [← retraction_expRadial p, ← retraction_expRadial q, h])

/-- Exponential polar coordinates are a local diffeomorphism. -/
private theorem isLocalDiffeomorph_expRadial :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R4) ∞ expRadial := by
  have hne : ∀ p : ℝ × S3, expRadial p ≠ 0 := fun p h => by
    simpa [h, (Real.exp_pos p.1).ne'] using (norm_expRadial p).symm
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R4) ∞ expRadial := by
    rw [expRadial_eq]
    exact Manifold.contMDiff_radial.comp
      ((((Real.contDiff_exp.sub contDiff_const).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd)
  intro p
  exact ⟨{ toFun := expRadial
           invFun := fun y => (Real.log ‖y‖, Schoenflies.sphereRetraction 3 y)
           source := univ
           target := {0}ᶜ
           map_source' := fun q _ => hne q
           map_target' := fun _ _ => mem_univ _
           left_inv' := fun q _ =>
             Prod.ext (by rw [norm_expRadial, Real.log_exp]) (retraction_expRadial q)
           right_inv' := fun y hy => expRadial_log_retraction hy
           open_source := isOpen_univ
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := hs.contMDiffOn
           contMDiffOn_invFun := fun y (hy : y ≠ 0) =>
             (((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)).contMDiffAt.prodMk
               (Manifold.contMDiffAt_sphereRetraction hy)).contMDiffWithinAt },
    mem_univ _, fun _ _ => rfl⟩

/-- Exponential polar coordinates preserve orientation. -/
private theorem preservesAt_expRadial (p : ℝ × S3) :
    (Manifold.lineOrientation.prod (Manifold.sphereOrientation 3)).PreservesAt
      (Manifold.Orientation.euclidean 4) expRadial p := by
  have hd : 0 < deriv (fun s => Real.exp s - 1) p.1 := by
    simp [Real.exp_pos]
  have hr : -1 < Real.exp p.1 - 1 := by linarith [Real.exp_pos p.1]
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => Real.exp s - 1) p.1 :=
    (Real.differentiable_exp.sub_const 1 p.1).mdifferentiableAt
  rw [expRadial_eq]
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.preservesAt_radial (by norm_num)
      (p := Prod.map (fun s => Real.exp s - 1) id p) hr)
    (Manifold.Orientation.PreservesAt.prodMap
      (BordismB.preservesAt_lineOrientation_of_deriv_pos hd)
      ((Manifold.sphereOrientation 3).preservesAt_id p.2) he mdifferentiableAt_id)
    ((Manifold.isLocalDiffeomorphAt_radial hr).contMDiffAt.mdifferentiableAt (by simp))
    (he.prodMap mdifferentiableAt_id)

/-- Read inwards from the unit sphere, exponential polar coordinates reverse orientation. -/
private theorem preservesAt_inwardCollar (q : EuclideanHalfSpace 1 × S3) :
    (-(BordismB.halfLine.prod (Manifold.sphereOrientation 3))).PreservesAt
      (Manifold.Orientation.euclidean 4)
      (fun q : EuclideanHalfSpace 1 × S3 => expRadial (-Manifold.halfLineCoord q.1, q.2)) q := by
  have h := Manifold.Orientation.preservesAt_neg_neg_iff.2
    (Manifold.Orientation.PreservesAt.halfCollar_neg (p := q)
      (preservesAt_expRadial (-Manifold.halfLineCoord q.1, q.2))
      ((isLocalDiffeomorph_expRadial _).contMDiffAt.mdifferentiableAt (by simp)))
  rw [Manifold.Orientation.neg_neg] at h
  exact h

/-- The standard ball with a collar which is radial near the sphere. -/
private theorem exists_radialBall :
    ∃ (W₀ : BordismB E3 B3) (κ : W₀.carrier → R4),
      IsDomain (Manifold.Orientation.euclidean 4) W₀ κ ∧ range κ = closedBall 0 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S3, Manifold.halfLineCoord q.1 < ε →
        κ (W₀.outCollar q) = expRadial (-Manifold.halfLineCoord q.1, q.2) := by
  obtain ⟨W₀, ι, hι, hr, hend⟩ := HandleCalculus.exists_standardBall (m := 3) (by norm_num)
  have hdom : IsDomain (Manifold.Orientation.euclidean 4) W₀ ι := hι
  have hneg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map Neg.neg id : ℝ × S3 → ℝ × S3) :=
    ((Diffeomorph.mk (_root_.Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
      (Diffeomorph.refl (𝓡 3) S3 ∞)).isLocalDiffeomorph
  obtain ⟨κ, hκ, hκr, -, ε, hε, hc⟩ := BordismB.HandleCalculus.RoundAlgebra.exists_straightened
    hdom W₀.isLocalDiffeomorph_outCollar W₀.injective_outCollar
    (β := expRadial ∘ Prod.map Neg.neg id)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hneg p) (isLocalDiffeomorph_expRadial _))
    (injective_expRadial.comp (neg_injective.prodMap injective_id))
    (oP := -(BordismB.halfLine.prod (Manifold.sphereOrientation 3 : Manifold.Orientation (𝓡 3) S3)))
    (fun q => preservesAt_inwardCollar q)
    (fun p => by
      rw [hr, mem_closedBall_zero_iff, comp_apply, norm_expRadial, Real.exp_le_one_iff]
      exact neg_nonpos)
    (fun y => by
      refine (hend y).trans ?_
      show _ = Real.exp (-(0 : ℝ)) • _
      rw [neg_zero, Real.exp_zero, one_smul]
      rfl)
  exact ⟨W₀, κ, hκ, hκr.trans hr, ε, hε, hc⟩

/-- The reflection of four-space exchanges the two orientations. -/
private theorem preservesAt_flipAxis (v : R4) :
    (Manifold.Orientation.euclidean 4).PreservesAt (-Manifold.Orientation.euclidean 4)
      (BordismB.HandleCalculus.RoundAlgebra.flipAxis : R4 → R4) v := by
  exact BordismB.HandleCalculus.RoundAlgebra.isEmb_flipAxis.2.2 v

/-- **A cap in a chart.**  There is a four-ball capping the three-sphere which, in the closed
gluing with any filling, is the closed unit ball of a chart, always with the same
parametrisation. -/
theorem exists_capChart :
    ∃ (D : BordismB B3 E3) (e : D.carrier → R4),
      SimplyConnectedSpace D.carrier ∧ Subsingleton (H₂ D.carrier) ∧
      range e = closedBall 0 1 ∧
      ∀ M : BordismB E3 B3, ∃ i : R4 → (glue M D).carrier,
        (glue M D).IsBall i ∧ ∀ x, glueInr M D x = i (e x) := by
  obtain ⟨W₀, κ, hκ, hκr, ε, hε, hc⟩ := exists_radialBall
  let flip : R4 ≃ₗᵢ[ℝ] R4 := BordismB.HandleCalculus.RoundAlgebra.flipAxis
  let hκe : W₀.carrier ≃ₜ closedBall (0 : R4) 1 :=
    hκ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hκr)
  have := Metric.contractibleSpace_closedBall (x := (0 : R4)) zero_le_one
  have : ContractibleSpace W₀.reverse.carrier := hκe.contractibleSpace
  refine ⟨W₀.reverse, flip ∘ κ, SimplyConnectedSpace.ofContractible _,
    ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero (TopCat.of W₀.reverse.carrier)), ?_, fun M => ?_⟩
  · show range (flip ∘ κ) = _
    rw [range_comp, hκr, LinearIsometryEquiv.image_closedBall, map_zero]
  set D := W₀.reverse with hD
  have : Nonempty W₀.carrier :=
    ⟨hκe.symm ⟨0, mem_closedBall_self zero_le_one⟩⟩
  -- the chart before the reflection
  let i₀ : R4 → (glue M D).carrier := fun v =>
    if ‖v‖ ≤ 1 then glueInr M D (invFun κ v)
    else glueInl M D (M.outCollar (Manifold.halfLineMk (Real.log ‖v‖),
      Schoenflies.sphereRetraction 3 v))
  have hκnorm : ∀ w, ‖κ w‖ ≤ 1 := fun w =>
    mem_closedBall_zero_iff.1 (hκr ▸ mem_range_self w)
  have hi₁ : ∀ v, ‖v‖ ≤ 1 → i₀ v = glueInr M D (invFun κ v) := fun v hv => if_pos hv
  have hi₂ : ∀ v, ¬ ‖v‖ ≤ 1 → i₀ v = glueInl M D (M.outCollar
      (Manifold.halfLineMk (Real.log ‖v‖), Schoenflies.sphereRetraction 3 v)) := fun v hv =>
    if_neg hv
  have hi₀ : i₀ ∘ κ = glueInr M D := funext fun w =>
    (hi₁ _ (hκnorm w)).trans (congrArg (glueInr M D) (leftInverse_invFun hκ.1 w))
  have hseam : ∀ y : S3, κ (W₀.outCollar (Manifold.halfLineMk 0, y)) = y := fun y => by
    refine (hc (Manifold.halfLineMk 0, y)
      (by rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl])).trans ?_
    simp [expRadial, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  -- its polar coordinates are the bicollar
  have hpol : ∀ p : ℝ × S3, -ε < p.1 →
      i₀ (expRadial p) = bicollar M D (glueInl M D) (glueInr M D) (-p.1, p.2) := by
    rintro ⟨s, y⟩ (hs : -ε < s)
    rcases lt_or_ge 0 s with h | h
    · have h1 : ¬ ‖expRadial (s, y)‖ ≤ 1 := by
        rw [norm_expRadial, Real.exp_le_one_iff]
        exact not_le.2 h
      rw [hi₂ _ h1]
      simp only [norm_expRadial, Real.log_exp, retraction_expRadial, bicollar,
        if_pos (neg_nonpos.2 h.le), neg_neg]
      rfl
    · have h1 : ‖expRadial (s, y)‖ ≤ 1 := by
        rwa [norm_expRadial, Real.exp_le_one_iff]
      have h2 : κ (W₀.outCollar (Manifold.halfLineMk (-s), y)) = expRadial (s, y) := by
        have e : Manifold.halfLineCoord (Manifold.halfLineMk (-s)) = -s :=
          Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 h)
        refine (hc (Manifold.halfLineMk (-s), y) (by
          show Manifold.halfLineCoord (Manifold.halfLineMk (-s)) < ε
          linarith)).trans ?_
        show expRadial (-Manifold.halfLineCoord (Manifold.halfLineMk (-s)), y) = _
        rw [e, neg_neg]
      refine ((hi₁ _ h1).trans (congrArg (glueInr M D) ((congrArg (invFun κ) h2.symm).trans
        (leftInverse_invFun hκ.1 _)))).trans ?_
      rcases eq_or_lt_of_le h with rfl | h
      · simp only [bicollar, neg_zero, le_refl, if_true]
        exact ((BordismB.glueInl_eq_glueInr_iff M D _ _).2 ⟨y, rfl, rfl⟩).symm
      · simp only [bicollar, if_neg (not_le.2 (neg_pos.2 h))]
        rfl
  have hneg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map Neg.neg id : ℝ × S3 → ℝ × S3) :=
    ((Diffeomorph.mk (_root_.Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
      (Diffeomorph.refl (𝓡 3) S3 ∞)).isLocalDiffeomorph
  -- inside the open ball it is the second piece
  have hin : ∀ w, ‖κ w‖ < 1 → w ∉ D.inCollar '' {p | p.1.1 0 = 0} ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, R4) ∞ κ w := by
    refine fun w hw => ⟨fun hb => ?_, hκ.isLocalDiffeomorphAt ?_⟩
    · obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff D w).1 hb
      rw [show ‖κ (D.inCollar (Manifold.halfLineMk 0, y))‖ = 1 from
        (congrArg norm (hseam y)).trans (norm_eq_of_mem_sphere _)] at hw
      exact lt_irrefl _ hw
    · rw [hκr]
      exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)) ball_subset_closedBall
  have hball : ∀ v : R4, ‖v‖ ≤ 1 → ∃ w, κ w = v := fun v hv => by
    have h : v ∈ range κ := hκr.symm ▸ mem_closedBall_zero_iff.2 hv
    exact h
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i₀ := fun v => by
    rcases lt_or_ge ‖v‖ 1 with h | h
    · obtain ⟨w, rfl⟩ := hball v h.le
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (hin w h).2 ?_
      rw [hi₀]
      exact BordismB.isLocalDiffeomorphAt_glueInr M D w (hin w h).1
    · have hv : v ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      set p : ℝ × S3 := (Real.log ‖v‖, Schoenflies.sphereRetraction 3 v) with hp
      have hp1 : -ε < p.1 := lt_of_lt_of_le (neg_lt_zero.2 hε) (Real.log_nonneg h)
      rw [← expRadial_log_retraction hv]
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_expRadial p)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
          (hneg p) (BordismB.isLocalDiffeomorphAt_bicollar_glue M D _)) ?_)
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp1] with q hq
      exact (hpol q hq).symm
  -- injectivity
  have hmix : ∀ v v', ‖v‖ ≤ 1 → ¬ ‖v'‖ ≤ 1 → i₀ v ≠ i₀ v' := by
    intro v v' hv hv' he
    rw [hi₁ v hv, hi₂ v' hv'] at he
    obtain ⟨y, h1, -⟩ := (BordismB.glueInl_eq_glueInr_iff M D _ _).1 he.symm
    have h2 := congrArg Manifold.halfLineCoord (Prod.ext_iff.1 (M.injective_outCollar h1)).1
    have h3 : 0 < Real.log ‖v'‖ := Real.log_pos (not_le.1 hv')
    rw [Manifold.halfLineCoord_mk_of_nonneg h3.le,
      Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h2
    exact h3.ne' h2
  have hinj : Injective i₀ := by
    intro v v' he
    by_cases hv : ‖v‖ ≤ 1 <;> by_cases hv' : ‖v'‖ ≤ 1
    · obtain ⟨w, rfl⟩ := hball v hv
      obtain ⟨w', rfl⟩ := hball v' hv'
      rw [show w = w' from BordismB.injective_glueInr M D
        (((congrFun hi₀ w).symm.trans he).trans (congrFun hi₀ w'))]
    · exact absurd he (hmix v v' hv hv')
    · exact absurd he.symm (hmix v' v hv' hv)
    · rw [hi₂ v hv, hi₂ v' hv'] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (M.injective_outCollar (BordismB.injective_glueInl M D he))
      have h1' := congrArg Manifold.halfLineCoord h1
      rw [Manifold.halfLineCoord_mk_of_nonneg (Real.log_nonneg (not_le.1 hv).le),
        Manifold.halfLineCoord_mk_of_nonneg (Real.log_nonneg (not_le.1 hv').le)] at h1'
      have hne : v ≠ 0 := norm_ne_zero_iff.1 (by linarith [not_le.1 hv])
      have hne' : v' ≠ 0 := norm_ne_zero_iff.1 (by linarith [not_le.1 hv'])
      rw [← expRadial_log_retraction hne, ← expRadial_log_retraction hne', h1']
      exact congrArg (fun z => expRadial (Real.log ‖v'‖, z)) h2
  -- the orientation at the centre
  have hrev : (Manifold.Orientation.euclidean 4).PreservesAt (-(glue M D).orientation) i₀ 0 := by
    obtain ⟨w, hw⟩ := hball 0 (by simp)
    have hw1 : ‖κ w‖ < 1 := by simp [hw]
    rw [← hw]
    refine Manifold.Orientation.PreservesAt.of_comp_right (hκ.2.2.2 w) ?_
      ((hloc _).contMDiffAt.mdifferentiableAt (by simp))
      ((hin w hw1).2.contMDiffAt.mdifferentiableAt (by simp))
    rw [hi₀]
    have h := Manifold.Orientation.preservesAt_neg_neg_iff.2
      (BordismB.preservesAt_glueInr M D w (hin w hw1).1)
    rwa [show -D.orientation = W₀.orientation from Manifold.Orientation.neg_neg _] at h
  have hflip0 : flip (0 : R4) = 0 := map_zero _
  have hid : IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ (flip : R4 → R4) :=
    flip.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have hids : IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ (flip.symm : R4 → R4) :=
    flip.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  refine ⟨i₀ ∘ flip.symm, ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hids v) (hloc _),
    hinj.comp flip.symm.injective,
    Manifold.Orientation.preserves_of_connected
      (fun v => IsLocalDiffeomorphAt.comp _ _ (hids v) (hloc _)) (x₀ := 0) ?_⟩, fun x => ?_⟩
  · have h2 : (Manifold.Orientation.euclidean 4).PreservesAt (-(glue M D).orientation)
        ((i₀ ∘ flip.symm) ∘ flip) 0 := by
      rw [show (i₀ ∘ flip.symm) ∘ flip = i₀ from funext fun v => congrArg i₀
        (flip.symm_apply_apply v)]
      exact hrev
    have h3 := Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_flipAxis 0) h2
      ((IsLocalDiffeomorphAt.comp _ _ (hids _) (hloc _)).contMDiffAt.mdifferentiableAt (by simp))
      ((hid 0).contMDiffAt.mdifferentiableAt (by simp))
    rw [show (BordismB.HandleCalculus.RoundAlgebra.flipAxis : R4 → R4) 0 = 0 from hflip0] at h3
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h3
  · show _ = i₀ (flip.symm (flip (κ x)))
    rw [flip.symm_apply_apply]
    exact (congrFun hi₀ x).symm

variable {m : ℕ} {A L C : BordismB.ClosedOrientedManifold m}

/-- **The first piece of a gluing is a domain of it.** -/
theorem isDomain_glueInl (X : BordismB A L) (Y : BordismB L C) :
    IsDomain (glue X Y).orientation X (glueInl X Y) := by
  set β := bicollar X Y (glueInl X Y) (glueInr X Y) with hβdef
  have hβ := BordismB.isLocalDiffeomorphAt_bicollar_glue X Y
  -- the bicollar preserves orientation
  have hpos : ∀ t y, 0 < t →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt (glue X Y).orientation β (t, y) := by
    intro t y ht
    have hc : Manifold.halfLineCoord (Manifold.halfLineMk t) = t :=
      Manifold.halfLineCoord_mk_of_nonneg ht.le
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.lineOrientation.prod L.orientation)
      (glue X Y).orientation ((hβ (t, y)).mfderivToContinuousLinearEquiv (by simp)).bijective
      with h | h
    · exact h
    exfalso
    let p : EuclideanHalfSpace 1 × L.carrier := (Manifold.halfLineMk t, y)
    have hn : Y.inCollar p ∉ Y.inCollar '' {p | p.1.1 0 = 0} := fun hb => by
      obtain ⟨q, hq, he⟩ := hb
      have := congrArg (fun r : EuclideanHalfSpace 1 × L.carrier => Manifold.halfLineCoord r.1)
        (Y.injective_inCollar he)
      simp only [p, hc] at this
      exact ht.ne' (this.symm.trans hq)
    have h1 : (BordismB.halfLine.prod L.orientation).PreservesAt (-(glue X Y).orientation)
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p := by
      refine Manifold.Orientation.PreservesAt.halfCollar (p := p) ?_ ?_
      · rw [show Manifold.halfLineCoord p.1 = t from hc]
        exact h
      · exact (hβ _).contMDiffAt.mdifferentiableAt (by simp)
    have hev : (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) =ᶠ[𝓝 p]
        glueInr X Y ∘ Y.inCollar := by
      have hlt : ∀ᶠ q : EuclideanHalfSpace 1 × L.carrier in 𝓝 p, 0 < Manifold.halfLineCoord q.1 :=
        (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
          (Ioi_mem_nhds (show 0 < Manifold.halfLineCoord p.1 by rw [show _ = t from hc]; exact ht))
      filter_upwards [hlt] with q hq
      have e : q.1.1 0 = Manifold.halfLineCoord q.1 := rfl
      simp only [β, bicollar, e, if_neg (not_le.2 hq), Manifold.halfLineMk_coord, comp_apply]
    refine Manifold.Orientation.PreservesAt.not_neg ?_ (h1.congr_of_eventuallyEq hev)
    exact Manifold.Orientation.PreservesAt.comp (BordismB.preservesAt_glueInr X Y _ hn)
      (Y.preserves_inCollar p)
      ((BordismB.isLocalDiffeomorphAt_glueInr X Y _ hn).contMDiffAt.mdifferentiableAt (by simp))
      ((Y.isLocalDiffeomorph_inCollar p).contMDiffAt.mdifferentiableAt (by simp))
  have hz : ∀ y, (Manifold.lineOrientation.prod L.orientation).PreservesAt (glue X Y).orientation β
      (0, y) := fun y => by
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (hβ (0, y)) ?_
    refine mem_closure_of_tendsto
      ((((continuous_id.prodMk (continuous_const (y := y))).tendsto (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpos t y ht
  have hσ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map Neg.neg id : ℝ × L.carrier → ℝ × L.carrier) :=
    ((Diffeomorph.mk (_root_.Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
      (Diffeomorph.refl (𝓡 m) L.carrier ∞)).isLocalDiffeomorph
  refine BordismB.isDomain_of_collar (BordismB.injective_glueInl X Y)
    (BordismB.isGluing_glue X Y).contMDiff_left X.isLocalDiffeomorph_outCollar
    X.preserves_outCollar_neg (β := β ∘ Prod.map Neg.neg id)
    (fun y => IsLocalDiffeomorphAt.comp _ _ (hσ (0, y)) (hβ _)) (fun y => ?_)
    ⟨1, one_pos, fun p _ => ?_⟩
    fun w hw => ⟨BordismB.isLocalDiffeomorphAt_glueInl X Y w hw,
      BordismB.preservesAt_glueInl X Y w hw⟩
  · have h0 : (-Manifold.halfLineCoord (Manifold.halfLineMk 0), y) = ((0 : ℝ), y) := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
    have h1 := Manifold.Orientation.PreservesAt.halfCollar_neg
      (p := (Manifold.halfLineMk 0, y)) (by rw [h0]; exact hz y)
      ((hβ _).contMDiffAt.mdifferentiableAt (by simp))
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 h1
  · have e : p.1.1 0 = Manifold.halfLineCoord p.1 := rfl
    show glueInl X Y (X.outCollar p) = β (-(p.1.1 0), p.2)
    rw [hβdef]
    simp only [bicollar, e, if_pos (neg_nonpos.2 (Manifold.halfLineCoord_nonneg p.1)), neg_neg,
      Manifold.halfLineMk_coord]

end SimplyConnectedFour

end
