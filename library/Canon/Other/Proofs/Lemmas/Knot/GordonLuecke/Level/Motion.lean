import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.SegmentFlow
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Motions of a level that keep the trace of the other

In a tube of a surgery pair, turning the meridian discs by `1 / n` of a turn while moving them once
along the core keeps each point on its disc of the dual tube. So over a window there is, near a
regular pair, a flow of the sphere that moves the level of the knot at unit speed, keeps every
nearby level of the image, keeps the knot, and near the knot keeps the distance from it and the
point of the dual knot over which the image lies.

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_motion`
-/

noncomputable section

open Set Filter Function Metric Topology Bundle
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open Canon.PropertyR (contMDiffOn_invFun_range)
open Canon.PropertyR.SurgerySphere (contMDiff_sphereHeight)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function along the velocity of a curve through a point. -/
private theorem mfderiv_velocity {f : SphereThree → V} {γ : ℝ → SphereThree} {x : SphereThree}
    {c : V} {t : ℝ} (hx : γ t = x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ t) (h : HasDerivAt (fun s => f (γ s)) c t) :
    mfderiv (𝓡 3) 𝓘(ℝ, V) f x (mfderiv 𝓘(ℝ) (𝓡 3) γ t (1 : ℝ)) = c := by
  subst hx
  exact (DFunLike.congr_fun (hasMFDerivAt_unique (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt)
    h.hasFDerivAt.hasMFDerivAt) (1 : ℝ)).trans (one_smul ℝ c)

namespace SurgeryPair

variable (S : SurgeryPair) {lo hi lo' hi' : ℝ}

/-- A meridian disc moved along the core and turned by one `n`-th as much. -/
private def twist (q : ℝ × Circle × ℂ) : SphereThree :=
  S.tube (q.2.1 * Circle.exp q.1, q.2.2 * Circle.exp (q.1 / S.framing))

/-- The velocity of the twist. -/
private def twistField (x : SphereThree) : TangentSpace (𝓡 3) x :=
  haveI : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  mfderiv 𝓘(ℝ) (𝓡 3) (fun t => S.twist (t, invFun S.tube x)) 0 (1 : ℝ)

/-- The point of the dual knot over which the image lies in the dual tube. -/
private def dualPoint (x : SphereThree) : ℂ :=
  haveI : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  ((invFun S.dualTube (S.map x)).1 : ℂ)

private theorem isOpen_offCore : IsOpen (coreCircle S.tube)ᶜ :=
  S.isReciprocalGluing.isOpen_compl

private theorem tube_mem_core_iff {z : Circle} {w : ℂ} :
    S.tube (z, w) ∈ coreCircle S.tube ↔ w = 0 :=
  ⟨fun ⟨_, hu⟩ => (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hu)).symm,
    fun h => ⟨z, by rw [h]⟩⟩

private theorem contMDiffAt_dualPoint {x : SphereThree}
    (hx : x ∈ range S.tube) (hxc : x ∉ coreCircle S.tube) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ S.dualPoint x := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  have hd := S.dual_seifert.1.isOpenEmbedding
  obtain ⟨⟨z, w⟩, rfl⟩ := hx
  refine (contMDiff_coe_sphere (E := ℂ) (n := 1)).contMDiffAt.comp _
    ((contMDiff_fst (I := 𝓡 1) (J := 𝓘(ℝ, ℂ))).contMDiffAt.comp _ ?_)
  refine ((contMDiffOn_invFun_range S.dual_seifert.1.isLocalDiffeomorph
    hd.injective).contMDiffAt (hd.isOpen_range.mem_nhds ?_)).comp _
    (S.contMDiffOn_map.contMDiffAt (S.isOpen_offCore.mem_nhds hxc))
  exact ⟨_, (S.map_tube z w fun h => hxc (S.tube_mem_core_iff.2 h)).symm⟩

private theorem contMDiff_twist :
    ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞ S.twist := by
  refine S.seifert.1.isLocalDiffeomorph.contMDiff.comp (ContMDiff.prodMk ?_ ?_)
  · exact (contMDiff_fst.comp contMDiff_snd).mul (contMDiff_circleExp.comp contMDiff_fst)
  · exact contDiff_mul.contMDiff.comp ((contMDiff_snd.comp contMDiff_snd).prodMk_space
      ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
        (contMDiff_circleExp.comp ((contDiff_id.div_const _).contMDiff.comp contMDiff_fst))))

private theorem twist_zero (q : Circle × ℂ) : S.twist (0, q) = S.tube q := by
  simp [twist]

/-- The twist keeps the point of the dual knot below the image. -/
private theorem map_twist (t : ℝ) (z : Circle) {w : ℂ} (hw : w ≠ 0) :
    S.map (S.twist (t, z, w)) =
      S.dualTube (z * Circle.exp w.arg ^ (-S.framing), w * Circle.exp (t / S.framing)) := by
  set θ := t / S.framing
  have hw' : w * (Circle.exp θ : ℂ) ≠ 0 := mul_ne_zero hw (Circle.coe_ne_zero _)
  have harg : Circle.exp (w * (Circle.exp θ : ℂ)).arg = Circle.exp w.arg * Circle.exp θ := by
    refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw')) ?_)
    have hn : ‖w * (Circle.exp θ : ℂ)‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
    rw [Circle.coe_exp (Complex.arg _), Complex.norm_mul_exp_arg_mul_I, hn, Circle.coe_mul,
      Circle.coe_exp w.arg, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  have hn : (S.framing : ℝ) ≠ 0 := Int.cast_ne_zero.2 S.framing_ne_zero
  rw [twist, S.map_tube _ _ hw', harg, mul_zpow, ← Circle.exp_intCast_mul (t / S.framing)]
  congr 2
  rw [show ((-S.framing : ℤ) : ℝ) * (t / S.framing) = -t by push_cast; field_simp,
    mul_mul_mul_comm, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]

private theorem contMDiffOn_twistField :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, S.twistField x⟩ : TangentBundle (𝓡 3) SphereThree)) (range S.tube) := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  exact contMDiffOn_velocity S.contMDiff_twist
    (contMDiffOn_invFun_range S.seifert.1.isLocalDiffeomorph
      S.seifert.1.isOpenEmbedding.injective) fun x hx => by rw [twist_zero, invFun_eq hx]

/-- The derivative of a function along the twist. -/
private theorem mfderiv_twistField {f : SphereThree → V} {q : Circle × ℂ} {c : V}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (S.tube q))
    (h : HasDerivAt (fun t => f (S.twist (t, q))) c 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, V) f (S.tube q) (S.twistField (S.tube q)) = c := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  have hq : invFun S.tube (S.tube q) = q :=
    leftInverse_invFun S.seifert.1.isOpenEmbedding.injective q
  rw [twistField, hq]
  exact mfderiv_velocity (S.twist_zero q) hf
    ((S.contMDiff_twist.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) h

variable {S}

/-- Near a point of the tube over the window a field moves the level at unit speed and keeps the
distance from the core, the dual point and the height of the image. -/
private theorem exists_tube_field (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') :
    ∃ Y : (x : SphereThree) → TangentSpace (𝓡 3) x,
      let U := S.tube '' {q | ‖q.2‖ < 1 ∧ (S.tube (q.1, 0)).1 3 ∈ Ioo lo hi}
      IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) SphereThree)) U ∧
      ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x (Y x) = (1 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.radiusSq x (Y x) = (0 : ℝ) ∧
        (x ∉ coreCircle S.tube → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S.dualPoint x (Y x) = (0 : ℂ) ∧
          ((S.map x).1 3 ∈ Ioo lo' hi' →
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (S.map y).1 3) x (Y x) = (0 : ℝ))) := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  have hf := S.seifert.1.isOpenEmbedding
  set U := S.tube '' {q | ‖q.2‖ < 1 ∧ (S.tube (q.1, 0)).1 3 ∈ Ioo lo hi}
  have hcore : Continuous fun z => (S.tube (z, 0)).1 3 :=
    contMDiff_sphereHeight.continuous.comp hk.continuous_core
  have hU : IsOpen U := hf.isOpenMap _ ((isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_Ioo.preimage (hcore.comp continuous_fst)))
  set D : SphereThree → ℝ := fun x =>
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x (S.twistField x) with hDdef
  have hDc : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ D (range S.tube) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn
      ((contMDiff_sphereHeight.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
        S.contMDiffOn_twistField)
  have hD0 : ∀ x ∈ U, D x ≠ 0 := by
    rintro _ ⟨⟨z, w⟩, ⟨hw, hz⟩, rfl⟩ h0
    have hg : ∀ᶠ t in 𝓝 (0 : ℝ), (S.twist (t, z, w)).1 3 = (S.tube (z * Circle.exp t, 0)).1 3 := by
      have : Continuous fun t => (S.tube (z * Circle.exp t, 0)).1 3 :=
        hcore.comp (continuous_const.mul Circle.exp.continuous)
      filter_upwards [this.continuousAt.eventually_mem (Ioo_mem_nhds (by simpa using hz.1)
        (by simpa using hz.2))] with t ht
      refine hk.straight _ _ ?_ (.inr (Ioo_subset_Icc_self ht))
      rw [norm_mul, Circle.norm_coe, mul_one]
      exact hw.le
    have hd0 := hk.crossing z (Ioo_subset_Icc_self hz)
    exact hd0 ((S.mfderiv_twistField (contMDiff_sphereHeight.mdifferentiableAt (by simp))
      ((differentiableAt_of_deriv_ne_zero hd0).hasDerivAt.congr_of_eventuallyEq hg)).symm.trans h0)
  refine ⟨fun x => (D x)⁻¹ • S.twistField x, hU, ?_, ?_⟩
  · exact ((hDc.mono (image_subset_range _ _)).inv₀ hD0).smul_section
      (S.contMDiffOn_twistField.mono (image_subset_range _ _))
  rintro x hxU
  have hDx := hD0 x hxU
  obtain ⟨⟨z, w⟩, ⟨hw, -⟩, rfl⟩ := hxU
  have hsmul : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : SphereThree → W) {c : W},
      mfderiv (𝓡 3) 𝓘(ℝ, W) f (S.tube (z, w)) (S.twistField (S.tube (z, w))) = c →
      mfderiv (𝓡 3) 𝓘(ℝ, W) f (S.tube (z, w))
        ((D (S.tube (z, w)))⁻¹ • S.twistField (S.tube (z, w))) =
        ((D (S.tube (z, w)))⁻¹ • c : W) := fun f c h => by rw [map_smul, h]; rfl
  have hzero : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : SphereThree → W),
      mfderiv (𝓡 3) 𝓘(ℝ, W) f (S.tube (z, w)) (S.twistField (S.tube (z, w))) = (0 : W) →
      mfderiv (𝓡 3) 𝓘(ℝ, W) f (S.tube (z, w))
        ((D (S.tube (z, w)))⁻¹ • S.twistField (S.tube (z, w))) = (0 : W) :=
    fun {W} _ _ f h => (hsmul f (c := (0 : W)) h).trans (smul_zero (A := W) _)
  have hwt : ∀ t : ℝ, ‖w * (Circle.exp (t / S.framing) : ℂ)‖ = ‖w‖ := fun t => by
    rw [norm_mul, Circle.norm_coe, mul_one]
  refine ⟨(hsmul _ rfl).trans (inv_mul_cancel₀ hDx), ?_, fun hxc => ?_⟩
  · refine hzero _ (S.mfderiv_twistField ((S.contMDiffOn_radiusSq.contMDiffAt
      (hf.isOpen_range.mem_nhds (mem_range_self _))).mdifferentiableAt (by simp))
        ((hasDerivAt_const (0 : ℝ) (‖w‖ ^ 2)).congr_of_eventuallyEq ?_))
    exact .of_forall fun t => (S.radiusSq_tube _).trans (congrArg (· ^ 2) (hwt t))
  have hw0 : w ≠ 0 := fun h => hxc (S.tube_mem_core_iff.2 h)
  set ζ := z * Circle.exp w.arg ^ (-S.framing)
  refine ⟨hzero _ (S.mfderiv_twistField
    ((S.contMDiffAt_dualPoint (mem_range_self _) hxc).mdifferentiableAt (by simp))
      ((hasDerivAt_const (0 : ℝ) (ζ : ℂ)).congr_of_eventuallyEq (.of_forall fun t => ?_))),
        fun hg => ?_⟩
  · simp only [dualPoint, S.map_twist t z hw0,
      leftInverse_invFun S.dual_seifert.1.isOpenEmbedding.injective _]
    rfl
  refine hzero _ (S.mfderiv_twistField
    (((contMDiff_sphereHeight.contMDiffAt).comp _
      (S.contMDiffOn_map.contMDiffAt (S.isOpen_offCore.mem_nhds hxc))).mdifferentiableAt (by simp))
      ((hasDerivAt_const (0 : ℝ) ((S.dualTube (ζ, 0)).1 3)).congr_of_eventuallyEq
        (.of_forall fun t => ?_)))
  rw [S.map_tube z w hw0] at hg
  have h0 : (S.dualTube (ζ, w)).1 3 = (S.dualTube (ζ, 0)).1 3 :=
    hd.straight _ _ hw.le (.inl (Ioo_subset_Icc_self hg))
  show (S.map (S.twist (t, z, w))).1 3 = _
  rw [S.map_twist t z hw0]
  exact hd.straight _ _ ((hwt t).trans_le hw.le) (.inr (h0 ▸ Ioo_subset_Icc_self hg))

/-- Near a regular pair a field moves the level at unit speed and keeps the nearby levels of the
image, and in the tube the distance from the core and the dual point. -/
private theorem exists_motion_field (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {p : ℝ × ℝ} (hp : p ∈ Ioo lo hi ×ˢ Ioo lo' hi')
    (hreg : S.IsRegularPair p) :
    ∃ δ > 0, closedBall p δ ⊆ Ioo lo hi ×ˢ Ioo lo' hi' ∧
      ∃ X : (x : SphereThree) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞
          (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
        (∀ x : SphereThree, |x.1 3 - p.1| ≤ δ →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x (X x) = (1 : ℝ)) ∧
        (∀ x ∉ S.tube '' (univ ×ˢ ball 0 (1 / 2)), |(S.map x).1 3 - p.2| ≤ δ →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (S.map y).1 3) x (X x) = (0 : ℝ)) ∧
        ∀ x ∈ S.tube '' (univ ×ˢ closedBall 0 (3 / 4)),
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.radiusSq x (X x) = (0 : ℝ) ∧
          (x ∉ coreCircle S.tube → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S.dualPoint x (X x) = (0 : ℂ)) := by
  classical
  set O := S.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 2))
  have hO : IsOpen O := S.seifert.1.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hoff : ∀ {x}, x ∉ O → x ∉ coreCircle S.tube := fun hx ⟨z, hz⟩ =>
    hx ⟨(z, 0), ⟨trivial, mem_ball_self (by norm_num)⟩, hz⟩
  set R := {x | x ∉ coreCircle S.tube ∧ x ∉ S.tangencies}
  have hR : IsOpen R := isOpen_compl_tangencies
  obtain ⟨δ, hδ, hδW, hδR⟩ : ∃ δ > 0, closedBall p δ ⊆ Ioo lo hi ×ˢ Ioo lo' hi' ∧
      ∀ x ∉ O, S.heights x ∈ closedBall p δ → x ∈ R := by
    have hcl : IsClosed (S.heights '' (Oᶜ \ R)) :=
      ((hO.isClosed_compl.sdiff hR).isCompact.image_of_continuousOn
        (S.contMDiffOn_heights.continuousOn.mono fun x hx => hoff hx.1)).isClosed
    have hpn : p ∉ S.heights '' (Oᶜ \ R) := fun ⟨x, ⟨hxO, hxR⟩, hx⟩ =>
      hxR ⟨hoff hxO, fun h => h.2 (hreg x (hoff hxO) hx)⟩
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp) (hcl.isOpen_compl.mem_nhds hpn))
    exact ⟨δ, hδ, fun q hq => (hsub hq).1, fun x hx hxp =>
      not_not.1 fun h => (hsub hxp).2 ⟨x, ⟨hx, h⟩, rfl⟩⟩
  refine ⟨δ, hδ, hδW, ?_⟩
  set g : SphereThree → ℝ := fun x => (S.map x).1 3
  have hgsmooth : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (coreCircle S.tube)ᶜ :=
    contMDiff_sphereHeight.comp_contMDiffOn S.contMDiffOn_map
  set K₁ := {x : SphereThree | |x.1 3 - p.1| ≤ δ}
  set K₂ := {x | x ∉ O ∧ |g x - p.2| ≤ δ}
  set K₃ := S.tube '' (univ ×ˢ closedBall (0 : ℂ) (3 / 4))
  have hK₁ : IsClosed K₁ :=
    isClosed_le (contMDiff_sphereHeight.continuous.sub continuous_const).abs continuous_const
  have hK₂ : IsClosed K₂ :=
    ((hgsmooth.continuousOn.mono fun x hx => hoff hx).sub continuousOn_const).abs
      |>.preimage_isClosed_of_isClosed hO.isClosed_compl isClosed_Iic
  have hK₃ : IsClosed K₃ :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      S.seifert.1.isOpenEmbedding.continuous).isClosed
  have hpair : ∀ {a b : ℝ}, |a - p.1| ≤ δ → |b - p.2| ≤ δ → (a, b) ∈ closedBall p δ :=
    fun h h' => by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le h h'
  have hwin₁ : ∀ {a : ℝ}, |a - p.1| ≤ δ → a ∈ Ioo lo hi := fun h =>
    (hδW (hpair (b := p.2) h (by simpa using hδ.le))).1
  have hwin₂ : ∀ {b : ℝ}, |b - p.2| ≤ δ → b ∈ Ioo lo' hi' := fun h =>
    (hδW (hpair (a := p.1) (by simpa using hδ.le) h)).2
  let t : (x : SphereThree) → Set (TangentSpace (𝓡 3) x) := fun x => {Y |
    (x ∈ K₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : SphereThree => y.1 3) x Y = (1 : ℝ)) ∧
    (x ∈ K₂ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x Y = (0 : ℝ)) ∧
    (x ∈ K₃ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S.radiusSq x Y = (0 : ℝ)) ∧
    (x ∈ K₃ → x ∉ coreCircle S.tube → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S.dualPoint x Y = (0 : ℂ))}
  have ht : ∀ x, Convex ℝ (t x) := fun x => by
    have key : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
        (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] W) (c : W) (Y Z : EuclideanSpace ℝ (Fin 3))
        (a b : ℝ), a + b = 1 → Λ Y = c → Λ Z = c → Λ (a • Y + b • Z) = c :=
      fun Λ c Y Z a b hab hY hZ => by
        rw [map_add, map_smul, map_smul, hY, hZ, ← add_smul, hab, one_smul]
    exact fun Y hY Z hZ a b _ _ hab => ⟨fun h => key (W := ℝ) _ _ Y Z a b hab (hY.1 h) (hZ.1 h),
      fun h => key (W := ℝ) _ _ Y Z a b hab (hY.2.1 h) (hZ.2.1 h),
      fun h => key (W := ℝ) _ _ Y Z a b hab (hY.2.2.1 h) (hZ.2.2.1 h),
      fun h h' => key (W := ℂ) _ _ Y Z a b hab (hY.2.2.2 h h') (hZ.2.2.2 h h')⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (TangentSpace (𝓡 3) : SphereThree → Type _) t ht fun x => by
    by_cases h₁ : x ∈ K₁
    swap
    · exact ⟨K₁ᶜ, hK₁.isOpen_compl.mem_nhds h₁, fun _ => 0,
        (Bundle.contMDiff_zeroSection (n := ∞) (IB := 𝓡 3) (F := EuclideanSpace ℝ (Fin 3)) ℝ
          (TangentSpace (𝓡 3) : SphereThree → Type _)).contMDiffOn,
        fun y hy => ⟨fun h => absurd h hy, fun _ => map_zero _, fun _ => map_zero _,
          fun _ _ => map_zero _⟩⟩
    by_cases h₃ : x ∈ K₃
    · obtain ⟨T, hU, hT, hTv⟩ := exists_tube_field hk hd
      refine ⟨_, hU.mem_nhds ?_, T, hT, fun y hy => ⟨fun _ => (hTv y hy).1, fun h =>
        ((hTv y hy).2.2 (hoff h.1)).2 (hwin₂ h.2), fun _ => (hTv y hy).2.1,
        fun _ hc => ((hTv y hy).2.2 hc).1⟩⟩
      obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h₃
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨(z, w), ⟨(by linarith), ?_⟩, rfl⟩
      exact hk.straight z w (by linarith) (.inl (Ioo_subset_Icc_self (hwin₁ h₁))) ▸ hwin₁ h₁
    · by_cases h₂ : x ∈ K₂
      · obtain ⟨hxc, hxt⟩ := hδR x h₂.1 (hpair h₁ h₂.2)
        obtain ⟨G, Y, hG, hxG, hGW, hY, hYv⟩ := exists_local_field_mfderiv_eq S.isOpen_offCore
          S.contMDiffOn_heights hxc (not_not.1 fun h => hxt ⟨hxc, h⟩) ((1 : ℝ), (0 : ℝ))
        refine ⟨G ∩ K₃ᶜ, inter_mem (hG.mem_nhds hxG) (hK₃.isOpen_compl.mem_nhds h₃),
          Y, hY.mono inter_subset_left, fun u hu => ?_⟩
        have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights u :=
          (S.contMDiffOn_heights.contMDiffAt
            (S.isOpen_offCore.mem_nhds (hGW hu.1))).mdifferentiableAt (by simp)
        have he : ∀ Λ : ℝ × ℝ →L[ℝ] ℝ,
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun v => Λ (S.heights v)) u (Y u) = Λ (1, 0) := fun Λ =>
          (DFunLike.congr_fun (Λ.hasFDerivAt.hasMFDerivAt.comp u hF.hasMFDerivAt).mfderiv
            (Y u)).trans (congrArg Λ (hYv u hu.1))
        exact ⟨fun _ => he (.fst ℝ ℝ ℝ), fun _ => he (.snd ℝ ℝ ℝ),
          fun h => absurd h hu.2, fun h => absurd h hu.2⟩
      · have hne : x.1 3 ^ 2 ≠ 1 := by
          have := hk.subset (Ioo_subset_Icc_self (hwin₁ h₁))
          nlinarith [this.1, this.2]
        obtain ⟨U, Z, hU, hxU, -, hZ, hZv⟩ := exists_local_field_mfderiv_eq_one isOpen_univ
          contMDiff_sphereHeight.contMDiffOn (mem_univ x)
          (PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero hne)
        exact ⟨U ∩ (K₂ᶜ ∩ K₃ᶜ), inter_mem (hU.mem_nhds hxU) (inter_mem
          (hK₂.isOpen_compl.mem_nhds h₂) (hK₃.isOpen_compl.mem_nhds h₃)), Z,
          hZ.mono inter_subset_left, fun y hy => ⟨fun _ => hZv y hy.1,
            fun h => absurd h hy.2.1, fun h => absurd h hy.2.2, fun h => absurd h hy.2.2⟩⟩
  exact ⟨fun x => X x, X.contMDiff, fun x hx => (hX x).1 hx,
    fun x hx hxp => (hX x).2.1 ⟨hx, hxp⟩, fun x hx => ⟨(hX x).2.2.1 hx, (hX x).2.2.2 hx⟩⟩

/-- Near a regular pair of a window a flow moves the level of the knot at unit speed, keeps the
nearby levels of the image and the knot, and near the knot keeps the distance from it and the
point of the dual knot below the image. -/
theorem exists_motion (hk : IsLevelInterval S.tube lo hi)
    (hd : IsLevelInterval S.dualTube lo' hi') {p : ℝ × ℝ} (hp : p ∈ Ioo lo hi ×ˢ Ioo lo' hi')
    (hreg : S.IsRegularPair p) :
    ∃ ε > 0, closedBall p ε ⊆ Ioo lo hi ×ˢ Ioo lo' hi' ∧
      ∃ Φ : ℝ → SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
        (∀ x, Continuous fun t => Φ t x) ∧ (∀ x, Φ 0 x = x) ∧ (∀ t x, Φ (-t) (Φ t x) = x) ∧
        ∀ᶠ t in 𝓝 (0 : ℝ),
          (∀ x : SphereThree, |x.1 3 - p.1| ≤ ε → (Φ t x).1 3 = x.1 3 + t) ∧
          (∀ x, Φ t x ∈ coreCircle S.tube ↔ x ∈ coreCircle S.tube) ∧
          (∀ x ∉ coreCircle S.tube, |(S.map x).1 3 - p.2| ≤ ε →
            (S.map (Φ t x)).1 3 = (S.map x).1 3) ∧
          ∀ x ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 4)), x ∉ coreCircle S.tube →
            ∃ z w w', ‖w'‖ = ‖w‖ ∧ S.map x = S.dualTube (z, w) ∧
              S.map (Φ t x) = S.dualTube (z, w') := by
  classical
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  obtain ⟨δ, hδ, hδW, X, hX, hX₁, hX₂, hX₃⟩ := exists_motion_field hk hd hp hreg
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hint⟩ := exists_diffeomorph_flow hX
  refine ⟨δ / 2, half_pos hδ, (closedBall_subset_closedBall (by linarith)).trans hδW, Φ,
    fun x => (hint x).continuous, hΦ0, fun t x => by rw [← hΦadd, neg_add_cancel, hΦ0], ?_⟩
  have hf := S.seifert.1.isOpenEmbedding
  have hd' := S.dual_seifert.1.isOpenEmbedding
  have hstay : ∀ {C N : Set SphereThree}, IsClosed C → IsOpen N → C ⊆ N →
      ∃ τ > 0, ∀ x ∈ C, ∀ t : ℝ, |t| ≤ τ → Φ t x ∈ N := fun {C N} hC hN hCN => by
    obtain ⟨τ, hτ, V, -, hCV, hV⟩ := IsCompact.exists_time_forall_mem hC.isCompact hN hCN
      (Φ := fun t x => Φ t x) hΦ0 fun x _ => .of_forall fun q => hΦ.continuous.continuousAt
    exact ⟨τ, hτ, fun x hx t ht => (hV t ht x (hCV hx)).1⟩
  have hclosed : ∀ r : ℝ, IsClosed (S.tube '' (univ ×ˢ closedBall (0 : ℂ) r)) := fun r =>
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hopen : ∀ r : ℝ, IsOpen (S.tube '' (univ ×ˢ ball (0 : ℂ) r)) := fun r =>
    hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  set g : SphereThree → ℝ := fun x => (S.map x).1 3
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (coreCircle S.tube)ᶜ :=
    contMDiff_sphereHeight.comp_contMDiffOn S.contMDiffOn_map
  -- points stay in the larger tube
  obtain ⟨τ₁, hτ₁, hT₁⟩ := hstay (hclosed (5 / 8)) (hopen (3 / 4))
    (image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))))
  obtain ⟨τ₂, hτ₂, hT₂⟩ := hstay (C := {x : SphereThree | |x.1 3 - p.1| ≤ δ / 2})
    (isClosed_le (contMDiff_sphereHeight.continuous.sub continuous_const).abs continuous_const)
    (isOpen_lt (contMDiff_sphereHeight.continuous.sub continuous_const).abs continuous_const)
    (N := {x : SphereThree | |x.1 3 - p.1| < δ}) fun x (hx : |x.1 3 - p.1| ≤ δ / 2) =>
      show |x.1 3 - p.1| < δ by linarith
  set Q := S.tube '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))
  set O := S.tube '' (univ ×ˢ ball (0 : ℂ) (5 / 8))
  have hQoff : Qᶜ ⊆ (coreCircle S.tube)ᶜ := fun x hx ⟨z, hz⟩ =>
    hx ⟨(z, 0), ⟨trivial, by simp⟩, hz⟩
  have hOQ : Oᶜ ⊆ Qᶜ := compl_subset_compl.2
    (image_mono (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))))
  have hgc : ContinuousOn (fun x => |g x - p.2|) (coreCircle S.tube)ᶜ :=
    (hg.continuousOn.sub continuousOn_const).abs
  obtain ⟨τ₃, hτ₃, hT₃⟩ := hstay (C := Oᶜ ∩ (fun x => |g x - p.2|) ⁻¹' Iic (δ / 2))
    ((hgc.mono (hOQ.trans hQoff)).preimage_isClosed_of_isClosed (hopen _).isClosed_compl
      isClosed_Iic)
    ((hgc.mono hQoff).isOpen_inter_preimage (hclosed _).isOpen_compl isOpen_Iio)
    (N := Qᶜ ∩ (fun x => |g x - p.2|) ⁻¹' Iio δ)
    fun x hx => ⟨hOQ hx.1, lt_of_le_of_lt (mem_Iic.1 hx.2) (half_lt_self hδ)⟩
  filter_upwards [closedBall_mem_nhds (0 : ℝ) (lt_min hτ₁ (lt_min hτ₂ hτ₃))] with t ht
  rw [mem_closedBall, Real.dist_eq, sub_zero, le_min_iff, le_min_iff] at ht
  -- in the tube the distance and the dual point are kept
  have hkeep : ∀ x ∈ S.tube '' (univ ×ˢ closedBall (0 : ℂ) (5 / 8)), ∀ s : ℝ, |s| ≤ τ₁ →
      ∃ z w, S.tube (z, w) = Φ s x ∧ ‖w‖ ^ 2 = S.radiusSq x := fun x hx s hs => by
    obtain ⟨⟨z, w⟩, -, he⟩ := hT₁ x hx s hs
    refine ⟨z, w, he, ?_⟩
    have h := eq_add_smul_of_field (τ := τ₁) (f := S.radiusSq) (c := 0) (hint x) (fun r hr => by
      have hm := hT₁ x hx r hr
      exact ⟨(S.contMDiffOn_radiusSq.contMDiffAt (hf.isOpen_range.mem_nhds
          (image_subset_range _ _ hm))).mdifferentiableAt (by simp),
        (hX₃ _ (image_mono (prod_mono subset_rfl ball_subset_closedBall) hm)).1⟩) hs
    rw [smul_zero, add_zero, hΦ0, ← he, radiusSq_tube] at h
    exact h
  have hcore : ∀ x, ∀ s : ℝ, |s| ≤ τ₁ → x ∈ coreCircle S.tube → Φ s x ∈ coreCircle S.tube := by
    rintro _ s hs ⟨z, rfl⟩
    obtain ⟨z', w, he, hn⟩ := hkeep (S.tube (z, 0))
      ⟨(z, 0), ⟨trivial, by simp; norm_num⟩, rfl⟩ s hs
    rw [radiusSq_tube] at hn
    rw [← he]
    exact S.tube_mem_core_iff.2 (by simpa using hn)
  have hiff : ∀ s : ℝ, |s| ≤ τ₁ → ∀ x, Φ s x ∈ coreCircle S.tube ↔ x ∈ coreCircle S.tube :=
    fun s hs x => ⟨fun h => by
      have := hcore _ (-s) (by rwa [abs_neg]) h
      rwa [← hΦadd, neg_add_cancel, hΦ0] at this, hcore x s hs⟩
  -- the dual point is kept
  have hdual : ∀ x ∈ S.tube '' (univ ×ˢ closedBall (0 : ℂ) (5 / 8)), x ∉ coreCircle S.tube →
      ∃ z w w', ‖w'‖ = ‖w‖ ∧ ‖w‖ ≤ 1 ∧ S.map x = S.dualTube (z, w) ∧
        S.map (Φ t x) = S.dualTube (z, w') := fun x hx hxc => by
    obtain ⟨z', w', he', hn⟩ := hkeep x hx t ht.1
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hx
    rw [mem_closedBall_zero_iff] at hw
    rw [radiusSq_tube] at hn
    have hw0 : w ≠ 0 := fun h => hxc (S.tube_mem_core_iff.2 h)
    have hw0' : w' ≠ 0 := fun h =>
      hxc ((hiff t ht.1 _).1 (he' ▸ S.tube_mem_core_iff.2 h))
    have h := eq_add_smul_of_field (τ := τ₁) (f := S.dualPoint) (c := 0) (hint (S.tube (z, w)))
      (fun r hr => by
        have hm := hT₁ (S.tube (z, w)) ⟨(z, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩ r hr
        have hc : Φ r (S.tube (z, w)) ∉ coreCircle S.tube := fun h => hxc ((hiff r hr _).1 h)
        exact ⟨(S.contMDiffAt_dualPoint (image_subset_range _ _ hm) hc).mdifferentiableAt
            (by simp),
          (hX₃ _ (image_mono (prod_mono subset_rfl ball_subset_closedBall) hm)).2 hc⟩) ht.1
    rw [smul_zero, add_zero, hΦ0, ← he', dualPoint, dualPoint, S.map_tube z' w' hw0',
      S.map_tube z w hw0, leftInverse_invFun hd'.injective,
      leftInverse_invFun hd'.injective] at h
    refine ⟨_, w, w', (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn, by linarith,
      S.map_tube z w hw0, ?_⟩
    rw [← he', S.map_tube z' w' hw0']
    exact congrArg (fun u => S.dualTube (u, w')) (Subtype.ext h)
  refine ⟨fun x hx => ?_, hiff t ht.1, fun x hxc hxp => ?_, fun x hx hxc => ?_⟩
  · have h := eq_add_smul_of_field (τ := τ₂) (f := fun y : SphereThree => y.1 3) (hint x)
      (fun r hr => ⟨contMDiff_sphereHeight.mdifferentiableAt (by simp),
        hX₁ _ (le_of_lt (hT₂ x hx r hr))⟩) ht.2.1
    simpa [hΦ0] using h
  · by_cases hxO : x ∈ O
    · obtain ⟨z, w, w', hn, hw, e, e'⟩ :=
        hdual x (image_mono (prod_mono subset_rfl ball_subset_closedBall) hxO) hxc
      have hgx : g x ∈ Ioo lo' hi' := (hδW (show ((p.1, g x) : ℝ × ℝ) ∈ closedBall p δ by
        rw [mem_closedBall, Prod.dist_eq]
        exact max_le (by simpa using hδ.le) (hxp.trans (by linarith)))).2
      simp only [g, e] at hgx ⊢
      rw [e', hd.straight z w' (hn.trans_le hw) (.inr ?_),
        hd.straight z w hw (.inl (Ioo_subset_Icc_self hgx))]
      rw [← hd.straight z w hw (.inl (Ioo_subset_Icc_self hgx))]
      exact Ioo_subset_Icc_self hgx
    · have h := eq_add_smul_of_field (τ := τ₃) (f := g) (c := 0) (hint x) (fun r hr => by
        obtain ⟨hnQ, hb⟩ := hT₃ x ⟨hxO, hxp⟩ r hr
        exact ⟨(hg.contMDiffAt (S.isOpen_offCore.mem_nhds (hQoff hnQ))).mdifferentiableAt
            (by simp),
          hX₂ _ (fun h => hnQ (image_mono (prod_mono subset_rfl ball_subset_closedBall) h))
            (le_of_lt hb)⟩) ht.2.2
      simpa [hΦ0, g] using h
  · obtain ⟨z, w, w', hn, -, e, e'⟩ :=
      hdual x
        (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall (by norm_num))) hx) hxc
    exact ⟨z, w, w', hn, e, e'⟩

end SurgeryPair

end Canon.GordonLuecke

end
