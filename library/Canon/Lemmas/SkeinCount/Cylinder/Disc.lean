/-
The disc bounded by the standing cylinder, as a curve.
-/
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SkeinCount.Cylinder.Class
import Canon.Lemmas.SkeinCount.Cylinder.DiscCurve

/-!
# The disc of the standing cylinder

The curve `z ↦ (z, 0, 0)` is transverse to the standing cylinder brane and misses its chain, so its
linking number is zero.
-/

noncomputable section

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The inclusion of the plane as the first axis. -/
def firstAxis : ℂ →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℂ, 0, 0]

theorem firstAxis_apply (z : ℂ) : firstAxis z = ![z, 0, 0] := by
  funext k
  fin_cases k <;> simp [firstAxis]

/-- The disc `z ↦ (z, 0, 0)`. -/
def discCurve : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun p := firstAxis (val p)
  contMDiff_toFun := firstAxis.contMDiff.comp Disc.contMDiff_val
  nodes := ∅
  isNodeSet := isNodeSet_empty _

theorem mfderiv_discCurve (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q : Surface => firstAxis (val q)) p v =
      firstAxis (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) := by
  have h := firstAxis.hasFDerivAt.hasMFDerivAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  rw [← Disc.mfderiv_val]
  exact DFunLike.congr_fun h.mfderiv v

theorem partialDeriv_one {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    discCurve.partialDeriv p 1 = Disc.stretch p • firstAxis (Complex.I * val p) := by
  refine (mfderiv_discCurve p _).trans ?_
  rw [Disc.planeEquiv_single_one, mul_one, Disc.scale_boundary _ ((mem_boundary_iff p).1 hp),
    ← map_smul, Complex.real_smul]
  rfl

theorem partialDeriv_zero {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    discCurve.partialDeriv p 0 = Disc.stretch p • firstAxis (-val p) := by
  refine (mfderiv_discCurve p _).trans ?_
  rw [Disc.planeEquiv_single_zero, Disc.scale_boundary _ ((mem_boundary_iff p).1 hp),
    ← map_smul, Complex.real_smul, mul_assoc,
    show Complex.I * val p * Complex.I = -val p by linear_combination val p * Complex.I_sq]
  rfl

theorem mem_standing {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    firstAxis (val p) ∈ range (standing.map 0) := by
  refine (range_cylinderMap one_pos).symm.subset ⟨?_, ?_, ?_⟩
  · rw [firstAxis_apply]
    exact (mem_boundary_iff p).1 hp
  all_goals simp [firstAxis_apply]

theorem norm_lt {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) : ‖val p‖ < 1 :=
  lt_of_le_of_ne (norm_val_le p) fun h => Set.disjoint_left.1
    ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) hp ((mem_boundary_iff p).2 h)

theorem chainMap_ne {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) (w : Chain) :
    firstAxis (val p) ≠ chainMap 1 w := by
  intro h
  have key : ∀ e : ℝ, e * e = 1 → ∀ v : halfDomain, flapFun 1 e v.1.val ≠ firstAxis (val p) := by
    intro e he v hv
    have := ((flapFun_mem one_pos he _).1 ⟨v, hv⟩).1
    rw [firstAxis_apply] at this
    exact (norm_lt hp).ne this
  rcases w with v | v
  · exact key 1 (one_mul 1) v h.symm
  · exact key (-1) (by norm_num) v h.symm

theorem isTransverse : discCurve.IsTransverse standing.toBraneFamily 0 := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => mem_standing hp, fun p hp => ?_,
    fun p hp => ?_⟩
  · have hp' : p ∈ (𝓡∂ 2).boundary Surface := hp.1
    rw [partialDeriv_zero hp', partialDeriv_one hp']
    have hs := Disc.stretch_pos p
    have h2 := Disc.sq_add_sq hp'
    refine ⟨?_, fun m hm => ?_⟩
    · show 0 < Flat.form ![_, _]
      rw [Flat.form_apply]
      simp [Fin.sum_univ_three, firstAxis_apply, Complex.real_smul]
      nlinarith [mul_pos hs hs]
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      rw [show (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (standing.map 0) m
          (standing.vectorField 0 m)) = Flat.real Flat.field from
        (mfderiv_cylinderMap 1 m Flat.field).trans (fderiv_cylinderFun_axis 1 m.2)] at hab
      have h0 := congrArg Complex.re (congrFun hab 0)
      have h1 := congrArg Complex.im (congrFun hab 0)
      have h3 := congrArg Complex.re (congrFun hab 2)
      simp [firstAxis_apply, Flat.real_apply, Flat.field, Complex.real_smul] at h0 h1 h3
      refine ⟨?_, h3⟩
      by_contra ha
      rcases h0 with h | h | h <;> rcases h1 with h' | h' | h' <;>
        first | exact ha h | exact ha h' | exact hs.ne' h | exact hs.ne' h' | nlinarith
  · have hp' : p ∈ (𝓡∂ 2).interior Surface := hp.1
    refine ⟨fun h => ?_, fun w hw => absurd hw (chainMap_ne hp' w)⟩
    have h0 := ((range_cylinderMap one_pos).subset h).1
    exact (norm_lt hp').ne (by simpa [discCurve, firstAxis_apply] using h0)

theorem hasClass : discCurve.HasClass standing 0 (flatDiscClass 0) := by
  refine ⟨Disc.fundamentalClass, fun p hp => mem_standing hp,
    fun ψ h₀ hc hi hm hh => Disc.fundamentalClass_restrict ψ h₀ hc hi hm hh, ?_⟩
  refine (SkeinCount.map_discClass _ _ Disc.retract.continuous.continuousOn
    Disc.mapsTo_retract_sphere).trans (SkeinCount.discClass_congr
      (continuous_flatDisc 0).continuousOn (mapsTo_flatDisc 0) fun z hz => ?_).symm
  show flatDisc 0 z = (firstAxis (val (Disc.retract z)), (0 : ℝ))
  rw [Disc.val_retract, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul,
    firstAxis_apply]
  rfl

theorem isHolomorphicAlongBoundary :
    discCurve.IsHolomorphicOn Flat.complexStructure ((𝓡∂ 2).boundary _) := by
  intro p hp
  rw [partialDeriv_zero hp, partialDeriv_one hp]
  show _ = Complex.I • (Disc.stretch p • firstAxis (Complex.I * val p))
  funext k
  fin_cases k <;> simp [firstAxis_apply, Complex.real_smul, Complex.ext_iff]

/-- The disc leaves the chain at its boundary. -/
theorem leavesChain : discCurve.LeavesChain standing.toBraneFamily 0 :=
  isTransverse.leavesChain ⟨Flat.isTamed, startsAlongRays 1⟩ isHolomorphicAlongBoundary

theorem linkingNumber : discCurve.linkingNumber standing 0 = 0 := by
  classical
  refine leavesChain.linkingNumber_eq.trans (finsum_eq_zero_of_forall_eq_zero fun q => ?_)
  split_ifs with hq
  · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
    exact chainMap_ne hq q.2
  · rfl

/-- A small disc about the middle of the disc. -/
def smallDisc (z : ℂ) : Surface := Disc.retract ((1 / 2 : ℝ) • z)

theorem val_smallDisc {z : ℂ} (hz : ‖z‖ ≤ 1) : val (smallDisc z) = (1 / 2 : ℝ) • z := by
  have h : ‖(1 / 2 : ℝ) • z‖ ≤ 1 := by
    rw [norm_smul]
    norm_num
    linarith
  rw [smallDisc, Disc.val_retract, max_eq_left h, inv_one, one_smul]

/-- Any class of the curve projects to the local class of the identical disc at the origin. -/
theorem map_firstCoord_of_hasClass {A : standing.RelativeClass}
    (hA : discCurve.HasClass standing 0 A) :
    (relativeHomology.map ℤ firstCoord (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_firstCoord (fun _ => 1) fun _ => one_pos) 2).hom A =
      JHolomorphic.discClass ({0}ᶜ : Set ℂ) fun z => z := by
  obtain ⟨z, h, hloc, rfl⟩ := hA
  have hv : ∀ w ∈ closedBall (0 : ℂ) 1, val (smallDisc w) = (1 / 2 : ℝ) • w := fun w hw =>
    val_smallDisc (mem_closedBall_zero_iff.1 hw)
  have h0 : val (smallDisc 0) = 0 := by simp [hv 0 (mem_closedBall_self zero_le_one)]
  have hbd : MapsTo (ContinuousMap.id Surface) ((𝓡∂ 2).boundary Surface)
      ({smallDisc 0}ᶜ : Set Surface) := fun p hp h => by
    have := (mem_boundary_iff p).1 hp
    rw [show p = smallDisc 0 from h, h0, norm_zero] at this
    exact zero_ne_one this
  have hcont : ContinuousOn smallDisc (closedBall 0 1) :=
    (Disc.retract.continuous.comp (continuous_const_smul (1 / 2 : ℝ))).continuousOn
  have hinj : InjOn smallDisc (closedBall 0 1) := fun a ha b hb e => by
    have := congrArg val e
    rw [hv a ha, hv b hb] at this
    exact smul_right_injective ℂ (by norm_num) this
  have hint : MapsTo smallDisc (closedBall 0 1) ((𝓡∂ 2).interior Surface) := fun w hw => by
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff, hv w hw, norm_smul]
    have := mem_closedBall_zero_iff.1 hw
    norm_num
    linarith
  have hhol : ∃ r > 0, DifferentiableOn ℂ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (smallDisc 0) ∘ smallDisc) (ball 0 r) := by
    refine ⟨1, one_pos, DifferentiableOn.congr
      (f := fun w : ℂ => cayley (Disc.index (smallDisc 0)) (((1 / 2 : ℝ) : ℂ) * w))
      (fun w hw => ?_) fun w hw => ?_⟩
    · refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.div (by fun_prop)
        (by fun_prop) (sub_ne_zero.2 fun e => ?_))
      have h1 := congrArg norm e
      rw [norm_centre, norm_mul, Complex.norm_real] at h1
      have := mem_ball_zero_iff.1 hw
      norm_num at h1
      linarith
    · simp only [Function.comp_apply, Disc.chartAt_eq, toComplex_chart,
        hv w (ball_subset_closedBall hw), Complex.real_smul]
  have e := hloc smallDisc hbd hcont hinj hint hhol
  let valMap : C(Surface, ℂ) := ⟨val, continuous_val⟩
  have hs : MapsTo valMap ({smallDisc 0}ᶜ : Set Surface) ({0}ᶜ : Set ℂ) := fun p hp hv0 =>
    hp (val_injective ((show val p = 0 from hv0).trans h0.symm))
  have hsphere : MapsTo smallDisc (sphere 0 1) ({smallDisc 0}ᶜ : Set Surface) := fun w hw he => by
    have := hinj (sphere_subset_closedBall hw) (mem_closedBall_self zero_le_one) he
    simp [this] at hw
  have hd := congrArg (relativeHomology.map ℤ valMap (subset_univ _) (subset_univ _)
    (mapsTo_univ _ _) hs 2).hom e
  have key : JHolomorphic.discClass ({0}ᶜ : Set ℂ) (valMap ∘ smallDisc) =
      JHolomorphic.discClass ({0}ᶜ : Set ℂ) fun w => w := by
    have := Disc.discClass_compl_eq (f := fun w : ℂ => ((1 / 2 : ℝ) : ℂ) * w)
      (by fun_prop) (fun a _ b _ e => mul_left_cancel₀ (by norm_num) e) one_pos (by fun_prop)
      (by simp)
    rw [mul_zero] at this
    refine Eq.trans (SkeinCount.discClass_congr (continuous_val.comp_continuousOn hcont)
      (hs.comp hsphere) fun w hw => ?_) this
    show val (smallDisc w) = _
    rw [hv w hw, Complex.real_smul]
  have hd' := hd.trans ((SkeinCount.map_discClass valMap hs hcont hsphere).trans key)
  refine Eq.trans ?_ hd'
  have c1 := relativeHomology.map_comp ℤ (ContinuousMap.id discCurve.carrier)
    (valMap : C(discCurve.carrier, ℂ))
    (subset_univ ((𝓡∂ 2).boundary discCurve.carrier)) (subset_univ _) (subset_univ _)
    (mapsTo_univ _ _) hbd (mapsTo_univ _ _) hs 2
  have c2 := relativeHomology.map_comp ℤ
    (⟨fun p => (discCurve.toFun p, (0 : ℝ)),
      discCurve.contMDiff_toFun.continuous.prodMk continuous_const⟩ :
        C(discCurve.carrier, (Fin 3 → ℂ) × ℝ)) firstCoord
    (subset_univ _) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h (mapsTo_univ _ _)
    (mapsTo_firstCoord (fun _ => 1) fun _ => one_pos) 2
  refine (congrArg (fun g => g.hom z) c2).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun g => g.hom z) c1)
  exact congrArg (fun g : relativeHomology ℤ (univ : Set discCurve.carrier)
      ((𝓡∂ 2).boundary discCurve.carrier) (subset_univ _) 2 ⟶
      relativeHomology ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 2 => g.hom z)
    (relativeHomology.map_congr ℤ
      (ContinuousMap.ext fun p => by
        show firstAxis (val p) 0 = val p
        rw [firstAxis_apply]
        rfl) _ _ _ _ _ _ 2)

end SkeinsOnBranes.Cylinder
