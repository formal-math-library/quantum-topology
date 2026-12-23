/-
The fundamental group of the zero surgery on a knot, as a quotient of that of the exterior.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.SolidTorusFilling
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.Topology.GluedSpaceCollar
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The group of the zero surgery on a knot

Away from the core of the new solid torus the zero surgery deforms onto the exterior, and the
meridian of the new solid torus is freely homotopic to the framing curve.  By the filling of a
solid torus the group of the exterior maps onto that of the surgery and every homomorphism that
kills the framing curve factors through it.

## Main results

* `FarTopology.Rank.surjective_map_toSurgery`: the exterior carries the fundamental group.
* `FarTopology.Rank.exists_monoidHom_comp_map_toSurgery`: the factorisation.
-/

open Set Metric Topology Function Knot Manifold3
open scoped Manifold unitInterval NNReal

noncomputable section

namespace FarTopology.Rank

open CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1} (T : Tube K)

/-- The tube of the core of the new solid torus. -/
def coreTube (p : ℝ × ℂ) : T.ZeroSurgerySpace :=
  T.newTorus (⟨Homeomorph.unitBall p.2, ball_subset_closedBall (Homeomorph.unitBall p.2).2⟩,
    Circle.exp p.1)

/-- The surgery without the core of the new solid torus. -/
abbrev offCore : Set T.ZeroSurgerySpace := (range fun s : ℝ => coreTube T (s, 0))ᶜ

/-- The tube of the new core is an open map into the surgery. -/
theorem isOpenMap_coreTube : IsOpenMap (coreTube T) := by
  let iV : ball (0 : ℂ) 1 × Circle → T.ZeroSurgerySpace :=
    fun x => T.newTorus (⟨x.1, ball_subset_closedBall x.1.2⟩, x.2)
  have hr : range iV = (range T.toSurgery)ᶜ := by
    refine Subset.antisymm ?_ fun m hm => ?_
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain ⟨t, -, ht⟩ := T.toSurgery_eq_newTorus_iff.1 hy
      have := mem_ball_zero_iff.1 x.1.2
      rw [show (x.1 : ℂ) = _ from ht, Complex.norm_exp_ofReal_mul_I] at this
      exact lt_irrefl _ this
    · rcases T.surgery_cases m with ⟨x, rfl⟩ | ⟨⟨w, z⟩, rfl⟩
      · exact absurd (mem_range_self x) hm
      · refine ⟨(⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h1 => ?_)⟩,
          z), rfl⟩
        obtain ⟨t, ht⟩ := CappedTube.exists_eq_exp_of_norm_eq_one h1
        exact hm ⟨T.framingTorus (Circle.exp t, z), T.toSurgery_eq_newTorus_iff.2
          ⟨t, T.framingTorus_exp t z, ht⟩⟩
  have hV : IsOpenEmbedding iV :=
    ⟨T.isClosedEmbedding_newTorus.isEmbedding.comp
      ((IsEmbedding.inclusion ball_subset_closedBall).prodMap IsEmbedding.id),
      hr ▸ T.isClosedEmbedding_toSurgery.isClosed_range.isOpen_compl⟩
  exact hV.isOpenMap.comp ((Homeomorph.unitBall.isOpenMap.prodMap
    isLocalHomeomorph_circleExp.isOpenMap).comp (Homeomorph.prodComm ℝ ℂ).isOpenMap)

/-- The tube of the new core is continuous. -/
theorem continuous_coreTube : Continuous (coreTube T) :=
  T.newTorus.continuous.comp (Continuous.prodMk (Continuous.subtype_mk
    (continuous_subtype_val.comp (Homeomorph.unitBall.continuous.comp continuous_snd)) _)
    (by fun_prop))

/-- The tube of the new core has period `2π` along the core. -/
theorem coreTube_periodic (s : ℝ) (w : ℂ) :
    coreTube T (s + 2 * Real.pi, w) = coreTube T (s, w) := by
  simp only [coreTube, Circle.periodic_exp s]

/-- The tube of the new core is injective up to the period. -/
theorem coreTube_injective (s s' : ℝ) (w w' : ℂ) (h : coreTube T (s, w) = coreTube T (s', w')) :
    w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.isClosedEmbedding_newTorus.injective h)
  refine ⟨Homeomorph.unitBall.injective (Subtype.ext (congrArg
    (fun v : closedBall (0 : ℂ) 1 => (v : ℂ)) h1)), ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
  exact ⟨k, by linarith⟩

/-- A point of the new solid torus is off its core exactly when its disc coordinate is not zero. -/
theorem newTorus_mem_offCore_iff (p : closedBall (0 : ℂ) 1 × Circle) :
    T.newTorus p ∈ offCore T ↔ (p.1 : ℂ) ≠ 0 := by
  refine ⟨fun h h0 => ?_, fun h => ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = p.2 := ⟨_, Circle.exp_arg p.2⟩
    refine h ⟨s, congrArg T.newTorus (Prod.ext (Subtype.ext ?_) hs)⟩
    simp [h0]
  · rintro ⟨s, hs⟩
    have := congrArg (fun q => (q.1 : ℂ)) (T.isClosedEmbedding_newTorus.injective hs)
    exact h (by simpa using this.symm)

/-- The exterior lies off the new core. -/
theorem toSurgery_mem_offCore (x : T.exterior) : T.toSurgery x ∈ offCore T := by
  rintro ⟨s, hs⟩
  obtain ⟨t, -, ht⟩ := T.toSurgery_eq_newTorus_iff.1 hs.symm
  exact Complex.exp_ne_zero _ (ht.symm.trans (by simp))

/-- The surgery without the core deforms onto the exterior. -/
theorem exists_retraction_offCore :
    ∃ r : C(offCore T, T.exterior), (∀ x, r ⟨T.toSurgery x, toSurgery_mem_offCore T x⟩ = x) ∧
      ((⟨fun x => ⟨T.toSurgery x, toSurgery_mem_offCore T x⟩,
        T.toSurgery.continuous.subtype_mk _⟩ : C(T.exterior, offCore T)).comp r).Homotopic
          (ContinuousMap.id _) := by
  have hmem : ∀ p : ℝ≥0 × Circle × Circle,
      (1 + (p.1 : ℝ))⁻¹ • (p.2.1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [p.1.coe_nonneg])
  let d₀ : ℝ≥0 × Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun p => (⟨_, hmem p⟩, p.2.2)
  have hnorm : ∀ p, ‖((d₀ p).1 : ℂ)‖ = (1 + (p.1 : ℝ))⁻¹ := fun p => by
    show ‖(1 + (p.1 : ℝ))⁻¹ • (p.2.1 : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hne : ∀ p, ((d₀ p).1 : ℂ) ≠ 0 := fun p => by
    rw [← norm_ne_zero_iff, hnorm]
    positivity
  let ρ : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0} → ℝ≥0 × Circle × Circle :=
    fun x => (Real.toNNReal (‖(x.1.1 : ℂ)‖⁻¹ - 1),
      ⟨‖(x.1.1 : ℂ)‖⁻¹ • (x.1.1 : ℂ), mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm x.2)⟩, x.1.2)
  have hρd : LeftInverse ρ fun p => ⟨d₀ p, hne p⟩ := fun p => by
    have hr : (0 : ℝ) < 1 + p.1 := by positivity
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) rfl)
    · show (Real.toNNReal (‖((d₀ p).1 : ℂ)‖⁻¹ - 1) : ℝ) = p.1
      rw [hnorm, inv_inv, add_sub_cancel_left, Real.coe_toNNReal _ p.1.coe_nonneg]
    · show ‖((d₀ p).1 : ℂ)‖⁻¹ • ((d₀ p).1 : ℂ) = p.2.1
      rw [hnorm, inv_inv]
      exact smul_inv_smul₀ hr.ne' _
  have hd₀ : IsEmbedding d₀ := IsEmbedding.subtypeVal.comp <| hρd.isEmbedding (by
    refine Continuous.prodMk (continuous_real_toNNReal.comp
      ((Continuous.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.2 x.2).sub continuous_const))
      (Continuous.prodMk (Continuous.subtype_mk ((Continuous.inv₀ (by fun_prop) fun x =>
        norm_ne_zero_iff.2 x.2).smul (by fun_prop)) _) (by fun_prop))) (by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
      (Continuous.smul (Continuous.inv₀ (by fun_prop) fun p : ℝ≥0 × Circle × Circle =>
        (by positivity : (1 + (p.1 : ℝ)) ≠ 0)) (by fun_prop)) _)
      (by fun_prop)) _)
  obtain ⟨H, hH0, hH1, hHS⟩ := exists_deformation_of_collar (S := range T.toSurgery)
    (T := range T.newTorus) (U := offCore T) (d := T.newTorus ∘ d₀)
    T.isClosedEmbedding_toSurgery.isClosed_range T.isClosedEmbedding_newTorus.isClosed_range
    (fun m _ => T.surgery_cases m) (T.isClosedEmbedding_newTorus.isEmbedding.comp hd₀)
    (by
      ext m
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        have h0 : (0 : ℝ) < ‖(x.1 : ℂ)‖ := norm_pos_iff.2 ((newTorus_mem_offCore_iff T x).1 hx)
        refine ⟨ρ ⟨x, (newTorus_mem_offCore_iff T x).1 hx⟩,
          congrArg T.newTorus (Prod.ext (Subtype.ext ?_) rfl)⟩
        show (1 + ((Real.toNNReal (‖(x.1 : ℂ)‖⁻¹ - 1) : ℝ≥0) : ℝ))⁻¹ •
          (‖(x.1 : ℂ)‖⁻¹ • (x.1 : ℂ)) = x.1
        rw [Real.coe_toNNReal _ (by
          have := one_le_inv_iff₀.2 ⟨h0, mem_closedBall_zero_iff.1 x.1.2⟩
          linarith), add_sub_cancel, inv_inv, smul_inv_smul₀ h0.ne']
      · rintro ⟨p, rfl⟩
        exact ⟨mem_range_self _, (newTorus_mem_offCore_iff T _).2 (hne p)⟩)
    fun p => by
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨t, -, ht⟩ := T.toSurgery_eq_newTorus_iff.1 hy
        have := hnorm p
        rw [ht, Complex.norm_exp_ofReal_mul_I, eq_comm, inv_eq_one, add_eq_left] at this
        exact NNReal.coe_eq_zero.1 this
      · intro hp
        obtain ⟨t, ht⟩ := CappedTube.exists_eq_exp_of_norm_eq_one
          ((hnorm p).trans (by simp [hp]))
        exact ⟨T.framingTorus (Circle.exp t, (d₀ p).2), T.toSurgery_eq_newTorus_iff.2
          ⟨t, T.framingTorus_exp t _, ht⟩⟩
  let ψ := T.isClosedEmbedding_toSurgery.isEmbedding.toHomeomorph
  let r : C(offCore T, T.exterior) := ⟨fun x => ψ.symm ⟨(H (x, 1)).1, hH1 x⟩,
    ψ.symm.continuous.comp ((by fun_prop : Continuous fun x => (H (x, 1)).1).subtype_mk _)⟩
  have hr : ∀ x, T.toSurgery (r x) = (H (x, 1)).1 := fun x =>
    congrArg Subtype.val (ψ.apply_symm_apply ⟨_, hH1 x⟩)
  refine ⟨r, fun x => T.isClosedEmbedding_toSurgery.injective ((hr _).trans ?_), ?_⟩
  · rw [hHS _ _ (mem_range_self x)]
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => H (q.2, q.1)
      continuous_toFun := H.continuous.comp continuous_swap
      map_zero_left := hH0
      map_one_left := fun x => Subtype.ext (hr x).symm }⟩

/-- The base point of the tube of the core lies off the core. -/
theorem coreTube_zero_one_mem : coreTube T (0, 1) ∈ offCore T := by
  rw [coreTube, newTorus_mem_offCore_iff]
  simp [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply]

/-- The surgery without the new core is path connected. -/
theorem isPathConnected_offCore : IsPathConnected (offCore T) := by
  have := K.pathConnectedSpace_complement_knot
  have : PathConnectedSpace T.exterior := Function.Surjective.pathConnectedSpace
    (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
    T.exteriorRetraction.continuous
  obtain ⟨r, -, ⟨F⟩⟩ := exists_retraction_offCore T
  rw [isPathConnected_iff_pathConnectedSpace]
  refine ⟨⟨⟨_, coreTube_zero_one_mem T⟩⟩, fun x y => ?_⟩
  have hx : ∀ x, Joined ((ContinuousMap.comp _ r) x) x := fun x =>
    ⟨{ toFun := fun t => F (t, x), source' := F.apply_zero x, target' := F.apply_one x }⟩
  refine (hx x).symm.trans (Joined.trans ?_ (hx y))
  exact ⟨(PathConnectedSpace.somePath (r x) (r y)).map
    (T.toSurgery.continuous.subtype_mk (toSurgery_mem_offCore T))⟩

/-- The new core is closed. -/
theorem isClosed_core : IsClosed (range fun s : ℝ => coreTube T (s, 0)) := by
  have h : (range fun s : ℝ => coreTube T (s, 0)) =
      range fun z : Circle => T.newTorus (⟨0, mem_closedBall_self zero_le_one⟩, z) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨Circle.exp s, congrArg T.newTorus (Prod.ext (Subtype.ext (by simp)) rfl)⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
      exact ⟨s, congrArg T.newTorus (Prod.ext (Subtype.ext (by simp)) rfl)⟩
  rw [h]
  exact (isCompact_range (T.newTorus.continuous.comp (by fun_prop))).isClosed

/-- **The exterior carries the group of the zero surgery.** -/
theorem surjective_map_toSurgery (x₀ : T.exterior) :
    Surjective (FundamentalGroup.map T.toSurgery x₀) := by
  obtain ⟨r, hr, hh⟩ := exists_retraction_offCore T
  let j : C(T.exterior, offCore T) :=
    ⟨fun x => ⟨T.toSurgery x, toSurgery_mem_offCore T x⟩, T.toSurgery.continuous.subtype_mk _⟩
  let E : ContinuousMap.HomotopyEquiv T.exterior (offCore T) :=
    ⟨j, r, by rw [show r.comp j = ContinuousMap.id _ from ContinuousMap.ext hr], hh⟩
  rw [show T.toSurgery = (⟨Subtype.val, continuous_subtype_val⟩ :
    C(offCore T, T.ZeroSurgerySpace)).comp j from rfl]
  intro g
  obtain ⟨a, ha⟩ := (FundamentalGroup.map_subtypeVal_surjective_of_tube (continuous_coreTube T)
    (isOpenMap_coreTube T) (coreTube_periodic T) (coreTube_injective T) (isClosed_core T)
    (isPathConnected_offCore T) (j x₀)) g
  obtain ⟨g₀, hg₀⟩ := (FundamentalGroup.mulEquivOfHomotopyEquiv E x₀).surjective a
  refine ⟨g₀, ?_⟩
  rw [FundamentalGroup.map_comp_apply, ← ha, ← hg₀]
  induction g₀ using Quotient.inductionOn with
  | _ γ => rfl

/-- **Killing the framing curve is enough.** A homomorphism of the group of the exterior that
kills the framing curve factors through the group of the zero surgery. -/
theorem exists_monoidHom_comp_map_toSurgery {G : Type*} [Group G] (x₀ : T.exterior)
    (φ : FundamentalGroup T.exterior x₀ →* G) (l : C(Circle, T.exterior))
    (hl : ∀ t : ℝ, (l (Circle.exp t) : Sphere₃) = T 0 (t, 1))
    (hφ : FundamentalGroup.KillsLoop φ l) :
    ∃ ψ : FundamentalGroup T.ZeroSurgerySpace (T.toSurgery x₀) →* G,
      ψ.comp (FundamentalGroup.map T.toSurgery x₀) = φ := by
  obtain ⟨r, hr, -⟩ := exists_retraction_offCore T
  let j : C(T.exterior, offCore T) :=
    ⟨fun x => ⟨T.toSurgery x, toSurgery_mem_offCore T x⟩, T.toSurgery.continuous.subtype_mk _⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_offCore T)
  -- the meridian of the new solid torus
  have hγm : ∀ z : Circle, coreTube T (0, (z : ℂ)) ∈ offCore T := fun z => by
    rw [coreTube, newTorus_mem_offCore_iff]
    simp [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe]
  let γ : C(Circle, offCore T) :=
    ⟨fun z => ⟨coreTube T (0, (z : ℂ)), hγm z⟩,
      Continuous.subtype_mk ((continuous_coreTube T).comp (by fun_prop)) hγm⟩
  have hγl : (j.comp l).Homotopic γ := by
    have hm : ∀ q : I × Circle, ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (√2)⁻¹) • (q.2 : ℂ) ∈
        closedBall (0 : ℂ) 1 ∧
          ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (√2)⁻¹) • (q.2 : ℂ) ≠ 0 := fun q => by
      have h2 : (√2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
      have h3 : (0 : ℝ) < (√2)⁻¹ := by positivity
      have hc : 0 < (1 - (q.1 : ℝ)) + (q.1 : ℝ) * (√2)⁻¹ := by
        nlinarith [q.1.2.1, q.1.2.2]
      refine ⟨?_, smul_ne_zero hc.ne' q.2.coe_ne_zero⟩
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos hc]
      nlinarith [q.1.2.1, q.1.2.2]
    refine ⟨{
      toFun := fun q => ⟨T.newTorus (⟨_, (hm q).1⟩, 1),
        (newTorus_mem_offCore_iff T _).2 (hm q).2⟩
      continuous_toFun := Continuous.subtype_mk (T.newTorus.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const)) _
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => Subtype.ext ?_ }⟩
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      exact (T.toSurgery_eq_newTorus_iff.2 ⟨t, by simpa using hl t, by simp [Circle.coe_exp]⟩).symm
    · refine congrArg T.newTorus (Prod.ext (Subtype.ext ?_) (by simp))
      simp [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
        Circle.norm_coe, one_add_one_eq_two]
  let b : offCore T := ⟨coreTube T (0, 1), coreTube_zero_one_mem T⟩
  let μ : Path b b := (FundamentalGroup.circleLoop γ).cast (Subtype.ext (by simp [b, γ]))
    (Subtype.ext (by simp [b, γ]))
  have hμ : ∀ s : I, (μ s : T.ZeroSurgerySpace) =
      coreTube T (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s => by
    simp [μ, γ, FundamentalGroup.circleLoop, Circle.coe_exp]
  let p : Path b (j x₀) := PathConnectedSpace.somePath _ _
  let φU : FundamentalGroup (offCore T) (j x₀) →* G :=
    φ.comp (FundamentalGroup.mapOfEq r (hr x₀))
  have hkill : FundamentalGroup.KillsLoop φU γ := by
    refine FundamentalGroup.KillsLoop.of_homotopic (fun g hg => hφ _ ?_) hγl
    have h := hg.map_of_eq (f := r) (hr x₀)
    rwa [← ContinuousMap.comp_assoc, show r.comp j = ContinuousMap.id _ from ContinuousMap.ext hr,
      ContinuousMap.id_comp] at h
  obtain ⟨ψ, hψ⟩ := FundamentalGroup.exists_monoidHom_comp_map_eq_of_tube (continuous_coreTube T)
    (isOpenMap_coreTube T) (coreTube_periodic T) (coreTube_injective T) (isClosed_core T)
    (isPathConnected_offCore T) μ hμ
    (φU.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) (hkill _ (by
      rw [MulEquiv.coe_toMonoidHom, FundamentalGroup.representsLoop_mulEquivOfPath_iff]
      exact FundamentalGroup.representsLoop_fromPath μ γ fun s => rfl))
  refine ⟨ψ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (p.map continuous_subtype_val)).symm.toMonoidHom, MonoidHom.ext fun g => ?_⟩
  let g' := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm (FundamentalGroup.map j x₀ g)
  have h := DFunLike.congr_fun hψ g'
  simp only [MonoidHom.comp_apply] at h ⊢
  refine (congrArg ψ ?_).trans (h.trans ?_)
  · refine (MulEquiv.symm_apply_eq _).2 ?_
    show _ = FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map continuous_subtype_val)
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(offCore T, T.ZeroSurgerySpace)) b g')
    refine Eq.trans ?_ (FundamentalGroup.map_fundamentalGroupMulEquivOfPath
      (⟨Subtype.val, continuous_subtype_val⟩ : C(offCore T, T.ZeroSurgerySpace)) p g')
    simp only [g', MulEquiv.apply_symm_apply]
    rw [← FundamentalGroup.map_comp_apply]
    rfl
  · show φU (FundamentalGroup.fundamentalGroupMulEquivOfPath p g') = _
    simp only [g', MulEquiv.apply_symm_apply, φU, MonoidHom.comp_apply]
    refine congrArg φ ?_
    rw [← FundamentalGroup.mapOfEq_rfl_apply j, ← MonoidHom.comp_apply,
      FundamentalGroup.mapOfEq_comp j r rfl (hr x₀) (hr x₀)]
    refine DFunLike.congr_fun (?_ : FundamentalGroup.mapOfEq (r.comp j) (hr x₀) =
      MonoidHom.id _) g
    exact FundamentalGroup.mapOfEq_eq_id_of_homotopicRel
      (by rw [show r.comp j = ContinuousMap.id _ from ContinuousMap.ext hr]
          exact ContinuousMap.HomotopicRel.refl _) _

end FarTopology.Rank

end
