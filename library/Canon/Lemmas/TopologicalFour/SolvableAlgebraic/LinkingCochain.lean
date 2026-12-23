/-
The linking cochain of a closed curve of the knot exterior in the zero surgery.
-/
import Canon.Lemmas.GordonLitherland.Branched.LinkingCochain
import Canon.Lemmas.Knot.LinkingPotential
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.TubeAngleLift
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.Normalisation
import Mathlib.Topology.TietzeExtension

/-!
# Linking cochains in the zero surgery

Let `T` be a tube of a knot of `ℝ³` in the 3-sphere and `z` a closed curve off the closed tube
with linking number zero with the knot.  The solid angle of `z` has a real lift on the tube, so it
extends over the glued solid torus: the zero surgery carries a rational cochain which is a
cocycle off `z` and takes on the loops of the exterior their linking numbers with `z`.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_tubeLift`: the real lift.
* `TopologicalFour.SolvableAlgebraic.exists_surgeryCochain`: the cochain.
-/

open Set AlgebraicTopology Topology Knot Metric Manifold3
open Knot.CappedTube (Sphere₃)
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- The Gauss integral of two disjoint closed curves is `4π` times their linking number. -/
theorem linkingIntegral_eq_mul {z x : ℝ → EuclideanSpace ℝ (Fin 3)} (hz : ContDiff ℝ 1 z)
    (hx : ContDiff ℝ 1 x) (hzp : Function.Periodic z (2 * Real.pi))
    (hxp : Function.Periodic x (2 * Real.pi)) (hne : ∀ u t, z u ≠ x t) :
    linkingIntegral z x = 4 * Real.pi * curveLinkingNumber z x := by
  obtain ⟨m, hm⟩ := exists_int_linkingIntegral hz hx hzp hxp hne
  rw [curveLinkingNumber, hm, mul_div_cancel_left₀ _ (by positivity), round_intCast]

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube k.toSphere)

/-- The point of the surgery over a point of space; points of the open tube go to the glued
solid torus and are not meant. -/
def surgeryPoint (p : EuclideanSpace ℝ (Fin 3)) : T.ZeroSurgerySpace :=
  open Classical in
  if h : stereoInv p ∈ T.exterior then T.toSurgery ⟨stereoInv p, h⟩ else T.newTorus
    (⟨0, by simp⟩, 1)

theorem surgeryPoint_of_mem {p : EuclideanSpace ℝ (Fin 3)} (h : stereoInv p ∈ T.exterior) :
    surgeryPoint T p = T.toSurgery ⟨stereoInv p, h⟩ := by
  classical
  exact dif_pos h

/-- The map to the surgery is continuous on the points over the exterior. -/
theorem continuousOn_surgeryPoint :
    ContinuousOn (surgeryPoint T) (stereoInv ⁻¹' T.exterior) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (stereoInv ⁻¹' T.exterior).domRestrict (surgeryPoint T) =
      T.toSurgery ∘ fun p : ↥(stereoInv ⁻¹' T.exterior) =>
        (⟨stereoInv (p : EuclideanSpace ℝ (Fin 3)), p.2⟩ : T.exterior) :=
    funext fun p => surgeryPoint_of_mem T p.2
  rw [h]
  exact T.toSurgery.continuous.comp
    ((continuous_stereoInv.comp continuous_subtype_val).subtype_mk _)

/-- The points off the closed tube. -/
def offTube : Set (EuclideanSpace ℝ (Fin 3)) :=
  stereoInv ⁻¹' T.closedTubeᶜ

theorem offTube_subset : offTube T ⊆ stereoInv ⁻¹' T.exterior := fun p hp => by
  rcases (T.exterior_union_closedTube).ge (mem_univ (stereoInv p)) with h | h
  exacts [h, absurd h hp]

/-- **The real lift.**  The solid angle of a closed curve off the closed tube that does not link
the knot has a periodic real lift on the closed tube. -/
theorem exists_tubeLift {z : ℝ → EuclideanSpace ℝ (Fin 3)} (hz : ContDiff ℝ ∞ z)
    (hzp : Function.Periodic z (2 * Real.pi)) (hzT : ∀ t, z t ∈ offTube T)
    (hlk : curveLinkingNumber z (k 0) = 0) :
    ∃ G : C(ℝ × ℂ, ℝ), (∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) ∧
      ∀ t w, ‖w‖ ≤ 1 → (G (t, w) : AddCircle (4 * Real.pi)) =
        GordonLitherland.coneAngle z (T 0 (t, w)).1 := by
  have hz1 : ContDiff ℝ 1 z := hz.of_le (by norm_num)
  set q : ℝ × ℂ → Sphere₃ := fun p => T 0 (p.1, (max 1 ‖p.2‖)⁻¹ • p.2) with hq
  have hle : ∀ w : ℂ, ‖(max 1 ‖w‖)⁻¹ • w‖ ≤ 1 := fun w => by
    have h0 : (0 : ℝ) < max 1 ‖w‖ := one_pos.trans_le (le_max_left _ _)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_one₀ h0]
    exact le_max_right _ _
  have hqc : Continuous q := (T.contMDiff 0).continuous.comp (continuous_fst.prodMk
    (((continuous_const.max continuous_snd.norm).inv₀ fun p => (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_snd))
  have hqz : ∀ p, (q p).1 ∈ (GordonLitherland.loopCone z)ᶜ := fun p hp => by
    rcases GordonLitherland.mem_loopCone_iff.1 hp with h | ⟨u, hu⟩
    · simpa [h] using norm_eq_of_mem_sphere (q p)
    · rw [norm_eq_of_mem_sphere, inv_one, one_smul] at hu
      refine hzT u ?_
      rw [show stereoInv (z u) = q p from Subtype.ext hu.symm]
      exact mem_iUnion.2 ⟨0, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hle p.2)⟩, rfl⟩
  let g : C(ℝ × ℂ, AddCircle (4 * Real.pi)) := ⟨fun p => GordonLitherland.coneAngle z (q p).1,
    (GordonLitherland.continuousOn_coneAngle hz1 hzp).comp_continuous
      (continuous_subtype_val.comp hqc) hqz⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (g (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (4 * Real.pi)).existsUnique_continuousMap_lifts g (0, 0) e₀ he₀
  have hGg : ∀ p, (G p : AddCircle (4 * Real.pi)) = g p := fun p => congrFun hG p
  refine ⟨G, fun t w => ?_, fun t w hw => ?_⟩
  · have h1 := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
      (f := fun p : ℝ × ℂ => G (p.1 + 2 * Real.pi, p.2)) (g := G)
      (by fun_prop) G.continuous.continuousOn (c := 0)
      (fun p _ => by
        rw [hGg, hGg]
        simp only [g, hq, ContinuousMap.coe_mk, T.periodic 0, sub_self])
      (mem_univ (t, w)) (mem_univ (0, 0))
    have hk : ContDiff ℝ 1 (k 0) :=
      (contMDiff_iff_contDiff.1 (k.contMDiff 0)).of_le (by simp)
    have hne : ∀ u v, z u ≠ k 0 v := fun u v h => hzT u (by
      rw [h, ← Link.toSphere_apply, ← T.core 0 v]
      exact mem_iUnion.2 ⟨0, _, ⟨mem_univ _, by simp⟩, rfl⟩)
    have h2 := sub_eq_linkingIntegral_of_coe_eq_solidAngleAt hz1 hzp hk hne
      (φ := fun v => G (v, 0)) (by fun_prop) fun v => by
        rw [hGg]
        simp only [g, hq, ContinuousMap.coe_mk, smul_zero, T.core, Link.toSphere_apply]
        simpa using GordonLitherland.coneAngle_smul_stereoInv z one_pos (k 0 v)
    rw [linkingIntegral_eq_mul hz1 hk hzp (k.periodic 0) hne, hlk, Int.cast_zero,
      mul_zero] at h2
    simp only [zero_add] at h1
    linarith
  · rw [hGg]
    simp only [g, hq, ContinuousMap.coe_mk, max_eq_left hw, inv_one, one_smul]

/-- The loop of a periodic curve over the exterior, in the surgery. -/
def surgeryLoop {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : Continuous x)
    (hxp : Function.Periodic x (2 * Real.pi)) (hxT : ∀ t, stereoInv (x t) ∈ T.exterior) :
    Path (surgeryPoint T (x 0)) (surgeryPoint T (x 0)) where
  toFun s := surgeryPoint T (x (2 * Real.pi * s))
  continuous_toFun := (continuousOn_surgeryPoint T).comp_continuous (hx.comp (by fun_prop))
    fun _ => hxT _
  source' := by simp
  target' := by
    have h := hxp 0
    rw [zero_add] at h
    simp [h]

theorem surgeryLoop_apply {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : Continuous x)
    (hxp : Function.Periodic x (2 * Real.pi)) (hxT : ∀ t, stereoInv (x t) ∈ T.exterior)
    (s : unitInterval) : surgeryLoop T hx hxp hxT s = surgeryPoint T (x (2 * Real.pi * s)) :=
  rfl

/-- **The linking cochain.**  The zero surgery carries a cochain which is a cocycle off a curve
that does not link the knot and whose value on a loop of the exterior is the linking number. -/
theorem exists_surgeryCochain {z : ℝ → EuclideanSpace ℝ (Fin 3)} (hz : ContDiff ℝ ∞ z)
    (hzp : Function.Periodic z (2 * Real.pi)) (hzT : ∀ t, z t ∈ offTube T)
    (hlk : curveLinkingNumber z (k 0) = 0) :
    ∃ e : singularCochain T.ZeroSurgerySpace ℚ 1,
      IsVanishingOn (singularCoboundary ℚ T.ZeroSurgerySpace ℚ 1 e)
        (range fun t => surgeryPoint T (z t))ᶜ ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin 3)) (hx : ContDiff ℝ 1 x)
        (hxp : Function.Periodic x (2 * Real.pi)) (hxT : ∀ t, stereoInv (x t) ∈ T.exterior),
        (∀ u t, z u ≠ x t) →
        valueAt (Finsupp.single
          (SingularSimplex.ofPath (surgeryLoop T hx.continuous hxp hxT)) 1) e =
            curveLinkingNumber z x := by
  have hz1 : ContDiff ℝ 1 z := hz.of_le (by norm_num)
  obtain ⟨G, hGp, hG⟩ := exists_tubeLift T hz hzp hzT hlk
  -- the lift on the boundary torus extends over the solid torus
  let Gc : C(ℝ, C(ℂ, ℝ)) := G.curry
  have hGc : Function.Periodic (fun t => Gc t) (2 * Real.pi) := fun t =>
    ContinuousMap.ext fun w => hGp t w
  let h₀ : C(Circle × Circle, ℝ) :=
    ⟨fun p => G (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), by
      have hq : IsQuotientMap (Prod.map Circle.exp (id : Circle → Circle)) :=
        ((Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id)).isQuotientMap
          ((Circle.exp.continuous).prodMap continuous_id)
          (Circle.exp_surjective.prodMap Function.surjective_id)
      rw [hq.continuous_iff]
      have h : (fun p : Circle × Circle => G (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) ∘
          Prod.map Circle.exp id = fun p : ℝ × Circle => G (p.1, (p.2 : ℂ)) := by
        funext p
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp p.1))
        have h := congrArg (fun f : C(ℂ, ℝ) => f (p.2 : ℂ)) (hGc.int_mul m p.1)
        simp only [Function.comp_apply, Prod.map, id_eq, hm]
        exact h
      rw [h]
      fun_prop⟩
  obtain ⟨h₁, hh₁⟩ := h₀.exists_extension Tube.isClosedEmbedding_torusToSolidTorus
  let A : T.exterior → AddCircle (4 * Real.pi) := fun x => GordonLitherland.coneAngle z x.1.1
  have hseam : ∀ y, A (T.framingTorus y) = (h₁ (torusToSolidTorus y) : AddCircle (4 * Real.pi)) := by
    rintro ⟨a, b⟩
    have : h₁ (torusToSolidTorus (a, b)) = h₀ (a, b) := congrArg (fun f : C(_, ℝ) => f (a, b)) hh₁
    rw [this]
    show GordonLitherland.coneAngle z (T.framingTorus (a, b) : Sphere₃).1 = _
    conv_lhs => rw [← Circle.exp_arg a]
    rw [T.framingTorus_exp]
    exact (hG _ _ (Circle.norm_coe b).le).symm
  set Φ : T.ZeroSurgerySpace → AddCircle (4 * Real.pi) :=
    GluedSpace.desc (a := T.framingTorus) (b := torusToSolidTorus) A
      (fun p => (h₁ p : AddCircle (4 * Real.pi))) hseam with hΦdef
  have hΦl : ∀ x, Φ (T.toSurgery x) = A x := fun x => GluedSpace.desc_inl A (fun p => (h₁ p : AddCircle (4 * Real.pi))) hseam x
  have hΦr : ∀ p, Φ (T.newTorus p) = (h₁ p : AddCircle (4 * Real.pi)) := fun p =>
    GluedSpace.desc_inr A (fun p => (h₁ p : AddCircle (4 * Real.pi))) hseam p
  set D : Set T.ZeroSurgerySpace := (range fun t => surgeryPoint T (z t))ᶜ with hD
  have hA : ContinuousOn A {x | T.toSurgery x ∈ D} := by
    refine ((GordonLitherland.continuousOn_coneAngle hz1 hzp).comp
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn fun x hx hc => ?_)
    rcases GordonLitherland.mem_loopCone_iff.1 hc with h | ⟨u, hu⟩
    · simpa [h] using norm_eq_of_mem_sphere x.1
    · refine hx ⟨u, ?_⟩
      simp only [norm_eq_of_mem_sphere, inv_one, one_smul] at hu
      show surgeryPoint T (z u) = _
      rw [show surgeryPoint T (z u) = T.toSurgery ⟨stereoInv (z u), offTube_subset T (hzT u)⟩
        from surgeryPoint_of_mem T _]
      exact congrArg T.toSurgery (Subtype.ext (Subtype.ext hu.symm))
  have hcov : D ⊆ range T.toSurgery ∪ range T.newTorus := fun m _ =>
    (T.surgery_cases m).imp id id
  have hΦ : ContinuousOn Φ D := by
    intro m hm
    refine ContinuousWithinAt.mono (t := D ∩ range T.toSurgery ∪ range T.newTorus) ?_
      fun y hy => (hcov hy).imp (fun h => ⟨hy, h⟩) id
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hmr : m ∈ range T.toSurgery
      · obtain ⟨x, rfl⟩ := hmr
        rw [← image_preimage_eq_inter_range, ContinuousWithinAt,
          ← T.isClosedEmbedding_toSurgery.isInducing.map_nhdsWithin_eq, Filter.tendsto_map'_iff]
        exact (hA x hm).congr (fun y _ => hΦl y) (hΦl x)
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hmr (T.isClosedEmbedding_toSurgery.isClosed_range.closure_subset_iff.2
            inter_subset_right h)
    · by_cases hmr : m ∈ range T.newTorus
      · obtain ⟨p, rfl⟩ := hmr
        rw [← image_univ, ContinuousWithinAt,
          ← T.isClosedEmbedding_newTorus.isInducing.map_nhdsWithin_eq, Filter.tendsto_map'_iff]
        refine (Continuous.continuousWithinAt (f := Φ ∘ T.newTorus) (s := univ) ?_)
        have : Φ ∘ T.newTorus = fun p => (h₁ p : AddCircle (4 * Real.pi)) := funext hΦr
        rw [this]
        exact continuous_quotient_mk'.comp h₁.continuous
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hmr (T.isClosedEmbedding_newTorus.isClosed_range.closure_subset h)
  obtain ⟨s, hs⟩ : ∃ s : AddCircle (4 * Real.pi) → ℝ, ∀ c, (s c : AddCircle (4 * Real.pi)) = c :=
    ⟨Function.surjInv QuotientAddGroup.mk_surjective, Function.surjInv_eq _⟩
  have hne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨fun σ => (AddCircle.windingCochain Φ s σ : ℚ), ?_, fun x hx hxp hxT hxz => ?_⟩
  · intro σ hσ
    have h := AddCircle.isVanishingOn_coboundary_windingCochain hne hs hΦ σ hσ
    rw [singularCoboundary_apply] at h ⊢
    simpa [Int.cast_sum] using congrArg (Int.cast : ℤ → ℚ) h
  · have hmem : ∀ t, surgeryLoop T hx.continuous hxp hxT t ∈ D := fun t => by
      rintro ⟨u, hu⟩
      simp only [surgeryLoop_apply] at hu
      rw [surgeryPoint_of_mem T (offTube_subset T (hzT u)), surgeryPoint_of_mem T (hxT _)] at hu
      exact hxz u _ (stereoInv_injective
        (congrArg Subtype.val (T.isClosedEmbedding_toSurgery.injective hu)))
    have h := AddCircle.mul_windingCochain_ofPath_loop hne hs hΦ
      (surgeryLoop T hx.continuous hxp hxT) hmem
    obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt hz1 hzp hx hxz
    rw [AddCircle.liftIncrease_eq (c := -solidAngleAt z (x 0))
      (θ := fun t => F (2 * Real.pi * t)) (by fun_prop) fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [hFΩ, Path.extend_apply _ ht, surgeryLoop_apply, surgeryPoint_of_mem T (hxT _), hΦl]
        simpa [A] using (GordonLitherland.coneAngle_smul_stereoInv z one_pos
          (x (2 * Real.pi * t))).symm, mul_zero, mul_one, hF2,
      linkingIntegral_eq_mul hz1 hx hzp hxp hxz] at h
    rw [valueAt_apply, Finsupp.linearCombination_single, one_smul]
    exact_mod_cast mul_left_cancel₀ hne h

end TopologicalFour.SolvableAlgebraic
