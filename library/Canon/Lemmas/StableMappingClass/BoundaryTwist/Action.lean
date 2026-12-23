/-
The action of a twist of a boundary collar on the fundamental group at the boundary.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLineIcc
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.StableMappingClass.BoundaryTwist

/-!
# The action of a boundary twist

A collar of a boundary circle covers a neighbourhood of its points below the top, so the twist
of the collar is freely homotopic to the identity by turning the bottom circle back.  The track
of a point of that circle is the circle, so the twist acts there by conjugation by its loop.

## Main definitions

* `StableMappingClass.bottomCircle ha`: the bottom circle of a collar.
* `StableMappingClass.bottomClass ha hx`: the class of its loop at the point of parameter `1`.

## Main results

* `StableMappingClass.image_collar_mem_nhds`: a collar is open below its top.
* `StableMappingClass.boundaryAction_eq_conj`: every left boundary twist has a collar with whose
  loop it conjugates.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Topology Manifold Surface Surface.AnnulusTwist
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The bottom circle of a map of the annulus. -/
def bottomCircle {X : Type*} [TopologicalSpace X] {a : Circle × Icc (0 : ℝ) 1 → X}
    (ha : Continuous a) : C(Circle, X) :=
  ⟨fun z => a (z, ⊥), ha.comp (continuous_id.prodMk continuous_const)⟩

/-- The class of the bottom loop at the point of parameter `1`. -/
def bottomClass {X : Type*} [TopologicalSpace X] {a : Circle × Icc (0 : ℝ) 1 → X}
    (ha : Continuous a) {x : X} (hx : a (1, ⊥) = x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop (bottomCircle ha)).cast hx.symm hx.symm))

/-- A homotopy of the identity to a map fixing the base point makes it the conjugation by the
track of the point. -/
theorem mul_mapOfEq_track {X : Type*} [TopologicalSpace X] {x : X} {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) (hf : f x = x) {τ : Path x x}
    (hτ : ∀ t, τ t = H (t, x)) (p : FundamentalGroup X x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk τ) * p =
      FundamentalGroup.mapOfEq f hf p *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk τ) := by
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain rfl : τ = ((H.evalAt x).cast (rfl : (ContinuousMap.id X) x = x).symm hf.symm : Path x x) :=
    Path.ext (funext hτ)
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.eq]
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H r
  refine ⟨(K.pathCast (rfl : (ContinuousMap.id X) x = x).symm hf.symm).cast ?_ ?_⟩ <;>
    (ext t; refine (Path.trans_apply _ _ t).trans (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
     split_ifs <;> rfl)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {a : Circle × Icc (0 : ℝ) 1 → S}

omit [T2Space S] in
/-- A collar of the boundary maps the neighbourhoods of each point below its top to
neighbourhoods. -/
theorem image_collar_mem_nhds (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (hbd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S) {p : Circle × Icc (0 : ℝ) 1}
    (hp : (p.2 : ℝ) < 1) {U : Set (Circle × Icc (0 : ℝ) 1)} (hU : U ∈ 𝓝 p) :
    a '' U ∈ 𝓝 (a p) := by
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  rcases p.2.2.1.lt_or_eq with h0 | h0
  · obtain ⟨Φ, hmem, heq⟩ := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint has
      (AnnulusExtension.isInteriorPoint_annulus h0 hp) (hbij p)
    rw [heq hmem]
    refine mem_of_superset (Φ.toOpenPartialHomeomorph.map_nhds_eq hmem ▸
      image_mem_map (inter_mem hU (Φ.open_source.mem_nhds hmem))) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.1, heq hq.2⟩
  · -- at the bottom, reparametrise the height by the half line
    obtain ⟨z, s⟩ := p
    obtain rfl : s = ⊥ := Subtype.ext (h0.symm.trans (Icc.coe_bot (0 : ℝ) 1).symm)
    let ρ : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun h =>
      projIcc 0 1 zero_le_one (halfLineCoord h / (1 + halfLineCoord h))
    have hσv : ∀ h, (ρ h : ℝ) = halfLineCoord h / (1 + halfLineCoord h) := fun h => by
      have h0 : 0 ≤ halfLineCoord h := h.2
      exact congrArg Subtype.val (projIcc_of_mem _
        ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩)
    have hσs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ρ := by
      have hc : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ halfLineCoord :=
        (EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp (𝓡∂ 1).contMDiff
      have hq : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
          (fun h => halfLineCoord h / (1 + halfLineCoord h)) := fun h =>
        (((contDiffAt_id (𝕜 := ℝ) (n := ∞)).div (contDiffAt_const.add contDiffAt_id) (by
          have : 0 ≤ halfLineCoord h := h.2
          simp only [id]; simp only [halfLineCoord] at this ⊢; linarith)).contMDiffAt).comp h (hc h)
      refine contMDiffOn_projIcc.comp_contMDiff hq fun h => ?_
      rw [← hσv h]
      exact (ρ h).2
    have hmk : halfLineCoord (halfLineMk 0) = 0 := by simp [halfLineCoord, halfLineMk]
    have hσ0 : ρ (halfLineMk 0) = ⊥ := Subtype.ext (by rw [hσv, hmk]; simp)
    have hσd : HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) ρ (halfLineMk 0)
        ((1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
      refine Manifold.hasMFDerivAt_halfLine_icc_of_lt (φ := fun t => t / (1 + t)) hσv ?_
        (by rw [hσv, hmk]; norm_num)
      rw [hmk]
      have h := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
      exact h.congr_deriv (by simp)
    let c : EuclideanHalfSpace 1 × Circle → S := fun q => a (q.2, ρ q.1)
    have hκ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
        (fun q : EuclideanHalfSpace 1 × Circle => (q.2, ρ q.1)) :=
      contMDiff_snd.prodMk (hσs.comp contMDiff_fst)
    have hκd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1))
        (fun q : EuclideanHalfSpace 1 × Circle => (q.2, ρ q.1)) (halfLineMk 0, z)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).prod
          (((1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
            (ContinuousLinearMap.fst ℝ _ _))) :=
      (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 1) (halfLineMk 0, z)).prodMk
        (hσd.comp (halfLineMk 0, z) (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 1) (halfLineMk 0, z)))
    have hcd : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, z)) := by
      rw [show mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, z) = _ from
        (((has.mdifferentiableAt (by simp)).hasMFDerivAt).comp (halfLineMk 0, z) hκd).mfderiv]
      refine (hbij _).comp ⟨fun u v h => ?_, fun u => ⟨(u.2, u.1), Prod.ext rfl (one_smul ℝ u.2)⟩⟩
      exact Prod.ext ((one_smul ℝ u.1).symm.trans ((congrArg Prod.snd h).trans (one_smul ℝ v.1)))
        (congrArg Prod.fst h)
    obtain ⟨Φ, hmem, heq⟩ := Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv
      (has.comp hκ) z hcd (Eventually.of_forall fun b => hbd ⟨(b, ρ (halfLineMk 0)), by
        rw [hσ0]; exact Icc.coe_bot (0 : ℝ) 1, rfl⟩)
    have h : c '' ((fun q : EuclideanHalfSpace 1 × Circle => (q.2, ρ q.1)) ⁻¹' U) ∈
        𝓝 (c (halfLineMk 0, z)) := by
      have hV : (fun q : EuclideanHalfSpace 1 × Circle => (q.2, ρ q.1)) ⁻¹' U ∈
          𝓝 (halfLineMk 0, z) := hκ.continuous.continuousAt.preimage_mem_nhds (by
        show U ∈ 𝓝 (z, ρ (halfLineMk 0))
        rwa [hσ0])
      rw [show c (halfLineMk 0, z) = Φ (halfLineMk 0, z) from heq hmem]
      refine mem_of_superset (Φ.toOpenPartialHomeomorph.map_nhds_eq hmem ▸
        image_mem_map (inter_mem hV (Φ.open_source.mem_nhds hmem))) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq.1, heq hq.2⟩
    rw [show c (halfLineMk 0, z) = a (z, ⊥) by simp [c, hσ0]] at h
    exact mem_of_superset h (by rintro _ ⟨q, hq, rfl⟩; exact ⟨_, hq, rfl⟩)

/-- The twist of a collar acts at the point of parameter `1` of its bottom by conjugation by the
inverse of the bottom loop. -/
theorem mapOfEq_collarTwist (ha : IsEmbedding a)
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (hbd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S) {f : C(S, S)}
    (hfa : ∀ p, f (a p) = a (twist 1 p)) (hfo : ∀ y, y ∉ range a → f y = y) {x : S}
    (hx : a (1, ⊥) = x) (hfx : f x = x) (p : FundamentalGroup S x) :
    FundamentalGroup.mapOfEq f hfx p =
      (bottomClass ha.continuous hx)⁻¹ * p * bottomClass ha.continuous hx := by
  have hclosed : IsClosed (range a) := (isCompact_range ha.continuous).isClosed
  set W : Set S := a '' {q | (q.2 : ℝ) < 1}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun y ⟨q, hq, hqy⟩ => hqy ▸
    image_collar_mem_nhds has hor hbd hq
      ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).mem_nhds hq)
  let θ : unitInterval → Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun t q =>
    (q.1 * Circle.exp (2 * Real.pi * t * (profile q.2 - 1)), q.2)
  have hθc : Continuous (uncurry θ) := by
    have := contDiff_profile.continuous
    fun_prop
  have htop : ∀ t q, ¬ ((q.2 : ℝ) < 1) → θ t q = q := fun t q hq => by
    have h1 : profile (q.2 : ℝ) = 1 := profile_of_ge (by linarith)
    simp [θ, h1]
  let F : unitInterval × S → S := fun y => AnnulusExtension.extend a (θ y.1) y.2
  have hFa : ∀ t q, F (t, a q) = a (θ t q) := fun t q =>
    AnnulusExtension.extend_apply ha.injective _ q
  have hFW : ∀ t y, y ∉ W → F (t, y) = y := fun t y hy => by
    by_cases hr : y ∈ range a
    · obtain ⟨q, rfl⟩ := hr
      rw [hFa, htop t q fun hq => hy ⟨q, hq, rfl⟩]
    · exact AnnulusExtension.extend_of_notMem _ hr
  have hFc : Continuous F := by
    have hcover : {y : unitInterval × S | y.2 ∈ range a} ∪ {y | y.2 ∉ W} = univ :=
      eq_univ_of_forall fun y => (em (y.2 ∈ range a)).imp id fun h hy =>
        h (image_subset_range _ _ hy)
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hclosed.preimage continuous_snd)
      (hW.isClosed_compl.preimage continuous_snd)
    · rw [continuousOn_iff_continuous_domRestrict]
      let e := ha.toHomeomorph
      have : {y : unitInterval × S | y.2 ∈ range a}.domRestrict F =
          fun y => a (θ y.1.1 (e.symm ⟨y.1.2, y.2⟩)) := by
        funext y
        obtain ⟨q, hq⟩ := y.2
        have hs : (⟨y.1.2, y.2⟩ : range a) = e q := Subtype.ext hq.symm
        rw [hs, e.symm_apply_apply, domRestrict_apply]
        exact (congrArg (fun z => F (y.1.1, z)) hq.symm).trans (hFa _ q)
      rw [this]
      exact ha.continuous.comp (hθc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))
    · exact continuousOn_snd.congr fun y hy => hFW _ _ hy
  let H : (ContinuousMap.id S).Homotopy f :=
    { toFun := F
      continuous_toFun := hFc
      map_zero_left := fun y => by
        by_cases hy : y ∈ range a
        · obtain ⟨q, rfl⟩ := hy
          rw [hFa]
          simp [θ]
        · exact AnnulusExtension.extend_of_notMem _ hy
      map_one_left := fun y => by
        by_cases hy : y ∈ range a
        · obtain ⟨q, rfl⟩ := hy
          rw [hFa, hfa, twist_apply]
          refine congrArg a (Prod.ext (congrArg (q.1 * ·) ?_) rfl)
          simp [mul_sub, Circle.exp_sub]
        · exact (AnnulusExtension.extend_of_notMem _ hy).trans (hfo y hy).symm }
  set L := (FundamentalGroup.circleLoop (bottomCircle ha.continuous)).cast hx.symm hx.symm
  have hτ : ∀ t, L.symm t = H (t, x) := fun t => by
    have h0 : profile (0 : ℝ) = 0 := profile_of_le (by norm_num)
    subst hx
    refine Eq.trans ?_ (hFa t (1, ⊥)).symm
    simp [θ, L, h0, FundamentalGroup.circleLoop, bottomCircle, mul_sub, Circle.exp_sub]
  have key := mul_mapOfEq_track H hfx hτ p
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L.symm) =
    (bottomClass ha.continuous hx)⁻¹ from rfl] at key
  rw [key, mul_assoc, inv_mul_cancel, mul_one]

/-- A left boundary twist acts at a point of the boundary on its collar by conjugation by the
bottom loop. -/
theorem boundaryAction_eq_conj (ha : IsEmbedding a)
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (hbd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    (f : diffeoGroup o (∅ : Set S))
    (hfa : ∀ p, (f : S ≃ₜ S) (a p) = a (twist 1 p)) (hfo : ∀ y, y ∉ range a → (f : S ≃ₜ S) y = y)
    {t : Mod o (∅ : Set S)} (ht : QuotientGroup.mk f = t⁻¹) {x : S} (hx : a (1, ⊥) = x)
    (hxb : x ∈ (𝓡∂ 2).boundary S) :
    boundaryAction hxb t = MulAut.conj (bottomClass ha.continuous hx) := by
  rw [← inv_inj, ← map_inv, ← map_inv, ← ht]
  refine MulEquiv.ext fun p => ?_
  rw [boundaryAction_mk_apply, MulAut.conj_apply, inv_inv]
  exact mapOfEq_collarTwist ha has hor hbd hfa hfo hx _ p

end StableMappingClass
