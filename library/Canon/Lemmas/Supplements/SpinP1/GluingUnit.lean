/-
The product cylinder is a unit for the gluing of spin bordisms with p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.CylinderUnit
import Canon.Lemmas.Supplements.SpinP1.FrameSlide
import Canon.Lemmas.Supplements.SpinP1.Gluing
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds

/-!
# The unit laws for spin bordisms with `p₁`-structure

A gluing of a spin bordism with `p₁`-structure and the product cylinder over its target, or over its
source, is equivalent to the bordism.  The bordism is itself a gluing of the two: its collar is
moved inwards and the cylinder fills the gap.

## Main results

* `Supplements.SpinP1.equiv_of_isGluing_cylinder_right`: the cylinder over the target.
* `Supplements.SpinP1.equiv_of_isGluing_cylinder_left`: the cylinder over the source.
-/

open BordismB Set Function Manifold Manifold.OrientedFrameBundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

/-- The frames of an end in terms of the differential of the collar. -/
theorem isEndFrame_of_tangentMap {m : ℕ} {M N P : ClosedOrientedManifold m} {W : BordismB M N}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c) {s : ℝ}
    {p : OrientedFrameBundle P.orientation} {a : OrientedFrameBundle W.orientation}
    (h : a.1.1 = c (halfLineMk 0, p.1.1))
    (h₀ : a.1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0) =
      tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c
        ⟨(halfLineMk 0, p.1.1), (EuclideanSpace.single (0 : Fin 1) s, 0)⟩)
    (h₁ : ∀ i : Fin m, a.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ) =
      tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c
        ⟨(halfLineMk 0, p.1.1), (0, vec p (Fin.cast finrank_euclideanSpace_fin.symm i))⟩) :
    W.IsEndFrame c s p a := by
  refine ⟨h, h₀.trans ?_, fun i => (h₁ i).trans ?_⟩
  · refine (congrArg (tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c) ?_).trans
      (tangentMap_comp_at (f := fun t : EuclideanHalfSpace 1 => (t, p.1.1)) _ (hc _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).symm
    rw [tangentMap_prod_left]
    refine congrArg (Bundle.TotalSpace.mk _) (Prod.ext (PiLp.ext fun i => ?_) rfl)
    rw [Subsingleton.elim i 0]
    simp
  · refine (congrArg (tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c) ?_).trans
      (tangentMap_comp_at (f := fun x : P.carrier => (halfLineMk 0, x)) _ (hc _)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).symm
    rw [tangentMap_prod_right, ← totalSpaceMk_vec p]

/-- The frames of the ends lie over the boundary. -/
theorem mem_boundary_of_mem_endFrames {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {a : OrientedFrameBundle W.orientation} (h : a ∈ W.endFrames) :
    a.1.1 ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq]
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  rcases h with ⟨p, h⟩ | ⟨p, h⟩
  · exact Or.inl ⟨_, h0, h.1.symm⟩
  · exact Or.inr ⟨_, h0, h.1.symm⟩

/-- Two product structures on a cylinder are isomorphic relative to the frames of the ends. -/
theorem isPullback_id_of_isProductSpin {P : ClosedOrientedManifold 2}
    {ϱ : RigidSpinStructure P.orientation} {r r' : RigidSpinStructure (cylinder P).orientation}
    (h : IsProductSpin ϱ r) (h' : IsProductSpin ϱ r') :
    r.IsPullback id r' (cylinder P).endFrames := by
  obtain ⟨u, hu, e⟩ := h'.exists_gauge two_pos h
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨u, ?_, RigidSpinStructure.transport_injective e⟩
  rintro a (⟨p, h⟩ | ⟨p, h⟩)
  · rw [h.eq (isEndFrame_cylinderFrame_zero p), hu]
  · rw [h.eq (isEndFrame_cylinderFrame_one p), hu]

/-- **A product cylinder in a collar.**  Let a collar `c` of a bordism be shifted by a map `j₁`, and
a cylinder be mapped into the gap by a map `j₂`.  A spin structure of the bordism is isomorphic,
relative to the frames of the ends, to one that pulls back along `j₁` to itself and along `j₂` to
the product structure. -/
theorem exists_spin_collar {M N P : ClosedOrientedManifold 2} (W : BordismB M N)
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (ho : (halfLine.prod P.orientation).Preserves W.orientation c ∨
      (halfLine.prod P.orientation).Reverses W.orientation c)
    (hb : ∀ p, c p ∈ (𝓡∂ 3).boundary W.carrier → halfLineCoord p.1 = 0) {s : ℝ}
    {q : RigidSpinStructure W.orientation} {ϱ : RigidSpinStructure P.orientation}
    (hq : W.IsSpinRestriction c s q ϱ) {γ σ : ℝ → ℝ} (hγ : IsCylinderReparam γ)
    (hσ : IsCollarShift σ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, g t = γ u ∧ deriv g t = s * deriv γ u)
    {r : RigidSpinStructure (cylinder P).orientation} (hr : IsProductSpin ϱ r)
    (hf₁ : W.orientation.Preserves W.orientation (collarTwist c σ))
    (hd₁ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 (collarTwist c σ)) {j₂ : (cylinder P).carrier → W.carrier}
    (e₂ : j₂ = fun w => c (halfLineMk (g (P1Cylinder.height P w)), P1Cylinder.proj P w))
    (hf₂ : (cylinder P).orientation.Preserves W.orientation j₂)
    (hd₂ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j₂) :
    ∃ q' : RigidSpinStructure W.orientation, q'.IsPullback id q W.endFrames ∧
      q.IsPullback (collarTwist c σ) q' univ ∧ r.IsPullback j₂ q' (cylinder P).endFrames := by
  obtain ⟨κ, μ, hκ, hμ, hμ_pos, hκ₀, hμ₀, hκR, hμR, hγκ, hσκ⟩ := exists_slide hγ hσ
  obtain ⟨Φ, F, hΦ, hF⟩ := exists_frameSlide hc hinj ho hb hκ hμ (fun t _ => hμ_pos t) hκ₀ hμ₀
    hκR hμR
  obtain ⟨q', hq', e⟩ := exists_spin_comap_of_homotopy F hF q
  refine ⟨q', hq'.mono fun a => mem_boundary_of_mem_endFrames, ?_, ?_⟩
  · refine (RigidSpinStructure.isPullback_iff hf₁ hd₁).2 ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
    have h0 : ∀ v, collarSlide (𝓡∂ 3) (𝓡 2) c κ μ
        (tangentMap (𝓡∂ 3) (𝓡∂ 3) (collarTwist c σ) v) = v :=
      collarSlide_tangentMap_collarTwist hc hinj hσ.contDiff (fun _ => hσ.nonneg) hσ.eq_self hσκ
    have h : Φ.comp (push hf₁ hd₁) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext ((hΦ _).1.trans ?_)
        (funext fun i => ((hΦ _).2 i).trans (h0 _)))
      refine (congrArg (fun v => (collarSlide (𝓡∂ 3) (𝓡 2) c κ μ v).proj) ?_).trans
        (congrArg Bundle.TotalSpace.proj (h0 ⟨a.1.1, 0⟩))
      exact congrArg (Bundle.TotalSpace.mk _) (map_zero _).symm
    rw [e, ← PathTransport.comap_comp, h]
    exact (PathTransport.gauge_one _).symm
  · have hg₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht => by
      obtain ⟨u, hu, h, -⟩ := hgγ t ht
      exact h ▸ hγ.nonneg hu.1
    have key : ∀ v : TangentBundle (𝓡∂ 3) (cylinder P).carrier,
        collarSlide (𝓡∂ 3) (𝓡 2) c κ μ (tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂ v) =
          tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c ⟨(halfLineMk 0, P1Cylinder.proj P v.proj),
            (EuclideanSpace.single (0 : Fin 1)
              (s * mvfderiv (𝓡∂ 3) (P1Cylinder.height P) v.proj v.2),
              mfderiv (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj P) v.proj v.2)⟩ := by
      intro v
      obtain ⟨u, hu, hgu, hdu⟩ :=
        hgγ (P1Cylinder.height P v.proj) (cylinderDiffeomorph P v.proj).1.2
      let v₀ : TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × P.carrier) :=
        ⟨(halfLineMk 0, P1Cylinder.proj P v.proj), (EuclideanSpace.single (0 : Fin 1)
          (s * mvfderiv (𝓡∂ 3) (P1Cylinder.height P) v.proj v.2),
            mfderiv (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj P) v.proj v.2)⟩
      have hv : tangentMap (𝓡∂ 3) (𝓡∂ 3) j₂ v =
          tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (cylinderSlide (γ u) (deriv γ u) v₀) := by
        rw [e₂]
        refine (P1Cobordism.tangentMap_cylinder_collar P hc hg hg₀ v).trans (congrArg _ ?_)
        rw [hgu, hdu]
        refine congrArg (Bundle.TotalSpace.mk _) (Prod.ext (PiLp.ext fun i => ?_) rfl)
        rw [Subsingleton.elim i 0]
        simp [v₀]
        ring
      have h0 : cylinderSlide 0 1 v₀ = v₀ := by
        have h : halfLineCoord v₀.proj.1 = 0 := halfLineCoord_mk_of_nonneg le_rfl
        exact h ▸ cylinderSlide_self v₀
      rw [hv, collarSlide_cylinderSlide hc hinj κ μ (hγ.nonneg hu.1), (hγκ _ hu).1, (hγκ _ hu).2,
        h0]
    have h : IsProductSpin ϱ (RigidSpinStructure.comap hf₂ hd₂ q') := by
      intro p₁' p₂' γ' p₁ p₂ δ hδ
      obtain ⟨_, _, δ', hδ', hv⟩ := hq p₁ p₂ δ
      refine Eq.trans ?_ hv
      show (q'.transport.comap _).toFun γ' = _
      rw [e]
      refine q.transport.toFun_congr _ δ' fun t => ?_
      refine IsEndFrame.eq ?_ (hδ' t)
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hδ t
      let E : TangentBundle (𝓡 2) P.carrier → ℝ →
          TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (EuclideanHalfSpace 1 × P.carrier) := fun z x =>
        ⟨(halfLineMk 0, z.proj), (EuclideanSpace.single (0 : Fin 1) x, z.2)⟩
      refine isEndFrame_of_tangentMap (hc.mdifferentiable (by simp)) ?_ ?_ fun i => ?_
      · refine (hΦ _).1.trans ((congrArg (fun v => (collarSlide (𝓡∂ 3) (𝓡 2) c κ μ v).proj)
          (congrArg (Bundle.TotalSpace.mk _) (map_zero _).symm)).trans
            ((congrArg Bundle.TotalSpace.proj (key ⟨(γ' t).1.1, 0⟩)).trans ?_))
        exact congrArg (fun x => c (halfLineMk 0, x)) h₀
      · refine ((hΦ _).2 _).trans ((key _).trans (congrArg _ ?_))
        refine congrArg₂ E (x := tangentMap (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj P)
          ((γ' t).1.2 (Fin.cast finrank_euclideanSpace_fin.symm 0))) (x' := ⟨(δ t).1.1, 0⟩)
          (Bundle.TotalSpace.ext ?_ (heq_of_eq h₂)) ((congrArg (s * ·) h₁).trans (mul_one s))
        rw [← totalSpaceMk_vec]
        exact h₀
      · refine ((hΦ _).2 _).trans ((key _).trans (congrArg _ ?_))
        refine (congrArg₂ E (h₃ i).2 ((congrArg (s * ·) (h₃ i).1).trans (mul_zero s))).trans ?_
        rw [← totalSpaceMk_vec (δ t)]
        refine congrArg (Bundle.TotalSpace.mk _) (Prod.ext (PiLp.ext fun i => ?_) rfl)
        simp
    exact (isPullback_id_of_isProductSpin hr h).comp (Orientation.Preserves.id _) hf₂ hf₂
      contMDiff_id hd₂ (RigidSpinStructure.isPullback_comap hf₂ hd₂ q') fun _ _ => trivial

/-- The same for `p₁`-structures: up to homotopy relative to the boundary the structure of the
bordism pulls back along the shift of a collar to itself, and along a cylinder in the gap to the
product structure. -/
theorem exists_p1_collar {M N P : ClosedOrientedManifold 2} (W : BordismB M N)
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (ho : (halfLine.prod P.orientation).Preserves W.orientation c ∨
      (halfLine.prod P.orientation).Reverses W.orientation c)
    (hb : ∀ p, c p ∈ (𝓡∂ 3).boundary W.carrier → halfLineCoord p.1 = 0) {s : ℝ}
    {θ : P1Lift W.orientation 0} {α : P1Lift P.orientation 1} (hθ : W.IsP1Restriction c s θ α)
    {γ σ : ℝ → ℝ} (hγ : IsCylinderReparam γ) (hσ : IsCollarShift σ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hgγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, g t = γ u ∧ deriv g t = s * deriv γ u)
    {β : P1Lift (cylinder P).orientation 0} (hβ : IsProductP1 α β) :
    ∃ φ : P1Lift W.orientation 0, θ.Homotopic φ ∧ θ.IsPullback (collarTwist c σ) φ ∧
      β.IsPullback (fun w => c (halfLineMk (g (P1Cylinder.height P w)), P1Cylinder.proj P w))
        φ := by
  obtain ⟨φ, hφ, h₂, h₁⟩ := exists_homotopic_collarTwist W hc hinj ho hb θ hγ hσ
  refine ⟨φ, hφ, fun x u => (h₂ x u).symm, fun w u => ?_⟩
  obtain ⟨v, hv, hgv, hdv⟩ := hgγ (P1Cylinder.height P w) (cylinderDiffeomorph P w).1.2
  have hg₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht => by
    obtain ⟨u, hu, h, -⟩ := hgγ t ht
    exact h ▸ hγ.nonneg hu.1
  have hv' := P1Cobordism.tangentMap_cylinder_collar P hc hg hg₀ ⟨w, u.2⟩
  refine Eq.trans ?_ ((congrArg (fun v : TangentBundle (𝓡∂ 3) W.carrier =>
    φ.toFun v.proj (u.1, v.2)) hv').symm)
  let d : ℝ := mvfderiv (𝓡∂ 3) (P1Cylinder.height P) w u.2
  let e := mfderiv (𝓡∂ 3) (𝓡 2) (P1Cylinder.proj P) w u.2
  refine (hβ w u).trans ((hθ (P1Cylinder.proj P w) (fun _ => d, e)).symm.trans
    ((h₁ v hv (P1Cylinder.proj P w) 0 (s * d) e).symm.trans ?_))
  rw [Subsingleton.elim u.1 0]
  refine congrArg (fun q : ℝ × ℝ => φ.toFun (c (halfLineMk q.1, P1Cylinder.proj P w))
    (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk q.1, P1Cylinder.proj P w)
      (EuclideanSpace.single (0 : Fin 1) q.2, e))) (Prod.ext hgv.symm ?_ :
        (γ v, deriv γ v * (s * d)) = (g (P1Cylinder.height P w),
          deriv g (P1Cylinder.height P w) * d))
  rw [hdv]
  ring

variable {S T : SpinP1Surface} {W : SpinP1Bordism S T}

/-- **Right unit law**: a gluing of a spin bordism with `p₁`-structure and the product cylinder over
its target is equivalent to the bordism. -/
theorem equiv_of_isGluing_cylinder_right {C : SpinP1Bordism T T} {hf}
    (hC : C.IsMappingCylinder (Diffeomorph.refl _ _ _) hf) {X : SpinP1Bordism S T} {j₁ j₂}
    (h : W.IsGluing C X j₁ j₂) : X.Equiv W := by
  obtain ⟨β, r, k₀, k₁, k₂, k₃, hβ, hr, rfl⟩ := hC
  obtain ⟨γ, hγ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have hG : IsGluing W.bordism (cylinder T.manifold) W.bordism _ _ :=
    isGluing_cylinder_right W.bordism (cylinder T.manifold)
      (cylinderDiffeomorph T.manifold) (cylinderDiffeomorph_inCollar T.manifold)
      (cylinderDiffeomorph_outCollar T.manifold) hσ hγ
  have hg : ContDiff ℝ ∞ fun t => 1 - γ t := contDiff_const.sub hγ.contDiff
  have hgγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, 1 - γ t = 1 - γ (1 - u) ∧
      deriv (fun t => 1 - γ t) t = -1 * deriv (fun u => 1 - γ (1 - u)) u := fun t ht =>
    ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [sub_sub_cancel], by
      rw [IsCylinderReparam.deriv_mirror, sub_sub_cancel]
      simp⟩
  obtain ⟨φ, hφ, hp, hp'⟩ := exists_p1_collar W.bordism W.bordism.isLocalDiffeomorph_outCollar
    W.bordism.injective_outCollar (Or.inr W.bordism.reverses_outCollar)
    W.bordism.halfLineCoord_eq_zero_of_outCollar W.p1_outCollar hγ.mirror hσ hg hgγ hβ
  obtain ⟨q, hq, hs, hs'⟩ := exists_spin_collar W.bordism W.bordism.isLocalDiffeomorph_outCollar
    W.bordism.injective_outCollar (Or.inr W.bordism.reverses_outCollar)
    W.bordism.halfLineCoord_eq_zero_of_outCollar W.spin_outCollar hγ.mirror hσ hg hgγ hr
    hG.preserves_left (hG.contMDiff_left.of_le (by simp)) rfl hG.preserves_right
    (hG.contMDiff_right.of_le (by simp))
  obtain ⟨l₀, l₁, l₂, l₃, hX⟩ := exists_equiv_of_homotopic W hφ hq
  exact equiv_trans (equiv_of_isGluing (X' := ⟨W.bordism, φ, l₀, l₁, q, l₂, l₃⟩) h
    ⟨⟨hG, hs.mono (subset_univ _), hs'⟩, φ, P1Lift.homotopic_equivalence.refl φ, hp, hp'⟩
    (equiv_refl _) (equiv_refl _)) hX

/-- **Left unit law**: a gluing of the product cylinder over the source of a spin bordism with
`p₁`-structure and the bordism is equivalent to the bordism. -/
theorem equiv_of_isGluing_cylinder_left {C : SpinP1Bordism S S} {hf}
    (hC : C.IsMappingCylinder (Diffeomorph.refl _ _ _) hf) {X : SpinP1Bordism S T} {j₁ j₂}
    (h : C.IsGluing W X j₁ j₂) : X.Equiv W := by
  obtain ⟨β, r, k₀, k₁, k₂, k₃, hβ, hr, rfl⟩ := hC
  obtain ⟨γ, hγ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have hσi : ContDiff ℝ ∞ (invFun σ) := by
    have h := MonotoneInterpolation.contDiffOn_invFun hσ.contDiff hσ.deriv_pos
    rwa [hσ.surjective.range_eq, contDiffOn_univ] at h
  let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    ⟨⟨σ, invFun σ, hσ.invFun_apply, hσ.apply_invFun⟩, hσ.contDiff.contMDiff, hσi.contMDiff⟩
  have hG : IsGluing (cylinder S.manifold) W.bordism W.bordism _
      (collarTwist W.bordism.inCollar σ) :=
    isGluing_cylinder_left W.bordism (cylinder S.manifold) (cylinderDiffeomorph S.manifold)
      (cylinderDiffeomorph_inCollar S.manifold) (cylinderDiffeomorph_outCollar S.manifold) hγ Φ
      hσ.strictMono hσ.eq_add_one hσ.eq_self
  have hgγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, γ t = γ u ∧ deriv γ t = 1 * deriv γ u :=
    fun t ht => ⟨t, ht, rfl, (one_mul _).symm⟩
  obtain ⟨φ, hφ, hp, hp'⟩ := exists_p1_collar W.bordism W.bordism.isLocalDiffeomorph_inCollar
    W.bordism.injective_inCollar (Or.inl W.bordism.preserves_inCollar)
    W.bordism.halfLineCoord_eq_zero_of_inCollar W.p1_inCollar hγ hσ hγ.contDiff hgγ hβ
  obtain ⟨q, hq, hs, hs'⟩ := exists_spin_collar W.bordism W.bordism.isLocalDiffeomorph_inCollar
    W.bordism.injective_inCollar (Or.inl W.bordism.preserves_inCollar)
    W.bordism.halfLineCoord_eq_zero_of_inCollar W.spin_inCollar hγ hσ hγ.contDiff hgγ hr
    hG.preserves_right (hG.contMDiff_right.of_le (by simp)) rfl hG.preserves_left
    (hG.contMDiff_left.of_le (by simp))
  obtain ⟨l₀, l₁, l₂, l₃, hX⟩ := exists_equiv_of_homotopic W hφ hq
  exact equiv_trans (equiv_of_isGluing (X' := ⟨W.bordism, φ, l₀, l₁, q, l₂, l₃⟩) h
    ⟨⟨hG, hs', hs.mono (subset_univ _)⟩, φ, P1Lift.homotopic_equivalence.refl φ, hp', hp⟩
    (equiv_refl _) (equiv_refl _)) hX

end Supplements.SpinP1
