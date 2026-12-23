/-
Product spin structures at the ends of the cylinder, and their uniqueness.
-/
import Canon.Lemmas.SpinTQFT.Rigid.CylinderSpin
import Canon.Lemmas.SpinTQFT.Rigid.SeamFrames
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.FundamentalGroup.FibreLoop
import Canon.Lemmas.Manifold.FrameBundleTransport

/-!
# Product spin structures at the ends

The frames of the ends of a cylinder are adapted frames, so a product structure restricts to the
surface at both ends; so every spin surface has a product cylinder.  Two product structures
differ by a change of marks that leaves the adapted frames alone.

## Main results

* `BordismB.IsProductSpin.isSpinRestriction_inCollar`, `isSpinRestriction_outCollar`
* `BordismB.IsProductSpin.exists_gauge`
* `BordismB.ExtendedSpinBordism.exists_isCylinder`
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace BordismB

open Manifold.OrientedFrameBundle

variable {m : ℕ} {M : ClosedOrientedManifold m}

/-- A function of the coordinate of the half line with values in the segment moves the unit
vector at the end with the speed of the function. -/
theorem mfderiv_comp_halfLine_unit {c : EuclideanHalfSpace 1 → ℝ} {f : ℝ → ℝ} {d : ℝ}
    (hc : ∀ t, c t = f (Manifold.halfLineCoord t)) (hf : HasDerivAt f d 0) (s : ℝ) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) c (Manifold.halfLineMk 0)
      (s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = (s * d : ℝ) := by
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
  have hf' : HasDerivAt f d (Manifold.halfLineCoord (Manifold.halfLineMk 0)) := by rwa [h0]
  have h := hf'.hasFDerivAt.hasMFDerivAt.comp (Manifold.halfLineMk 0)
    (Manifold.hasMFDerivAt_halfLineCoord (Manifold.halfLineMk 0))
  rw [show c = f ∘ Manifold.halfLineCoord from funext hc, h.mfderiv]
  show ((s • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0) • d = s * d
  simp

/-- The frames of an end are adapted, the collar leaving it along the segment. -/
theorem isEndFrame_cylinderFrame {c : EuclideanHalfSpace 1 × M.carrier → (cylinder M).carrier}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (t₀ : Icc (0 : ℝ) 1) (s : ℝ)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hsd : s * d = 1)
    (hfst : ∀ z, ((cylinderDiffeomorph M (c z)).1 : ℝ) = f (Manifold.halfLineCoord z.1))
    (hsnd : ∀ z, (cylinderDiffeomorph M (c z)).2 = z.2)
    (hzero : ∀ x, (cylinderDiffeomorph M (c (Manifold.halfLineMk 0, x))).1 = t₀)
    (p : Manifold.OrientedFrameBundle M.orientation) :
    (cylinder M).IsEndFrame c s p (cylinderFrame M (t₀, p)) := by
  have hx : (cylinderFrame M (t₀, p)).1.1 = c (Manifold.halfLineMk 0, p.1.1) :=
    (cylinderDiffeomorph M).injective
      ((proj_cylinderFrame (t₀, p)).trans
        (Prod.ext (hzero _).symm (hsnd (Manifold.halfLineMk 0, p.1.1)).symm))
  obtain ⟨g0, g1, g2, g3⟩ := isAdapted_cylinderFrame t₀ p
  have hd : MDifferentiable (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) :=
    (cylinderDiffeomorph M).mdifferentiable (by simp)
  have hfst' : MDifferentiable (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ)
      (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (n := 1) |>.mdifferentiable one_ne_zero).comp
      (mdifferentiable_fst.comp hd)
  have hsnd' : MDifferentiable (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) :=
    mdifferentiable_snd.comp hd
  have hinj : ∀ u v : TangentBundle (𝓡∂ (m + 1)) (cylinder M).carrier, u.1 = v.1 →
      (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) u).2 =
        (tangentMap (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun w => ((cylinderDiffeomorph M w).1 : ℝ)) v).2 →
      tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) u =
        tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2) v → u = v := by
    intro u v h0 h1 h2
    rw [(tangentMap_fst_snd u).1, (tangentMap_fst_snd v).1] at h1
    rw [(tangentMap_fst_snd u).2, (tangentMap_fst_snd v).2] at h2
    have e : ∀ w, tangentMap ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (cylinderDiffeomorph M).symm
        (tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) w) = w := fun w => by
      rw [← tangentMap_comp_at w ((cylinderDiffeomorph M).symm.mdifferentiable (by simp) _) (hd _),
        show (cylinderDiffeomorph M).symm ∘ (cylinderDiffeomorph M) = id from
          funext (cylinderDiffeomorph M).symm_apply_apply, tangentMap_id]
      rfl
    rw [← e u, ← e v]
    congr 1
    set a := tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) u with ha
    set b := tangentMap (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (cylinderDiffeomorph M) v with hb
    have hab : a.1 = b.1 := congrArg (cylinderDiffeomorph M) h0
    obtain ⟨⟨a₁, a₂⟩, va⟩ := a
    obtain ⟨⟨b₁, b₂⟩, vb⟩ := b
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    refine congrArg (Bundle.TotalSpace.mk _)
      (Prod.ext ?_ (eq_of_heq (Bundle.TotalSpace.mk.inj h2).2))
    rw [Models.Interval.eq_smul_one a₁ va.1, Models.Interval.eq_smul_one a₁ vb.1,
      ← Models.Interval.dval_eq, ← Models.Interval.dval_eq]
    exact congrArg (fun r : ℝ => r • (1 : TangentSpace (𝓡∂ 1) a₁)) h1
  have hline : MDifferentiable (𝓡∂ 1) (𝓡∂ (m + 1)) fun t => c (t, p.1.1) :=
    (hc.mdifferentiable (by simp)).comp (mdifferentiable_id.prodMk mdifferentiable_const)
  have hslice : MDifferentiable (𝓡 m) (𝓡∂ (m + 1)) fun x => c (Manifold.halfLineMk 0, x) :=
    (hc.mdifferentiable (by simp)).comp (mdifferentiable_const.prodMk mdifferentiable_id)
  refine ⟨hx, hinj _ _ ?_ ?_ ?_, fun i => hinj _ _ ?_ ?_ ?_⟩
  · rw [← totalSpaceMk_vec]
    exact hx
  · rw [g1, ← tangentMap_comp_at _ (hfst' _) (hline _)]
    exact ((mfderiv_comp_halfLine_unit (fun t => hfst (t, p.1.1)) hf s).trans hsd).symm
  · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · rw [← totalSpaceMk_vec]
      show (cylinderDiffeomorph M _).2 = (cylinderDiffeomorph M _).2
      rw [hx]
      rfl
    · rw [g2, ← tangentMap_comp_at _ (hsnd' _) (hline _),
        show ((fun w => (cylinderDiffeomorph M w).2) ∘ fun t => c (t, p.1.1)) = fun _ => p.1.1 from
          funext fun t => hsnd _]
      show _ = mfderiv (𝓡∂ 1) (𝓡 m) (fun _ : EuclideanHalfSpace 1 => p.1.1) _ _
      rw [mfderiv_const]
      rfl
  · obtain ⟨b, -, hv⟩ := p.2
    rw [← totalSpaceMk_vec (cylinderFrame M (t₀, p)), hv]
    exact hx
  · obtain ⟨b, -, hv⟩ := p.2
    rw [(g3 i).1, ← tangentMap_comp_at _ (hfst' _) (hslice _), hv,
      show ((fun w => ((cylinderDiffeomorph M w).1 : ℝ)) ∘
        fun x => c (Manifold.halfLineMk 0, x)) = fun _ => (t₀ : ℝ) from
          funext fun x => congrArg Subtype.val (hzero x)]
    show _ = mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun _ : M.carrier => (t₀ : ℝ)) _ _
    rw [mfderiv_const]
    rfl
  · rw [(g3 i).2, ← tangentMap_comp_at _ (hsnd' _) (hslice _),
      show ((fun w => (cylinderDiffeomorph M w).2) ∘ fun x => c (Manifold.halfLineMk 0, x)) = id
        from funext fun x => hsnd _, tangentMap_id]
    rfl

/-- The profile of the collars starts with speed one. -/
theorem hasDerivAt_collarProfile_zero : HasDerivAt collarProfile 1 0 :=
  ((hasDerivAt_id' (0 : ℝ)).div (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1)
    (by norm_num)).congr_deriv (by simp)

/-- The frames of the incoming end are the adapted frames at the time `0`. -/
theorem isEndFrame_cylinderFrame_zero (p : Manifold.OrientedFrameBundle M.orientation) :
    (cylinder M).IsEndFrame (cylinder M).inCollar 1 p
      (cylinderFrame M (⟨0, by simp⟩, p)) := by
  refine isEndFrame_cylinderFrame (cylinder M).isLocalDiffeomorph_inCollar.contMDiff _ 1
    hasDerivAt_collarProfile_zero
    (one_mul 1) (fun z => cylinderInCollar_fst z) (fun z => rfl) (fun x => Subtype.ext ?_) p
  show ((cylinderInCollar M.carrier (Manifold.halfLineMk 0, x)).1 : ℝ) = 0
  rw [cylinderInCollar_fst]
  simp [collarProfile]

/-- The frames of the outgoing end are the adapted frames at the time `1`. -/
theorem isEndFrame_cylinderFrame_one (p : Manifold.OrientedFrameBundle M.orientation) :
    (cylinder M).IsEndFrame (cylinder M).outCollar (-1) p
      (cylinderFrame M (⟨1, by simp⟩, p)) := by
  refine isEndFrame_cylinderFrame (cylinder M).isLocalDiffeomorph_outCollar.contMDiff _ (-1)
    (hasDerivAt_collarProfile_zero.const_sub 1)
    (by norm_num) (fun z => cylinderOutCollar_fst z) (fun z => rfl) (fun x => Subtype.ext ?_) p
  show ((cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x)).1 : ℝ) = 1
  rw [cylinderOutCollar_fst]
  simp [collarProfile]

namespace IsProductSpin

variable {σ : Manifold.RigidSpinStructure M.orientation}
  {q q' : Manifold.RigidSpinStructure (cylinder M).orientation}

/-- Along adapted frames a product structure is that of the surface. -/
theorem toFun_cylinderFrame (h : IsProductSpin σ q) {p₁ p₂} (γ : Path p₁ p₂) {t₁ t₂}
    (θ : Path t₁ t₂) :
    q.toFun ((θ.prod γ).map (cylinderFrame M).continuous) = σ.toFun γ :=
  h _ _ _ _ _ γ fun _ => isAdapted_cylinderFrame _ _

/-- A product structure restricts to the surface at the incoming end. -/
theorem isSpinRestriction_inCollar (h : IsProductSpin σ q) :
    (cylinder M).IsSpinRestriction (cylinder M).inCollar 1 q σ := fun _ _ γ =>
  ⟨_, _, ((Path.refl _).prod γ).map (cylinderFrame M).continuous,
    fun t => isEndFrame_cylinderFrame_zero (γ t), h.toFun_cylinderFrame γ _⟩

/-- A product structure restricts to the surface at the outgoing end. -/
theorem isSpinRestriction_outCollar (h : IsProductSpin σ q) :
    (cylinder M).IsSpinRestriction (cylinder M).outCollar (-1) q σ := fun _ _ γ =>
  ⟨_, _, ((Path.refl _).prod γ).map (cylinderFrame M).continuous,
    fun t => isEndFrame_cylinderFrame_one (γ t), h.toFun_cylinderFrame γ _⟩

/-- **Product structures are unique relative to the adapted frames.** -/
theorem exists_gauge (hm : 0 < m) (h : IsProductSpin σ q) (h' : IsProductSpin σ q') :
    ∃ u : Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ,
      (∀ z, u (cylinderFrame M z) = 1) ∧ q'.transport = q.transport.gauge u := by
  classical
  -- agreement over one point
  have hfib : ∀ {b : Manifold.OrientedFrameBundle (cylinder M).orientation} (ℓ : Path b b),
      (∀ t, proj (ℓ t) = proj b) → q.toFun ℓ = q'.toFun ℓ := by
    intro b ℓ hℓ
    let v : C({p : Manifold.OrientedFrameBundle (cylinder M).orientation //
        proj p ∈ (univ : Set (cylinder M).carrier)},
        Manifold.OrientedFrameBundle (cylinder M).orientation) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have e := PathTransport.eq_of_forall_proj_eq (q.transport.comap v) (q'.transport.comap v)
      (fun p hp i j hij => ((q.transport.toFun_congr _ _ fun _ => rfl).trans
        (q.map_rotationLoop p i j hij)).trans ((q'.transport.toFun_congr _ _ fun _ => rfl).trans
          (q'.map_rotationLoop p i j hij)).symm)
      (ℓ.subtypeMk fun _ => mem_univ _) hℓ
    exact ((q.transport.toFun_congr _ _ fun _ => rfl).trans e).trans
      (q'.transport.toFun_congr _ _ fun _ => rfl)
  -- agreement between adapted frames
  have hpath : ∀ {z₁ z₂} (γ : Path (cylinderFrame M z₁) (cylinderFrame M z₂)),
      q.toFun γ = q'.toFun γ := by
    intro z₁ z₂ γ
    let θ : C(unitInterval, Icc (0 : ℝ) 1) :=
      ⟨fun t => (cylinderDiffeomorph M (proj (γ t))).1, continuous_fst.comp
        ((cylinderDiffeomorph M).continuous.comp (proj.continuous.comp γ.continuous))⟩
    obtain ⟨α, hα0, hα⟩ := exists_lift M.orientation
      ((cylinderFoot M).comp γ.toContinuousMap) z₁.2 (by
        show z₁.2.1.1 = (cylinderDiffeomorph M (proj (γ 0))).2
        rw [γ.source, proj_cylinderFrame])
    have h1 : proj (α 1) = proj z₂.2 := by
      rw [hα 1]
      show (cylinderDiffeomorph M (proj (γ 1))).2 = _
      rw [γ.target, proj_cylinderFrame]
      rfl
    obtain ⟨β, hβ⟩ := exists_path_forall_proj_eq (α 1) z₂.2 h1
    let δ : Path z₁.2 z₂.2 := Path.trans (⟨α, hα0, rfl⟩ : Path z₁.2 (α 1)) β
    let θ' : Path z₁.1 z₂.1 := Path.trans (⟨θ, by
        show (cylinderDiffeomorph M (proj (γ 0))).1 = _
        rw [γ.source, proj_cylinderFrame], by
        show (cylinderDiffeomorph M (proj (γ 1))).1 = _
        rw [γ.target, proj_cylinderFrame]⟩ : Path z₁.1 z₂.1) (Path.refl _)
    let Δ : Path (cylinderFrame M z₁) (cylinderFrame M z₂) :=
      (θ'.prod δ).map (cylinderFrame M).continuous
    have hval : q.toFun Δ = q'.toFun Δ :=
      (h.toFun_cylinderFrame δ θ').trans (h'.toFun_cylinderFrame δ θ').symm
    have hnull : ((γ.trans Δ.symm).map (proj (o := (cylinder M).orientation)).continuous).Homotopic
        (Path.refl _) := by
      have hsame : (Δ.map (proj (o := (cylinder M).orientation)).continuous).Homotopic
          (γ.map (proj (o := (cylinder M).orientation)).continuous) := by
        have he : Δ.map (proj (o := (cylinder M).orientation)).continuous =
            (γ.map proj.continuous).trans (Path.refl _) := by
          refine Path.ext (funext fun t => (cylinderDiffeomorph M).injective ?_)
          refine (proj_cylinderFrame ((θ'.prod δ) t)).trans ?_
          show (θ' t, (δ t).1.1) = cylinderDiffeomorph M (((γ.map _).trans _) t)
          simp only [θ', δ, Path.trans_apply]
          split_ifs with ht
          · exact Prod.ext rfl (hα _)
          · refine Prod.ext ?_ ?_
            · show z₂.1 = (cylinderDiffeomorph M (proj (cylinderFrame M z₂))).1
              rw [proj_cylinderFrame]
            · show (β _).1.1 = (cylinderDiffeomorph M (proj (cylinderFrame M z₂))).2
              rw [proj_cylinderFrame]
              exact (hβ _).trans h1
        rw [he]
        exact ⟨Path.Homotopy.transRefl _⟩
      rw [Path.map_trans]
      exact (Path.Homotopic.hcomp hsame.symm (Path.Homotopic.refl _)).trans
        (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm _⟩)
    obtain ⟨ℓ, hℓ, he⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one proj
      (exists_isOpen_transport (cylinder M).orientation) _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans Δ.symm)))
      (Path.Homotopic.Quotient.eq.2 hnull)
    have hh : ℓ.Homotopic (γ.trans Δ.symm) := Path.Homotopic.Quotient.eq.1 he
    have hl := hfib ℓ hℓ
    rw [← q.transport_toFun, ← q'.transport_toFun, q.transport.map_homotopic hh,
      q'.transport.map_homotopic hh, PathTransport.map_trans, PathTransport.map_trans,
      PathTransport.toFun_symm, PathTransport.toFun_symm] at hl
    simp only [Manifold.RigidSpinStructure.transport_toFun, hval] at hl
    exact mul_right_cancel hl
  -- every frame is joined to an adapted one
  have hjoin : ∀ b : Manifold.OrientedFrameBundle (cylinder M).orientation,
      ∃ z, ∃ _ : Path (cylinderFrame M z) b, True := fun b => by
    obtain ⟨p, hp⟩ := exists_proj_eq M.orientation (by simpa using hm) (cylinderFoot M b)
    obtain ⟨γ, -⟩ := exists_path_forall_proj_eq
      (cylinderFrame M ((cylinderDiffeomorph M (proj b)).1, p)) b
      ((cylinderDiffeomorph M).injective ((proj_cylinderFrame _).trans (Prod.ext rfl hp)))
    exact ⟨_, γ, trivial⟩
  choose Z Γ _ using hjoin
  refine ⟨fun b => (q.transport.toFun (Γ b))⁻¹ * q'.transport.toFun (Γ b), fun z => ?_,
    PathTransport.ext' fun {b b'} γ => ?_⟩
  · show (q.toFun (Γ _))⁻¹ * q'.toFun (Γ _) = 1
    rw [hpath (Γ (cylinderFrame M z)), inv_mul_cancel]
  · have e : q.transport.toFun ((Γ b).trans (γ.trans (Γ b').symm)) =
        q'.transport.toFun ((Γ b).trans (γ.trans (Γ b').symm)) := hpath _
    simp only [PathTransport.map_trans, PathTransport.toFun_symm] at e
    rw [PathTransport.gauge_toFun]
    calc q'.transport.toFun γ = (q'.transport.toFun (Γ b))⁻¹ * (q'.transport.toFun (Γ b) *
          (q'.transport.toFun γ * (q'.transport.toFun (Γ b'))⁻¹)) * q'.transport.toFun (Γ b') := by
          group
      _ = (q'.transport.toFun (Γ b))⁻¹ * (q.transport.toFun (Γ b) *
          (q.transport.toFun γ * (q.transport.toFun (Γ b'))⁻¹)) * q'.transport.toFun (Γ b') := by
          rw [e]
      _ = _ := by simp only [mul_inv_rev, inv_inv, mul_assoc]

end IsProductSpin

namespace ExtendedSpinBordism

/-- **Every spin surface has a product cylinder.** -/
theorem exists_isCylinder (S : ExtendedSpinSurface) : ∃ W : ExtendedSpinBordism S S, W.IsCylinder := by
  obtain ⟨q, hq⟩ := exists_isProductSpin S.spin
  exact ⟨_, isCylinder_iff.2
    ⟨q, hq.isSpinRestriction_inCollar, hq.isSpinRestriction_outCollar, hq, rfl⟩⟩

end ExtendedSpinBordism

end BordismB

end
