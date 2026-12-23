/-
Surgery systems of stabilisations whose spheres carry halves of hyperbolic pairs.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Planes
import Canon.Lemmas.SimplyConnectedFour.Isometry.System
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Classes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Complement

/-!
# The classes of the spheres of a stabilisation

For each stabilisation of a simply connected closed four-manifold `X` there is a surgery system
whose spheres are, in homology, the first halves of orthogonal hyperbolic pairs with orthogonal
isometric to the form of `X`.  Each surgery is placed in a ball off the earlier spheres, so that
these pass unchanged to the sum.

## Main results

* `BordismB.IsSumData.comp_smul`: the two balls of a sum scaled inversely.
* `SimplyConnectedFour.exists_summandClasses`: the class of the sphere of one surgery.
* `SimplyConnectedFour.exists_surgerySystem_classes`: the systems.
-/

open Set Function Filter Topology Metric Manifold
open HandleCalculus HandleCalculus.Wall
open BordismB (IsInteriorSum IsSphereProductSum IsStabilisation IsSumData)
open Manifold.CircleSurgery (sphereChart poleMap poleMap_zero toSphere coe_toSphere flipSphere
  coe_flipSphere negCoord_apply circleVector)
open IntegralForm
open scoped Manifold ContDiff

noncomputable section

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace BordismB

/-- **Scaling the balls of a sum inversely.** -/
theorem IsSumData.comp_smul {A B : ClosedOrientedManifold 3}
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {W W' : BordismB A B} {i₁ : R4 → W.carrier} {i₂ : R4 → S.carrier}
    {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {c : ℝ} (hc : 0 < c) :
    IsSumData o S W W' (i₁ ∘ fun x => c • x) (i₂ ∘ fun x => c⁻¹ • x) j₁ j₂ := by
  have hdiff : ∀ a : ℝ, 0 < a →
      IsLocalDiffeomorph 𝓘(ℝ, R4) 𝓘(ℝ, R4) ∞ (fun x : R4 => a • x) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o).Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, R4) o)
        (fun x : R4 => a • x) := fun a ha => by
    let L : R4 ≃L[ℝ] R4 := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := R4) (Units.mk0 a ha.ne')
    refine ⟨L.toDiffeomorph.isLocalDiffeomorph, fun v => ⟨L.toLinearEquiv, fun u => ?_, ?_⟩⟩
    · exact (DFunLike.congr_fun L.hasFDerivAt.hasMFDerivAt.mfderiv u).symm
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      refine (_root_.Orientation.map_eq_iff_det_pos o L.toLinearEquiv (Fintype.card_fin _)).2 ?_
      have e : (L.toLinearEquiv : R4 →ₗ[ℝ] R4) = a • LinearMap.id := by
        ext v : 1
        simp [L]
      rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos ha _
  obtain ⟨hd, ho⟩ := hdiff c hc
  obtain ⟨hd', ho'⟩ := hdiff c⁻¹ (inv_pos.2 hc)
  have him : (fun x : R4 => c • x) '' ({0}ᶜ : Set R4) = {0}ᶜ := by
    ext x
    refine ⟨?_, fun hx => ⟨c⁻¹ • x, smul_ne_zero (inv_ne_zero hc.ne') hx, by
      simp [smul_smul, hc.ne']⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact smul_ne_zero hc.ne' hy
  exact
    { h with
      left := fun v => IsLocalDiffeomorphAt.comp _ _ (hd v) (h.left _)
      left_inj := h.left_inj.comp (smul_right_injective R4 hc.ne')
      right := fun v => IsLocalDiffeomorphAt.comp _ _ (hd' v) (h.right _)
      right_inj := h.right_inj.comp (smul_right_injective R4 (inv_ne_zero hc.ne'))
      preserves := fun v => Manifold.Orientation.PreservesAt.comp (h.preserves _) (ho v)
        ((h.left _).contMDiffAt.mdifferentiableAt (by simp))
        ((hd v).contMDiffAt.mdifferentiableAt (by simp))
      reverses := fun v => Manifold.Orientation.PreservesAt.comp (h.reverses _) (ho' v)
        ((h.right _).contMDiffAt.mdifferentiableAt (by simp))
        ((hd' v).contMDiffAt.mdifferentiableAt (by simp))
      smooth₁ := by simpa only [Function.comp_apply, smul_zero] using h.smooth₁
      injOn₁ := by simpa only [Function.comp_apply, smul_zero] using h.injOn₁
      smooth₂ := by simpa only [Function.comp_apply, smul_zero] using h.smooth₂
      injOn₂ := by simpa only [Function.comp_apply, smul_zero] using h.injOn₂
      preserves₁ := by simpa only [Function.comp_apply, smul_zero] using h.preserves₁
      preserves₂ := by simpa only [Function.comp_apply, smul_zero] using h.preserves₂
      cover := by simpa only [Function.comp_apply, smul_zero] using h.cover
      inter := by
        rw [Function.comp_apply, Function.comp_apply, smul_zero, smul_zero, image_comp i₁, him]
        exact h.inter
      glue := fun x hx => by
        rw [Function.comp_apply, Function.comp_apply, h.glue _ (smul_ne_zero hc.ne' hx)]
        congr 2
        rw [Manifold.inversion_eq_div_sq_smul, Manifold.inversion_eq_div_sq_smul, norm_smul,
          Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
        congr 1
        have := norm_ne_zero_iff.2 hx
        field_simp }

end BordismB

namespace SimplyConnectedFour

variable {X W V S : ClosedFour}

/-- The class of the sphere of a surgery in the summand `S² × S²`: isotropic, with a dual, the two
detecting every class. -/
theorem exists_summandClasses [SimplyConnectedSpace S.carrier] {u : H₂ S.carrier}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    {P : LinearMap.BilinForm ℤ (H₂ S.carrier)} (hP : IsHomologyIntersectionForm S.orientation P)
    (huu : P u u = 0) (hux : ∃ x, P u x = 1) :
    ∃ w, P w w = 0 ∧ P u w = 1 ∧ ∀ z, P z u = 0 → P z w = 0 → z = 0 := by
  obtain ⟨P', e, f, hP', hee, hff, hef, hspan⟩ := exists_hyperbolicBasis ψ hψ
  obtain rfl : P' = P := (existsUnique_form S.orientation).unique hP' hP
  have hfe : P' f e = 1 := (form_symm hP _ _).trans hef
  have hval : ∀ m n p q : ℤ, P' (m • e + n • f) (p • e + q • f) = m * q + n * p := fun m n p q => by
    simp [map_zsmul, hee, hff, hef, hfe]
  obtain ⟨x, hux⟩ := hux
  obtain ⟨k, l, rfl⟩ := hspan x
  obtain ⟨m, n, rfl⟩ := hspan u
  rw [hval] at huu hux
  refine ⟨(k - k * l * m) • e + (l - k * l * n) • f, ?_, ?_, fun z hzu hzw => ?_⟩
  · rw [hval]
    linear_combination (-2 * k * l) * hux + (k * l) ^ 2 * huu
  · rw [hval]
    linear_combination hux - k * l * huu
  obtain ⟨p, q, rfl⟩ := hspan z
  rw [hval] at hzu hzw
  rcases mul_eq_zero.1 (show m * n = 0 by linarith) with rfl | rfl
  · have hnk : n * k = 1 := by linarith
    have hp : p = 0 := by
      have : p * n = 0 := by linarith
      linear_combination k * this - p * hnk
    subst hp
    have hq : q = 0 := by
      simp only [mul_zero, zero_mul, sub_zero, zero_add] at hzw
      linear_combination n * hzw - q * hnk
    simp [hq]
  · have hml : m * l = 1 := by linarith
    have hq : q = 0 := by
      have : q * m = 0 := by linarith
      linear_combination l * this - q * hml
    subst hq
    have hp : p = 0 := by
      simp only [mul_zero, zero_mul, sub_zero, add_zero] at hzw
      linear_combination m * hzw - p * hml
    simp [hp]

/-- **Surgery systems of stabilisations with their classes.** -/
theorem exists_surgerySystem_classes [SimplyConnectedSpace X.carrier] {γ : H₂ S2}
    (hγ : ∀ y, ∃ n : ℤ, y = n • γ) {Q₀ : LinearMap.BilinForm ℤ (H₂ X.carrier)}
    (hQ₀ : IsHomologyIntersectionForm X.orientation Q₀) :
    ∀ {n : ℕ} {W : ClosedFour} {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)},
    IsStabilisation n X W → IsHomologyIntersectionForm W.orientation Q →
    ∃ (U : Fin n → CircleModel → X.carrier) (G : Fin n → SphereModel → W.carrier)
      (K : X.carrier → W.carrier) (h : IsSurgerySystem X W U G K)
      (b : Fin n → Classes W) (r : Classes W →ₗ[ℤ] Classes X),
      IsSystem (classesForm Q) ⊤
        (fun i => classesEquiv W (coreClass γ (h.sphereTube i))) b ∧
      (∀ z ∈ perp (classesForm Q) (range (fun i => classesEquiv W (coreClass γ (h.sphereTube i))) ∪
          range b),
        ∀ z' ∈ perp (classesForm Q) (range (fun i => classesEquiv W (coreClass γ (h.sphereTube i))) ∪
          range b), classesForm Q₀ (r z) (r z') = classesForm Q z z') ∧
      ∀ x, ∃ z ∈ perp (classesForm Q)
        (range (fun i => classesEquiv W (coreClass γ (h.sphereTube i))) ∪ range b), r z = x
  | 0, W, Q, hW, hQ => by
    obtain ⟨U, G, K, h⟩ := exists_surgerySystem hW
    obtain ⟨φ, hφ, -, -⟩ := BordismB.exists_boundary_fix (show X.Equiv W from hW)
    refine ⟨U, G, K, h, Fin.elim0, (((classesEquiv X).toAddMonoidHom.comp
      (push₂ (⟨φ.symm, φ.symm.continuous⟩ : C(W.carrier, X.carrier))).toAddMonoidHom).comp
        (classesEquiv W).symm.toAddMonoidHom).toIntLinearMap,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun z _ z' _ => ?_, fun x => ?_⟩
    · obtain ⟨z, rfl⟩ := (classesEquiv W).surjective z
      obtain ⟨z', rfl⟩ := (classesEquiv W).surjective z'
      simp
      exact hQ.apply_map_diffeomorph hQ₀ φ.symm hφ.diffeomorph_symm z z'
    · obtain ⟨x, rfl⟩ := (classesEquiv X).surjective x
      refine ⟨classesEquiv W (push₂ (⟨φ, φ.continuous⟩ : C(X.carrier, W.carrier)) x),
        mem_perp_system.2 fun i => i.elim0, ?_⟩
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, LinearMap.toAddMonoidHom_coe]
      rw [push₂_comp, show (⟨φ.symm, φ.symm.continuous⟩ : C(W.carrier, X.carrier)).comp
        ⟨φ, φ.continuous⟩ = ContinuousMap.id _ from
          ContinuousMap.ext fun p => φ.symm_apply_apply p, push₂_id]
  | n + 1, W, Q, ⟨V, hV, S, ψ, hψ, hs⟩, hQ => by
    have := simplyConnectedSpace_stabilisation hV
    have := simplyConnectedSpace_of_sphereProduct ψ
    obtain ⟨Q₁, hQ₁, -⟩ := existsUnique_form V.orientation
    obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
    obtain ⟨U, G, K, hK, b, r, hab, hiso, hsurj⟩ := exists_surgerySystem_classes hγ hQ₀ hV hQ₁
    obtain ⟨b₁, b₂, c₁, c₂, hb⟩ := hs.exists_euclidean
    -- the centre of the sum is moved off the spheres
    obtain ⟨p, hp⟩ := hK.isSimplyConnected_compl_sphereCores.isPathConnected.nonempty
    obtain ⟨τ, hτ, hτp, hτi⟩ := exists_movePoint p (b₁ 0)
    have hK₁ := hK.map τ hτ (fun x => x.elim) (fun x => x.elim)
    have hclass : ∀ i, coreClass γ (hK₁.sphereTube i) = coreClass γ (hK.sphereTube i) := fun i => by
      show push₂ (coreMap (hK₁.sphereTube i)) γ = push₂ (coreMap (hK.sphereTube i)) γ
      refine LinearMap.congr_fun (push₂_congr
        (f := (⟨τ, τ.continuous⟩ : C(V.carrier, V.carrier)).comp (coreMap (hK.sphereTube i))) ?_) γ
      simpa using hτi.comp (ContinuousMap.Homotopic.refl (coreMap (hK.sphereTube i)))
    -- a small ball at the centre
    have hclosed : IsClosed (sphereCores fun i => τ ∘ G i) :=
      isClosed_iUnion_of_finite fun i => (isCompact_range
        (coreMap (hK₁.sphereTube i)).continuous).isClosed
    have h0 : b₁ 0 ∉ sphereCores fun i => τ ∘ G i := by
      intro hc
      obtain ⟨i, s, hs'⟩ := mem_iUnion.1 hc
      exact hp (mem_iUnion.2 ⟨i, s, τ.injective (hs'.trans hτp.symm)⟩)
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1
      (hclosed.isOpen_compl.preimage hb.left.contMDiff.continuous) 0 h0
    have hb' := hb.comp_smul (half_pos hε)
    obtain ⟨T, F, k, hT, hF, hloc, hinj, himg, htube, hin, hout, o, i₁, i₂, j₁, j₂, e, hd, hpole,
      hFP, hj₁, hi₁, hsupp, hcoreT⟩ := hb'.exists_surgeryMap_supported ψ
    subst hj₁
    have hball : ∀ i s, τ (G i (s, 0)) ∉ (b₁ ∘ fun x : R4 => (ε / 2) • x) '' closedBall 0 1 := by
      rintro i s ⟨x, hx, he⟩
      refine hεb (mem_ball_zero_iff.2 ?_) (mem_iUnion.2 ⟨i, s, he.symm⟩)
      rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le]
      calc ε / 2 * ‖x‖ ≤ ε / 2 * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (half_pos hε).le
        _ < ε := by linarith
    -- one more surgery
    have hTt : IsCircleTubeIn V T := ⟨hT.1, hT.2.1, hT.2.2⟩
    have hFt : IsSphereTubeIn W F := ⟨hF.1, hF.2.1, hF.2.2⟩
    obtain ⟨ρ, c, hρ, hc, hTG⟩ := exists_thin_apart hK₁.sphereTube hTt
      fun i s θ he => hball i s ((show τ (G i (s, 0)) = T (0, θ) from he) ▸ hcoreT θ)
    have hcoreT' : (range fun θ => thinCircle c T ((0 : EuclideanSpace ℝ (Fin 3)), θ)) =
        T '' {p | p.1 = 0} := by
      ext y
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, by
          simp [thinCircle, HandleCalculus.Wall.squash_zero]⟩
      · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
        exact ⟨θ, by simp [thinCircle, HandleCalculus.Wall.squash_zero]⟩
    have hcoreF' : (range fun s => thinSphere c F (s, (0 : EuclideanSpace ℝ (Fin 2)))) =
        F '' {q | q.2 = 0} := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨(s, (0 : EuclideanSpace ℝ (Fin 2))), rfl, by
          simp [thinSphere, HandleCalculus.Wall.squash_zero]⟩
      · rintro ⟨⟨s, v⟩, rfl : v = 0, rfl⟩
        exact ⟨s, by simp [thinSphere, HandleCalculus.Wall.squash_zero]⟩
    obtain ⟨T', -, h'⟩ := (hK₁.thin hρ).exists_cons (hTt.thin hc) (hFt.thin hc) (k := k)
      (fun y hy => hloc y fun hy' => by
        obtain ⟨θ, hθ⟩ := hcoreT'.symm.subset hy'
        exact hy θ hθ)
      (by rw [hcoreT']; exact hinj) (by rw [hcoreT', hcoreF']; exact himg)
      (fun a ha θ => by
        show k (T (squash c a, θ)) = F (_, squash c (‖a‖ • circleVector θ))
        rw [htube _ (mt (HandleCalculus.Wall.squash_eq_zero_iff hc).1 ha) θ, meridian_squash hc ha])
      hin hout hTG
    -- the classes in the sum
    obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ :=
      exists_sumData_formEquiv hd hQ₁ hP hQ (form_injective hQ₁) (form_injective hP)
    let G' : Fin (n + 1) → SphereModel → W.carrier :=
      Fin.cons (thinSphere c F) fun i => k ∘ thinSphere (ρ i) (τ ∘ G i)
    have hG' : IsSurgerySystem X W (Fin.cons T' _) G' _ := h'
    have hold : ∀ i : Fin n, Φ (coreClass γ (hG'.sphereTube i.succ)) =
        (coreClass γ (hK.sphereTube i), 0) := fun i => by
      have hc' : ∀ s, τ (G i (s, 0)) ∈ ({i₁ 0}ᶜ : Set V.carrier) := fun s he =>
        hball i s ⟨0, mem_closedBall_self zero_le_one, hi₁.symm.trans (mem_singleton_iff.1 he).symm⟩
      let g : C(S2, ({i₁ 0}ᶜ : Set V.carrier)) :=
        ⟨fun s => ⟨coreMap (hK₁.sphereTube i) s, hc' s⟩,
          (coreMap (hK₁.sphereTube i)).continuous.subtype_mk _⟩
      have e1 : coreMap (hG'.sphereTube i.succ) = (isNeck_of_sumData hd).glueLeft.comp g :=
        ContinuousMap.ext fun s => by
          show G' i.succ (s, 0) = j₁ (τ (G i (s, 0)))
          simp only [G', Fin.cons_succ, comp_apply, thinSphere, HandleCalculus.Wall.squash_zero]
          exact hsupp _ (hball i s)
      rw [← hclass i]
      show Φ (push₂ (coreMap (hG'.sphereTube i.succ)) γ) =
        (push₂ (coreMap (hK₁.sphereTube i)) γ, 0)
      rw [e1, ← push₂_comp, hΦ₁, push₂_comp]
      rfl
    obtain ⟨u, hnew⟩ : ∃ u, Φ (coreClass γ (hG'.sphereTube 0)) = (0, u) := by
      have hg : ∀ s : S2, e.symm (sphereChart (s, 0)) ∈ ({i₂ 0}ᶜ : Set S.carrier) := fun s he => by
        have h1 := congrArg (fun y => ((e y).2 : EuclideanSpace ℝ (Fin 3)) 2)
          (mem_singleton_iff.1 he)
        simp only [e.apply_symm_apply, hpole] at h1
        have h0 := CircleSurgery.toSphere_toPlane (v := (poleMap 0).2)
          (CircleSurgery.modelMap_mem (z := 0) (CircleSurgery.axisCoord_ne_zero (by simp))).1
        rw [poleMap_zero.2] at h0
        rw [← h0] at h1
        simp [sphereChart, coe_flipSphere, negCoord_apply, coe_toSphere] at h1
        norm_num at h1
      have hcont : Continuous fun s : S2 => e.symm (sphereChart (s, 0)) :=
        e.symm.continuous.comp (CircleSurgery.isLocalDiffeomorph_sphereChart.contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const))
      let g : C(S2, ({i₂ 0}ᶜ : Set S.carrier)) := ⟨fun s => ⟨_, hg s⟩, hcont.subtype_mk _⟩
      have e1 : coreMap (hG'.sphereTube 0) = (isNeck_of_sumData hd).symm.glueLeft.comp g :=
        ContinuousMap.ext fun s => by
          show G' 0 (s, 0) = j₂ (e.symm (sphereChart (s, 0)))
          simp only [G', Fin.cons_zero, thinSphere, HandleCalculus.Wall.squash_zero]
          exact hFP _
      refine ⟨push₂ ((inclCompl (i₂ 0)).comp g) γ, ?_⟩
      show Φ (push₂ (coreMap (hG'.sphereTube 0)) γ) = _
      rw [e1, ← push₂_comp, hΦ₂, push₂_comp]
    have hu : P u u = 0 ∧ ∃ x, P u x = 1 := by
      have ex : IsExchange V W T F k :=
        ⟨⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hloc z hz).1,
          fun z hz => (hloc z hz).2, hinj, himg, htube⟩
      have hf : coreClass γ (hG'.sphereTube 0) = push₂ ex.sphereTube.coreMap γ :=
        LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun s => by
          show G' 0 (s, 0) = F (s, 0)
          simp [G', thinSphere, HandleCalculus.Wall.squash_zero])) γ
      obtain ⟨a, ⟨a', ha'⟩, haa, -, hsurj'⟩ := ex.sphereTube.exists_dualClass hQ
      obtain ⟨z, hz⟩ := hsurj' ex.subsingleton_homologyOne_compl 1
      obtain ⟨m, rfl⟩ := hγ a'
      rw [map_zsmul, ← hf] at ha'
      subst ha'
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hΦ, hnew] at hz
      simp only [map_zero, LinearMap.zero_apply, zero_add] at hz
      refine ⟨?_, m • (Φ z).2, by rw [map_zsmul, smul_eq_mul]; exact hz⟩
      have hm : m * m = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hz with h1 | h1 <;> simp [h1]
      have h1 : m * m * P u u = 0 := by
        simpa [hΦ, hnew, map_zsmul, mul_assoc] using haa
      rwa [hm, one_mul] at h1
    obtain ⟨w, hww, huw, hS⟩ := exists_summandClasses ψ hψ hP hu.1 hu.2
    -- the system
    let ι : Classes V → Classes W := fun c => classesEquiv W (Φ.symm ((classesEquiv V).symm c, 0))
    have hι : ∀ c c', classesForm Q (ι c) (ι c') = classesForm Q₁ c c' := fun c c' => by
      obtain ⟨x, rfl⟩ := (classesEquiv V).surjective c
      obtain ⟨y, rfl⟩ := (classesEquiv V).surjective c'
      simp [ι, hΦ]
    have hι0 : ∀ c, ∀ v : H₂ S.carrier,
        classesForm Q (ι c) (classesEquiv W (Φ.symm (0, v))) = 0 ∧
          classesForm Q (classesEquiv W (Φ.symm (0, v))) (ι c) = 0 := fun c v => by
      simp [ι, hΦ]
    let fst' : Classes W →ₗ[ℤ] Classes V := (((classesEquiv V).toAddMonoidHom.comp
      (AddMonoidHom.fst _ _)).comp (Φ.toAddEquiv.toAddMonoidHom.comp
        (classesEquiv W).symm.toAddMonoidHom)).toIntLinearMap
    set a₁ : Fin n → Classes V := fun i => classesEquiv V (coreClass γ (hK.sphereTube i))
    have ha : (fun i => classesEquiv W (coreClass γ (hG'.sphereTube i))) =
        Fin.cons (classesEquiv W (Φ.symm (0, u))) (ι ∘ a₁) := funext fun i => by
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero, ← hnew, Φ.symm_apply_apply]
      | succ i =>
        show _ = classesEquiv W (Φ.symm ((classesEquiv V).symm (a₁ i), 0))
        rw [(classesEquiv V).symm_apply_apply, ← hold, Φ.symm_apply_apply]
    refine ⟨_, G', _, hG', Fin.cons (classesEquiv W (Φ.symm (0, w))) (ι ∘ b), r.comp fst',
      ?_, ?_, ?_⟩ <;> rw [ha]
    · refine ⟨fun i => ?_, fun _ => ⟨trivial, trivial⟩, fun i j hij => ?_⟩
      · induction i using Fin.cases with
        | zero =>
          refine ⟨?_, ?_, ?_⟩ <;> simp [hΦ, hu.1, hww, huw]
        | succ i =>
          simp only [Fin.cons_succ, comp_apply]
          exact ⟨(hι _ _).trans (hab.pair i).left, (hι _ _).trans (hab.pair i).right,
            (hι _ _).trans (hab.pair i).pairing⟩
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => simp [(hι0 _ _).2]
        | succ i =>
          induction j using Fin.cases with
          | zero => simp [(hι0 _ _).1]
          | succ j => simpa [hι] using hab.orth i j fun e => hij (congrArg Fin.succ e)
    · intro z hz z' hz'
      have key : ∀ x, classesEquiv W x ∈ perp (classesForm Q)
          (range (Fin.cons (classesEquiv W (Φ.symm (0, u))) (ι ∘ a₁)) ∪
            range (Fin.cons (classesEquiv W (Φ.symm (0, w))) (ι ∘ b) : Fin (n + 1) → Classes W)) →
          (Φ x).2 = 0 ∧ classesEquiv V (Φ x).1 ∈ perp (classesForm Q₁) (range a₁ ∪ range b) := by
        intro x hx
        have hxp := mem_perp_system.1 hx
        refine ⟨?_, mem_perp_system.2 fun i => ?_⟩
        · obtain ⟨h₁, h₂⟩ := hxp 0
          exact hS _ (by simpa [hΦ] using h₁) (by simpa [hΦ] using h₂)
        · obtain ⟨h₁, h₂⟩ := hxp i.succ
          obtain ⟨q, hq⟩ := (classesEquiv V).surjective (b i)
          rw [← hq]
          simp [ι, hΦ, a₁, ← hq] at h₁ h₂ ⊢
          exact ⟨h₁, h₂⟩
      obtain ⟨x, rfl⟩ := (classesEquiv W).surjective z
      obtain ⟨x', rfl⟩ := (classesEquiv W).surjective z'
      obtain ⟨hx2, hx1⟩ := key x hz
      obtain ⟨hx2', hx1'⟩ := key x' hz'
      simpa [fst', hΦ, hx2, hx2'] using hiso _ hx1 _ hx1'
    · intro x
      obtain ⟨z, hz, hzx⟩ := hsurj x
      refine ⟨ι z, mem_perp_system.2 fun i => ?_, ?_⟩
      · induction i using Fin.cases with
        | zero => simpa using ⟨(hι0 z u).1, (hι0 z w).1⟩
        | succ i => simpa [hι] using mem_perp_system.1 hz i
      · simp [fst', ι, hzx]

end SimplyConnectedFour
