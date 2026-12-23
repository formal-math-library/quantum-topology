import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CollarComplementGroup
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Finitary.CappedEnd
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TorusCurve
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Puncture
import Canon.Other.Proofs.Skein.Curves

/-!
# A surface with a handle as a sum with a torus

Let a closed surface of genus `g` less a point be embedded in a closed surface of genus `g + 1`.
The points off the image of the surface less a disc, with the disc turned inside out by `w ↦ 1/w`,
form a torus, and the big surface is the sum of the two along the disc. A curve of the big surface
that misses the small one and does not separate becomes a longitude of the torus.

## Main results

* `Canon.exists_handleSum`: the torus, its disc and its coordinates.
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Topology Manifold ContDiff

namespace Canon

open QuantumRep (puncturedOpens)

/-- An orientation of the plane of complex numbers is constant. -/
theorem ManifoldOrientation.orient_eq_orient_complex (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ)
    (a b : ℂ) : o.orient a = o.orient b := by
  have hb : ∀ y : ℂ, Bijective (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) y) := fun y => by
    rw [differential, mfderiv_id]
    exact bijective_id
  have h : PreservesOrientationAt o (.ofVectorSpace (o.orient a)) id b := by
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => contMDiffAt_id) (fun y _ => hb y) (mem_univ a) ?_ (mem_univ b)
    show PreservesOrientation _ (o.orient a) (o.orient a)
    rw [differential, mfderiv_id]
    exact preservesOrientation_id _
  rw [PreservesOrientationAt, differential, mfderiv_id] at h
  exact PreservesOrientation.unique h (preservesOrientation_id _)

/-- Away from the origin the inversion of the complex plane preserves orientation. -/
theorem preservesOrientationAt_complexInv (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ) {w : ℂ}
    (hw : w ≠ 0) : PreservesOrientationAt o o (fun u : ℂ => u⁻¹) w := by
  show PreservesOrientation _ (o.orient w) (o.orient w⁻¹)
  rw [o.orient_eq_orient_complex w⁻¹ w, preservesOrientation_self_iff_det_pos, differential,
    mfderiv_eq_fderiv]
  have hd := ((hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hd]
  have hc : (-(w ^ 2)⁻¹ : ℂ) ≠ 0 := neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hw))
  have : LinearMap.det (Algebra.lmul ℝ ℂ (-(w ^ 2)⁻¹)) = Complex.normSq (-(w ^ 2)⁻¹) := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
  refine lt_of_lt_of_eq (Complex.normSq_pos.2 hc)
    (this.symm.trans (congrArg (LinearMap.det (M := ℂ) (A := ℝ)) ?_))
  refine LinearMap.ext fun u => ?_
  simp [mul_comm]

/-- Off the image of a surface less a point in one of the next genus the surface less a disc
leaves a torus, glued to it by the inversion of the disc, in which a curve that does not separate
and misses the image is a longitude. -/
theorem exists_handleSum {g : ℕ} (G S : ClosedOrientedManifold 2)
    (hG : IsSurfaceOfType (g + 1) 0 G.carrier) (hS : IsSurfaceOfType g 0 S.carrier)
    (x₀ : S.carrier) (e : puncturedOpens ({x₀} : Finset S.carrier) → G.carrier)
    (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving (S.orientation.restrict (puncturedOpens {x₀})) G.orientation e)
    (l : SimpleClosedCurve (𝓡 2) G.carrier)
    (hl : Disjoint l.range (range e)) (hln : IsConnected (l.range)ᶜ)
    (dS : ℂ → S.carrier) (hdS : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ dS) (hdi : Injective dS)
    (hd0 : dS 0 = x₀) (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ)
    (hdo : IsOrientationPreserving o S.orientation dS) :
    ∃ (T : ClosedOrientedManifold 2) (dT : ℂ → T.carrier) (fT : T.carrier → G.carrier)
      (ψ : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)),
      IsSurfaceOfType 1 0 T.carrier ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ dT ∧ Injective dT ∧
      IsOrientationPreserving o T.orientation dT ∧
      (∀ x, x ≠ dT 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ fT x) ∧
      InjOn fT {dT 0}ᶜ ∧
      (∀ x, x ≠ dT 0 → PreservesOrientationAt T.orientation G.orientation fT x) ∧
      (∀ (w : ℂ) (y : puncturedOpens ({x₀} : Finset S.carrier)), w ≠ 0 →
        (y : S.carrier) = dS w⁻¹ → fT (dT w) = e y) ∧
      (∀ a y, a ≠ dT 0 → fT a = e y → a ∈ range dT) ∧
      fT '' {dT 0}ᶜ ∪ range e = univ ∧
      (∀ t, ∃ x, x ∉ range dT ∧ fT x = l t ∧
        ψ x = (Circle.exp (2 * Real.pi * t), 1)) := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let P := puncturedOpens ({x₀} : Finset S.carrier)
  have hP : ∀ y, y ∈ P ↔ y ≠ x₀ := fun y => by simp [P, puncturedOpens]
  have hdne : ∀ u : ℂ, u ≠ 0 → dS u ≠ x₀ := fun u hu h => hu (hdi (h.trans hd0.symm))
  let g₀ : G.carrier := e ⟨dS 1, (hP _).2 (hdne 1 one_ne_zero)⟩
  have : Nonempty G.carrier := ⟨g₀⟩
  -- the embedding read on the whole surface
  let ê : S.carrier → G.carrier := fun y => if h : y ∈ P then e ⟨y, h⟩ else g₀
  have hêe : ∀ y : P, ê y = e y := fun y => dif_pos y.2
  have hêd : ∀ y, y ≠ x₀ → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ê y := fun y hy =>
    IsLocalDiffeomorphAt.of_comp_right (P.isLocalDiffeomorph_val ⟨y, (hP y).2 hy⟩)
      ((he ⟨y, (hP y).2 hy⟩).congr_of_eventuallyEq (.of_forall hêe) :
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (ê ∘ Subtype.val) ⟨y, (hP y).2 hy⟩)
  have hêo : ∀ y, y ≠ x₀ → PreservesOrientationAt S.orientation G.orientation ê y :=
    fun y hy => PreservesOrientationAt.of_comp_right (f := Subtype.val)
      (x := (⟨y, (hP y).2 hy⟩ : P))
      (S.orientation.isOrientationPreserving_restrict P _)
      (PreservesOrientationAt.congr (f := e) (f' := ê ∘ Subtype.val) (heo ⟨y, (hP y).2 hy⟩)
        (.of_forall hêe))
      ((hêd y hy).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have hêi : ∀ y z, y ≠ x₀ → z ≠ x₀ → ê y = ê z → y = z := fun y z hy hz h => by
    rw [hêe ⟨y, (hP y).2 hy⟩, hêe ⟨z, (hP z).2 hz⟩] at h
    exact congrArg Subtype.val (hei h)
  have hrange : range e = ê '' {x₀}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (hP _).1 y.2, hêe y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, (hP y).2 hy⟩, (hêe _).symm⟩
  have hêopen : ∀ W : Set S.carrier, IsOpen W → W ⊆ {x₀}ᶜ → IsOpen (ê '' W) := by
    intro W hW hsub
    have : ê '' W = e '' (Subtype.val ⁻¹' W) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, (hP y).2 (hsub hy)⟩, hy, (hêe _).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, hêe y⟩
    rw [this]
    exact he.isOpenMap _ (hW.preimage continuous_subtype_val)
  have hêc : ContinuousOn ê {x₀}ᶜ := fun y hy =>
    (hêd y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hdemb : IsOpenEmbedding dS :=
    .of_continuous_injective_isOpenMap hdS.contMDiff.continuous hdi hdS.isOpenMap
  -- the two pieces
  have houter : (range dS)ᶜ ⊆ {x₀}ᶜ := fun y hy h => hy ⟨0, hd0.trans (Eq.symm h)⟩
  have houterc : IsCompact (ê '' (range dS)ᶜ) :=
    hdemb.isOpen_range.isClosed_compl.isCompact.image_of_continuousOn (hêc.mono houter)
  let A : TopologicalSpace.Opens G.carrier :=
    ⟨(ê '' (range dS)ᶜ)ᶜ, houterc.isClosed.isOpen_compl⟩
  let κ := Complex.orthonormalBasisOneI.repr
  let κd := κ.toContinuousLinearEquiv.toDiffeomorph
  have hκl : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ κd.symm := κd.symm.isLocalDiffeomorph
  let q : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
    o.comap κd.symm (κd.symm.contMDiff.of_le (by simp))
      fun v => bijective_differential (hκl v) (by simp)
  have hqo : IsOrientationPreserving q o κd.symm := o.isOrientationPreserving_comap _ _ _
  let F : EuclideanSpace ℝ (Fin 2) → G.carrier := fun v => ê (dS (κd.symm v)⁻¹)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hκne : ∀ v ∈ U, (κd.symm v)⁻¹ ≠ (0 : ℂ) := fun v hv =>
    inv_ne_zero fun h => hv (κ.symm.map_eq_zero_iff.1 h)
  have hFA : ∀ v ∈ U, F v ∈ A := fun v hv ⟨z, hz, h⟩ =>
    hz ⟨_, hêi _ _ (hdne _ (hκne v hv)) (houter hz) h.symm⟩
  have hFi : InjOn F U := fun v hv w hw h => κd.symm.injective (inv_injective
    (hdi (hêi _ _ (hdne _ (hκne v hv)) (hdne _ (hκne w hw)) h)))
  have hFd : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F v := fun v hv => by
    have hv' : κd.symm v ≠ (0 : ℂ) := fun h => hv (κ.symm.map_eq_zero_iff.1 h)
    have h1 := (hκl v).comp (g := fun u : ℂ => u⁻¹) (hg := isLocalDiffeomorphAt_inv hv')
    have h2 := h1.comp (g := dS) (hg := hdS _)
    exact h2.comp (g := ê) (hg := hêd _ (hdne _ (hκne v hv)))
  have hFo : ∀ v ∈ U, PreservesOrientationAt q G.orientation F v := fun v hv => by
    have hv' : κd.symm v ≠ (0 : ℂ) := fun h => hv (κ.symm.map_eq_zero_iff.1 h)
    have hi := isLocalDiffeomorphAt_inv hv'
    have h1 : PreservesOrientationAt q o ((fun u : ℂ => u⁻¹) ∘ κd.symm) v :=
      (preservesOrientationAt_complexInv o hv').comp (hqo v) (hi.mdifferentiableAt (by simp))
        ((hκl v).mdifferentiableAt (by simp))
    have h1d := (hκl v).comp (g := fun u : ℂ => u⁻¹) (hg := hi)
    have h2 : PreservesOrientationAt q S.orientation (dS ∘ (fun u : ℂ => u⁻¹) ∘ κd.symm) v :=
      PreservesOrientationAt.comp (hdo _) h1 ((hdS _).mdifferentiableAt (by simp))
        (h1d.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp (g := ê) (f := dS ∘ (fun u : ℂ => u⁻¹) ∘ κd.symm)
      (hêo _ (hdne _ (hκne v hv))) h2
      ((hêd _ (hdne _ (hκne v hv))).mdifferentiableAt (by simp))
      ((h1d.comp (g := dS) (hg := hdS _)).mdifferentiableAt (by simp))
  have hFb : ∀ v ∈ U, Bijective (mfderiv (𝓡 2) (𝓡 2) F v) := fun v hv =>
    ((hFd v hv).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hFc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F U :=
    fun v hv => (hFd v hv).contMDiffAt.contMDiffWithinAt
  have hinv := fun v (hv : v ∈ U) =>
    map_nhds_and_contMDiffAt_invFunOn hU hFc hFi hv (hFb v hv)
  have he0 : κ 1 ∈ U := fun h => one_ne_zero (κ.map_eq_zero_iff.1 h)
  let a₀ : A := ⟨F (κ 1), hFA _ he0⟩
  have : Nonempty A := ⟨a₀⟩
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) A ∞ :=
    { toFun := fun v => if h : F v ∈ A then ⟨F v, h⟩ else a₀
      invFun := fun a => invFunOn F U a
      source := U
      target := Subtype.val ⁻¹' (F '' U)
      map_source' := fun v hv => by
        show _ ∈ F '' U
        rw [dif_pos (hFA v hv)]
        exact ⟨v, hv, rfl⟩
      map_target' := fun a ⟨v, hv, h⟩ => invFunOn_mem ⟨v, hv, h⟩
      left_inv' := fun v hv => by
        show invFunOn F U _ = v
        rw [dif_pos (hFA v hv)]
        exact hFi.leftInvOn_invFunOn hv
      right_inv' := fun a ⟨v, hv, h⟩ => by
        refine Subtype.ext ?_
        rw [dif_pos (hFA _ (invFunOn_mem ⟨v, hv, h⟩))]
        exact invFunOn_eq ⟨v, hv, h⟩
      open_source := hU
      open_target := by
        refine IsOpen.preimage continuous_subtype_val (isOpen_iff_mem_nhds.2 ?_)
        rintro _ ⟨v, hv, rfl⟩
        rw [← (hinv v hv).1]
        exact image_mem_map (hU.mem_nhds hv)
      contMDiffOn_toFun := fun v hv => by
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hc := (hFd v hv).contMDiffAt
        have hev : (Subtype.val ∘ fun v => if h : F v ∈ A then (⟨F v, h⟩ : A) else a₀) =ᶠ[𝓝 v] F :=
          eventually_of_mem (hU.mem_nhds hv) fun y hy => by simp [dif_pos (hFA y hy)]
        exact (A.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
          (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hc.continuousAt.congr hev.symm))
          (hc.congr_of_eventuallyEq hev)
      contMDiffOn_invFun := by
        rintro a ⟨v, hv, h⟩
        have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (invFunOn F U) (a : G.carrier) := h ▸ (hinv v hv).2
        exact (h1.comp a contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt }
  have hΦval : ∀ v ∈ U, (Φ v : G.carrier) = F v := fun v hv =>
    congrArg Subtype.val (dif_pos (hFA v hv))
  have hΦo : ∀ v ∈ Φ.source,
      PreservesOrientationAt q (G.orientation.restrict A) Φ v := fun v hv =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := G.orientation)
      (G.orientation.isOrientationPreserving_restrict A (Φ v))
      ((hFo v hv).congr (eventually_of_mem (hU.mem_nhds hv) fun y hy => hΦval y hy))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (Φ.mdifferentiableAt (by simp) hv)
  have hzero : ∀ {v}, v ∉ Φ.source → v = 0 := fun hv => not_not.1 hv
  -- a point of the embedded surface off the first piece lies on the rim
  have hrim : ∀ (z : S.carrier), z ≠ x₀ → ê z ∈ A → ∃ u : ℂ, u ≠ 0 ∧ dS u = z :=
    fun z hz hA => by
      obtain ⟨u, hu⟩ := not_not.1 fun h => hA (mem_image_of_mem ê h)
      exact ⟨u, fun h0 => hz (hu.symm.trans (h0 ▸ hd0)), hu⟩
  have hFu : ∀ u : ℂ, u ≠ 0 → κ u⁻¹ ∈ U ∧ F (κ u⁻¹) = ê (dS u) := fun u hu =>
    ⟨fun h => inv_ne_zero hu (κ.map_eq_zero_iff.1 h), by
      show ê (dS (κ.symm (κ u⁻¹))⁻¹) = _
      rw [κ.symm_apply_apply, inv_inv]⟩
  -- the glued surface is closed
  have hout : ∀ R : ℝ, 0 ≤ R → IsOpen (ê '' (dS '' closedBall (0 : ℂ) R)ᶜ) := fun R hR =>
    hêopen _ ((isCompact_closedBall _ _).image hdS.contMDiff.continuous).isClosed.isOpen_compl
      fun y hy h => hy ⟨0, mem_closedBall_self hR, hd0.trans (Eq.symm h)⟩
  have : T2Space (OpenGluing Φ) := OpenGluing.t2Space fun a ha b hb => by
    obtain rfl := hzero hb
    have hsub : (dS '' ball (0 : ℂ) 1)ᶜ ⊆ {x₀}ᶜ := fun y hy h =>
      hy ⟨0, mem_ball_self one_pos, hd0.trans (Eq.symm h)⟩
    have hK : IsCompact (ê '' (dS '' ball (0 : ℂ) 1)ᶜ) :=
      (hdS.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn (hêc.mono hsub)
    have haK : (a : G.carrier) ∉ ê '' (dS '' ball (0 : ℂ) 1)ᶜ := by
      rintro ⟨z, hz, hza⟩
      obtain ⟨u, hu, rfl⟩ := hrim z (hsub hz) (hza ▸ a.2)
      obtain ⟨hmem, hF'⟩ := hFu u hu
      exact ha ⟨κ u⁻¹, hmem, hF'.trans hza⟩
    refine ⟨Subtype.val ⁻¹' (ê '' (dS '' ball (0 : ℂ) 1)ᶜ)ᶜ,
      (hK.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds haK,
      ball 0 1, ball_mem_nhds _ one_pos, fun v hv hvU hvK => hvK ?_⟩
    rw [hΦval v hvU]
    refine ⟨_, fun ⟨u, hu, hue⟩ => ?_, rfl⟩
    rw [hdi hue, mem_ball_zero_iff, norm_inv] at hu
    have h1 : ‖κd.symm v‖ < 1 := (κ.symm.norm_map v).trans_lt (mem_ball_zero_iff.1 hv)
    exact absurd hu (not_lt.2 (one_le_inv₀ (norm_pos_iff.2 fun h => hκne v hvU
      (by rw [h, inv_zero])) |>.2 h1.le))
  have : CompactSpace (OpenGluing Φ) := by
    refine OpenGluing.compactSpace
      (K := Subtype.val ⁻¹' (ê '' (dS '' closedBall (0 : ℂ) 1)ᶜ)ᶜ)
      (K' := closedBall 0 1) ?_ (isCompact_closedBall _ _) fun x => ?_
    · rw [Subtype.isCompact_iff]
      convert (hout 1 zero_le_one).isClosed_compl.isCompact using 1
      refine Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, fun h => hx ?_⟩, rfl⟩
      exact image_mono (compl_subset_compl.2 (image_subset_range _ _)) h
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · by_cases ha : (a : G.carrier) ∈ ê '' (dS '' closedBall (0 : ℂ) 1)ᶜ
      · obtain ⟨z, hz, hza⟩ := ha
        obtain ⟨u, hu, rfl⟩ := hrim z
          (fun h => hz ⟨0, mem_closedBall_self zero_le_one, hd0.trans h.symm⟩) (hza ▸ a.2)
        obtain ⟨hmem, hF'⟩ := hFu u hu
        refine .inr ⟨κ u⁻¹, ?_, (OpenGluing.left_eq_right_iff.2
          ⟨hmem, Subtype.ext ((hΦval _ hmem).trans (hF'.trans hza))⟩).symm⟩
        rw [mem_closedBall_zero_iff, κ.norm_map, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 fun h => hz ⟨u, by simpa using h, rfl⟩))
      · exact .inl ⟨a, ha, rfl⟩
    · exact .inr ⟨b, by simp [hzero hb], rfl⟩
  let T : ClosedOrientedManifold 2 :=
    { carrier := OpenGluing Φ, orientation := OpenGluing.orientation hΦo }
  -- the maps
  let dT : ℂ → OpenGluing Φ := fun w => OpenGluing.right Φ (κd w)
  let fT : OpenGluing Φ → G.carrier := extend (OpenGluing.left Φ) Subtype.val fun _ => g₀
  have hfl : ∀ a : A, fT (OpenGluing.left Φ a) = a :=
    fun a => OpenGluing.left_injective.extend_apply _ _ a
  have hd00 : dT 0 = OpenGluing.right Φ 0 := congrArg (OpenGluing.right Φ) κ.map_zero
  have hlne : ∀ a : A, OpenGluing.left Φ a ≠ dT 0 := fun a h =>
    (OpenGluing.left_eq_right_iff.1 h).1 κ.map_zero
  have hsurj : ∀ x, x ≠ dT 0 → ∃ a, OpenGluing.left Φ a = x := fun x hx => by
    refine (OpenGluing.exists_left_or_right x).resolve_right ?_
    rintro ⟨b, hb, rfl⟩
    exact hx (by rw [hd00, hzero hb])
  have hfTd : ∀ x, x ≠ dT 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ fT x := fun x hx => by
    obtain ⟨a, rfl⟩ := hsurj x hx
    exact IsLocalDiffeomorphAt.of_comp_right (OpenGluing.isLocalDiffeomorph_left a)
      ((A.isLocalDiffeomorph_val a).congr_of_eventuallyEq (.of_forall hfl) :
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fT ∘ OpenGluing.left Φ) a)
  have hmeet : ∀ (a : A) (y : P), (a : G.carrier) = e y → OpenGluing.left Φ a ∈ range dT := by
    intro a y hy
    obtain ⟨u, hu, hud⟩ := hrim y ((hP _).1 y.2) (by rw [hêe, ← hy]; exact a.2)
    obtain ⟨hmem, hF'⟩ := hFu u hu
    exact ⟨u⁻¹, (OpenGluing.left_eq_right_iff.2
      ⟨hmem, Subtype.ext ((hΦval _ hmem).trans (by rw [hF', hud, hêe, hy]))⟩).symm⟩
  -- the torus is connected: the big surface goes onto it
  let π : G.carrier → OpenGluing Φ :=
    fun x => if h : x ∈ A then OpenGluing.left Φ ⟨x, h⟩ else dT 0
  have hπl : ∀ a : A, π a = OpenGluing.left Φ a := fun a => dif_pos a.2
  have hπd : ∀ x ∈ A, ContMDiffAt (𝓡 2) (𝓡 2) ∞ π x := fun x hx =>
    contMDiffAt_subtype_iff.1 (((OpenGluing.isLocalDiffeomorph_left (Φ := Φ)).contMDiff
      (⟨x, hx⟩ : A)).congr_of_eventuallyEq (.of_forall hπl))
  have hπc : Continuous π := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ A
    · exact (hπd x hx).continuousAt
    refine fun W hW => ?_
    rw [show π x = OpenGluing.right Φ 0 from (dif_neg hx).trans hd00] at hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1
      (OpenGluing.isOpenEmbedding_right.continuous.continuousAt.preimage_mem_nhds hW)
    obtain ⟨z, hz, rfl⟩ := not_not.1 hx
    refine mem_map.2 (mem_of_superset ((hout (ε / 2)⁻¹ (by positivity)).mem_nhds
      (mem_image_of_mem ê fun h => hz (image_subset_range _ _ h))) ?_)
    rintro _ ⟨y, hy, rfl⟩
    show π (ê y) ∈ W
    by_cases hyA : ê y ∈ A
    swap
    · rw [show π (ê y) = OpenGluing.right Φ 0 from (dif_neg hyA).trans hd00]
      exact mem_of_mem_nhds hW
    obtain ⟨u, hu, rfl⟩ := hrim y
      (fun h => hy ⟨0, mem_closedBall_self (by positivity), hd0.trans h.symm⟩) hyA
    obtain ⟨hmem, hF'⟩ := hFu u hu
    rw [show π (ê (dS u)) = OpenGluing.right Φ (κ u⁻¹) from (dif_pos hyA).trans
      (OpenGluing.left_eq_right_iff.2 ⟨hmem, Subtype.ext ((hΦval _ hmem).trans hF')⟩)]
    refine hεW ?_
    rw [mem_ball_zero_iff, κ.norm_map, norm_inv]
    have h1 : (ε / 2)⁻¹ < ‖u‖ := not_le.1 fun h => hy ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩
    exact (inv_lt_of_inv_lt₀ (by positivity) h1).trans (by linarith)
  have hπs : Surjective π := fun x => by
    by_cases hx : x = dT 0
    · obtain ⟨z, hz⟩ : ∃ z, z ∉ range dS := by
        by_contra! h
        have : CompactSpace ℂ :=
          (hdemb.isEmbedding.toHomeomorphOfSurjective h).symm.compactSpace
        exact noncompact_univ ℂ isCompact_univ
      exact ⟨ê z, (dif_neg fun h => h (mem_image_of_mem ê hz)).trans hx.symm⟩
    · obtain ⟨a, rfl⟩ := hsurj x hx
      exact ⟨a, hπl a⟩
  have := hG.connectedSpace
  have : ConnectedSpace T.carrier := hπs.connectedSpace hπc
  -- its Euler characteristic
  let polar : Circle × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => κ (expPolarPoint p)
  have hpol : IsOpenEmbedding polar :=
    κ.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_expPolarPoint
  have hpolU : range polar = U := by
    ext v
    constructor
    · rintro ⟨p, rfl⟩ h
      exact (circleProdRealHomeomorph p).2 (κ.map_eq_zero_iff.1 h)
    · intro hv
      refine ⟨circleProdRealHomeomorph.symm ⟨κ.symm v, fun h => hv (κ.symm.map_eq_zero_iff.1 h)⟩,
        ?_⟩
      show κ (circleProdRealHomeomorph _ : {w : ℂ // w ≠ 0}) = v
      rw [circleProdRealHomeomorph.apply_symm_apply, κ.apply_symm_apply]
  have hFpol : IsOpenEmbedding (F ∘ polar) := by
    refine .of_continuous_injective_isOpenMap
      (hFc.continuousOn.comp_continuous hpol.continuous fun p => hpolU ▸ mem_range_self p)
      (fun p p' h => hpol.injective (hFi (hpolU ▸ mem_range_self p) (hpolU ▸ mem_range_self p') h))
      fun W hW => isOpen_iff_mem_nhds.2 ?_
    rw [image_comp]
    rintro _ ⟨v, hv, rfl⟩
    have hvU : v ∈ U := hpolU ▸ image_subset_range _ _ hv
    rw [← (hinv v hvU).1]
    exact image_mem_map ((hpol.isOpenMap _ hW).mem_nhds hv)
  have hI : (A : Set G.carrier) ∩ range e = range (F ∘ polar) := by
    rw [range_comp, hpolU]
    ext x
    constructor
    · rintro ⟨hx, y, rfl⟩
      obtain ⟨u, hu, hud⟩ := hrim y ((hP _).1 y.2) (by rw [hêe]; exact hx)
      exact ⟨κ u⁻¹, (hFu u hu).1, by rw [(hFu u hu).2, hud, hêe]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hFA v hv, hrange ▸ mem_image_of_mem ê (hdne _ (hκne v hv))⟩
  have hcov : (A : Set G.carrier) ∪ range e = univ := eq_univ_of_forall fun x =>
    or_iff_not_imp_left.2 fun hx => by
      obtain ⟨z, hz, rfl⟩ := not_not.1 hx
      exact hrange ▸ mem_image_of_mem ê (houter hz)
  have hGχ := (hG.hasEulerChar_compl ∅).of_homeomorph
    ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ G.carrier))
  have hIχ : HasEulerChar ↥((A : Set G.carrier) ∩ range e) 0 :=
    (hasEulerChar_range_annulus hFpol.isEmbedding).of_homeomorph (Homeomorph.setCongr hI.symm)
  have heχ : HasEulerChar ↥(range e) (1 - 2 * (g : ℤ)) := by
    have h := (hS.hasEulerChar_compl {x₀}).of_homeomorph
      (IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiff.continuous hei
        he.isOpenMap).isEmbedding.toHomeomorph
    rwa [Finset.card_singleton, show (2 : ℤ) - 2 * g - ((1 : ℕ) : ℤ) = 1 - 2 * g by push_cast; ring]
      at h
  obtain ⟨a, haχ⟩ := HasEulerChar.exists_of_cover A.isOpen he.isOpenMap.isOpen_range hcov hGχ hIχ
  have ha : a = -1 := by
    have h := hGχ.unique (haχ.of_cover A.isOpen he.isOpenMap.isOpen_range hcov heχ hIχ)
    simp only [Finset.card_empty] at h
    push_cast at h
    linarith
  have hl' : HasEulerChar ↥(range (OpenGluing.left Φ)) a :=
    haχ.of_homeomorph (OpenGluing.isOpenEmbedding_left (Φ := Φ)).isEmbedding.toHomeomorph
  have hJ : range (OpenGluing.left Φ) ∩ range (OpenGluing.right Φ) =
      range (OpenGluing.right Φ ∘ polar) := by
    rw [range_comp, hpolU]
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      exact ⟨b, (OpenGluing.left_eq_right_iff.1 hb.symm).1, hb⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨_, (OpenGluing.right_of_mem hv).symm⟩, v, rfl⟩
  have hTχ : HasEulerChar T.carrier 0 := by
    have h := hl'.of_cover OpenGluing.isOpenEmbedding_left.isOpen_range
      OpenGluing.isOpenEmbedding_right.isOpen_range (eq_univ_of_forall fun x => by
        obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
        exacts [.inl ⟨a, rfl⟩, .inr ⟨b, rfl⟩])
      (hasEulerChar_range_of_contractible OpenGluing.isOpenEmbedding_right.isEmbedding)
      ((hasEulerChar_range_annulus
        (OpenGluing.isOpenEmbedding_right.comp hpol).isEmbedding).of_homeomorph
          (Homeomorph.setCongr hJ.symm))
    rwa [ha, show (-1 : ℤ) + 1 - 0 = 0 by norm_num] at h
  have hT1 : IsSurfaceOfType 1 0 T.carrier := by
    obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface T
    obtain rfl : m = 1 := by
      have := hTχ.unique
        ((StandardSurface.hasEulerChar_surface m).of_homeomorph D.toHomeomorph.symm)
      omega
    exact (StandardSurface.isSurfaceOfType 1).of_homeomorph D.toHomeomorph.symm
  -- the curve
  have hlA : ∀ t, l t ∈ A := fun t ⟨z, hz, h⟩ =>
    disjoint_left.1 hl ⟨t, rfl⟩ (hrange ▸ ⟨z, houter hz, h⟩)
  have hfπ : ∀ t, fT (π (l t)) = l t := fun t => by rw [hπl ⟨l t, hlA t⟩, hfl]
  let lT : SimpleClosedCurve (𝓡 2) T.carrier :=
    { toFun := fun t => π (l t)
      contMDiff_toFun := fun t => (hπd _ (hlA t)).comp t (l.contMDiff_toFun t)
      periodic := l.periodic.comp π
      injective_mod := fun s t h =>
        l.injective_mod s t (by rw [← hfπ s, ← hfπ t]; exact congrArg fT h)
      immersion := fun t h => l.immersion t (by
        have hc := mfderiv_comp t
          ((hfTd (π (l t)) (by rw [hπl ⟨l t, hlA t⟩]; exact hlne _)).mdifferentiableAt (by simp))
          (((hπd _ (hlA t)).comp t (l.contMDiff_toFun t)).mdifferentiableAt (by simp))
        rw [show fT ∘ (π ∘ l.toFun) = l.toFun from funext hfπ] at hc
        exact (DFunLike.congr_fun hc (1 : ℝ)).trans
          ((congrArg (mfderiv (𝓡 2) (𝓡 2) fT (π (l t))) h).trans (map_zero _))) }
  have hlT : IsConnected lT.rangeᶜ := by
    convert hln.image π hπc.continuousOn using 1
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := hπs x
      exact ⟨y, fun ⟨t, ht⟩ => hx ⟨t, congrArg π ht⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ ⟨t, ht⟩
      change π (l t) = π y at ht
      by_cases hyA : y ∈ A
      · rw [hπl ⟨l t, hlA t⟩, hπl ⟨y, hyA⟩] at ht
        exact hy ⟨t, congrArg Subtype.val (OpenGluing.left_injective ht)⟩
      · rw [hπl ⟨l t, hlA t⟩, show π y = dT 0 from dif_neg hyA] at ht
        exact hlne _ ht
  obtain ⟨ψ, hψ⟩ := lT.exists_diffeomorph_prod_circle hT1 hlT
  refine ⟨T, dT, fT, ψ, hT1, fun w => (κd.isLocalDiffeomorph w).comp (K := 𝓡 2) (P := OpenGluing Φ)
      (OpenGluing.isLocalDiffeomorph_right _), OpenGluing.right_injective.comp κd.injective,
    fun w => ?_, hfTd, fun x hx y hy h => ?_, fun x hx => ?_, fun w y hw hy => ?_,
    fun x y hx hxy => ?_, eq_univ_of_forall fun x => ?_, fun t => ?_⟩
  · refine PreservesOrientationAt.comp (g := OpenGluing.right Φ) (f := κd)
      (OpenGluing.isOrientationPreserving_right hΦo _) ?_
      (OpenGluing.isLocalDiffeomorph_right.contMDiff.mdifferentiableAt (by simp))
      (κd.contMDiff.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.of_comp_left (g := κd.symm) (hqo _)
      ((preservesOrientationAt_id w).congr (.of_forall fun u => κd.symm_apply_apply u))
      (κd.symm.contMDiff.mdifferentiableAt (by simp)) (κd.contMDiff.mdifferentiableAt (by simp))
  · obtain ⟨a, rfl⟩ := hsurj x hx
    obtain ⟨b, rfl⟩ := hsurj y hy
    rw [hfl, hfl] at h
    rw [Subtype.ext h]
  · obtain ⟨a, rfl⟩ := hsurj x hx
    exact PreservesOrientationAt.of_comp_right (OpenGluing.isOrientationPreserving_left hΦo a)
      (PreservesOrientationAt.congr (f := (Subtype.val : A → G.carrier))
        (f' := fT ∘ OpenGluing.left Φ) (G.orientation.isOrientationPreserving_restrict A a)
        (.of_forall hfl))
      ((hfTd _ hx).mdifferentiableAt (by simp))
      (OpenGluing.isLocalDiffeomorph_left.contMDiff.mdifferentiableAt (by simp))
  · have hv : κd w ∈ U := fun h => hw (κ.map_eq_zero_iff.1 h)
    show fT (OpenGluing.right Φ (κd w)) = e y
    rw [OpenGluing.right_of_mem (Φ := Φ) hv, hfl, hΦval _ hv, ← hêe, hy]
    show ê (dS (κd.symm (κd w))⁻¹) = _
    rw [κd.symm_apply_apply]
  · obtain ⟨b, rfl⟩ := hsurj x hx
    exact hmeet b y ((hfl b).symm.trans hxy)
  · by_cases hx : x ∈ A
    · exact .inl ⟨_, hlne ⟨x, hx⟩, hfl ⟨x, hx⟩⟩
    · obtain ⟨z, hz, rfl⟩ := not_not.1 hx
      exact .inr (hrange ▸ mem_image_of_mem ê (houter hz))
  · refine ⟨π (l t), ?_, hfπ t, hψ t⟩
    rintro ⟨w, hw⟩
    rw [hπl ⟨l t, hlA t⟩] at hw
    obtain ⟨hv, hΦe⟩ := OpenGluing.left_eq_right_iff.1 hw.symm
    have hlt : F (κd w) = l t := (hΦval _ hv).symm.trans (congrArg Subtype.val hΦe)
    exact disjoint_left.1 hl ⟨t, rfl⟩
      (hlt ▸ hrange ▸ mem_image_of_mem ê (hdne _ (hκne _ hv)))

end Canon

end
