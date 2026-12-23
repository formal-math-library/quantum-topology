import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.CoreHeight
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.MorseNudge
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Moves
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Raise
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Turn
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift

/-!
# The planar piece in general position for the height

A surgery sphere for a knot of generic height is in position when the height has no critical
point on the strips of the planar piece near the knot, no pole lies on the piece, and on the piece
the height is Morse with distinct critical values, other than those of the knot. Every reducing
sphere has one in position with the same marks: both tubes are squeezed, the tube is turned, the
poles are pushed off and the piece is nudged along a field that raises the height.

## Main definitions

* `Canon.PropertyR.SurgerySphere.IsInPosition`

## Main results

* `Canon.PropertyR.SurgerySphere.IsInPosition.not_isCriticalPoint_of_near`
* `Canon.PropertyR.SurgerySphere.exists_isInPosition`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

open ThinPosition
open BorromeanTubes (squeeze)

local instance : Nonempty SphereThree := ⟨toSphereThree 0⟩

/-- The height on the planar piece. -/
def paramHeight {K : Knot} (S : SurgerySphere K) (x : S.domain) : ℝ := (S.param x).1 3

/-- The new torus is squeezed from one that still meets the sphere in meridian discs. -/
def HasRoom {K : Knot} (S : SurgerySphere K) : Prop :=
  ∃ σ : Circle × ℂ → S.surgered.carrier, IsOpenEmbedding σ ∧
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ ∧
    (∀ z w, S.newTube (z, w) = σ (z, squeeze 1 w)) ∧
    ∀ z w, σ (z, w) ∈ S.carrier ↔ z ∈ S.marks

/-- A surgery sphere whose planar piece is in general position for the height. -/
structure IsInPosition {K : Knot} (S : SurgerySphere K) : Prop where
  /-- Near the knot the strips of the piece avoid the poles and have no level point. -/
  standardEnd : ∃ δ > 0, (∀ z : Circle, ∀ w : ℂ, ‖w‖ ≤ δ → (S.tube (z, w)).1 3 ^ 2 ≠ 1) ∧
    ∀ u ∈ S.marks, ∀ s r : ℝ, |r| ≤ δ →
      fderiv ℝ (fun q : ℝ × ℝ => tubeHeight S.tube (q.1, q.2 • (u : ℂ))) (s, r) ≠ 0
  /-- The new torus is squeezed from one that still meets the sphere in meridian discs. -/
  room : S.HasRoom
  /-- The poles are off the piece. -/
  pole : ∀ p ∈ S.planar, p.1 3 ^ 2 ≠ 1
  morse : IsMorseFunction (𝓡 2) S.paramHeight
  finite_critical : {x | IsCriticalPoint (𝓡 2) S.paramHeight x}.Finite
  injOn_critical : InjOn S.paramHeight {x | IsCriticalPoint (𝓡 2) S.paramHeight x}
  value_notMem : ∀ x, IsCriticalPoint (𝓡 2) S.paramHeight x →
    S.paramHeight x ∉ ThinPosition.height K '' critical K

variable {K : Knot} (S : SurgerySphere K)

theorem contMDiff_sphereHeight :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => x.1 3 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  ContMDiff.comp (g := fun v : EuclideanSpace ℝ (Fin 4) => v 3)
    (contDiff_piLp_apply (p := 2) (i := (3 : Fin 4))).contMDiff contMDiff_coe_sphere

theorem contMDiff_paramHeight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ S.paramHeight :=
  contMDiff_sphereHeight.comp S.contMDiff_param

/-- Off the poles the height has no critical point. -/
theorem mfderiv_sphereHeight_ne_zero {x : SphereThree} (hx : x.1 3 ^ 2 ≠ 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : SphereThree => x.1 3) x ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  intro h0
  set v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1 - x.1 3 • x.1 with hv
  have hx1 : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hmem : v ∈ (ℝ ∙ x.1)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [hv, inner_sub_right, inner_smul_right, hx1, EuclideanSpace.inner_single_right]
  rw [← range_mvfderiv_subtypeVal (n := 3) x] at hmem
  obtain ⟨t, ht⟩ := hmem
  let pr : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hcomp := HasMFDerivAt.comp x (g := pr) pr.hasFDerivAt.hasMFDerivAt
    ((contMDiff_coe_sphere (n := 3) x).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hz : v 3 = 0 := by
    rw [← ht]
    exact (DFunLike.congr_fun (hcomp.mfderiv.symm.trans h0) t :)
  simp [hv] at hz
  exact hx (by linarith [sq (x.1 3)])

/-- Where the sphere runs near the knot in a strip without level point, the height on the piece
has no critical point. -/
theorem not_isCriticalPoint_of_strip {δ : ℝ}
    (hend : ∀ u ∈ S.marks, ∀ s ∈ Icc (-Real.pi) Real.pi, ∀ r : ℝ, |r| ≤ δ →
      fderiv ℝ (fun q : ℝ × ℝ => tubeHeight S.tube (q.1, q.2 • (u : ℂ))) (s, r) ≠ 0)
    {x : S.domain} {z : Circle} {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ δ)
    (hx : S.collar (x.1, 0) = S.newTube (z, w)) :
    ¬ IsCriticalPoint (𝓡 2) S.paramHeight x := by
  intro hcrit
  classical
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨(x.1, 0)⟩
  have hzm : z ∈ S.marks := (S.newTube_mem_iff z w).1 ⟨x.1, hx⟩
  set s₀ := w.arg
  set r₀ := ‖w‖
  have hr₀ : 0 < r₀ := norm_pos_iff.2 hw0
  have hw' : w = (r₀ : ℂ) * (Circle.exp s₀ : Circle) := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  -- the strip, read on the sphere
  set c := fun q : ℝ × ℝ => S.newTube (z, (q.2 : ℂ) * (Circle.exp q.1 : Circle))
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ c := by
    refine (S.gluing.newTube_isLocalDiffeomorph ()).contMDiff.comp
      (contMDiff_const.prodMk ?_)
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).contMDiff).prodMk_space
        (contMDiff_coe_sphere.comp (contMDiff_circleExp.comp contDiff_fst.contMDiff))))
  set X : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q =>
    (invFun S.collar (c q)).1
  have hmem : ∀ q, c q ∈ range fun y => S.collar (y, 0) := fun q =>
    (S.newTube_mem_iff z _).2 hzm
  have hcX : ∀ q, S.collar (X q, 0) = c q := fun q => by
    obtain ⟨y, hy⟩ := hmem q
    show S.collar ((invFun S.collar (c q)).1, 0) = c q
    rw [← hy, leftInverse_invFun S.collar_isOpenEmbedding.injective (y, 0)]
  have hXs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X := fun q => by
    have h1 : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (invFun S.collar) (c q) :=
      (PropertyR.contMDiffOn_invFun_range S.collar_isLocalDiffeomorph
        S.collar_isOpenEmbedding.injective).contMDiffAt
          (S.collar_isOpenEmbedding.isOpen_range.mem_nhds ⟨(X q, 0), hcX q⟩)
    exact (h1.comp q (hc q)).fst
  have hc0 : c (s₀, r₀) = S.newTube (z, w) := by simp only [c, ← hw']
  have hX0 : X (s₀, r₀) = x.1 :=
    congrArg Prod.fst (S.collar_isOpenEmbedding.injective
      (a₁ := (X (s₀, r₀), (0 : ℝ))) (a₂ := (x.1, (0 : ℝ))) ((hcX _).trans (hc0.trans hx.symm)))
  have hev : ∀ᶠ q in 𝓝 (s₀, r₀), ∀ (h : X q ∈ S.domain),
      tubeHeight S.tube (q.1, q.2 • (z : ℂ)) = S.paramHeight ⟨X q, h⟩ := by
    filter_upwards [continuousAt_snd.eventually (eventually_gt_nhds hr₀)] with q hq h
    show (S.tube (Circle.exp q.1, q.2 • (z : ℂ))).1 3 = (S.param ⟨X q, h⟩).1 3
    rw [S.param_eq_tube (x := ⟨X q, h⟩) (z := z) (mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne')
      (Circle.coe_ne_zero _)) (hcX q)]
    simp only [exchangeCircles, Complex.arg_real_mul _ hq, Circle.exp_arg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, Circle.norm_coe, mul_one,
      Complex.real_smul]
  -- so the derivative of the strip would vanish
  refine hend z hzm s₀ ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩ r₀
    (by rwa [abs_of_pos hr₀]) ?_
  have : Nonempty S.domain := ⟨x⟩
  let X' : ℝ × ℝ → S.domain := fun q => invFunOn Subtype.val univ (X q)
  have hX'q : ∀ q (h : X q ∈ S.domain), X' q = ⟨X q, h⟩ := fun q h =>
    Subtype.ext (invFunOn_eq (f := Subtype.val) ⟨⟨X q, h⟩, mem_univ _, rfl⟩)
  have hX'0 : X' (s₀, r₀) = x :=
    (hX'q _ (hX0.symm ▸ x.2)).trans (Subtype.ext hX0)
  have hnear : ∀ᶠ q in 𝓝 (s₀, r₀), X q ∈ S.domain :=
    hXs.continuous.continuousAt.preimage_mem_nhds (S.domain.isOpen.mem_nhds (hX0.symm ▸ x.2))
  have hX's : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X' (s₀, r₀) := by
    have h := (contMDiffAt_invFunOn_of_injOn isOpen_univ Subtype.val_injective.injOn (mem_univ x)
      (S.domain.isLocalDiffeomorph_val (n := ∞) (I := 𝓡 2) x)).1
    rw [← hX0] at h
    exact h.comp _ (hXs _)
  have heq : (fun q : ℝ × ℝ => tubeHeight S.tube (q.1, q.2 • (z : ℂ))) =ᶠ[𝓝 (s₀, r₀)]
      S.paramHeight ∘ X' := by
    filter_upwards [hnear, hev] with q hq h
    simp only [Function.comp_apply, hX'q q hq, h hq]
  rw [heq.fderiv_eq, ← mfderiv_eq_fderiv]
  rw [(((S.contMDiff_paramHeight (X' (s₀, r₀))).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (s₀, r₀) (hX's.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
  rw [hX'0, hcrit.2]
  exact ContinuousLinearMap.zero_comp _

theorem IsInPosition.not_isCriticalPoint_of_near (h : S.IsInPosition) :
    ∃ δ > 0, ∀ (x : S.domain) z w, ‖w‖ ≤ δ → S.collar (x.1, 0) = S.newTube (z, w) →
      ¬ IsCriticalPoint (𝓡 2) S.paramHeight x := by
  obtain ⟨δ, hδ, -, hend⟩ := h.standardEnd
  refine ⟨δ, hδ, fun x z w hw hx => S.not_isCriticalPoint_of_strip
    (fun u hu s _ => hend u hu s) (fun h0 => ?_) hw hx⟩
  exact x.2 ⟨z, by rw [hx, h0]⟩

/-- Off a thinner new torus the piece is compact. -/
theorem isCompact_offTube {r : ℝ} (hr : 0 < r) :
    IsCompact {x : S.domain | S.collar (x.1, 0) ∉ S.newTube '' (univ ×ˢ ball (0 : ℂ) r)} := by
  refine S.domain.2.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.2 ?_
  have hclosed : IsClosed {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      S.collar (x, 0) ∉ S.newTube '' (univ ×ˢ ball (0 : ℂ) r)} :=
    (((S.gluing.newTube_isOpenEmbedding ()).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage
      S.contMDiff_section.continuous).isClosed_compl
  refine (hclosed.isCompact).of_isClosed_subset ?_ (image_subset_iff.2 fun x hx => hx)
  convert hclosed using 1
  refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx => ?_
  have hxd : x ∈ S.domain := S.mem_domain.2 fun ⟨z, hz⟩ =>
    hx ⟨(z, 0), ⟨mem_univ _, mem_ball_self hr⟩, hz⟩
  exact ⟨⟨x, hxd⟩, hx, rfl⟩

/-- A point of the core is a point of the knot, and a critical point of the height along the core
lies over one of the height on the knot. -/
theorem finite_critical_core (hK : HasGenericHeight K) :
    (∀ z : Circle, (S.tube (z, 0)).1 3 ^ 2 ≠ 1) ∧
      (Circle.exp '' {s | deriv (fun s => tubeHeight S.tube (s, 0)) s = 0}).Finite :=
  finite_critical_tubeHeight_core S.seifert.1.isOpenEmbedding S.seifert.1.isLocalDiffeomorph
    S.coreCircle_tube hK

/-- Every surgery sphere of a knot of generic height gives one in position with the same
marks. -/
theorem exists_isInPosition (hK : HasGenericHeight K) (S : SurgerySphere K) :
    ∃ S' : SurgerySphere K, S'.IsInPosition ∧ S'.marks = S.marks ∧
      (S.IsReducing → S'.IsReducing) := by
  classical
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  set o := ManifoldOrientation.sphere 3
  set S₀ := S.squeezed one_pos
  have hfo₀ := S₀.seifert.1.isOpenEmbedding
  have hf₀ := S₀.seifert.1.isLocalDiffeomorph
  -- turn the tube
  obtain ⟨hpole₀, hfin₀⟩ := S₀.finite_critical_core hK
  obtain ⟨Φ, hΦ, hΦ0, hΦh, hturn⟩ := exists_turn_transverse hfo₀ hf₀ hpole₀ hfin₀ S₀.marks 1
    (σ := fun _ => 1) fun _ => one_ne_zero
  have hΦK : ∀ p ∈ K.1.sphereImage, Φ p = p := fun p hp => by
    obtain ⟨z, rfl⟩ := S₀.coreCircle_tube.symm ▸ hp
    exact hΦ0 z
  have hΦo := hΦ.isOrientationPreserving o
  obtain ⟨D₁, rfl⟩ := hΦ.exists_diffeomorph
  set S₁ := S₀.transport D₁ hΦo (image_congr hΦK |>.trans (image_id' _))
  obtain ⟨δ, hδ, hδpole, hδend⟩ := exists_standardEnd (f := S₁.tube)
    S₁.seifert.1.isLocalDiffeomorph (fun z => by
      show (D₁ (S₀.tube (z, 0))).1 3 ^ 2 ≠ 1
      rw [hΦ0]; exact hpole₀ z)
    (Z := (fun u : Circle => (u : ℂ)) '' ↑S₁.marks) (S₁.marks.finite_toSet.image _).isCompact
    fun s hs u hu => by
      obtain ⟨v, hv, rfl⟩ := hu
      exact (hturn s (by simpa only [show (fun s => tubeHeight S₁.tube (s, 0)) =
        fun s => tubeHeight S₀.tube (s, 0) from funext hΦh] using hs)).1 v hv
  -- the tube near the knot
  set B : ℝ → Set SphereThree := fun r => S₁.tube '' (univ ×ˢ closedBall (0 : ℂ) r)
  have hBc : ∀ r, IsClosed (B r) := fun r =>
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      S₁.seifert.1.isOpenEmbedding.continuous).isClosed
  have hBK : ∀ r, 0 ≤ r → K.1.sphereImage ⊆ B r := fun r hr p hp => by
    obtain ⟨z, rfl⟩ := S₁.coreCircle_tube.symm ▸ hp
    exact ⟨(z, 0), ⟨mem_univ _, mem_closedBall_self hr⟩, rfl⟩
  -- a move off the tube
  have hstep : ∀ (T : SurgerySphere K), T.HasRoom →
      T.marks = S.marks → (∀ z w, ‖w‖ ≤ δ → T.tube (z, w) = S₁.tube (z, w)) →
      ∀ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, IsOrientationPreserving o o D →
      (∀ p ∈ B δ, D p = p) →
      ∃ T' : SurgerySphere K, T'.HasRoom ∧
        T'.marks = S.marks ∧ (∀ z w, ‖w‖ ≤ δ → T'.tube (z, w) = S₁.tube (z, w)) ∧
        (T.IsReducing → T'.IsReducing) ∧ T'.planar = D '' T.planar := by
    intro T hroom hm ht D hD hDB
    have hDK : D '' K.1.sphereImage = K.1.sphereImage :=
      (image_congr fun p hp => hDB p (hBK δ hδ.le hp)).trans (image_id' _)
    refine ⟨T.transport D hD hDK, hroom, hm, fun z w hw => ?_, id, T.planar_transport _ _ _⟩
    show D (T.tube (z, w)) = _
    rw [ht z w hw]
    exact hDB _ ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  have hroom₁ : S₁.HasRoom :=
    ⟨S.newTube, S.gluing.newTube_isOpenEmbedding (), S.gluing.newTube_isLocalDiffeomorph (),
      fun _ _ => rfl, S.newTube_mem_iff⟩
  -- push one pole off
  have hclear : ∀ (T : SurgerySphere K) (p : SphereThree), p ∉ B δ →
      ∀ U : Set SphereThree, IsOpen U → p ∈ U → Disjoint U (B δ) →
      ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, IsOrientationPreserving o o D ∧
        (∀ q ∉ U, D q = q) ∧ p ∉ D '' T.planar := by
    intro T p hpB U hU hpU hUB
    by_cases hp : p ∈ T.planar
    swap
    · exact ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id o, fun _ _ => rfl,
        fun ⟨q, hq, e⟩ => hp (e ▸ hq : p ∈ T.planar)⟩
    obtain ⟨x, rfl⟩ := T.range_param.symm ▸ hp
    -- a nearby point off the piece, on a parallel sphere
    set γ : ℝ → SphereThree := fun t =>
      invFunOn T.map (coreCircle T.tube)ᶜ (T.collar (x.1, t))
    have hγ : ContinuousAt γ 0 := by
      have h := (contMDiffAt_invFunOn_of_injOn T.isOpen_compl_core T.injOn_map (T.param_notMem x)
        (T.isLocalDiffeomorphAt_map (T.param_notMem x))).1.continuousAt
      rw [T.map_param x] at h
      exact ContinuousAt.comp (g := invFunOn T.map (coreCircle T.tube)ᶜ)
        (f := fun t : ℝ => T.collar (x.1, t)) h
        (T.collar_isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt
    have hγ0 : γ 0 = T.param x := rfl
    have hoff : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∉ T.planar := by
      have hcore : ∀ᶠ t in 𝓝 (0 : ℝ), T.collar (x.1, t) ∈ (coreCircle T.newTube)ᶜ :=
        (T.collar_isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt.preimage_mem_nhds
          (((isCompact_range ((T.gluing.newTube_isOpenEmbedding ()).continuous.comp
            (continuous_id.prodMk continuous_const))).isClosed).isOpen_compl.mem_nhds x.2)
      filter_upwards [nhdsWithin_le_nhds hcore, self_mem_nhdsWithin] with t ht ht0 hm
      obtain ⟨y, hy⟩ := (hm.2 : T.map (γ t) ∈ T.carrier)
      rw [show T.map (γ t) = T.collar (x.1, t) from invFunOn_eq (T.image_map.symm.subset ht)] at hy
      exact ht0 (congrArg Prod.snd (T.collar_isOpenEmbedding.injective hy)).symm
    have hpush : ∀ᶠ t in 𝓝 (0 : ℝ),
        ∃ g, IsIsotopicToIdIn (𝓡 3) U g ∧ g (T.param x) = γ t := by
      have h := eventually_exists_isIsotopicToIdIn_apply_eq (n := 3) hU hpU
      rw [← hγ0] at h ⊢
      exact hγ.tendsto.eventually h
    obtain ⟨t, ⟨g, hg, hgt⟩, ht⟩ :=
      (Filter.Eventually.and (hpush.filter_mono nhdsWithin_le_nhds) hoff).exists
    obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
    obtain ⟨g', hg', hl, hr⟩ := hg.exists_inverse
    obtain ⟨D, rfl⟩ := hg'.exists_diffeomorph
    refine ⟨D, hg'.isOrientationPreserving o, fun q hq => hg'.apply_of_notMem hq, ?_⟩
    rintro ⟨q, hq, e⟩
    exact ht (by rw [← hgt, ← e, hr]; exact hq)
  -- both poles
  have hnorth : ∀ p : SphereThree, p.1 3 ^ 2 = 1 → p ∉ B δ := by
    rintro p hp ⟨q, hq, rfl⟩
    exact hδpole q.1 q.2 (mem_closedBall_zero_iff.1 hq.2) hp
  have hfinp : {p : SphereThree | p.1 3 ^ 2 = 1}.Finite := by
    refine ((Set.toFinite ({EuclideanSpace.single 3 1, -EuclideanSpace.single 3 1} :
      Set (EuclideanSpace ℝ (Fin 4)))).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
    have h1 : ‖p.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have hp' : p.1 3 ^ 2 = 1 := hp
    have h0 : p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.1 2 = 0 :=
      ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]),
        pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 2)]),
        pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)])⟩
    rcases (sq_eq_one_iff.1 hp') with h | h
    · left; ext i; fin_cases i <;> simp [h0, h]
    · right; ext i; fin_cases i <;> simp [h0, h]
  obtain ⟨T₂, hroom₂, hm₂, ht₂, hred₂, hclean⟩ : ∃ T : SurgerySphere K,
      T.HasRoom ∧
      T.marks = S.marks ∧ (∀ z w, ‖w‖ ≤ δ → T.tube (z, w) = S₁.tube (z, w)) ∧
      (S.IsReducing → T.IsReducing) ∧ ∀ p ∈ hfinp.toFinset, p ∉ T.planar := by
    suffices ∀ P ⊆ hfinp.toFinset, ∃ T : SurgerySphere K,
        T.HasRoom ∧
        T.marks = S.marks ∧ (∀ z w, ‖w‖ ≤ δ → T.tube (z, w) = S₁.tube (z, w)) ∧
        (S.IsReducing → T.IsReducing) ∧ ∀ p ∈ P, p ∉ T.planar from this _ Finset.Subset.rfl
    intro P
    induction P using Finset.induction_on with
    | empty => exact fun _ => ⟨S₁, hroom₁, rfl, fun _ _ _ => rfl, id, by simp⟩
    | insert p P hpP ih =>
      intro hsub
      obtain ⟨T, hr, hm, ht, hred, hT⟩ := ih ((Finset.subset_insert p P).trans hsub)
      have hpp : p.1 3 ^ 2 = 1 := hfinp.mem_toFinset.1 (hsub (Finset.mem_insert_self p P))
      obtain ⟨D, hDo, hDfix, hDp⟩ := hclear T p (hnorth p hpp) ((B δ)ᶜ \ ↑P)
        ((hBc δ).isOpen_compl.sdiff P.finite_toSet.isClosed)
        ⟨hnorth p hpp, by simpa using hpP⟩
        (disjoint_left.2 fun q hq hB => hq.1 hB)
      obtain ⟨T', hr', hm', ht', hred', hplan⟩ :=
        hstep T hr hm ht D hDo fun q hq => hDfix q fun h => h.1 hq
      refine ⟨T', hr', hm', ht', hred' ∘ hred, fun q hq => ?_⟩
      rw [hplan]
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact hDp
      · rintro ⟨y, hy, e⟩
        have hqq : D q = q := hDfix q fun h => h.2 (Finset.mem_coe.2 hq')
        exact hT q hq' (D.injective (e.trans hqq.symm) ▸ hy)
  -- no critical point near the knot
  have hlocal : ∀ T : SurgerySphere K, T.marks = S.marks →
      (∀ z w, ‖w‖ ≤ δ → T.tube (z, w) = S₁.tube (z, w)) →
      ∀ u ∈ T.marks, ∀ s r : ℝ, |r| ≤ δ / 2 →
        fderiv ℝ (fun q : ℝ × ℝ => tubeHeight T.tube (q.1, q.2 • (u : ℂ))) (s, r) ≠ 0 := by
    intro T hm ht u hu s r hr
    have hev : (fun q : ℝ × ℝ => tubeHeight T.tube (q.1, q.2 • (u : ℂ))) =ᶠ[𝓝 (s, r)]
        fun q => tubeHeight S₁.tube (q.1, q.2 • (u : ℂ)) := by
      filter_upwards [continuousAt_snd.abs.eventually
        (eventually_lt_nhds (show |r| < δ by linarith))] with q hq
      show (T.tube _).1 3 = (S₁.tube _).1 3
      rw [ht _ _ (by rw [norm_smul, Circle.norm_coe, mul_one]; exact hq.le)]
    rw [hev.fderiv_eq]
    exact hδend _ ⟨u, show u ∈ S.marks from hm ▸ hu, rfl⟩ s r (by linarith [abs_nonneg r])
  have hend₂ := hlocal T₂ hm₂ ht₂
  have hpole₂ : ∀ p ∈ T₂.planar, p.1 3 ^ 2 ≠ 1 := fun p hp h =>
    hclean p (hfinp.mem_toFinset.2 h) hp
  -- the part of the piece away from the knot
  have hσ := T₂.gluing.newTube_isOpenEmbedding ()
  set L : ℝ → Set T₂.domain := fun r =>
    {x | T₂.collar (x.1, 0) ∉ T₂.newTube '' (univ ×ˢ ball (0 : ℂ) r)}
  have hLc : ∀ r, 0 < r → IsCompact (L r) := fun r hr => T₂.isCompact_offTube hr
  have hnotL : ∀ r ≤ δ / 2, ∀ x ∉ L r, ¬ IsCriticalPoint (𝓡 2) T₂.paramHeight x := by
    intro r hr x hx
    obtain ⟨⟨z, w⟩, hw, hzw⟩ := not_not.1 hx
    exact T₂.not_isCriticalPoint_of_strip (fun u hu s _ => hend₂ u hu s)
      (fun h0 => x.2 ⟨z, by rw [← hzw, show w = 0 from h0]⟩)
      ((mem_ball_zero_iff.1 hw.2).le.trans hr) hzw.symm
  have hfar : ∀ r, r ≤ δ → ∀ x : T₂.domain, T₂.param x ∈ B r → ∀ r', r < r' → x ∉ L r' := by
    rintro r hrδ x ⟨⟨z, w⟩, ⟨-, hw⟩, he⟩ r' hr' hxL
    rw [mem_closedBall_zero_iff] at hw
    rw [← ht₂ z w (hw.trans hrδ)] at he
    have hw0 : w ≠ 0 := fun h => T₂.param_notMem x ⟨z, by rw [← he, h]⟩
    refine hxL ⟨exchangeCircles (z, w), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_exchangeCircles_snd]
      exact hw.trans_lt hr'
    · rw [← T₂.gluing.gluing () z w hw0, he, T₂.map_param]
  set W₀ : Set SphereThree := {p | p.1 3 ^ 2 ≠ 1} \ B (δ / 8)
  have hLW : T₂.param '' L (δ / 4) ⊆ W₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hpole₂ _ (T₂.range_param ▸ mem_range_self x),
      fun hB => hfar _ (by linarith) x hB _ (by linarith) hx⟩
  have hpoles : IsOpen {p : SphereThree | p.1 3 ^ 2 ≠ 1} := hfinp.isClosed.isOpen_compl
  obtain ⟨W, hWo, hLW', hWV⟩ := normal_exists_closure_subset
    ((hLc _ (by linarith)).image T₂.contMDiff_param.continuous).isClosed
    (hpoles.sdiff (hBc _)) hLW
  -- a field raising the height
  obtain ⟨v, hv, η, hη, hmove⟩ := exists_forall_small_raise (h := fun x : SphereThree => x.1 3)
    contMDiff_sphereHeight isClosed_closure.isCompact hpoles (fun p hp => (hWV hp).1)
    (fun p hp => mfderiv_sphereHeight_ne_zero (hWV hp).1) one_pos
  have hL' : T₂.param ⁻¹' W ⊆ L (δ / 16) := fun x hx hN => by
    obtain ⟨⟨z, w⟩, hw, hzw⟩ := hN
    have hw0 : w ≠ 0 := fun h => x.2 ⟨z, by rw [← hzw, h]⟩
    have hwn : ‖w‖ < δ / 16 := mem_ball_zero_iff.1 hw.2
    refine (hWV (subset_closure hx)).2 ⟨exchangeCircles (z, w),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [norm_exchangeCircles_snd]; linarith
    · rw [T₂.param_eq_tube hw0 hzw.symm, ht₂]
      rw [norm_exchangeCircles_snd]; linarith
  obtain ⟨d, hd, hdW, hdη, hmorse, hfinite, hinjc, hval⟩ := exists_small_morse_nudge
    (e := T₂.param) T₂.contMDiff_param T₂.injective_param T₂.injective_mfderiv_param
    (h := fun x : SphereThree => x.1 3) contMDiff_sphereHeight hv hWo hLW' hL'
    (hLc _ (by linarith)) (hLc _ (by linarith)) (hnotL _ (by linarith))
    (hK.finite_critical.image (ThinPosition.height K)) hη
  -- move along the field
  have hdC : ∀ p ∉ closure W, d p = 0 := fun p hp => by_contra fun h =>
    hp (subset_closure (hdW (subset_tsupport _ h)))
  obtain ⟨Θ, hΘo, hΘ0, hΘV, -, hraise⟩ := hmove d hd hdC hdη
  have hΘB : ∀ p ∈ B (δ / 8), Θ p = p := fun p hp => hΘ0 p (hdC p fun h => (hWV h).2 hp)
  have hΘK : Θ '' K.1.sphereImage = K.1.sphereImage :=
    (image_congr fun p hp => hΘB p (hBK _ (by linarith) hp)).trans (image_id' _)
  set S' := T₂.transport (Θ) hΘo hΘK
  have hh : S'.paramHeight = fun x : T₂.domain => (T₂.param x).1 3 + d (T₂.param x) :=
    funext fun x => by
      show (S'.param x).1 3 = _
      rw [T₂.param_transport x, hraise]
  refine ⟨S', ⟨⟨δ / 16, by linarith, fun z w hw => ?_, fun u hu s r hr => ?_⟩, hroom₂, ?_, ?_, ?_,
    ?_, ?_⟩, hm₂, hred₂⟩
  · show (Θ (T₂.tube (z, w))).1 3 ^ 2 ≠ 1
    rw [ht₂ z w (by linarith),
      hΘB _ ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (by linarith)⟩, rfl⟩]
    exact hδpole z w (by linarith)
  · have hev : (fun q : ℝ × ℝ => tubeHeight T₂.tube (q.1, q.2 • (u : ℂ))) =ᶠ[𝓝 (s, r)]
        fun q => tubeHeight S'.tube (q.1, q.2 • (u : ℂ)) := by
      filter_upwards [continuousAt_snd.abs.eventually
        (eventually_lt_nhds (show |r| < δ / 8 by linarith))] with q hq
      have hn : ‖q.2 • (u : ℂ)‖ ≤ δ / 8 := by
        rw [norm_smul, Circle.norm_coe, mul_one]; exact hq.le
      show (T₂.tube _).1 3 = (Θ (T₂.tube _)).1 3
      rw [ht₂ _ _ (by linarith), hΘB _ ⟨(Circle.exp q.1, q.2 • (u : ℂ)),
        ⟨mem_univ _, mem_closedBall_zero_iff.2 hn⟩, rfl⟩]
    rw [← hev.fderiv_eq]
    exact hend₂ u hu s r (by linarith)
  · intro p hp h
    rw [show S'.planar = Θ '' T₂.planar from T₂.planar_transport _ _ _] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    by_cases hdq : d q = 0
    · rw [hraise, hdq, add_zero] at h
      exact hpole₂ q hq h
    · exact hΘV q (subset_closure (hdW (subset_tsupport _ hdq))) h
  · rwa [hh]
  · rwa [hh]
  · rwa [hh]
  · intro x hx
    rw [hh] at hx ⊢
    exact (hval x hx).2

end Canon.PropertyR.SurgerySphere
