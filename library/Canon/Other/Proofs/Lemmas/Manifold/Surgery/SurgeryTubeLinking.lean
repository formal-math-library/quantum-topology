import Canon.Other.Proofs.Lemmas.Knot.Linking.LocalMeridianTurns
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeCrossingLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeSpatialChart
import Canon.Other.Proofs.Lemmas.Topology.LoopSquare
import Canon.Other.Proofs.Lemmas.Topology.TubeStretch

/-!
# Linking with the core of a tube in a surgery

Let the linking matrix `A` present the first homology of a surgery and let the core of a tube, a
topological one, have the class of `y`, with `A w = n y`. A character of the first homology of the
complement of the core takes the value `n` on the meridian and, modulo `n`, the value `-(w · v)`
on a class that goes to the class of `v` in the surgery.

## Main results

* `Canon.SpatialFramedLink.exists_tubeCharacter`
-/

noncomputable section

open Set Filter Topology Metric Matrix
open scoped Manifold ContDiff

namespace Canon

open GaussIntegral HopfPair AbelianizedFundamentalGroup

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The change of base point along the constant path is the identity. -/
theorem AbelianizedFundamentalGroup.conj_refl {X : Type*} [TopologicalSpace X] {x : X}
    (c : AbelianizedFundamentalGroup X x) : conj (Path.refl x) c = c := by
  refine (conj (Path.refl x)).injective ?_
  rw [← conj_trans, conj_eq ((Path.refl x).trans (Path.refl x)) (Path.refl x)]

/-- A continuous real lift of the angle along a loop with a logarithmic shift. -/
theorem exists_lift_of_hasLogShift {f : ℝ → AddCircle (1 : ℝ)} {k : ℤ}
    (h : HasLogShift (fun t => AddCircle.toCircle (f t)) k) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ t, ((G t : ℝ) : AddCircle (1 : ℝ)) = f t) ∧
      ∀ t, G (t + 1) = G t + k := by
  obtain ⟨θ, hθ, he, hs⟩ := h
  have hre : ∀ t, (θ t).re = 0 := fun t => by
    have := congrArg (‖·‖) (he t)
    simpa [Complex.norm_exp, Circle.norm_coe, Real.exp_eq_one_iff] using this
  refine ⟨fun t => (θ t).im / (2 * Real.pi), by fun_prop, fun t => ?_, fun t => ?_⟩
  · refine AddCircle.injective_toCircle one_ne_zero (Circle.ext ?_)
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    refine Eq.trans (congrArg Complex.exp (Complex.ext ?_ ?_)) (he t)
    · rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero, hre]
    · rw [Complex.mul_I_im, Complex.ofReal_re, div_one]
      field_simp
  · simp only [hs t, Complex.add_im]
    simp
    field_simp

namespace SpatialFramedLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- The complement in the sphere of a link and a further closed curve is path connected. -/
theorem pathConnectedSpace_compl_union (F : SpatialFramedLink) {δ : ℝ → V3}
    (hδ : ContDiff ℝ 1 δ) (hδp : Function.Periodic δ 1) :
    PathConnectedSpace ↥(F.toLink.sphereImage ∪ toSphereThree '' range δ)ᶜ := by
  have e : F.toLink.image ∪ range δ =
      ⋃ j : Option (Fin F.numComponents), range (j.elim δ F.curve) := by
    rw [iUnion_option, union_comm]
    rfl
  rw [Link.sphereImage, ← image_union]
  refine pathConnectedSpace_compl_image_toSphereThree
    (F.toLink.isCompact_image.union (hδp.compact_of_continuous one_ne_zero hδ.continuous)) ?_
  rw [e]
  exact isPathConnected_compl_curves _
    (fun j => j.rec hδ fun j => (F.smooth j).of_le (by simp)) fun j => j.rec hδp F.periodic

/-- For the core of a tube with the class of `y` and `A w = n y`, a character of the complement
of the core is `n` on the meridian and, modulo `n`, minus `w · v` on a class over that of `v`. -/
theorem exists_tubeCharacter [IsManifold (𝓡 3) 1 M]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (w₀ : ↥(F.toLink.sphereImage)ᶜ)
    {φ : (Fin F.numComponents → ℤ) →+ AbelianizedFundamentalGroup M (g.exteriorMap w₀)}
    (hker : ∀ x, φ x = 0 ↔ ∃ u, F.linkingMatrix *ᵥ u = x)
    (hfac : ∀ γ, φ (F.toLink.angleHom w₀ γ).toAdd =
      abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ))
    {T : Circle × ℂ → M} (hT : IsOpenEmbedding T)
    (hTo : IsTopologicallyOrientationPreserving (standardOrientation 3) o (T ∘ solidTorusCoord))
    {K : Set M} (hK : range (fun z : Circle => T (z, 0)) = K) (μ : C(Circle, ↥Kᶜ))
    (hμ : ∀ z : Circle, (μ z : M) = T (1, (z : ℂ))) {y w : Fin F.numComponents → ℤ} {n : ℤ}
    (q : Path (T (1, 0)) (g.exteriorMap w₀))
    (hy : φ y = conj q (abelianizedClass
      (curveClass (⟨fun z => T (z, 0), hT.continuous.comp (by fun_prop)⟩ : C(Circle, M)))))
    (hw : F.linkingMatrix *ᵥ w = n • y) :
    ∃ χ : AbelianizedFundamentalGroup ↥Kᶜ (μ 1) →+ ℤ,
      χ (abelianizedClass (curveClass μ)) = n ∧
      ∀ c v (p : Path (μ 1 : M) (g.exteriorMap w₀)),
        φ v = conj p (AbelianizedFundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)) (μ 1) c) →
        n ∣ χ c + w ⬝ᵥ v := by
  classical
  have := g.t2Space
  have := g.connectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  have := isPathConnected_iff_pathConnectedSpace.1 F.toLink.isPathConnected_complement
  have hpi := Real.pi_pos
  obtain ⟨a, w₁, ρ, G, hw₁, hρ, hρ1, hGc, hGi, hGo, hG⟩ := g.exists_tubeSpatialChart hT hTo
  obtain ⟨r, hr, c, Θ, wc, hcc, hcp, hΘc, hwc, hΘ1, hwc1, hcore, hoff, hcL, hcT⟩ :=
    ((eventually_hasAngleTurns_meridian hGc hρ hGi hGo).and
      (g.eventually_exists_crossingLoop hT hw₁ hρ hGc hG)).exists
  obtain ⟨ε, hturn, hε, hερ, hε34⟩ : ∃ ε : ℝ, HasAngleTurns (fun u t =>
      c t - G (ε • (verticalCircle u - horizontalCircle 0))) 1 ∧ 0 < ε ∧ ε ≤ ρ ∧ ε ≤ 3 / 4 :=
    ((hr c (1 / 4) hcc hcp ⟨by norm_num, by norm_num⟩ hcore hoff).and
      ((Ioc_mem_nhdsGT (show (0 : ℝ) < min ρ (3 / 4) by positivity) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (min ρ (3 / 4))))).exists.imp fun ε h =>
          ⟨h.1, h.2.1, h.2.2.trans (min_le_left _ _), h.2.2.trans (min_le_right _ _)⟩
  -- the meridian in space
  let e : ℝ → Circle := fun u => Circle.exp (2 * Real.pi * u - Real.pi / 2)
  let P : ℝ → V3 := fun u => G (ε • (verticalCircle u - horizontalCircle 0))
  have hPL : ∀ u, P u ∈ F.toLink.complement := fun u => (hG _).1
  have hPT : ∀ u, g.spatial ⟨P u, hPL u⟩ = T (Circle.exp a, w₁ + (ε : ℂ) * (e u : ℂ)) := fun u => by
    obtain ⟨h, he⟩ := hG (ε • (verticalCircle u - horizontalCircle 0))
    have hball : ε • (verticalCircle u - horizontalCircle 0) ∈ closedBall (0 : V3) ρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
      have h1 : ‖verticalCircle u - horizontalCircle 0‖ = 1 := by
        simp [horizontalCircle, verticalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rwa [h1, mul_one]
    rw [he hball]
    refine congrArg T (Prod.ext (by simp [horizontalCircle, verticalCircle]) ?_)
    refine congrArg (w₁ + ·) (Complex.ext ?_ ?_) <;>
      simp [e, horizontalCircle, verticalCircle, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  -- where the curve and its averages live
  let A : Set M := T '' ({Circle.exp a} ×ˢ (closedBall (0 : ℂ) 1 \ ball w₁ ε))
  have hA : IsClosed A :=
    ((isCompact_singleton.prod ((isCompact_closedBall _ _).diff isOpen_ball)).image
      hT.continuous).isClosed
  let OM : Set M := T '' (univ ×ˢ ball (0 : ℂ) (1 / 2)) \ A
  let O : Set V3 := Subtype.val '' (g.spatial ⁻¹' OM)
  have hO : IsOpen O := F.toLink.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val _
    (((hT.isOpenMap _ (isOpen_univ.prod isOpen_ball)).sdiff hA).preimage g.spatial.continuous)
  have hOM : ∀ {x : V3}, x ∈ O → ∀ h : x ∈ F.toLink.complement, g.spatial ⟨x, h⟩ ∈ OM := by
    rintro x ⟨x', hx', rfl⟩ h
    exact hx'
  have hcO : ∀ t, c t ∈ O := fun t => by
    obtain ⟨t', ht', e'⟩ := hcp.exists_mem_Ico₀ one_pos t
    rw [e']
    obtain ⟨h1, h2, h3⟩ := hcT t' (Ico_subset_Icc_self ht') (hcL t')
    refine ⟨⟨c t', hcL t'⟩, ?_, rfl⟩
    show g.spatial _ ∈ OM
    rw [h1]
    refine ⟨⟨_, ⟨trivial, mem_ball_zero_iff.2 h2⟩, rfl⟩, ?_⟩
    rintro ⟨⟨z, x⟩, ⟨hz, -, hx⟩, hzx⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hT.injective hzx)
    exact hx (h3 hz ▸ mem_ball_self hε)
  obtain ⟨η, hη, hthick⟩ :=
    (hcp.compact_of_continuous one_ne_zero hcc).exists_cthickening_subset_open
    hO (range_subset_iff.2 hcO)
  obtain ⟨h, hshift, hnear, hh⟩ : ∃ h : ℝ, HasLogShift (fun u => AddCircle.toCircle
      (solidAngle (loopAverage h fun t => c t - P u) 0)) 1 ∧
      (∀ t, ‖loopAverage h c t - c t‖ ≤ η) ∧ 0 < h :=
    ((hturn.and ((eventually_loopAverage_near (Z := Unit) (Γ := fun _ => c)
      (hcc.comp continuous_snd) (fun _ => hcp) hη).and self_mem_nhdsWithin))).exists.imp
        fun h hh => ⟨hh.1, fun t => hh.2.1 () t, hh.2.2⟩
  set δ : ℝ → V3 := loopAverage h c
  have hδc : ContDiff ℝ 1 δ := contDiff_loopAverage hcc
  have hδp : Function.Periodic δ 1 := periodic_loopAverage hcp
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (1 - s) • δ t + s • c t ∈ O := fun s hs t => by
    refine hthick (mem_cthickening_of_dist_le _ (c t) η (range c) ⟨t, rfl⟩ ?_)
    rw [dist_eq_norm, show (1 - s) • δ t + s • c t - c t = (1 - s) • (δ t - c t) by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans (hnear t)
  have hδO : ∀ t, δ t ∈ O := fun t => by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩ t
  have hOL : ∀ {x : V3}, x ∈ O → x ∈ F.toLink.complement := by
    rintro x ⟨x', -, rfl⟩
    exact x'.2
  have hδdis : ∀ j, AreDisjointLoops δ (F.curve j) := fun j =>
    { contDiff_left := hδc
      contDiff_right := (F.smooth j).of_le (by simp)
      periodic_left := hδp
      periodic_right := F.periodic j
      apply_ne := fun s t he => hOL (hδO s) (mem_iUnion.2 ⟨j, t, he.symm⟩) }
  set y' : Fin F.numComponents → ℤ := fun j => Canon.linkingNumber (hδdis j) with hy'def
  -- the averaged curve has the class of the core
  let z : ↥F.toLink.complement := ⟨δ 0, hOL (hδO 0)⟩
  let lδ : Path z z :=
    { toFun := fun t => ⟨δ t, hOL (hδO t)⟩
      continuous_toFun := (hδc.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp [z])
      target' := Subtype.ext (by simpa [z] using hδp 0) }
  have hy'φ : φ y' = φ y := by
    let b := PathConnectedSpace.somePath (F.toLink.complementMap z) w₀
    let γ₀ := FundamentalGroup.map F.toLink.complementMap z
      (FundamentalGroup.fromPath (.mk lδ))
    have hang : (F.toLink.angleHom w₀
        (FundamentalGroup.fundamentalGroupMulEquivOfPath b γ₀)).toAdd = y' := funext fun j => by
      rw [Link.angleHom_conj]
      exact F.toLink.isLinkingHom_angleHom z δ hδdis lδ (fun t => rfl) j
    rw [← hang, hfac, hy]
    let x₁ : M := g.spatial ⟨c 0, hcL 0⟩
    let pc : Path x₁ x₁ :=
      { toFun := fun t => g.spatial ⟨c t, hcL t⟩
        continuous_toFun := g.spatial.continuous.comp
          ((hcc.comp continuous_subtype_val).subtype_mk _)
        source' := congrArg g.spatial (Subtype.ext (by simp))
        target' := congrArg g.spatial (Subtype.ext (by simpa using hcp 0)) }
    have h1 : ∀ σ₁ : Path (g.spatial z) x₁,
        conj σ₁ (abelianizedClass (FundamentalGroup.fromPath (.mk (lδ.map g.spatial.continuous)))) =
          abelianizedClass (FundamentalGroup.fromPath (.mk pc)) := fun σ₁ => by
      have hm : ∀ u : ℝ × ℝ, (1 - (projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ)) • δ u.2 +
          (projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) • c u.2 ∈ F.toLink.complement := fun u =>
        hOL (hseg _ (projIcc (0 : ℝ) 1 zero_le_one u.1).2 u.2)
      have hs : Continuous fun u : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) :=
        continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
      let Hc : C(ℝ × ℝ, ↥F.toLink.complement) := ⟨fun u => ⟨_, hm u⟩,
        (((continuous_const.sub hs).smul (hδc.continuous.comp continuous_snd)).add
          (hs.smul (hcc.comp continuous_snd))).subtype_mk _⟩
      refine conj_square (g.spatial.comp Hc) (fun s => congrArg g.spatial (Subtype.ext ?_)) _ pc
        (fun t => congrArg g.spatial (Subtype.ext (by simp [Hc, lδ])))
        (fun t => congrArg g.spatial (Subtype.ext (by simp [Hc]))) σ₁
      show _ • δ 0 + _ • c 0 = _ • δ 1 + _ • c 1
      rw [show δ 1 = δ 0 by simpa using hδp 0, show c 1 = c 0 by simpa using hcp 0]
    have h2 := conj_of_turn ⟨T, hT.continuous⟩ hΘc hwc hΘ1 hwc1 pc
      (fun t => (hcT t t.2 (hcL t)).1) (PathConnectedSpace.somePath x₁ (T (1, 0)))
    rw [← h1 (PathConnectedSpace.somePath (g.spatial z) x₁)] at h2
    show abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ _) = conj q _
    refine Eq.trans ?_ (congrArg (conj q) h2)
    rw [← conj_trans, ← conj_trans]
    show AbelianizedFundamentalGroup.map g.exteriorMap w₀ (conj b (abelianizedClass γ₀)) = _
    rw [map_conj, conj_eq (b.map g.exteriorMap.continuous)]
    rfl
  obtain ⟨u₁, hu₁⟩ := (hker (y' - y)).1 (by rw [map_sub, hy'φ, sub_self])
  have hw' : F.linkingMatrix *ᵥ (w + n • u₁) = n • y' := by
    rw [mulVec_add, mulVec_smul, hw, hu₁, smul_sub, add_sub_cancel]
  -- the character of the surgery off the curve
  set Z : Set SphereThree := toSphereThree '' range δ with hZ
  have hd : Disjoint Z F.toLink.sphereImage := by
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hmem
    exact hOL (hδO t) (toSphereThree_injective.mem_set_image.1 hmem)
  have : PathConnectedSpace ↥(F.toLink.sphereImage ∪ Z)ᶜ :=
    F.pathConnectedSpace_compl_union hδc hδp
  have hψZ : ∀ p ∈ ψ '' Z, p ∈ OM := by
    rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    exact hOM (hδO t) (hOL (hδO t))
  have hOMA : ∀ {z : Circle} {x : ℂ}, T (z, x) ∈ OM → ‖x‖ < 1 / 2 ∧
      (z = Circle.exp a → ‖x - w₁‖ < ε ∨ 1 < ‖x‖) := by
    rintro z x ⟨⟨q', ⟨-, hq'⟩, e'⟩, hnA⟩
    rw [hT.injective e'] at hq'
    refine ⟨mem_ball_zero_iff.1 hq', fun hz => ?_⟩
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hnA ⟨(z, x), ⟨hz, mem_closedBall_zero_iff.2 hcon.2, fun hb => hcon.1.not_gt
      (mem_ball_iff_norm.1 hb)⟩, rfl⟩
  have hcircle : ∀ u, ¬ T (Circle.exp a, w₁ + (ε : ℂ) * (e u : ℂ)) ∈ OM := fun u hmem => by
    obtain ⟨h1, h2⟩ := hOMA hmem
    rcases h2 rfl with h3 | h3
    · simp [Circle.norm_coe, abs_of_pos hε] at h3
    · linarith
  have hU : ∀ u, toSphereThree (P u) ∈ (F.toLink.sphereImage ∪ Z)ᶜ := fun u => by
    rintro (hmem | ⟨x, ⟨t, rfl⟩, hx⟩)
    · exact hPL u (toSphereThree_injective.mem_set_image.1 hmem)
    · have := hOM (hδO t) (hOL (hδO t))
      rw [show (⟨δ t, hOL (hδO t)⟩ : ↥F.toLink.complement) = ⟨P u, hPL u⟩ from
        Subtype.ext (toSphereThree_injective hx), hPT] at this
      exact hcircle u this
  let u₀ : ↥(F.toLink.sphereImage ∪ Z)ᶜ := ⟨toSphereThree (P 0), hU 0⟩
  obtain ⟨hsurj, χ, hχ1, hχ2⟩ := exists_angleCharacter hτ g hδc hδp hδdis rfl hd u₀ hw'
  -- the complement of the core, pushed off the unit tube
  obtain ⟨H, hH0, hH1, hHfix⟩ := exists_tubeStretch hT hK
  let R : C(↥Kᶜ, ↥(ψ '' Z)ᶜ) :=
    ⟨fun p => ⟨H (1, p), fun hp => hH1 p (image_mono (prod_mono subset_rfl
        (ball_subset_ball (by norm_num))) (hψZ _ hp).1)⟩,
      (H.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hunit : ∀ (z' : Circle) (x : ℂ), ‖x‖ = 1 → T (z', x) ∈ (ψ '' Z)ᶜ := fun z' x hx hmem => by
    have := (hOMA (hψZ _ hmem)).1
    linarith
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Circle,
      T (Circle.exp a, (s : ℂ) * w₁ + ((1 - s + s * ε : ℝ) : ℂ) * (v : ℂ)) ∈ (ψ '' Z)ᶜ := by
    intro s hs v hmem
    set R' : ℝ := 1 - s + s * ε
    have hR' : ε ≤ R' ∧ R' ≤ 1 := by
      constructor <;> simp only [R'] <;> nlinarith [hs.1, hs.2]
    obtain ⟨-, h2⟩ := hOMA (hψZ _ hmem)
    rcases h2 rfl with h3 | h3
    · have e1 : (R' : ℂ) * (v : ℂ) =
          ((s : ℂ) * w₁ + (R' : ℂ) * (v : ℂ) - w₁) + ((1 - s : ℝ) : ℂ) * w₁ := by
        push_cast; ring
      have h4 := norm_add_le ((s : ℂ) * w₁ + (R' : ℂ) * (v : ℂ) - w₁) (((1 - s : ℝ) : ℂ) * w₁)
      rw [← e1, norm_mul, Circle.norm_coe, mul_one, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hR'.1]),
        Real.norm_of_nonneg (by linarith [hs.2])] at h4
      nlinarith [hs.1, hs.2]
    · have h4 := norm_add_le ((s : ℂ) * w₁) ((R' : ℂ) * (v : ℂ))
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (by linarith [hR'.1])] at h4
      simp only [R'] at h4
      nlinarith [hs.1, hs.2]
  let lm : Path u₀ u₀ :=
    { toFun := fun t => ⟨toSphereThree (P t), hU t⟩
      continuous_toFun := (continuous_toSphereThree.comp (hGc.comp
        (((contDiff_verticalCircle.continuous.comp continuous_subtype_val).sub
          continuous_const).const_smul ε))).subtype_mk _
      source' := Subtype.ext (by simp [u₀])
      target' := Subtype.ext (by
        simp only [u₀, P, Icc.coe_one]
        rw [show verticalCircle 1 = verticalCircle 0 by simpa using periodic_verticalCircle 0]) }
  let J := g.offSetMap hd
  have hJ : ∀ t : unitInterval, (J (lm t) : M) = T (Circle.exp a, w₁ + (ε : ℂ) * (e t : ℂ)) :=
    fun t => hPT t
  let rot : C(ℝ × ℝ, ↥(ψ '' Z)ᶜ) :=
    ⟨fun u => ⟨T (Circle.exp ((projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) * a),
      (Circle.exp (2 * Real.pi * u.2) : ℂ)), hunit _ _ (Circle.norm_coe _)⟩, by
      refine (hT.continuous.comp ?_).subtype_mk _
      fun_prop⟩
  let shr : C(ℝ × ℝ, ↥(ψ '' Z)ᶜ) :=
    ⟨fun u => ⟨T (Circle.exp a, ((projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) : ℂ) * w₁ +
      ((1 - (projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) + (projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) * ε :
        ℝ) : ℂ) * (Circle.exp (2 * Real.pi * u.2 -
          (projIcc (0 : ℝ) 1 zero_le_one u.1 : ℝ) * (Real.pi / 2)) : ℂ)),
      hnorm _ (projIcc (0 : ℝ) 1 zero_le_one u.1).2 _⟩, by
      refine (hT.continuous.comp ?_).subtype_mk _
      fun_prop⟩
  let mid : Path (rot (1, 0)) (rot (1, 0)) :=
    { toFun := fun t => rot (1, (t : ℝ))
      source' := rfl
      target' := Subtype.ext (by simp [rot]) }
  let σ₁ : Path (R (μ 1)) (rot (1, 0)) :=
    ({ toFun := fun s => rot ((s : ℝ), 0)
       source' := rfl
       target' := rfl } : Path (rot (0, 0)) (rot (1, 0))).cast (Subtype.ext (by
        show H (1, μ 1) = _
        rw [hHfix 1 (μ 1) 1 _ (hμ 1) (Circle.norm_coe _)]
        simp [rot, hμ])) rfl
  let σ₂ : Path (rot (1, 0)) (J u₀) :=
    ({ toFun := fun s => shr ((s : ℝ), 0)
       source' := rfl
       target' := rfl } : Path (shr (0, 0)) (shr (1, 0))).cast
      (Subtype.ext (by simp [rot, shr])) (Subtype.ext (by
        rw [← lm.source]
        show (J (lm 0) : M) = _
        rw [hJ]
        simp [shr, e]))
  let σX : Path (R (μ 1)) (J u₀) := σ₁.trans σ₂
  have hmer : conj σX (AbelianizedFundamentalGroup.map R (μ 1) (abelianizedClass (curveClass μ))) =
      abelianizedClass (FundamentalGroup.fromPath (.mk (lm.map J.continuous))) := by
    rw [conj_trans]
    have h1 := conj_square rot (fun s => Subtype.ext (by simp [rot]))
      ((circlePath.map μ.continuous).map R.continuous) mid (fun t => Subtype.ext (by
        show H (1, μ (circlePath t)) = _
        rw [hHfix 1 _ 1 _ (hμ _) (Circle.norm_coe _)]
        simp [rot, hμ, circlePath])) (fun t => rfl) σ₁
    have h2 := conj_square shr (fun s => Subtype.ext (by
        simp only [shr, ContinuousMap.coe_mk]
        refine congrArg T (Prod.ext rfl ?_)
        simp only [mul_zero, mul_one, zero_sub, sub_eq_add_neg (2 * Real.pi), Circle.exp_add,
          Circle.exp_two_pi, one_mul]))
      mid (lm.map J.continuous) (fun t => Subtype.ext
        (by show (rot (1, (t : ℝ)) : M) = _; simp [rot, shr]))
      (fun t => Subtype.ext (by
        show (J (lm t) : M) = _
        rw [hJ]
        simp [shr, e])) σ₂
    rw [← h2, ← h1]
    rfl
  refine ⟨χ.comp ((conj σX).toAddMonoidHom.comp (AbelianizedFundamentalGroup.map R (μ 1))),
    ?_, fun cc v p hv => ?_⟩
  · show χ (conj σX (AbelianizedFundamentalGroup.map R (μ 1) (abelianizedClass (curveClass μ)))) = n
    rw [hmer, ← conj_refl (abelianizedClass _)]
    obtain ⟨G₁, hG₁c, hG₁, hG₁s⟩ := exists_lift_of_hasLogShift hshift
    let ang : Fin F.numComponents → C(V3, AddCircle (1 : ℝ)) := fun j =>
      (F.toLink.componentAngle j).comp (F.toLink.complementMap.comp
        ⟨fun v => ⟨G v, (hG v).1⟩, hGc.subtype_mk _⟩)
    choose Gj hGj using fun j =>
      ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      (ang j) 0 (QuotientAddGroup.mk_surjective (ang j 0)).choose
      (QuotientAddGroup.mk_surjective (ang j 0)).choose_spec).exists
    have hval := hχ1 u₀ lm (Path.refl _) ⟨fun t => G₁ t, hG₁c.comp continuous_subtype_val⟩
      (fun j => (Gj j).comp ⟨fun t : unitInterval => ε • (verticalCircle t - horizontalCircle 0),
        ((contDiff_verticalCircle.continuous.comp continuous_subtype_val).sub
          continuous_const).const_smul ε⟩) 1 0 (fun t => ?_) (fun j t => ?_) ?_ (fun j => ?_)
    · rw [hval]; simp
    · show ((G₁ t : ℝ) : AddCircle (1 : ℝ)) = sphereAngle δ (toSphereThree (P t))
      rw [hG₁, sphereAngle, if_neg (toSphereThree_ne_northPole _), ofSphereThree_toSphereThree,
        solidAngle_eq_sub hδc hδp (fun s hs => hU t (Or.inr ⟨δ s, ⟨s, rfl⟩, by rw [hs]⟩))]
      congr 1
      exact funext fun s => loopAverage_sub_const hh.ne' hcc (P t) s
    · exact congrFun (hGj j).2 _
    · simpa using sub_eq_iff_eq_add'.2 (hG₁s 0)
    · simp [show verticalCircle 1 = verticalCircle 0 by simpa using periodic_verticalCircle 0]
  · show n ∣ χ (conj σX (AbelianizedFundamentalGroup.map R (μ 1) cc)) + w ⬝ᵥ v
    obtain ⟨zc, hzc⟩ := QuotientGroup.mk'_surjective _
      (Additive.toMul (conj σX (AbelianizedFundamentalGroup.map R (μ 1) cc)))
    obtain ⟨α, rfl⟩ := hsurj zc
    have hcc' : abelianizedClass (FundamentalGroup.map J u₀ α) =
        conj σX (AbelianizedFundamentalGroup.map R (μ 1) cc) := congrArg Additive.ofMul hzc
    have hdiv := hχ2 α
    rw [hcc'] at hdiv
    let incl : C(↥(F.toLink.sphereImage ∪ Z)ᶜ, ↥(F.toLink.sphereImage)ᶜ) :=
      ⟨inclusion (compl_subset_compl.2 subset_union_left), continuous_inclusion _⟩
    set v' := (F.toLink.angleHom (incl u₀) (FundamentalGroup.map incl u₀ α)).toAdd with hv'
    let valX : C(↥(ψ '' Z)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let inclK : C(↥Kᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
    have hmove : φ v' = φ v := by
      let b := PathConnectedSpace.somePath (incl u₀) w₀
      have hang : (F.toLink.angleHom w₀ (FundamentalGroup.fundamentalGroupMulEquivOfPath b
          (FundamentalGroup.map incl u₀ α))).toAdd = v' := by
        rw [Link.angleHom_conj]
      rw [← hang, hfac, hv]
      show AbelianizedFundamentalGroup.map g.exteriorMap w₀
        (conj b (abelianizedClass (FundamentalGroup.map incl u₀ α))) = _
      rw [map_conj]
      have e1 : AbelianizedFundamentalGroup.map g.exteriorMap (incl u₀)
          (abelianizedClass (FundamentalGroup.map incl u₀ α)) =
          AbelianizedFundamentalGroup.map valX (J u₀)
            (abelianizedClass (FundamentalGroup.map J u₀ α)) := by
        obtain ⟨l, rfl⟩ : ∃ l : Path u₀ u₀, FundamentalGroup.fromPath (.mk l) = α :=
          Quotient.inductionOn α fun l => ⟨l, rfl⟩
        rfl
      rw [e1, hcc', map_conj]
      -- the push-off does not change the class in the surgery
      have hRfix : (R (μ 1) : M) = μ 1 := hHfix 1 (μ 1) 1 _ (hμ 1) (Circle.norm_coe _)
      obtain ⟨l, rfl⟩ : ∃ l : Path (μ 1) (μ 1),
          abelianizedClass (FundamentalGroup.fromPath (.mk l)) = cc := by
        obtain ⟨zz, hzz⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul cc)
        obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath zz)
        exact ⟨l, congrArg Additive.ofMul hzz⟩
      let side : Path (inclK (μ 1)) (valX (R (μ 1))) := (Path.refl _).cast rfl hRfix
      have e2 := conj_square (H.comp ⟨fun u => (u.1, l.extend u.2), by fun_prop⟩)
        (fun s => by simp) (l.map inclK.continuous) ((l.map R.continuous).map valX.continuous)
        (fun t => by simp [hH0, inclK]) (fun t => by simp [R, valX]) side
      rw [show AbelianizedFundamentalGroup.map valX (R (μ 1)) (AbelianizedFundamentalGroup.map R
          (μ 1) (abelianizedClass (FundamentalGroup.fromPath (.mk l)))) = abelianizedClass
            (FundamentalGroup.fromPath (.mk ((l.map R.continuous).map valX.continuous))) from rfl,
        ← e2, ← conj_trans]
      exact (conj_trans (side.trans (σX.map valX.continuous)) (b.map g.exteriorMap.continuous)
        _).symm.trans (congrFun (congrArg DFunLike.coe (conj_eq _ p)) _)
    obtain ⟨u₂, hu₂⟩ := (hker (v' - v)).1 (by rw [map_sub, hmove, sub_self])
    obtain ⟨d, hd'⟩ := hdiv
    have hadj : (w + n • u₁) ⬝ᵥ (F.linkingMatrix *ᵥ u₂) = n * (y' ⬝ᵥ u₂) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, F.isSymm_linkingMatrix.eq, hw', smul_dotProduct,
        smul_eq_mul]
    rw [hu₂, dotProduct_sub, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at hadj
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hd'
    exact ⟨d - y' ⬝ᵥ u₂ - u₁ ⬝ᵥ v, by linear_combination hd' - hadj⟩

end SpatialFramedLink

end Canon
