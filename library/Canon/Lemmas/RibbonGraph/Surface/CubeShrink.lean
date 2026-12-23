/-
The parts of diagrams in a cube move to an arbitrarily small cube, for the locality of skein
categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.CarriedPicture
import Canon.Lemmas.RibbonGraph.Surface.SqueezedDrawing

/-!
# Shrinking a picture in a cube

An embedded cube with parts of diagrams in it may be tilted, while the coupons of a diagram are
upright for the surface. The cube is squeezed in itself into a small ball about its centre and the
ball is turned until its third direction points upwards, the coupons being shrunk and turned on
the way so that they stay upright. So diagrams pictured in a cube are isomorphic to diagrams with
the same picture in an arbitrarily small cube, with the coupons outside unchanged.

## Main statements

* `RibbonGraphB.exists_diagramMotion`: the motion in the cube for one diagram.
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_small`: the picture in a small cube.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Quaternion Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- The squeeze fixes the points outside a box a little wider than the middle one. -/
theorem mainSqueeze_eq_self {δ sf : ℝ} {x₀ : ℝ × ℝ × ℝ} (hδ : 0 < δ) (t : ℝ) {x : ℝ × ℝ × ℝ}
    (hx : x ∉ Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2)) :
    mainSqueeze δ x₀ sf t x = x := by
  refine boxSqueeze_eq_self (half_pos hδ) fun h => hx ?_
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only at * <;> linarith

/-- The squeeze at each time is injective and keeps the orientation. -/
theorem mainSqueeze_properties {δ sf : ℝ} {x₀ : ℝ × ℝ × ℝ} (hδ : 0 < δ)
    (hsf : sf ∈ Ico (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ)) (t : ℝ) :
    Function.Injective (mainSqueeze δ x₀ sf t) ∧ ∀ x,
      0 < det3 (fderiv ℝ (mainSqueeze δ x₀ sf t) x (1, 0, 0))
        (fderiv ℝ (mainSqueeze δ x₀ sf t) x (0, 1, 0))
        (fderiv ℝ (mainSqueeze δ x₀ sf t) x (0, 0, 1)) := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx₀
  have hs := squeezeFraction_mem hsf (2 * turnTime (moveTime t))
  exact ⟨boxSqueeze_injective (half_pos hδ) (a := (δ, δ, δ)) (b := (1 - δ, 1 - δ, 1 - δ))
      ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hs,
    det3_fderiv_boxSqueeze_pos (half_pos hδ) (a := (δ, δ, δ)) (b := (1 - δ, 1 - δ, 1 - δ))
      ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hs⟩

/-- The middle half of the cube lies in each wide middle box. -/
theorem middleHalf_subset {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    Icc ((1 / 4, 1 / 4, 1 / 4) : ℝ × ℝ × ℝ) (3 / 4, 3 / 4, 3 / 4) ⊆
      Icc (δ / 2, δ / 2, δ / 2) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2) := fun x hx => by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only at * <;> linarith

/-- Finitely many disjoint compact sets have disjoint thickenings of one radius. -/
theorem exists_disjoint_thickenings {ι X : Type*} [Finite ι] [MetricSpace X] {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ ρ > 0, Pairwise fun i j =>
      Disjoint (Metric.thickening ρ (K i)) (Metric.thickening ρ (K j)) := by
  have h : ∀ i j, ∀ᶠ ρ : ℝ in 𝓝[>] 0, i ≠ j →
      Disjoint (Metric.thickening ρ (K i)) (Metric.thickening ρ (K j)) := fun i j => by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · obtain ⟨δ, hδ, hdδ⟩ := (hd hij).exists_thickenings (hK i) (hK j).isClosed
      filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ _
      exact hdδ.mono (Metric.thickening_mono hρ.2.le _) (Metric.thickening_mono hρ.2.le _)
  obtain ⟨ρ, hρ, hρ0⟩ :=
    ((eventually_all.2 fun i => eventually_all.2 (h i)).and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ0, fun i j hij => hρ i j hij⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
  {ε : ℝ × ℝ × ℝ → M × ℝ} {A B : Boundary C}

/-- The squeeze towards the centre by the whole fraction, followed by the whole tilt. -/
def tiltedSqueeze (g : ℍ[ℝ]) (δ sf : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  cubeTilt g 1 ∘ mainSqueeze δ cubeCentre sf 1

/-- **The motion in the cube for one diagram.** If the coupons of a diagram over the square are
upward in the surface before and after the squeeze and the tilt of the cube, then a family of
maps of the cube, from the identity to the tilted squeeze, keeps them upward. -/
theorem exists_diagramMotion (hε : IsSurfaceCube U ε) (E : Diagram A B) {δ sf : ℝ} (hδ : 0 < δ)
    (hδ4 : δ < 1 / 4) (hsf : sf ∈ Ico (7 / 8 : ℝ) 1) {g : ℍ[ℝ]}
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0)
    (hsq : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).1 ∈ Ioo δ (1 - δ) ∧
      (E.plaque c q).2.1 ∈ Ioo δ (1 - δ) ∧ (E.plaque c q).2.2 ∈ Ioo δ (1 - δ))
    (hstart : ∀ c, ∀ q ∈ unitSquare,
      0 < pairing (heightCovector ε (E.plaque c q)) (fderiv ℝ (E.plaque c) q (0, 1)))
    (hfinish : ∀ c, ∀ q ∈ unitSquare,
      0 < pairing (heightCovector ε (tiltedHomothety g sf (E.plaque c q)))
        (quatTurn g (fderiv ℝ (E.plaque c) q (0, 1)))) :
    ∃ G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧
      (∀ t, ∀ x, x ∉ Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ)
        (1 - δ / 2, 1 - δ / 2, 1 - δ / 2) → G t x = x) ∧
      G 0 = id ∧ G 1 = tiltedSqueeze g δ sf ∧
      (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      ∀ t c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (ε (G t (E.plaque c p))).2) q (0, 1) := by
  have hx₀ : cubeCentre ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    simp only [cubeCentre]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  have hsf0 : sf ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hsf.1], hsf.2⟩
  have hKc : ∀ c, IsCompact (E.plaque c '' unitSquare) := fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (E.plaque_contDiff c).continuous
  obtain ⟨ρ, hρ, hρd⟩ := exists_disjoint_thickenings hKc fun c c' hne => disjoint_left.2 (by
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    exact hne (E.plaque_injective c' c q' q hq' hq h).1.symm)
  set Om : Set (ℝ × ℝ × ℝ) :=
    Ioo δ (1 - δ) ×ˢ Ioo δ (1 - δ) ×ˢ Ioo δ (1 - δ) with hOm
  have hOmo : IsOpen Om := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hOmid : Om ⊆ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := fun x hx =>
    ⟨⟨hx.1.1.le, hx.2.1.1.le, hx.2.2.1.le⟩, hx.1.2.le, hx.2.1.2.le, hx.2.2.2.le⟩
  choose h K hsm hKcpt hKO hκK hfix h0 h1 hinj hdet hup using fun c => exists_squareMotion hε hδ hδ4
    hsf hg (E.plaque_contDiff c) (E.plaque_immersion c)
    (fun q hq q' hq' e => (E.plaque_injective c c q q' hq hq' e).2)
    (O := Metric.thickening ρ (E.plaque c '' unitSquare) ∩ Om)
    (Metric.isOpen_thickening.inter hOmo)
    (image_subset_iff.2 fun q hq => ⟨Metric.self_subset_thickening hρ _ ⟨q, hq, rfl⟩,
      (hsq c q hq)⟩)
    (inter_subset_right.trans hOmid) (hstart c) (hfinish c)
  have hKd : Pairwise fun c c' => Disjoint (K c) (K c') := fun c c' hne =>
    (hρd hne).mono ((hKO c).trans inter_subset_left) ((hKO c').trans inter_subset_left)
  have hKL : ∀ c, K c ⊆ Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ)
      (1 - δ / 2, 1 - δ / 2, 1 - δ / 2) := fun c =>
    (((hKO c).trans inter_subset_right).trans hOmid).trans
      (Icc_subset_Icc ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
        ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩)
  have hcsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => combineMaps (fun c => h c z.1) z.2 :=
    contDiff_snd.add (ContDiff.sum fun c _ => (hsm c).sub contDiff_snd)
  have hslice : ∀ t, ContDiff ℝ ∞ (combineMaps fun c => h c t) := fun t =>
    hcsm.comp (contDiff_const.prodMk contDiff_id)
  have hid : ∀ t, (∀ c, h c t = id) → combineMaps (fun c => h c t) = id := fun t ht => by
    funext x
    simp [combineMaps, ht]
  set σ : ℝ → ℝ := fun t => turnTime (moveTime t) with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_turnTime.comp contDiff_moveTime
  have hmv0 : σ 0 = 0 := by
    simp [hσ, moveTime, turnTime_zero, Real.smoothTransition.zero_of_nonpos]
  have hmv1 : σ 1 = 1 := by
    simp only [hσ]
    rw [moveTime, Real.smoothTransition.one_of_one_le (by norm_num), turnTime_one]
  refine ⟨fun t => cubeTilt g (σ t) ∘ mainSqueeze δ cubeCentre sf t ∘
      combineMaps (fun c => h c t), ?_, fun t x hx => ?_, ?_, ?_, fun t => ?_, fun t x => ?_,
    fun t c q hq => ?_⟩
  · exact contDiff_cubeTilt hg (hσs.comp contDiff_fst)
      ((contDiff_mainSqueeze δ cubeCentre sf).comp (contDiff_fst.prodMk hcsm))
  · show cubeTilt g (σ t) (mainSqueeze δ cubeCentre sf t (combineMaps (fun c => h c t) x)) = x
    rw [combineMaps_eq_self (fun c => hfix c t) fun c hc => hx (hKL c hc),
      mainSqueeze_eq_self hδ t hx]
    exact cubeTilt_eq_self g _ fun hm => hx (middleHalf_subset (by linarith) hm)
  · show cubeTilt g (σ 0) ∘ mainSqueeze δ cubeCentre sf 0 ∘ combineMaps (fun c => h c 0) = id
    rw [hid 0 h0, hmv0, cubeTilt_of_le_half g (by norm_num)]
    funext x
    simp [mainSqueeze, moveTime, turnTime_zero, boxSqueeze_zero,
      Real.smoothTransition.zero_of_nonpos]
  · show cubeTilt g (σ 1) ∘ mainSqueeze δ cubeCentre sf 1 ∘ combineMaps (fun c => h c 1) = _
    rw [hid 1 h1, hmv1, Function.comp_id]
    rfl
  · exact (cubeTilt_injective hg _).comp ((mainSqueeze_properties hδ hsf0 hx₀ t).1.comp
      (combineMaps_injective hKd (fun c => hfix c t) fun c => hinj c t))
  · set f := combineMaps (fun c => h c t) with hf
    set Q := mainSqueeze δ cubeCentre sf t with hQ
    have hQd : Differentiable ℝ Q :=
      ((contDiff_mainSqueeze δ cubeCentre sf).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hTd : Differentiable ℝ (cubeTilt g (σ t)) :=
      (contDiff_cubeTilt hg contDiff_const contDiff_id).differentiable (by simp)
    have hfd : Differentiable ℝ f := (hslice t).differentiable (by simp)
    rw [fderiv_comp x (hTd _) ((hQd _).comp x (hfd x)), fderiv_comp x (hQd _) (hfd x)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map, det3_map (fderiv ℝ Q (f x))]
    refine mul_pos (det3_cubeTilt_pos hg _ _) (mul_pos ((mainSqueeze_properties hδ hsf0 hx₀ t).2 _)
      ?_)
    rcases eventually_combineMaps_eq (fun c => (hKcpt c).isClosed) hKd (fun c => hfix c t) x with
      ⟨c, hc⟩ | hc
    · rw [Filter.EventuallyEq.fderiv_eq hc]
      exact hdet c t x
    · rw [Filter.EventuallyEq.fderiv_eq (f₁ := f) (f := id) hc, fderiv_id]
      simp [det3]
  · refine lt_of_lt_of_eq (hup c t q hq) ?_
    refine congrArg (fun L => L ((0 : ℝ), (1 : ℝ)))
      (fderiv_eq_of_eqOn_unitSquare ?_ ?_ (fun p hp => ?_) hq)
    · exact (hε.2.1.comp (contDiff_cubeTilt hg contDiff_const ((contDiff_mainSqueeze δ cubeCentre
        sf).comp (contDiff_const.prodMk ((hsm c).comp
          (contDiff_const.prodMk (E.plaque_contDiff c))))))).differentiable (by simp)
    · exact (hε.2.1.comp (contDiff_cubeTilt hg contDiff_const ((contDiff_mainSqueeze δ cubeCentre
        sf).comp (contDiff_const.prodMk
          ((hslice t).comp (E.plaque_contDiff c)))))).differentiable (by simp)
    · show (ε _).2 = (ε _).2
      simp only [Function.comp_apply,
        combineMaps_eq hKd (fun c' => hfix c' t) (hκK c ⟨p, hp, rfl⟩)]
      rfl

/-- The differential of the tilted homothety. -/
theorem fderiv_tiltedHomothety (g : ℍ[ℝ]) (sf : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (tiltedHomothety g sf) x v = quatTurn g ((1 - sf) • v) := by
  have h : HasFDerivAt (tiltedHomothety g sf)
      ((quatTurnCLM g).comp ((1 - sf) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) x :=
    ((quatTurnCLM g).hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const cubeCentre).const_smul (1 - sf))).const_add cubeCentre
  rw [h.fderiv]
  rfl

/-- The tilted homothety is smooth. -/
theorem contDiff_tiltedHomothety (g : ℍ[ℝ]) (sf : ℝ) : ContDiff ℝ ∞ (tiltedHomothety g sf) :=
  contDiff_const.add
    ((quatTurnCLM g).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (1 - sf)))

/-- An embedded cube restricted to a tilted small cube inside it is an embedded cube. -/
theorem IsSurfaceCube.tiltedHomothety (hε : IsSurfaceCube U ε) {g : ℍ[ℝ]}
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0) {sf : ℝ} (hsf : sf < 1)
    (h : MapsTo (tiltedHomothety g sf) (Icc 0 1) (Icc 0 1)) :
    IsSurfaceCube U (ε ∘ RibbonGraphB.tiltedHomothety g sf) := by
  have hg0 : g ≠ 0 := by simpa using hg 1 ⟨zero_le_one, le_rfl⟩
  refine hε.comp_model (contDiff_tiltedHomothety g sf) ?_ h fun x _ => ?_
  · intro a _ b _ hab
    have e := congrArg (quatTurn (star g))
      (add_left_cancel (show cubeCentre + _ = cubeCentre + _ from hab))
    rw [quatTurn_star_quatTurn hg0, quatTurn_star_quatTurn hg0] at e
    exact sub_left_injective (smul_right_injective _ (sub_pos.2 hsf).ne' e)
  · have hp : pairing (cubeCentre - cubeCentre) (cubeCentre - cubeCentre) < 1 / 64 := by
      norm_num [pairing]
    have hdet := det3_cubeTilt_pos hg 1 cubeCentre
    rw [fderiv_cubeTilt g 1 hp, fderiv_cubeTilt g 1 hp, fderiv_cubeTilt g 1 hp,
      tiltQuat_of_one_le g (by norm_num)] at hdet
    have e : ∀ (a : ℝ) (u v w : ℝ × ℝ × ℝ), det3 (a • u) (a • v) (a • w) = a ^ 3 * det3 u v w :=
      fun a u v w => by simp [det3]; ring
    simp only [fderiv_tiltedHomothety, quatTurn_smul, e]
    exact mul_pos (pow_pos (sub_pos.2 hsf) 3) hdet

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The coupons of the part of a diagram in a cube are upward for the height along the cube. -/
theorem SurfaceDiagram.pairing_heightCovector_pos {S : SurfaceDiagram U X Y}
    (hε : IsSurfaceCube U ε) {E : Diagram A B}
    (hin : S.figure.inside (ε '' Icc 0 1) = E.figure.push ε) (c : Fin E.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    0 < pairing (heightCovector ε (E.plaque c q)) (fderiv ℝ (E.plaque c) q (0, 1)) := by
  have h : (ε ∘ unitSquare.domRestrict (E.plaque c), Arrow.mk (E.colouring.coupon c)) ∈
      (S.figure.inside (ε '' Icc 0 1)).2 := by
    rw [hin]
    exact ⟨_, ⟨c, rfl⟩, rfl⟩
  obtain ⟨j, hj⟩ := h.1
  have hp : 0 < fderiv ℝ (fun p => (S.plaque j p).2) q (0, 1) := S.plaque_upward j q hq
  have heq : EqOn (fun p => (S.plaque j p).2) ((fun x => (ε x).2) ∘ E.plaque c) unitSquare :=
    fun p hp' => congrArg Prod.snd (congrFun (congrArg Prod.fst hj) ⟨p, hp'⟩)
  rw [fderiv_eq_of_eqOn_unitSquare ((S.plaque_contMDiff j).2.differentiable (by simp))
    ((hε.2.1.comp (E.plaque_contDiff c)).differentiable (by simp)) heq hq,
    fderiv_comp q (hε.2.1.differentiable (by simp)).differentiableAt
      ((E.plaque_contDiff c).differentiable (by simp)).differentiableAt,
    ContinuousLinearMap.comp_apply, ← pairing_heightCovector] at hp
  exact hp

/-- A motion of the cube that keeps the coupons of the part in it upward moves a diagram to an
isomorphic one. -/
theorem SurfaceDiagram.exists_isomorphic_of_cubeMotion [T2Space M] {S : SurfaceDiagram U X Y}
    (hε : IsSurfaceCube U ε) {E : Diagram A B}
    (hin : S.figure.inside (ε '' Icc 0 1) = E.figure.push ε)
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hL : IsCompact L) (hLo : L ⊆ openCube)
    (hfix : ∀ t, ∀ x ∉ L, G t x = x) (h0 : G 0 = id) (hinj : ∀ t, Function.Injective (G t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1)))
    (hup : ∀ t c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (ε (G t (E.plaque c p))).2) q (0, 1)) :
    ∃ S', S.SpaceIsotopic S' ∧ S'.figure = S.figure.mapSpace (cubeMap ε (G 1)) := by
  have hfix' : ∀ t, ∀ x ∈ openCube, x ∉ L → G t x = x := fun t x _ hx => hfix t x hx
  have hmaps : ∀ t, MapsTo (G t) openCube openCube := fun t x hx => by
    by_contra hout
    have e := hinj t (hfix t (G t x) fun hm => hout (hLo hm))
    rw [e] at hout
    exact hout hx
  refine S.exists_isomorphic_of_compactMotion (G := fun t => cubeMap ε (G t))
    (hε.contMDiff_cubeMap hG hL hLo hfix') (hL.image hε.contMDiff.continuous)
    ((image_mono hLo).trans hε.image_subset) (fun x => ?_)
    (fun t x hx => cubeMap_eq_self (hfix' t) hx)
    (fun t => hε.cubeMap_injective (hinj t).injOn (hmaps t))
    (fun t x => hε.det3_cubeMap_pos hG hL hLo hfix' t (hmaps t) (hdet t) x)
    fun t _ j q hq => ?_
  · exact cubeMap_eq_self (L := ∅) (fun p _ _ => by rw [h0]; rfl) (by simp)
  · have hFd := hε.contMDiff_cubeMap_right hG hL hLo hfix' t
    by_cases hmeet : (range (unitSquare.domRestrict (S.plaque j)) ∩ ε '' Icc 0 1).Nonempty
    · have hin2 : (unitSquare.domRestrict (S.plaque j), Arrow.mk (S.colouring.coupon j)) ∈
          (S.figure.inside (ε '' Icc 0 1)).2 := ⟨⟨j, rfl⟩, hmeet⟩
      rw [hin] at hin2
      obtain ⟨w, ⟨c, rfl⟩, hwe⟩ := hin2
      rw [← spaceMapCLM_apply, ← spaceDeriv_comp_space
        (hFd.mdifferentiableAt (by simp)) ((S.contMDiff_plaque j).mdifferentiableAt (by simp))]
      show 0 < fderiv ℝ (fun p => (cubeMap ε (G t) (S.plaque j p)).2) q (0, 1)
      refine lt_of_lt_of_eq (hup t c q hq) (congrArg (fun L => L ((0 : ℝ), (1 : ℝ)))
        (fderiv_eq_of_eqOn_unitSquare ?_ ?_ (fun p hp => ?_) hq))
      · exact (hε.2.1.comp (hG.comp
          (contDiff_const.prodMk (E.plaque_contDiff c)))).differentiable (by simp)
      · exact ((contMDiff_snd.comp
          (hFd.comp (S.contMDiff_plaque j))).contDiff).differentiable (by simp)
      · have e : S.plaque j p = ε (E.plaque c p) :=
          (congrFun (congrArg Prod.fst hwe) ⟨p, hp⟩).symm
        show (ε (G t (E.plaque c p))).2 = (cubeMap ε (G t) (S.plaque j p)).2
        rw [e, hε.cubeMap_apply _ (E.plaque_mem_openCube c p hp)]
    · rw [spaceMapDeriv_of_eventually_eq_id]
      · exact S.plaque_upward j q hq
      · refine ((hL.image hε.contMDiff.continuous).isClosed.isOpen_compl.eventually_mem fun hy =>
          hmeet ⟨_, ⟨⟨q, hq⟩, rfl⟩, image_mono (hLo.trans openCube_subset_Icc) hy⟩).mono
            fun y hy => ?_
        exact cubeMap_eq_self (hfix' t) hy

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Near the centre of the cube a suitable turn makes all the coupons of finitely many diagrams
upward. -/
theorem eventually_tilted_upward (hε : IsSurfaceCube U ε) {n : ℕ} (E : Fin n → Diagram A B)
    {g : ℍ[ℝ]} {a : ℝ} (ha : 0 < a)
    (hgn : quatTurn (star g) (heightCovector ε cubeCentre) = a • (0, 0, 1)) :
    ∀ᶠ x in 𝓝 cubeCentre, ∀ i c, ∀ q ∈ unitSquare, 0 < pairing (heightCovector ε x)
      (quatTurn g (fderiv ℝ ((E i).plaque c) q (0, 1))) := by
  refine eventually_all.2 fun i => eventually_all.2 fun c => ?_
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
  have hp : Continuous fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => pairing z.1 z.2 := by
    unfold pairing
    fun_prop
  have hc : Continuous fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => pairing (heightCovector ε z.1)
      (quatTurnCLM g (fderiv ℝ ((E i).plaque c) z.2 (0, 1))) :=
    hp.comp ((hε.continuous_heightCovector.comp continuous_fst).prodMk
      ((quatTurnCLM g).continuous.comp (((((E i).plaque_contDiff c).continuous_fderiv
        (by simp)).clm_apply continuous_const).comp continuous_snd)))
  refine (hc.continuousAt (x := (cubeCentre, q))).eventually_const_lt ?_
  show 0 < pairing (heightCovector ε cubeCentre)
    (quatTurn g (fderiv ℝ ((E i).plaque c) q (0, 1)))
  rw [pairing_quatTurn, hgn]
  simpa [pairing] using mul_pos ha ((E i).plaque_upward c q hq)

/-- The image of the cube under the tilted homothety is short. -/
theorem dist_tiltedHomothety_le {g : ℍ[ℝ]} (hg : g ≠ 0) {sf : ℝ} (hsf : sf < 1) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : dist (tiltedHomothety g sf x) cubeCentre ≤ 1 - sf := by
  obtain ⟨⟨x1, x2, x3⟩, u1, u2, u3⟩ := hx
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at x1 x2 x3 u1 u2 u3
  have hw : pairing (quatTurn g ((1 - sf) • (x - cubeCentre)))
      (quatTurn g ((1 - sf) • (x - cubeCentre))) < (1 - sf) ^ 2 := by
    rw [pairing_quatTurn_self hg]
    have e : pairing ((1 - sf) • (x - cubeCentre)) ((1 - sf) • (x - cubeCentre)) =
        (1 - sf) ^ 2 * ((x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 + (x.2.2 - 1 / 2) ^ 2) := by
      simp [pairing, cubeCentre]
      ring
    rw [e]
    refine mul_lt_of_lt_one_right (pow_pos (sub_pos.2 hsf) 2) ?_
    nlinarith
  obtain ⟨h1, h2, h3⟩ := abs_lt_of_pairing_lt (sub_pos.2 hsf) hw
  rw [dist_eq_norm, tiltedHomothety, add_sub_cancel_left]
  exact max_le h1.le (max_le h2.le h3.le)

section Tilted

variable {g : ℍ[ℝ]} {δ sf : ℝ} (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0)
  (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 8) (hsf : sf ∈ Ico (7 / 8 : ℝ) 1)
include hg hδ hδ4 hsf

omit hg hsf in
/-- The centre lies in the middle box. -/
theorem cubeCentre_mem :
    cubeCentre ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
  simp only [cubeCentre]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only <;> linarith

omit hg hδ4 hsf in
/-- The wide middle box lies in the open cube. -/
theorem wideMiddle_subset :
    Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2) ⊆ openCube :=
  fun x hx => by
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only at * <;> linarith

omit hδ hδ4 hsf in
/-- The tilted squeeze is smooth. -/
theorem contDiff_tiltedSqueeze : ContDiff ℝ ∞ (tiltedSqueeze g δ sf) := by
  exact contDiff_cubeTilt (σ := fun _ => (1 : ℝ)) (f := mainSqueeze δ cubeCentre sf 1) hg
    contDiff_const (contDiff_mainSqueeze_right δ cubeCentre sf 1)

omit hg hsf in
/-- The tilted squeeze is the identity outside the wide middle box. -/
theorem tiltedSqueeze_eq_self {x : ℝ × ℝ × ℝ}
    (hx : x ∉ Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2)) :
    tiltedSqueeze g δ sf x = x := by
  rw [tiltedSqueeze, Function.comp_apply, mainSqueeze_eq_self hδ 1 hx]
  exact cubeTilt_eq_self g 1 fun hm => hx (middleHalf_subset (by linarith) hm)

omit hg hδ hδ4 in
/-- On the homothetic image of the cube the tilt is the rotation. -/
theorem cubeTilt_homothetyMap {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    cubeTilt g 1 (homothetyMap cubeCentre sf x) = tiltedHomothety g sf x ∧
      ∀ v, fderiv ℝ (cubeTilt g 1) (homothetyMap cubeCentre sf x) ((1 - sf) • v) =
        fderiv ℝ (tiltedHomothety g sf) x v := by
  have hp := pairing_homothety_le (sf := sf) ⟨hsf.1, hsf.2.le⟩ hx
  refine ⟨?_, fun v => ?_⟩
  · rw [homothetyMap, cubeTilt_apply g 1 hp.le, tiltQuat_of_one_le g (by norm_num)]
    rfl
  · rw [fderiv_cubeTilt g 1 (by rwa [homothetyMap, add_sub_cancel_left]),
      tiltQuat_of_one_le g (by norm_num), fderiv_tiltedHomothety]

omit hg in
/-- On the middle box the tilted squeeze is the tilted homothety. -/
theorem tiltedSqueeze_eq {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ)) :
    tiltedSqueeze g δ sf x = tiltedHomothety g sf x := by
  have hx1 : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at * <;> linarith
  rw [tiltedSqueeze, Function.comp_apply,
    mainSqueeze_one_eq hδ ⟨by linarith [hsf.1], hsf.2⟩ (cubeCentre_mem hδ hδ4) hx,
    (cubeTilt_homothetyMap (g := g) hsf hx1).1]

variable (E : Diagram A B)
  (hfig : ∀ z ∈ E.figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
    z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1)
  (hnear : ∀ top, ∀ z ∈ E.figure.1, |z.1.2.2 - level top| ≤ 2 * δ →
    z ∈ (if top then B else A).cylinder.1)
  (hcyl : ∀ top, ∀ z ∈ (if top then B else A).cylinder.1,
    |z.1.2.2 - level top| ≤ 2 * δ → z ∈ E.figure.1)
include hfig hnear hcyl

/-- The points of the tilted squeeze of a diagram in the small cube are the points of the
tilted homothetic diagram. -/
theorem mem_map_tiltedSqueeze_iff (y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (∃ z ∈ E.figure.1, z.1 ∈ openCube ∧
        tiltedSqueeze g δ sf z.1 ∈ tiltedHomothety g sf '' Icc 0 1 ∧
        (tiltedSqueeze g δ sf z.1, fderiv ℝ (tiltedSqueeze g δ sf) z.1 z.2.1,
          fderiv ℝ (tiltedSqueeze g δ sf) z.1 z.2.2.1, z.2.2.2) = y) ↔
      y ∈ (E.figure.map (tiltedHomothety g sf)).1 := by
  have hsf0 : sf ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hsf.1], hsf.2⟩
  have hiff := mem_map_mainSqueeze_iff hδ hsf0 (cubeCentre_mem hδ hδ4) (T := E.figure) (A := A)
    (B := B)
    (fun top z hz hI => ⟨fun hzT => ((Boundary.mem_cylinder_iff _ z).1 (hnear top z hzT hz)).2,
      fun hzc => hcyl top z ((Boundary.mem_cylinder_iff _ z).2 ⟨hI, hzc⟩) hz⟩)
    (fun z hz => by
      obtain ⟨a, b, e⟩ := hfig z hz
      exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, ⟨by linarith [b.1], by linarith [b.2]⟩, e⟩)
    (by linarith) (by simp only [cubeCentre]; linarith [hsf.1])
    (by simp only [cubeCentre]; linarith [hsf.1])
  have hchain : ∀ x v, fderiv ℝ (tiltedSqueeze g δ sf) x v = fderiv ℝ (cubeTilt g 1)
      (mainSqueeze δ cubeCentre sf 1 x) (fderiv ℝ (mainSqueeze δ cubeCentre sf 1) x v) :=
    fun x v => by
      have hT : Differentiable ℝ (cubeTilt g 1) :=
        (contDiff_cubeTilt (σ := fun _ => (1 : ℝ)) (f := id) hg contDiff_const
          contDiff_id).differentiable (by simp)
      have hQ : Differentiable ℝ (mainSqueeze δ cubeCentre sf 1) :=
        (contDiff_mainSqueeze_right δ cubeCentre sf 1).differentiable (by simp)
      rw [tiltedSqueeze, fderiv_comp x (hT _) (hQ x)]
      rfl
  constructor
  · rintro ⟨z, hz, hzo, ⟨x', hx', hxL⟩, rfl⟩
    have hQ : mainSqueeze δ cubeCentre sf 1 z.1 = homothetyMap cubeCentre sf x' :=
      cubeTilt_injective hg 1 (hxL.symm.trans (cubeTilt_homothetyMap (g := g) hsf hx').1.symm)
    obtain ⟨e', he', hee⟩ := (hiff _).1 ⟨z, hz, hzo, ⟨x', hx', hQ.symm⟩, rfl⟩
    simp only [Prod.mk.injEq, fderiv_homothetyMap] at hee
    obtain ⟨h1, h2, h3, h4⟩ := hee
    have hP := cubeTilt_homothetyMap (g := g) hsf (E.mem_Icc_of_mem_figure.1 e' he')
    refine ⟨e', he', Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ h4))⟩
    · show tiltedHomothety g sf e'.1 = tiltedSqueeze g δ sf z.1
      rw [← hP.1, h1]
      rfl
    · show fderiv ℝ (tiltedHomothety g sf) e'.1 e'.2.1 = fderiv ℝ (tiltedSqueeze g δ sf) z.1 z.2.1
      rw [hchain, ← h2, ← h1, hP.2]
    · show fderiv ℝ (tiltedHomothety g sf) e'.1 e'.2.2.1 =
        fderiv ℝ (tiltedSqueeze g δ sf) z.1 z.2.2.1
      rw [hchain, ← h3, ← h1, hP.2]
  · rintro ⟨e', he', rfl⟩
    have hem := E.mem_Icc_of_mem_figure.1 e' he'
    have hP := cubeTilt_homothetyMap (g := g) hsf hem
    obtain ⟨z, hz, hzo, -, hze⟩ := (hiff _).2 ⟨e', he', rfl⟩
    simp only [Prod.mk.injEq, fderiv_homothetyMap] at hze
    obtain ⟨h1, h2, h3, h4⟩ := hze
    have h1' : tiltedSqueeze g δ sf z.1 = tiltedHomothety g sf e'.1 := by
      rw [tiltedSqueeze, Function.comp_apply, h1, hP.1]
    refine ⟨z, hz, hzo, ⟨e'.1, hem, h1'.symm⟩, Prod.ext h1' (Prod.ext ?_ (Prod.ext ?_ h4))⟩
    · show fderiv ℝ (tiltedSqueeze g δ sf) z.1 z.2.1 = _
      rw [hchain, h2, h1, hP.2]
    · show fderiv ℝ (tiltedSqueeze g δ sf) z.1 z.2.2.1 = _
      rw [hchain, h3, h1, hP.2]

omit hcyl hg in
/-- The points of a diagram are shared with another one near the faces or end in the small
cube. -/
theorem mem_or_tiltedSqueeze_mem (E₂ : Diagram A B)
    (hcyl₂ : ∀ top, ∀ z ∈ (if top then B else A).cylinder.1,
      |z.1.2.2 - level top| ≤ 2 * δ → z ∈ E₂.figure.1) :
    ∀ z ∈ E.figure.1, z ∈ E₂.figure.1 ∨
      z.1 ∈ openCube ∧ tiltedSqueeze g δ sf z.1 ∈ tiltedHomothety g sf '' Icc 0 1 := by
  intro d hd
  by_cases hface : ∃ top, |d.1.2.2 - level top| ≤ 2 * δ
  · obtain ⟨top, htop⟩ := hface
    exact Or.inl (hcyl₂ top d (hnear top d hd htop) htop)
  · push Not at hface
    obtain ⟨a, b, e⟩ := hfig d hd
    have h0 := hface false
    have h1 := hface true
    simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg e.1] at h0
    simp only [level, if_true, abs_of_nonpos (sub_nonpos.2 e.2)] at h1
    have hdm : d.1 ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try simp only) <;>
        linarith [a.1, a.2, b.1, b.2]
    have hdo : d.1 ∈ openCube := by
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> (try simp only) <;>
        linarith [a.1, a.2, b.1, b.2]
    exact Or.inr ⟨hdo, tiltedSqueeze_eq (g := g) hδ hδ4 hsf hdm ▸
      mem_image_of_mem _ (openCube_subset_Icc hdo)⟩

end Tilted

/-- **A picture in a small cube.** Diagrams pictured in a cube by diagrams over the square are
isomorphic, for every neighbourhood of a point of the open cube, to diagrams pictured by the same
diagrams in a cube inside the neighbourhood, with the same coupons outside. -/
theorem SurfaceDiagram.IsCubePicture.exists_small [T2Space M] {n : ℕ}
    {T : Fin n → SurfaceDiagram U X Y} (E : Fin n → Diagram A B)
    (h : IsCubePicture ε (fun i => (E i).figure) T) :
    ∃ y₀ ∈ ε '' openCube, ∀ O ∈ 𝓝 y₀,
      ∃ (T' : Fin n → SurfaceDiagram U X Y) (ε' : ℝ × ℝ × ℝ → M × ℝ),
        (∀ i, (T i).SpaceIsotopic (T' i)) ∧ IsCubePicture ε' (fun i => (E i).figure) T' ∧
          MapsTo ε' (Icc 0 1) O ∧
          ∀ i, ((T' i).figure.outside (ε' '' Icc 0 1)).2 =
            ((T i).figure.outside (ε '' Icc 0 1)).2 := by
  have hε := h.cube
  have hin : ∀ i, (T i).figure.inside (ε '' Icc 0 1) = (E i).figure.push ε := h.inside_eq
  choose ηi hη0 hfig hnear hcyl hsq using fun i => (E i).exists_collar_margin
  obtain ⟨δ, hδi, hδ8, hδ⟩ : ∃ δ, (∀ i, 2 * δ ≤ ηi i) ∧ δ ≤ 1 / 8 ∧ 0 < δ := by
    have hc : ∀ i, ∀ᶠ δ : ℝ in 𝓝[>] 0, 2 * δ ≤ ηi i := fun i => by
      filter_upwards [Ioo_mem_nhdsGT (half_pos (hη0 i))] with δ hδ
      linarith [hδ.2]
    have h8 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 / 8 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with δ hδ
      exact hδ.2.le
    exact ((((eventually_all.2 hc).and h8)).and self_mem_nhdsWithin).exists.imp
      fun δ h => ⟨h.1.1, h.1.2, h.2⟩
  have hco : cubeCentre ∈ openCube := by
    simp only [cubeCentre]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num
  -- the turn that makes the middle upward
  obtain ⟨g, a, ha, hg, hgn⟩ :=
    exists_turn_onto (hε.heightCovector_ne_zero (openCube_subset_Icc hco))
  have hg0 : g ≠ 0 := by simpa using hg 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨ε cubeCentre, mem_image_of_mem ε hco, fun O hO => ?_⟩
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x, dist x cubeCentre < r → ε x ∈ O ∧ x ∈ openCube ∧
      ∀ i c, ∀ q ∈ unitSquare, 0 < pairing (heightCovector ε x)
        (quatTurn g (fderiv ℝ ((E i).plaque c) q (0, 1))) :=
    Metric.eventually_nhds_iff.1 ((hε.contMDiff.continuous.continuousAt.eventually_mem hO).and
      ((isOpen_openCube'.eventually_mem hco).and (eventually_tilted_upward hε E ha hgn)))
  set sf : ℝ := 1 - min (r / 2) (1 / 8) with hsfdef
  have hm0 : 0 < min (r / 2) (1 / 8) := lt_min (half_pos hr) (by norm_num)
  have hsf : sf ∈ Ico (7 / 8 : ℝ) 1 :=
    ⟨by linarith [min_le_right (r / 2) (1 / 8 : ℝ)], by linarith⟩
  have hLball : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      dist (RibbonGraphB.tiltedHomothety g sf x) cubeCentre < r := fun x hx =>
    lt_of_le_of_lt (dist_tiltedHomothety_le hg0 hsf.2 hx)
      (by linarith [min_le_left (r / 2) (1 / 8 : ℝ)])
  have hL : MapsTo (RibbonGraphB.tiltedHomothety g sf) (Icc 0 1) openCube :=
    fun x hx => (hball _ (hLball x hx)).2.1
  have hIoo : ∀ i {a : ℝ}, a ∈ Ioo (ηi i) (1 - ηi i) → a ∈ Ioo δ (1 - δ) := fun i a ha =>
    ⟨lt_of_le_of_lt (by linarith [hδi i]) ha.1, ha.2.trans_le (by linarith [hδi i])⟩
  have hsq' : ∀ i c, ∀ q ∈ unitSquare, ((E i).plaque c q).1 ∈ Ioo δ (1 - δ) ∧
      ((E i).plaque c q).2.1 ∈ Ioo δ (1 - δ) ∧ ((E i).plaque c q).2.2 ∈ Ioo δ (1 - δ) :=
    fun i c q hq => ⟨hIoo i (hsq i c q hq).1, hIoo i (hsq i c q hq).2.1, hIoo i (hsq i c q hq).2.2⟩
  have hmid : ∀ i c, ∀ q ∈ unitSquare,
      (E i).plaque c q ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := fun i c q hq => by
    obtain ⟨a, b, e⟩ := hsq' i c q hq
    exact ⟨⟨a.1.le, b.1.le, e.1.le⟩, a.2.le, b.2.le, e.2.le⟩
  have hfig' : ∀ i, ∀ z ∈ (E i).figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
      z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := fun i z hz => by
    obtain ⟨a, b, e⟩ := hfig i z hz
    have := hδi i
    exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, ⟨by linarith [b.1], by linarith [b.2]⟩, e⟩
  have hnear' : ∀ i top, ∀ z ∈ (E i).figure.1, |z.1.2.2 - level top| ≤ 2 * δ →
      z ∈ (if top then B else A).cylinder.1 := fun i top z hz h =>
    hnear i top z hz (h.trans (hδi i))
  have hcyl' : ∀ i top, ∀ z ∈ (if top then B else A).cylinder.1,
      |z.1.2.2 - level top| ≤ 2 * δ → z ∈ (E i).figure.1 := fun i top z hz h =>
    hcyl i top z hz (h.trans (hδi i))
  -- the motions
  have hmove : ∀ i, ∃ S, (T i).SpaceIsotopic S ∧
      S.figure = (T i).figure.mapSpace (cubeMap ε (tiltedSqueeze g δ sf)) := by
    intro i
    obtain ⟨G, hGsm, hGfix, hG0, hG1, hGinj, hGdet, hGup⟩ := exists_diagramMotion hε (E i) hδ
      (by linarith : δ < 1 / 4) hsf hg (hsq' i)
      (fun c q hq => SurfaceDiagram.pairing_heightCovector_pos hε (hin i) c hq)
      (fun c q hq => (hball _ (hLball _
        (openCube_subset_Icc ((E i).plaque_mem_openCube c q hq)))).2.2 i c q hq)
    rw [← hG1]
    exact SurfaceDiagram.exists_isomorphic_of_cubeMotion hε (hin i) hGsm isCompact_Icc
      (wideMiddle_subset hδ) hGfix hG0 hGinj hGdet hGup
  choose T' hiso hT' using hmove
  have hginj : Function.Injective (tiltedSqueeze g δ sf) := (cubeTilt_injective hg 1).comp
    (mainSqueeze_properties hδ ⟨by linarith [hsf.1], hsf.2⟩ (cubeCentre_mem hδ hδ8) 1).1
  have hplaque : ∀ i c, ∀ q ∈ unitSquare, tiltedSqueeze g δ sf ((E i).plaque c q) =
      RibbonGraphB.tiltedHomothety g sf ((E i).plaque c q) := fun i c q hq =>
    tiltedSqueeze_eq (g := g) hδ hδ8 hsf (hmid i c q hq)
  have hgfix : ∀ x ∉ Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2),
      tiltedSqueeze g δ sf x = x := fun x hx => tiltedSqueeze_eq_self hδ hδ8 hx
  refine ⟨T', ε ∘ RibbonGraphB.tiltedHomothety g sf, hiso,
    h.of_carried (wideMiddle_subset hδ) hgfix hL hplaque hT' isCompact_Icc
      (contDiff_tiltedSqueeze hg) hginj (contDiff_tiltedHomothety g sf)
      (fun i => mem_map_tiltedSqueeze_iff hg hδ hδ8 hsf (E i) (hfig' i) (hnear' i) (hcyl' i))
      (hε.tiltedHomothety hg hsf.2 (hL.mono_right openCube_subset_Icc))
      (fun i j => mem_or_tiltedSqueeze_mem (g := g) hδ hδ8 hsf (E i) (hfig' i) (hnear' i) (E j)
        (hcyl' j)),
    fun x hx => (hball _ (hLball x hx)).1,
    outside_carried_squares h (wideMiddle_subset hδ) hgfix hL hplaque hT'⟩

end RibbonGraphB

end
