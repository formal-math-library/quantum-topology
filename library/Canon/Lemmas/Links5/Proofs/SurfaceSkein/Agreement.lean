/-
Isotopy of ribbon graphs over a surface given by band vectors and of graphs given by normals.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.CommonFigure
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Framings
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Image
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.IsotopyStep
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Moved
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Nearby
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Turned
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Upright
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Agreement of the two notions of ribbon graphs over a surface

Ribbon graphs over an oriented surface are given by curves with vectors in their bands and arbitrary
embedded squares (`Canon.SkeinDiagram`), or by curves with normals of their bands and climbing
squares (`RibbonGraphB.SurfaceDiagram`).  Every graph of the second kind is drawn by one of the
first, and every one of the first is isotopic to one so drawn. Two graphs of the first kind are
isotopic exactly when the graphs from which they are drawn are.

## Main results

* `Links5.SurfaceSkein.exists_isDrawnFrom`, `Links5.SurfaceSkein.exists_isIsotopic_isDrawnFrom`
* `Links5.SurfaceSkein.isIsotopic_iff_ribbonIsotopic`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Filter Bundle
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (CouponColour SkeinObject SkeinDiagram IsIsotopicToIdIn)
open Canon.Skein (RibbonPicture)
open RibbonSkein.OtherBridge (labelArrow squarePoint)
open Published5 (RibbonIsotopic RibbonIsotopyStep)
open FurtherNotions.CouponTurn (forgetParameters fderiv_eq_of_eqOn)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas unitSquare shear)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C}

/-- The height grows along the square from its bottom base to its top base. -/
def Climbs (κ : ℝ × ℝ → M × ℝ) : Prop :=
  ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (κ p).2) q (0, 1)

omit [T2Space M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Whether a square climbs depends on its points only. -/
theorem Climbs.congr {κ κ' : ℝ × ℝ → M × ℝ} (h : Climbs κ) (e : EqOn κ κ' unitSquare)
    (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ)
    (hκ' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ') : Climbs κ' := fun q hq => by
  have h₁ : ∀ {κ : ℝ × ℝ → M × ℝ}, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ →
      DifferentiableAt ℝ (fun p => (κ p).2) q := fun hκ =>
    (contMDiff_snd.comp hκ).contDiff.differentiable (by simp) q
  rw [← fderiv_eq_of_eqOn (h₁ hκ) (h₁ hκ') (fun p hp => congrArg Prod.snd (e hp)) hq]
  exact h q hq

/-- The diagram `S`, given by normals, shows exactly the image of the diagram `T` under a map of the
thickened surface, with the parameters of the coupons. -/
structure ShowsImage (h : M × ℝ → M × ℝ) (T : SkeinDiagram X Y)
    (S : SurfaceDiagram (⊤ : Opens M) A B) : Prop where
  isFigureOf : IsFigureOf (T.picture.map h) S.figure
  coupon (c : Fin S.graph.coupons) : ∃ c', ∀ q ∈ unitSquare, S.plaque c q = h (T.graph.coupon c' q)

variable {T T' : SkeinDiagram X Y}
  {S S' : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)}

/-- The diagram `S`, given by normals, is isotopic to one that shows the image of `T` under a
diffeomorphism isotopic to the identity that makes the coupons of `T` climb. -/
def HasClass (T : SkeinDiagram X Y)
    (S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)) : Prop :=
  ∃ h, IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (univ ×ˢ Ioo (0 : ℝ) 1) h ∧
    (∀ c, Climbs (h ∘ T.graph.coupon c)) ∧ ∃ S', RibbonIsotopic S S' ∧ ShowsImage h T S'

/-- A diagram with climbing coupons is shown exactly. -/
theorem exists_figure (T : SkeinDiagram X Y) (hT : IsClimbing T) :
    ∃ S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y),
      IsFigureOf T.picture S.figure ∧ ∃ σ : Fin S.graph.coupons ≃ Fin T.graph.numCoupons, ∀ c q,
        S.plaque c q = T.graph.coupon (σ c) q := by
  have hf : SkeinDiagram.IsDiagramFamily T (fun i p => T.graph.loop i p.2)
      (fun i p => T.graph.edge i p.2) fun c p => T.graph.coupon c p.2 :=
    ⟨fun i => (T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
      fun i => (T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
      fun c => (T.graph.smooth_coupon c).comp contDiff_snd.contMDiff,
      fun _ => ⟨T, Canon.EmbeddedRibbonGraph.hasPieces_self _⟩⟩
  obtain ⟨S, -, -, ⟨h, -⟩, h', -⟩ := (exists_ribbonIsotopyStep hf (s₀ := 0) hT).self_of_nhds
  rw [hf.picture_member_zero (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl] at h
  exact ⟨S, h, h'⟩

/-- Every diagram given by bands has a class of diagrams given by normals. -/
theorem exists_hasClass [SigmaCompactSpace M] (T : SkeinDiagram X Y) : ∃ S, HasClass T S := by
  obtain ⟨h, hh, hup⟩ := exists_upright T one_pos
  obtain ⟨Φ, -, -, hΦ, hin⟩ := exists_isInnerMove hh
  have hc : ∀ c, Climbs (h ∘ T.graph.coupon c) := fun c q hq => by
    obtain ⟨ε, hε, hc⟩ := hup c
    exact hε.trans_le (hc q hq).2
  subst hΦ
  obtain ⟨S, hS, σ, hσ⟩ := exists_figure ((hin 1).push T) hc
  exact ⟨S, Φ 1, hh, hc, S, .refl _, (hin 1).picture_push T ▸ hS, fun c => ⟨σ c, fun q _ => hσ c q⟩⟩

/-- The class of a diagram given by bands is one isotopy class. -/
theorem HasClass.ribbonIsotopic (h : HasClass T S) (h' : HasClass T S') : RibbonIsotopic S S' := by
  obtain ⟨h, hh, hup, E, hE, hTE⟩ := h
  obtain ⟨h', hh', hup', E', hE', hTE'⟩ := h'
  obtain ⟨g, hg, hgl, -⟩ := hh.exists_inverse
  have hkh : (h' ∘ g) ∘ h = h' := funext fun x => congrArg h' (hgl x)
  have hk := hh'.comp hg
  obtain ⟨D, hD, hDf⟩ := exists_ribbonIsotopic_mapSpace E hk fun c => by
    obtain ⟨c', hc'⟩ := hTE.coupon c
    refine (hup' c').congr (κ' := (h' ∘ g) ∘ E.plaque c) (fun q hq => ?_)
      (hh'.contMDiff.comp (T.graph.smooth_coupon c')) (hk.contMDiff.comp (E.contMDiff_plaque c))
    show _ = h' (g (E.plaque c q))
    rw [hc' q hq, hgl]
    rfl
  have hDP : IsFigureOf (T.picture.map h') D.figure := by
    have e := RibbonPicture.map_map T.picture (hh.contMDiff.mdifferentiable (by simp))
      (hk.contMDiff.mdifferentiable (by simp))
    rw [hkh] at e
    rw [hDf, ← e]
    refine hTE.isFigureOf.map ?_ (hk.contMDiff.mdifferentiable (by simp)) fun x => ?_
    · rintro _ ⟨_, ⟨i, t, -, r, -, rfl⟩, rfl⟩
      rfl
    · obtain ⟨Φ, hΦ, -, h0, hk', -⟩ := hk
      exact hk' ▸ det3_spaceMapDeriv_isotopy_pos hΦ h0 1 x
  exact (hE.trans _ _ _ hD).trans _ _ _ ((ribbonIsotopic_of_isFigureOf hDP hTE'.isFigureOf).trans
    _ _ _ (hE'.symm _ _))

omit [T2Space M] [IsOrientedAtlas M] in
/-- Diagrams with one picture have the same coupons. -/
theorem exists_coupon_eq (e : T.picture = T'.picture) (c : Fin T.graph.numCoupons) :
    ∃ c', ∀ q ∈ unitSquare, T'.graph.coupon c' q = T.graph.coupon c q := by
  obtain ⟨c', hc'⟩ : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c p), T.graph.label c) ∈
      T'.picture.coupons := e ▸ ⟨c, rfl⟩
  exact ⟨c', fun q hq => congrFun (congrArg Prod.fst hc') (squarePoint ⟨q, hq⟩)⟩

omit [T2Space M] in
/-- The class of a diagram given by bands depends on its picture only. -/
theorem HasClass.congr (h : HasClass T S) (e : T.picture = T'.picture) : HasClass T' S := by
  obtain ⟨h, hh, hup, E, hE, hTE⟩ := h
  refine ⟨h, hh, fun c => ?_, E, hE, e ▸ hTE.isFigureOf, fun c => ?_⟩
  · obtain ⟨c', hc'⟩ := exists_coupon_eq e.symm c
    exact (hup c').congr (fun q hq => congrArg h (hc' q hq))
      (hh.contMDiff.comp (T.graph.smooth_coupon c')) (hh.contMDiff.comp (T'.graph.smooth_coupon c))
  · obtain ⟨c', hc'⟩ := hTE.coupon c
    obtain ⟨c'', hc''⟩ := exists_coupon_eq e c'
    exact ⟨c'', fun q hq => (hc' q hq).trans (congrArg h (hc'' q hq)).symm⟩

/-- Isotopic diagrams given by bands have the same class. -/
theorem HasClass.ribbonIsotopic_of_isotopyStep [SigmaCompactSpace M]
    (h : HasClass T S) (h' : HasClass T' S') (hT : T.IsotopyStep T') : RibbonIsotopic S S' := by
  obtain ⟨loop, edge, coupon, hf, hl0, he0, hc0, h1⟩ := hT.exists_family
  choose D hD using fun s => exists_hasClass (hf.member s)
  have key : ∀ a, ∀ᶠ s in 𝓝 a, RibbonIsotopic (D a) (D s) := by
    intro a
    obtain ⟨h, hh, hup⟩ := exists_upright (hf.member a) one_pos
    obtain ⟨Φ, -, -, hΦ, hin⟩ := exists_isInnerMove hh
    subst hΦ
    have hf' := (hin 1).isDiagramFamily_push hf
    have hc : ∀ c, Climbs fun p => Φ 1 (coupon c (a, p)) := fun c q hq => by
      obtain ⟨ε, hε, hc⟩ := hup c
      exact hε.trans_le (hc q hq).2
    have hpic : ∀ s, (hf'.member s).picture = (hf.member s).picture.map (Φ 1) := fun s =>
      (hf'.picture_eq (U := (hin 1).push (hf.member s)) ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩).symm.trans ((hin 1).picture_push _)
    filter_upwards [exists_ribbonIsotopyStep hf' hc, eventually_isClimbing hf' hc] with s hs hcs
    obtain ⟨E, E', hEE', ⟨hE, hE'⟩, ⟨σ, hσ⟩, σ', hσ'⟩ := hs
    have h₁ : HasClass (hf.member a) E :=
      ⟨Φ 1, hh, hc, E, .refl _, hpic a ▸ hE, fun c => ⟨σ c, fun q _ => hσ c q⟩⟩
    have h₂ : HasClass (hf.member s) E' :=
      ⟨Φ 1, hh, hcs, E', .refl _, hpic s ▸ hE', fun c => ⟨σ' c, fun q _ => hσ' c q⟩⟩
    exact (((hD a).ribbonIsotopic h₁).trans _ _ _ (.rel _ _ (.inr hEE'))).trans _ _ _
      (h₂.ribbonIsotopic (hD s))
  have : Std.Symm fun a b => RibbonIsotopic (D a) (D b) := ⟨fun _ _ h => h.symm _ _⟩
  have h01 := PreconnectedSpace.induction₂ (fun a b => RibbonIsotopic (D a) (D b)) key
    ⟨fun _ _ _ h h' => h.trans _ _ _ h'⟩ 0 1
  have h₀ := (h.congr (hf.picture_member_zero hl0 he0 hc0).symm).ribbonIsotopic (hD 0)
  exact (h₀.trans _ _ _ h01).trans _ _ _ ((hD 1).ribbonIsotopic (h'.congr (hf.picture_eq h1)))

/-- The slopes of a change of the first coordinate of the square are bounded. -/
theorem IsSideShift.exists_bound {g : ℝ × ℝ → ℝ} (hg : IsSideShift g) : ∃ K > 0, ∀ p ∈ unitSquare,
    |fderiv ℝ g p (0, 1)| ≤ K * fderiv ℝ g p (1, 0) := by
  have hc : ∀ v, Continuous fun p => fderiv ℝ g p v := fun v =>
    (hg.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hI.exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ g p (0, 1) / fderiv ℝ g p (1, 0))
    ((hc _).continuousOn.div (hc _).continuousOn fun p hp => (hg.pos p hp).ne')
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
  have h := (hK p hp).trans (le_max_left K 1)
  rwa [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hg.pos p hp),
    div_le_iff₀ (hg.pos p hp)] at h

omit [T2Space M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A map that makes the new coupon nearly level and steep makes the old one climb. -/
theorem IsSideShift.climbs {g : ℝ × ℝ → ℝ} (hg : IsSideShift g) {K : ℝ} (hK : 0 < K)
    (hgK : ∀ p ∈ unitSquare, |fderiv ℝ g p (0, 1)| ≤ K * fderiv ℝ g p (1, 0))
    {κ κ' : ℝ × ℝ → M × ℝ} (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ)
    (hκ' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ κ')
    (e : ∀ q ∈ unitSquare, κ' q = κ (shear g q)) {ε : ℝ} (hε : 0 < ε)
    (hup : ∀ q ∈ unitSquare, |fderiv ℝ (fun p => (κ' p).2) q (1, 0)| ≤ 1 / (2 * K) * ε ∧
      ε ≤ fderiv ℝ (fun p => (κ' p).2) q (0, 1)) : Climbs κ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := (RibbonGraphB.bijOn_shear hg.contDiff hg.side hg.pos).surjOn hq
  have hF : ContDiff ℝ ∞ fun p => (κ p).2 := (contMDiff_snd.comp hκ).contDiff
  have hF' : ContDiff ℝ ∞ fun p => (κ' p).2 := (contMDiff_snd.comp hκ').contDiff
  have hs := RibbonGraphB.contDiff_shear hg.contDiff
  set L := fderiv ℝ (fun p => (κ p).2) (shear g p)
  have hd : ∀ v, fderiv ℝ (fun p => (κ' p).2) p v = fderiv ℝ g p v * L (1, 0) + v.2 * L (0, 1) := by
    intro v
    rw [fderiv_eq_of_eqOn (hF'.differentiable (by simp) p)
      ((hF.comp hs).differentiable (by simp) p) (fun q hq => congrArg Prod.snd (e q hq)) hp]
    have h := ((hF.differentiable (by simp) (shear g p)).hasFDerivAt.comp p
      (hs.differentiable (by simp) p).hasFDerivAt).fderiv
    rw [show fderiv ℝ ((fun p => (κ p).2) ∘ shear g) p = _ from h, ContinuousLinearMap.comp_apply,
      RibbonGraphB.fderiv_shear_apply hg.contDiff, ← smul_eq_mul, ← smul_eq_mul, ← map_smul,
      ← map_smul, ← map_add]
    simp [L]
  obtain ⟨h₁, h₂⟩ := hup p hp
  rw [hd] at h₁ h₂
  simp only [zero_mul, add_zero, one_mul, abs_mul, abs_of_pos (hg.pos p hp)] at h₁ h₂
  have h₃ : |fderiv ℝ g p (0, 1) * L (1, 0)| ≤ ε / 2 := by
    rw [abs_mul]
    calc |fderiv ℝ g p (0, 1)| * |L (1, 0)| ≤ K * fderiv ℝ g p (1, 0) * |L (1, 0)| :=
          mul_le_mul_of_nonneg_right (hgK p hp) (abs_nonneg _)
      _ ≤ K * (1 / (2 * K) * ε) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h₁ hK.le
      _ = ε / 2 := by field_simp
  linarith [abs_le.1 h₃]

/-- The class of a diagram drawn from one given by normals is the class of the latter. -/
theorem IsDrawnFrom.hasClass [SigmaCompactSpace M] (h : IsDrawnFrom T S) : HasClass T S := by
  choose f g hg hf using h.coupon
  choose K hK hgK using fun c => (hg c).exists_bound
  obtain ⟨L, hL, hKL⟩ : ∃ L > 0, ∀ c, K c ≤ L := by
    obtain ⟨L, hL⟩ := (finite_range K).bddAbove
    exact ⟨max L 1, lt_max_of_lt_right one_pos, fun c => (hL ⟨c, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨h₁, hh, hup⟩ := exists_upright T (δ := 1 / (2 * L)) (by positivity)
  have hc : ∀ c, Climbs (h₁ ∘ T.graph.coupon c) := fun c q hq => by
    obtain ⟨ε, hε, hc⟩ := hup c
    exact hε.trans_le (hc q hq).2
  have hsurj : ∀ c', ∃ c, f c = c' := fun c' => by
    obtain ⟨ρ, -, _, ⟨c, rfl⟩, hc⟩ :
        (unitSquare.domRestrict (S.plaque c'), Arrow.mk (S.colouring.coupon c')) ∈
          (forgetParameters (S.figure.1, couponsOf T.picture)).2 :=
      h.isFigureOf.coupons_eq ▸ ⟨_, FurtherNotions.CouponTurn.keepsBases_refl, c', rfl⟩
    let q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
    have hq := (hf c q q.2).symm.trans (congrFun (congrArg Prod.fst hc) q)
    exact ⟨c, (S.plaque_injective _ _ _ _
      ((RibbonGraphB.bijOn_shear (hg c).contDiff (hg c).side (hg c).pos).mapsTo q.2) (ρ q).2 hq).1⟩
  have hS : ∀ c', Climbs (h₁ ∘ S.plaque c') := fun c' => by
    obtain ⟨c, rfl⟩ := hsurj c'
    obtain ⟨ε, hε, hc⟩ := hup c
    refine (hg c).climbs hL (fun p hp => (hgK c p hp).trans ?_)
      (hh.contMDiff.comp (S.contMDiff_plaque (f c))) (hh.contMDiff.comp (T.graph.smooth_coupon c))
      (fun q hq => congrArg h₁ (hf c q hq)) hε hc
    exact mul_le_mul_of_nonneg_right (hKL c) ((hg c).pos p hp).le
  obtain ⟨E, hE, hEf⟩ := exists_ribbonIsotopic_mapSpace S hh hS
  have hEP : IsFigureOf (T.picture.map h₁) E.figure := by
    rw [hEf]
    refine h.isFigureOf.map ?_ (hh.contMDiff.mdifferentiable (by simp)) fun x => ?_
    · rintro _ ⟨i, t, -, r, -, rfl⟩
      rfl
    · obtain ⟨Φ, hΦ, -, h0, hk', -⟩ := hh
      exact hk' ▸ det3_spaceMapDeriv_isotopy_pos hΦ h0 1 x
  obtain ⟨Φ, -, -, hΦ, hin⟩ := exists_isInnerMove hh
  subst hΦ
  obtain ⟨E', hE', σ, hσ⟩ := exists_figure ((hin 1).push T) hc
  rw [(hin 1).picture_push] at hE'
  exact ⟨Φ 1, hh, hc, E', hE.trans _ _ _ (ribbonIsotopic_of_isFigureOf hEP hE'), hE',
    fun c => ⟨σ c, fun q _ => hσ c q⟩⟩

omit [T2Space M] in
/-- Diagrams given by normals that differ by the parameters of their coupons only are joined by an
isotopy. -/
theorem exists_turned {S S' : SurfaceDiagram (⊤ : Opens M) A B}
    (h : forgetParameters S.figure = forgetParameters S'.figure) :
    ∃ E E' : SurfaceDiagram (⊤ : Opens M) A B, RibbonIsotopyStep E E' ∧ S.figure = E.figure ∧
      S'.figure = E'.figure := by
  obtain ⟨ρ, H, hH⟩ := FurtherNotions.SurfaceDeformation.exists_turn h
  obtain ⟨R, hR, hR01, hRt⟩ := H.exists_path
  let D : unitInterval → SurfaceDiagram (⊤ : Opens M) A B := fun t =>
    FurtherNotions.SurfaceDeformation.turn S (hRt t t.2)
  refine ⟨D 0, D 1, ⟨D, ⟨S.graph, S.colouring, fun r p => S.strand r p.2,
    fun r p => S.framing r p.2, fun c p => S.plaque c (R c p), fun r => ⟨?_, ?_, ?_⟩, fun c => ?_,
    fun t => rfl⟩, rfl, rfl⟩, ?_, ?_⟩
  · exact (((S.strand_contMDiff r).1.prodMk (S.strand_contMDiff r).2.contMDiff).comp
      contDiff_snd.contMDiff).contMDiffOn
  · exact ((S.framing_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn
  · exact ((S.framing_contMDiff r).2.comp contDiff_snd).contDiffOn
  · exact ((S.contMDiff_plaque c).comp (hR c).contMDiff).contMDiffOn
  · exact Prod.ext rfl (congrArg range (funext fun c => Prod.ext (funext fun q =>
      congrArg (S.plaque c) (hR01 c q q.2).1.symm) rfl))
  · rw [← hH]
    exact FurtherNotions.SurfaceDeformation.figure_turn_eq S H (hRt 1 unitInterval.one_mem)
      fun c q hq => (hR01 c q hq).2.symm

/-- **Every diagram given by normals is drawn by one given by bands.** -/
theorem exists_isDrawnFrom (S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)) :
    ∃ T : SkeinDiagram X Y, IsDrawnFrom T S := by
  obtain ⟨E, E', h, hE, -⟩ := exists_turned (S := S) rfl
  obtain ⟨T, -, -, hT, -⟩ := exists_isotopyStep h
  exact ⟨T, hT.congr hE.symm⟩

/-- Diagrams drawn from isotopic ones are isotopic. -/
theorem isIsotopic_of_ribbonIsotopic (hT : IsDrawnFrom T S)
    (hT' : IsDrawnFrom T' S') (h : RibbonIsotopic S S') : T.IsIsotopic T' := by
  have key : ∀ {S S' : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)}
      {T T' : SkeinDiagram X Y}, RibbonIsotopyStep S S' → IsDrawnFrom T S → IsDrawnFrom T' S' →
        T.IsIsotopic T' := fun h hT hT' => by
    obtain ⟨U, U', hU, hS, hS'⟩ := exists_isotopyStep h
    exact ((isIsotopic_of_isFigureOf hT.isFigureOf hS.isFigureOf).trans _ _ _
      (.rel _ _ hU)).trans _ _ _ (isIsotopic_of_isFigureOf hS'.isFigureOf hT'.isFigureOf)
  induction h generalizing T T' with
  | rel S S' h =>
    rcases h with h | h
    · obtain ⟨E, E', h, hE, hE'⟩ := exists_turned h
      exact key h (hT.congr hE) (hT'.congr hE')
    · exact key h hT hT'
  | refl S => exact isIsotopic_of_isFigureOf hT.isFigureOf hT'.isFigureOf
  | symm S S' _ ih => exact (ih hT' hT).symm _ _
  | trans S S' S'' _ _ ih ih' =>
    obtain ⟨U, hU⟩ := exists_isDrawnFrom S'
    exact (ih hT hU).trans _ _ _ (ih' hU hT')

/-- **Every diagram given by bands is isotopic to one drawn from a diagram given by normals.** -/
theorem exists_isIsotopic_isDrawnFrom [SigmaCompactSpace M] (T : SkeinDiagram X Y) :
    ∃ (T' : SkeinDiagram X Y) (S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)),
      T.IsIsotopic T' ∧ IsDrawnFrom T' S := by
  obtain ⟨h, hh, hup⟩ := exists_upright T one_pos
  obtain ⟨Φ, hΦ, h0, rfl, hin⟩ := exists_isInnerMove hh
  obtain ⟨S, hS, σ, hσ⟩ := exists_figure ((hin 1).push T) fun c q hq => by
    obtain ⟨ε, hε, hc⟩ := hup c
    exact hε.trans_le (hc q hq).2
  refine ⟨(hin 1).push T, S, isIsotopic_push hΦ h0 hin T, hS, fun c => ⟨σ.symm c, Prod.fst,
    ⟨contDiff_fst, fun _ => ⟨rfl, rfl⟩, fun p _ => ?_⟩, fun q _ => ?_⟩⟩
  · rw [fderiv_fst]
    exact one_pos
  · show _ = S.plaque (σ.symm c) q
    rw [hσ, σ.apply_symm_apply]

/-- Isotopic diagrams given by bands have the same class. -/
theorem HasClass.ribbonIsotopic_of_isIsotopic [SigmaCompactSpace M] (h : HasClass T S)
    (h' : HasClass T' S') (hT : T.IsIsotopic T') : RibbonIsotopic S S' := by
  induction hT generalizing S S' with
  | rel T T' hT => exact h.ribbonIsotopic_of_isotopyStep h' hT
  | refl T => exact h.ribbonIsotopic h'
  | symm T T' _ ih => exact (ih h' h).symm _ _
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨E, hE⟩ := exists_hasClass T'
    exact (ih h hE).trans _ _ _ (ih' hE h')

/-- **Diagrams given by bands are isotopic exactly when diagrams given by normals with their figures
are isotopic.** -/
theorem isIsotopic_iff_ribbonIsotopic [SigmaCompactSpace M] (hT : IsFigureOf T.picture S.figure)
    (hT' : IsFigureOf T'.picture S'.figure) : T.IsIsotopic T' ↔ RibbonIsotopic S S' := by
  obtain ⟨U, hU⟩ := exists_isDrawnFrom S
  obtain ⟨U', hU'⟩ := exists_isDrawnFrom S'
  have h := isIsotopic_of_isFigureOf hT hU.isFigureOf
  have h' := isIsotopic_of_isFigureOf hT' hU'.isFigureOf
  exact ⟨fun e => hU.hasClass.ribbonIsotopic_of_isIsotopic hU'.hasClass
    (((h.symm _ _).trans _ _ _ e).trans _ _ _ h'),
    fun e => (h.trans _ _ _ (isIsotopic_of_ribbonIsotopic hU hU' e)).trans _ _ _ (h'.symm _ _)⟩

end Links5.SurfaceSkein

end
