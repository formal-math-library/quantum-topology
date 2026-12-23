/-
Classes supported on the image of a section and their push-forwards.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Transfer
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.MarkBall
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws

/-!
# Classes supported on the image of a section

Let a class of degree two supported on the image of a section push forward to the scalar `μ`
along forgetting the point.  On small discs at a mark of a general smooth curve, in any coordinate
there, its cocycle has the value `μ`.  So it is `μ` times the class of the section.

Route: small balls across the image count their centres with the automorphisms of the curve, as
the balls below them do; then purity tested by these discs.

## Main definitions

* `StableMappingClass.Recon.markDisc`: the disc of a coordinate at a mark.

## Main results

* `exists_moduliHomeomorph_forget`: the identification, with forgetting, sections and counting.
* `isPushforward_forget_sectionClass`: the class of a section pushes forward to one.
* `eventually_markDisc`: the discs and their values.
* `exists_localFamily_mem`: central curves of local universal families are dense.
* `eq_smul_sectionClass`: a supported class is a multiple of the class of the section.
-/

open AlgebraicTopology DirectSum Set Metric Filter Topology Function
open StableMappingClass.Moduli ModuliIntersectionData
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g m d : ℕ}

/-- Under one system of homeomorphisms relabelling, forgetting and the sections are those of
stable curves, and the integrals count the centres of local families. -/
theorem exists_moduliHomeomorph_forget (hM : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
        e g n (M.relabel σ x) = relabelMap g σ (e g n x)) ∧
      (∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
        e g n (M.forget h x) = forgetClass h (e g (n + 1) x)) ∧
      (∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
        e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x)) ∧
      ∀ g n, 2 < 2 * g + n → ∀ φ B,
        StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ B →
          CountsPoint (fun b => (e g n).symm (φ b)) (B ⟨0, by simp⟩).automorphismCount
            (M.integral g n) := by
  obtain ⟨e, hr, hs, -, hf, hc⟩ := exists_moduliHomeomorph hM
  refine ⟨e, hr, hf, fun g m i pt x => ?_, hc⟩
  show e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2)
    (Nat.add_zero g) rfl (M.relabel _ x, pt))) = _
  rw [hr, hs, hr]
  rfl

/-- **The class of a section pushes forward to one** along forgetting the point. -/
theorem isPushforward_forget_sectionClass (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1)) D 1 := by
  have := subsingleton_space_zero_three hM
  simpa using isPushforward_mul_section (forget_comp_sectionMap hM h i pt) hD 1

/-- The disc of classes of a smooth curve with a further mark moving in a coordinate `ξ`, scaled
by `ρ`. -/
def markDisc {C : StableNodalCurve g (m + 1)} {Y : Type 1}
    (j : StableNodalCurve.Moduli g (m + 2) → Y)
    (ξ : OpenPartialHomeomorph C.carrier ℂ) (ρ : ℝ) (z : ℂ) : Y :=
  j (extraMarkClass C (ξ.symm ((ρ : ℂ) * z)))

/-- **The discs and their values.** -/
theorem eventually_markDisc (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (hd : 3 * g + (m + 1) - 3 = d)
    {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    (hsec : ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)),
      e g (m + 2) (sectionMap M i pt x) = moduliSection g i (e 0 3 pt) (e g (m + 1) x))
    (hcount : ∀ g n, 2 < 2 * g + n → ∀ φ B,
      StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ B →
        CountsPoint (fun b => (e g n).symm (φ b)) (B ⟨0, by simp⟩).automorphismCount
          (M.integral g n))
    (B : BallFamilyData g (m + 1) d)
    (hB : IsOpenEmbedding fun b => StableNodalCurve.Moduli.mk (B.curve b))
    (i : Fin (m + 1)) (pt : M.space 0 3)
    {ξ : OpenPartialHomeomorph (B.curve (ballCentre d)).carrier ℂ}
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (B.curve (ballCentre d)).carrier)
    (hmem : (B.curve (ballCentre d)).mark i ∈ ξ.source)
    (hξ0 : ξ ((B.curve (ballCentre d)).mark i) = 0) {α : Fin 3 → ℂ} (hαp : IsPositiveTriangle α)
    (hα : ∀ l, ‖α l‖ < 1) {O : Set (M.space g (m + 2))} (hO : IsOpen O)
    (hOmem : sectionMap M i pt ((e g (m + 1)).symm (.mk (B.curve (ballCentre d)))) ∈ O) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ σ, IsDisc (markDisc (e g (m + 2)).symm ξ ρ) α σ ∧
      Finsupp.single σ 1 ∈ singularChainsIn _ O 2 ∧
      singularChainBoundary _ 2 (Finsupp.single σ 1) ∈
        singularChainsIn _ (O \ range (sectionMap M i pt)) 1 ∧
      ∀ (T : singularCocyclesB ℂ (M.space g (m + 2)) ℂ 2) (μ : ℂ),
        IsRelCocycleOn (range (sectionMap M i pt)) univ T.1 →
        IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
          (ComplexCohomology.of 2 (Submodule.Quotient.mk T)) (μ • 1) → T.1 σ = μ := by
  classical
  have hC : (B.curve (ballCentre d)).nodes = 0 := B.nodes_eq _
  have := t2Space g (m + 1)
  have := t2Space g (m + 2)
  have := compactSpace_moduli g (m + 2)
  have hT1 : T2Space (M.space g (m + 1)) := (e g (m + 1)).symm.t2Space
  have hT2 : T2Space (M.space g (m + 2)) := (e g (m + 2)).symm.t2Space
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isMarkChart B i
  obtain ⟨Ψ, hΨ, hext⟩ := hΨ₀.exists_extending hξ hmem hξ0
  -- the atlas upstairs
  have hd' : 3 * g + (m + 2) - 3 = d + 1 := by omega
  have hat := exists_isOrbifoldAtlas_moduli (fun g n h C => (exists_orbifoldChart h C).imp
    fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) g (m + 2)
  have hchart : ∀ C : StableNodalCurve g (m + 2),
      ∃ c : OrbifoldChart (3 * g + (m + 2) - 3) (StableNodalCurve.Moduli g (m + 2)),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ HasFamilies c :=
    fun C => (exists_orbifoldChart (by omega) C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩
  have hcountY := hcount g (m + 2) (by omega)
  obtain ⟨_, -, -, -, -, -, hint, -⟩ := id hM
  have hintY := (hint g (m + 2) (by omega)).1
  rw [hd'] at hat hchart hcountY hintY
  obtain ⟨weight, chart, hY, hweight, hlift⟩ := hat
  have hJ : (M.integral g (m + 2)).comp (ComplexCohomology.pullback
      ⟨e g (m + 2), (e g (m + 2)).continuous⟩).toLinearMap = hY.integral := by
    refine integral_eq_of_countsPoint (Nat.succ_ne_zero d) hY hweight hlift hchart
      (fun k a hk => ?_)
      fun φ P hφ => CountsPoint.map_homeomorph (e g (m + 2)) (hcountY φ P hφ)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact (congrArg (M.integral g (m + 2)) (singularCohomologyRingMap_of ℂ _ k a)).trans
      (hintY k _ hk)
  have hcountX := hcount g (m + 1) h
  rw [hd] at hcountX
  -- the coordinate and the neighbourhood
  obtain ⟨ε, hε, hεξ⟩ := Metric.mem_nhds_iff.1 (inter_mem hext
    (show {z : ℂ | z ∈ ξ.target ∧
        (e g (m + 2)).symm (extraMarkClass (B.curve (ballCentre d)) (ξ.symm z)) ∈ O} ∈ 𝓝 0 by
      have h0t : (0 : ℂ) ∈ ξ.target := hξ0 ▸ ξ.map_source hmem
      refine inter_mem (ξ.open_target.mem_nhds h0t) ((((e g (m + 2)).symm.continuous.comp
        (continuous_extraMarkClass hC h)).continuousAt.comp
          (ξ.continuousAt_symm h0t)).preimage_mem_nhds
        (hO.mem_nhds ?_))
      rw [comp_apply, comp_apply, ← hξ0, ξ.left_inv hmem, extraMarkClass_mark _ i (e 0 3 pt)]
      convert hOmem using 1
      rw [Homeomorph.symm_apply_eq, hsec, Homeomorph.apply_symm_apply]))
  filter_upwards [Ioo_mem_nhdsGT hε,
    eventually_markBall h hd hB hΨ (e 0 3 pt) hY hweight hlift] with ρ hρI hball
  obtain ⟨hsub, hρ, hcont, hforget, hS, hφc⟩ := hball
  have hρε : ∀ z : ℂ, ‖z‖ < 1 → (ρ : ℂ) * z ∈ ball (0 : ℂ) ε := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (mul_lt_of_lt_one_right hρ hz).trans hρI.2
  set φ : BallBase (d + 1) → M.space g (m + 2) :=
    fun b => (e g (m + 2)).symm (markBall B Ψ ρ b) with hφdef
  have hdisc : ∀ b : BallBase (d + 1), Fin.tail b.1 = 0 →
      φ b = markDisc (e g (m + 2)).symm ξ ρ (b.1 0) := fun b hb => by
    have hz := (hεξ (hρε (b.1 0) ((norm_le_pi_norm b.1 0).trans_lt (mem_ball_zero_iff.1 b.2)))).1
    show (e g (m + 2)).symm (B.extraMarkMap (Ψ.symm (markPoint d ρ b))) = _
    have hp : markPoint d ρ b = ((ρ : ℂ) * b.1 0, 0) :=
      Prod.ext rfl (show (ρ : ℂ) • Fin.tail b.1 = 0 by rw [hb, smul_zero])
    rw [hp, show Ψ.symm ((ρ : ℂ) * b.1 0, 0) = _ from hz, B.extraMarkMap_incl]
    rfl
  have hline : ∀ z : ℂ, ‖z‖ < 1 → (Fin.cons z 0 : Fin (d + 1) → ℂ) ∈ ball 0 1 := fun z hz =>
    mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun l =>
      Fin.cases (by simpa using hz) (fun l => by simp) l)
  have hfS : ∀ z : ℂ, ‖z‖ < 1 →
      markDisc (e g (m + 2)).symm ξ ρ z ∈ range (sectionMap M i pt) → z = 0 := fun z hz hzS => by
    have h1 := hdisc ⟨_, hline z hz⟩ (Fin.tail_cons _ _)
    simp only [Fin.cons_zero] at h1
    rw [← h1] at hzS
    obtain ⟨x, hx⟩ := hzS
    have := (hS ⟨_, hline z hz⟩).1 ⟨e g (m + 1) x, by
      rw [← hsec, hx]; exact (e g (m + 2)).apply_symm_apply _⟩
    simpa using this
  have hφcont : Continuous φ := (e g (m + 2)).symm.continuous.comp hcont
  obtain ⟨σ, hσ⟩ := exists_isDisc hα (f := markDisc (e g (m + 2)).symm ξ ρ) fun z hz =>
    ((((e g (m + 2)).symm.continuous.comp (continuous_extraMarkClass hC h)).continuousAt.comp
      ((ξ.continuousAt_symm (hεξ (hρε z (mem_ball_zero_iff.1 hz))).2.1).comp
        (continuous_const.mul continuous_id).continuousAt))).continuousWithinAt
  obtain ⟨hin, hbd⟩ := hσ.mem_singularChainsIn hαp hα
    (fun z hz => (hεξ (hρε z hz)).2.2) hfS
  refine ⟨σ, hσ, hin, hbd, fun T μ hT hpush => ?_⟩
  -- the value
  set ψ : C(BallBase d, M.space g (m + 1)) :=
    ⟨fun b => (e g (m + 1)).symm (.mk (B.curve (ballShift hρ hsub b))),
      (e g (m + 1)).symm.continuous.comp (hB.continuous.comp (continuous_ballShift hρ hsub))⟩
  have hlocal : StableNodalCurve.IsLocalFamily d
      (fun b => StableNodalCurve.Moduli.mk ((B.restrict hρ hsub).curve b))
      (B.restrict hρ hsub).curve :=
    ⟨hB.comp (.of_continuous_injective_isOpenMap (continuous_ballShift hρ hsub)
      (ballShift_injective hρ hsub) fun U hU => by
        rw [isOpen_ball.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image]
        exact isOpen_image_ballShift hρ hsub hU), fun _ => rfl, (B.restrict hρ hsub).isBallFamily⟩
  have hψc : CountsPoint ψ (B.curve (ballCentre d)).automorphismCount (M.integral g (m + 1)) := by
    have h0 : ballShift hρ hsub (ballCentre d) = ballCentre d := Subtype.ext (by simp [ballShift])
    have key := hcountX _ _ hlocal
    rw [show ((B.restrict hρ hsub).curve ⟨0, by simp⟩).automorphismCount =
        (B.curve (ballCentre d)).automorphismCount from
      congrArg (fun b => (B.curve b).automorphismCount) h0] at key
    exact key
  have hφcM : CountsPoint φ (B.curve (ballCentre d)).automorphismCount (M.integral g (m + 2)) := by
    have h1 := CountsPoint.map_homeomorph (e g (m + 2)).symm (φ := φ) (I := hY.integral)
      (a := (B.curve (ballCentre d)).automorphismCount) (by simpa [hφdef] using hφc)
    convert h1 using 1
    rw [← hJ, LinearMap.comp_assoc, ← AlgHom.comp_toLinearMap]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    rw [singularCohomologyRingMap_map]
    exact congrArg (M.integral g (m + 2)) ((DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) x
      ).symm.trans (congrArg (fun q => singularCohomologyRingMap ℂ q x)
        (ContinuousMap.ext fun y => ((e g (m + 2)).symm_apply_apply y).symm)))
  have hq : ∀ b, M.forget h (φ b) = ψ ⟨Fin.tail b.1, tail_mem_ball b⟩ := fun b => by
    show M.forget h _ = (e g (m + 1)).symm _
    rw [← hforget b, ← Homeomorph.symm_apply_eq, Homeomorph.symm_symm, hf,
      Homeomorph.apply_symm_apply]
  have hS' : ∀ b, φ b ∈ range (sectionMap M i pt) ↔ b.1 0 = 0 := fun b => by
    rw [← hS b]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e g (m + 1) x, by rw [← hsec, hx]; exact (e g (m + 2)).apply_symm_apply _⟩
    · rintro ⟨x, hx⟩
      exact ⟨(e g (m + 1)).symm x, (e g (m + 2)).injective (by
        rw [hsec, Homeomorph.apply_symm_apply, hx]
        exact ((e g (m + 2)).apply_symm_apply _).symm)⟩
  have hψinj : ∀ b, ψ b = ψ ⟨0, mem_ball_self one_pos⟩ → b.1 = 0 := fun b hb =>
    congrArg Subtype.val (ballShift_injective hρ hsub (hB.injective
      ((e g (m + 1)).symm.injective hb)))
  have hne : ((B.curve (ballCentre d)).automorphismCount : ℂ) ≠ 0 := by
    have := finite_automorphisms h (B.curve (ballCentre d))
    rw [automorphismCount_eq_card hC]
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  -- a class of the centre
  obtain ⟨om, hom, hI⟩ : ∃ om : singularCocyclesB ℂ (M.space g (m + 1)) ℂ (2 * d),
      IsVanishingOn om.1 {ψ ⟨0, mem_ball_self one_pos⟩}ᶜ ∧
        M.integral g (m + 1) (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk om)) ≠ 0 := by
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ m = 2 := by omega
      have := subsingleton_space_zero_three hM
      refine ⟨constantCocycle ℂ (M.space 0 (2 + 1)) (1 : ℂ), fun τ hτ => ?_, ?_⟩
      · exact absurd (Subsingleton.elim _ _) (hτ (stdSimplex.vertex 0))
      · show M.integral 0 (2 + 1) 1 ≠ 0
        rw [(integralFacts_of_isDeligneMumford hM).integral_one]
        exact one_ne_zero
    have hatX := exists_isOrbifoldAtlas_space hM h (by omega)
    rw [hd] at hatX
    obtain ⟨_, _, wX, cX, hX, hintX⟩ := hatX
    have hψe : IsOpenEmbedding ψ := (e g (m + 1)).symm.isOpenEmbedding.comp hlocal.1
    obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero d
    obtain ⟨r, hr⟩ := exists_isAffineSimplex ψ.continuous hp
    obtain ⟨om, hom, hom1⟩ := hX.exists_pointCocycle hd0 hψe hp hr
    refine ⟨om, mem_relativeCochains_iff_isVanishingOn.1 hom, fun h0 => ?_⟩
    have := hψc p hp r hr om hom
    rw [h0, zero_mul, hom1] at this
    exact zero_ne_one this
  have := subsingleton_space_zero_three hM
  have hJI : M.integral g (m + 2) (ComplexCohomology.of 2 (Submodule.Quotient.mk T) *
      ComplexCohomology.pullback (M.forget h)
        (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk om))) =
      μ * M.integral g (m + 1) (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk om)) :=
    (hpush _).symm.trans (by rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul])
  have hval := value_mul_eq_of_countsPoint (μ := μ) (φ := ⟨φ, hφcont⟩) (ψ := ψ)
    (forget_comp_sectionMap hM h i pt) (hT.1.mono fun y hy => ⟨mem_univ _, hy⟩) hq hS' hψinj hφcM
    hψc om hom hI hJI hαp hα (σ := σ) fun t ht => by
      rw [hσ]
      refine ((hdisc ⟨_, ht⟩ (Fin.tail_cons _ _)).trans ?_).symm
      simp only [Fin.cons_zero]
  exact mul_right_cancel₀ hne hval

/-- **Central curves of local universal families are dense.** -/
theorem exists_localFamily_mem (h : 2 < 2 * g + (m + 1)) (hd : 3 * g + (m + 1) - 3 = d)
    {O : Set (StableNodalCurve.Moduli g (m + 1))} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ B : BallFamilyData g (m + 1) d,
      IsOpenEmbedding (fun b => StableNodalCurve.Moduli.mk (B.curve b)) ∧
        StableNodalCurve.Moduli.mk (B.curve (ballCentre d)) ∈ O := by
  have hchart : ∀ C : StableNodalCurve g (m + 1),
      ∃ c : OrbifoldChart (3 * g + (m + 1) - 3) (StableNodalCurve.Moduli g (m + 1)),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ HasFamilies c :=
    fun C => (exists_orbifoldChart h C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩
  rw [hd] at hchart
  obtain ⟨φ, P, ⟨hφ, hφP, hP⟩, hmem⟩ := exists_isLocalFamily hchart hO hne
  obtain ⟨B, rfl⟩ := BallFamilyData.exists_of_isBallFamily hP
  obtain rfl : φ = fun b => StableNodalCurve.Moduli.mk (B.curve b) := funext hφP
  exact ⟨B, hφ, hmem⟩

/-- **A class supported on the image of a section is a multiple of its class.** -/
theorem eq_smul_sectionClass (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    {T : singularCocyclesB ℂ (M.space g (m + 2)) ℂ 2}
    (hT : IsRelCocycleOn (range (sectionMap M i pt)) univ T.1) {μ : ℂ}
    (hpush : IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk T)) (μ • 1)) :
    ComplexCohomology.of 2 (Submodule.Quotient.mk T) = μ • D := by
  classical
  obtain ⟨TD, rfl, hTD⟩ := exists_supported_sectionClass hM h i pt hD
  obtain ⟨c, hc⟩ := exists_charts_inHyperplanes_sectionMap hM h i pt
  obtain ⟨e, -, hf, hsec, hcount⟩ := exists_moduliHomeomorph_forget hM
  have := small_space hM g (m + 2)
  have := compactSpace_space hM g (m + 1)
  have := t2Space g (m + 2)
  have : T2Space (M.space g (m + 2)) := (e g (m + 2)).symm.t2Space
  have h1 : IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk TD)) ((1 : ℂ) • 1) := by
    rw [one_smul]
    exact isPushforward_forget_sectionClass hM h i pt hD
  set u := T - μ • TD with hu
  have hrel : IsRelCocycleOn (range (sectionMap M i pt)) univ u.1 := by
    refine ⟨fun σ hσ => ?_, fun σ _ => by rw [mem_singularCocycles_iff.1 u.2]; rfl⟩
    rw [hu, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, hT.1 σ hσ,
      hTD.1 σ hσ, smul_zero, sub_zero]
  set A : Set (StableNodalCurve.Moduli g (m + 1)) :=
    {x | ∃ B : BallFamilyData g (m + 1) (3 * g + (m + 1) - 3),
      IsOpenEmbedding (fun b => StableNodalCurve.Moduli.mk (B.curve b)) ∧
        StableNodalCurve.Moduli.mk (B.curve (ballCentre _)) = x}
  have hA : Dense ((e g (m + 1)).symm '' A) :=
    (e g (m + 1)).symm.surjective.denseRange.dense_image (e g (m + 1)).symm.continuous
    (dense_iff_inter_open.2 fun O hO hne => by
      obtain ⟨B, hB, hmem⟩ := exists_localFamily_mem h rfl hO hne
      exact ⟨_, hmem, B, hB, rfl⟩)
  have hkill : KillsRelCycles (range (sectionMap M i pt)) univ u.1 := by
    rw [← eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, (hc x).1⟩]
    refine killsRelCycles_of_testCycles (isCompact_range (sectionMap M i pt).continuous).isClosed
      c (fun x => (hc x).2) (T₀ := TD.1) (hrel.mono (subset_univ _))
      (hTD.mono (subset_univ _)) (D := sectionMap M i pt '' ((e g (m + 1)).symm '' A))
      (inter_subset_left.trans
        ((sectionMap M i pt).continuous.range_subset_closure_image_dense hA)) ?_
    rintro _ ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩ O hO hwO
    obtain ⟨z, hz⟩ := exists_isCoordinateSystem (B.curve (ballCentre _)).injective_mark
    obtain ⟨α, hαp, hαmem⟩ := exists_triangle_mem (1 : ℂ) isOpen_ball
      (mem_ball_self (x := (0 : ℂ)) one_pos)
    have hα : ∀ l, ‖α l‖ < 1 := fun l => mem_ball_zero_iff.1 (by simpa using hαmem l)
    obtain ⟨ρ, σ, -, hin, hbd, hv⟩ := (eventually_markDisc hM h rfl hf hsec hcount B hB i pt
      (hz.1 i).1 (hz.1 i).2.1 (hz.1 i).2.2.1 hαp hα hO hwO).exists
    refine ⟨_, hin, hbd, ?_, ?_⟩
    · rw [hu, Submodule.coe_sub, Submodule.coe_smul, linearCombination_sub_cochain,
        linearCombination_smul_cochain, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, hv T μ hT hpush, hv TD 1 hTD h1,
        smul_eq_mul, mul_one, sub_self]
    · rw [Finsupp.linearCombination_single, one_smul, hv TD 1 hTD h1]
      exact one_ne_zero
  have h0 : ((singularCoboundariesB ℂ (M.space g (m + 2)) ℂ 2).submoduleOf _).mkQ
      (T - μ • TD) = 0 :=
    mk_eq_zero_of_killsRelCycles hkill
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact (congrArg _ h0).trans (map_smul _ _ _)

end StableMappingClass.Recon
