/-
Balls of curves with a further mark near a mark.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Value
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMarkContinuity
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionClass
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.MarkChart
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.PointedFamily
import Canon.Lemmas.StableMappingClass.Recon.Framed.GoodPoints

/-!
# Small balls across the image of a section

Over a local universal family of smooth curves, coordinates at the mark `i` give a small ball of
curves with a further mark: the first coordinate places the mark, the others are the parameters.
It meets the image of the section at `i` in the hyperplane of the first coordinate alone, lies
over the small ball of the family, and counts its centre with the number of automorphisms of the
central curve: near it lie as many preimages of a class of weight one as there are automorphisms.

## Main definitions

* `StableMappingClass.Recon.markPoint`, `markBall`: the ball.

## Main results

* `extraMarkClass_apply_automorphism`: the classes of the images of a point agree.
* `eventually_markBall`: the properties of small balls.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli ModuliIntersectionData
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g m d : ℕ}

/-- The parameters `(ρ b₀, ρ b')` of a point `(b₀, b')` of the ball. -/
def markPoint (d : ℕ) (ρ : ℝ) (b : Fin (d + 1) → ℂ) : ℂ × (Fin d → ℂ) :=
  ((ρ : ℂ) * b 0, (ρ : ℂ) • Fin.tail b)

/-- The parameters depend holomorphically on the point. -/
theorem differentiable_markPoint (d : ℕ) (ρ : ℝ) : Differentiable ℂ (markPoint d ρ) :=
  ((differentiable_apply (0 : Fin (d + 1))).const_mul _).prodMk
    (differentiable_pi.2 fun i => (differentiable_apply i.succ).const_mul (ρ : ℂ))

/-- The parameters of a point of the unit ball are small. -/
theorem markPoint_mem_ball {ρ : ℝ} (hρ : 0 < ρ) {b : Fin (d + 1) → ℂ}
    (hb : b ∈ ball (0 : Fin (d + 1) → ℂ) 1) : markPoint d ρ b ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at hb ⊢
  refine max_lt ?_ ((pi_norm_lt_iff hρ).2 fun i => ?_) <;>
  · simp only [markPoint, norm_mul, Pi.smul_apply, smul_eq_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Fin.tail]
    exact mul_lt_of_lt_one_right hρ ((norm_le_pi_norm b _).trans_lt hb)

/-- A point of a smooth curve and its image by an automorphism give one class. -/
theorem extraMarkClass_apply_automorphism {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0)
    (h : 2 < 2 * g + (m + 1)) {e : RiemannSurface.Biholomorph C.carrier C.carrier}
    (he : IsNodalIso C C e) {y : C.carrier} (hy : y ∉ range C.mark) :
    extraMarkClass C (e.toEquiv y) = extraMarkClass C y := by
  obtain ⟨D, -, hD, hyD⟩ := exists_presented_extraMark hC hy h
  rw [hyD]
  refine extraMarkClass_eq_mk ?_
  have h' := hD.map e
  rw [image_empty] at h'
  convert h' using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simpa using he.2 j

variable (B : BallFamilyData g (m + 1) d) (Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ)))

/-- **The small ball of curves with a further mark** given by coordinates at a section. -/
def markBall (ρ : ℝ) (b : BallBase (d + 1)) : StableNodalCurve.Moduli g (m + 2) :=
  B.extraMarkMap (Ψ.symm (markPoint d ρ b))

variable {B Ψ} {i : Fin (m + 1)}

/-- The value at a point with given parameters. -/
theorem IsMarkChart.exists_extraMarkMap_eq (hΨ : IsMarkChart B i Ψ) {p : ℂ × (Fin d → ℂ)}
    (hp : p ∈ Ψ.target) : ∃ (hb : p.2 ∈ ball (0 : Fin d → ℂ) 1)
      (y : (B.curve ⟨p.2, hb⟩).carrier), B.extraMarkMap (Ψ.symm p) = extraMarkClass _ y ∧
        (y ∈ range (B.curve ⟨p.2, hb⟩).mark ↔ p.1 = 0) ∧
        (p.1 = 0 → y = (B.curve ⟨p.2, hb⟩).mark i) := by
  obtain ⟨hb, y, hy, hiff, hzero⟩ := hΨ.exists_incl hp
  exact ⟨hb, y, by rw [← hy, B.extraMarkMap_incl], hiff, hzero⟩

/-- The ball meets the image of the section at the zeros of its first coordinate. -/
theorem IsMarkChart.extraMarkMap_mem_range_iff (hΨ : IsMarkChart B i Ψ)
    (h : 2 < 2 * g + (m + 1)) (q : StableNodalCurve.Moduli 0 3) {p : ℂ × (Fin d → ℂ)}
    (hp : p ∈ Ψ.target) :
    B.extraMarkMap (Ψ.symm p) ∈ range (moduliSection g i q) ↔ p.1 = 0 := by
  obtain ⟨hb, y, hy, hiff, hzero⟩ := hΨ.exists_extraMarkMap_eq hp
  rw [hy]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h0 => ⟨.mk (B.curve _), by
    rw [hzero h0, extraMarkClass_mark _ i q]⟩⟩
  by_contra h0
  obtain ⟨D, hD0, -, hyD⟩ := exists_presented_extraMark (B.nodes_eq _) (mt hiff.1 h0) h
  exact nodes_ne_zero_of_mk_eq_moduliSection (hx.trans hyD).symm hD0

/-- **Small balls across the image of the section.** -/
theorem eventually_markBall (h : 2 < 2 * g + (m + 1)) (hd : 3 * g + (m + 1) - 3 = d)
    (hφ : IsOpenEmbedding fun b => StableNodalCurve.Moduli.mk (B.curve b))
    (hΨ : IsMarkChart B i Ψ) (q : StableNodalCurve.Moduli 0 3)
    [T2Space (StableNodalCurve.Moduli g (m + 2))] [CompactSpace (StableNodalCurve.Moduli g (m + 2))]
    {weight : StableNodalCurve.Moduli g (m + 2) → ℕ}
    {chart : StableNodalCurve.Moduli g (m + 2) →
      OrbifoldChart (d + 1) (StableNodalCurve.Moduli g (m + 2))}
    (hY : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ φ P, StableNodalCurve.IsLocalFamily (g := g) (n := m + 2) (d + 1) φ P →
      ∃ (U : Set (Fin (d + 1) → ℂ)) (ψ : (Fin (d + 1) → ℂ) → Fin (d + 1) → ℂ)
        (hU : U ⊆ ball 0 1), IsOpen U ∧ 0 ∈ U ∧ DifferentiableOn ℂ ψ U ∧
        MapsTo ψ U (chart (φ ⟨0, mem_ball_self one_pos⟩)).source ∧
        ∀ b (hb : b ∈ U), (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (ψ b) = φ ⟨b, hU hb⟩) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ hsub : ball (0 : Fin d → ℂ) ρ ⊆ ball 0 1, ∃ hρ : 0 < ρ,
      Continuous (markBall B Ψ ρ) ∧
      (∀ b, forgetClass h (markBall B Ψ ρ b) =
        .mk (B.curve (ballShift hρ hsub ⟨Fin.tail b.1, tail_mem_ball b⟩))) ∧
      (∀ b, markBall B Ψ ρ b ∈ range (moduliSection g i q) ↔ b.1 0 = 0) ∧
      CountsPoint (markBall B Ψ ρ) (B.curve (ballCentre d)).automorphismCount hY.integral := by
  classical
  set C := B.curve (ballCentre d) with hCdef
  have hC : C.nodes = 0 := B.nodes_eq _
  have hfin := finite_automorphisms h C
  obtain ⟨δ, hδ, hδT⟩ : ∃ δ > (0 : ℝ), ball (0 : ℂ × (Fin d → ℂ)) δ ⊆ Ψ.target :=
    Metric.mem_nhds_iff.1 (Ψ.open_target.mem_nhds (by
      have := Ψ.map_source hΨ.mem
      rwa [hΨ.apply_mark] at this))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ρ hρI
  obtain ⟨hρ, hρδ⟩ := hρI
  have hsub : ball (0 : Fin d → ℂ) ρ ⊆ ball 0 1 :=
    ball_subset_ball (hρδ.le.trans (min_le_right _ _))
  have hu : ∀ b : BallBase (d + 1), markPoint d ρ b ∈ Ψ.target := fun b =>
    hδT (ball_subset_ball (hρδ.le.trans (min_le_left _ _)) (markPoint_mem_ball hρ b.2))
  have hcont : Continuous (markBall B Ψ ρ) := (B.continuous_extraMarkMap h).comp
    (Ψ.continuousOn_symm.comp_continuous
      ((differentiable_markPoint d ρ).continuous.comp continuous_subtype_val) hu)
  have hforget : ∀ b, forgetClass h (markBall B Ψ ρ b) =
      .mk (B.curve (ballShift hρ hsub ⟨Fin.tail b.1, tail_mem_ball b⟩)) := fun b => by
    obtain ⟨hb, y, hy, -⟩ := hΨ.exists_extraMarkMap_eq (hu b)
    rw [markBall, hy, forgetClass_extraMarkClass (B.nodes_eq _) h]
    exact congrArg (fun b' => StableNodalCurve.Moduli.mk (B.curve b'))
      (Subtype.ext (zero_add _).symm)
  have hS : ∀ b, markBall B Ψ ρ b ∈ range (moduliSection g i q) ↔ b.1 0 = 0 := fun b => by
    rw [markBall, hΨ.extraMarkMap_mem_range_iff h q (hu b), markPoint]
    simp [hρ.ne']
  have htail : ∀ b, forgetClass h (markBall B Ψ ρ b) = .mk C → Fin.tail b.1 = 0 := fun b hb => by
    have h1 := congrArg Subtype.val (hφ.injective ((hforget b).symm.trans hb))
    simpa [ballShift, hρ.ne'] using h1
  have h0 : markBall B Ψ ρ (ballCentre (d + 1)) = extraMarkClass C (C.mark i) := by
    have hp : markPoint d ρ (ballCentre (d + 1) : BallBase (d + 1)) = (0, 0) :=
      Prod.ext (mul_zero _) (by ext; simp [markPoint, Fin.tail])
    rw [markBall, hp, ← hΨ.apply_mark, Ψ.left_inv hΨ.mem, B.extraMarkMap_incl]
  have hfib : ∀ b, markBall B Ψ ρ b = markBall B Ψ ρ ⟨0, mem_ball_self one_pos⟩ →
      (b : Fin (d + 1) → ℂ) = 0 := fun b hb => by
    have hb0 : b.1 0 = 0 := (hS b).1 (hb ▸ (hS _).2 rfl)
    have ht := htail b (by rw [hb, h0, forgetClass_extraMarkClass hC h])
    exact funext fun j => Fin.cases hb0 (fun j => congrFun ht j) j
  refine ⟨hsub, hρ, hcont, hforget, hS, hY.countsPoint_integral_of_branched hcont hfib ?_⟩
  intro O hO hmem
  -- a general point of the central curve near the mark
  obtain ⟨F, hF, hmarks, hfix⟩ := exists_finite_forall_fixed h hC
  have := C.compactSpace
  have hincl : Continuous (B.incl (ballCentre d)) := (B.isFibre_incl _).1.continuous
  set N : Set C.carrier := B.incl (ballCentre d) ⁻¹'
    (Ψ.source ∩ Ψ ⁻¹' (Prod.fst ⁻¹' ball (0 : ℂ) (ρ / 2)))
  have hN : IsOpen N := ((Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source
    (isOpen_ball.preimage continuous_fst))).preimage hincl
  choose e he hσe using fun σ : automorphisms C => mem_automorphisms.1 σ.2
  set W := (extraMarkClass C ⁻¹' O) ∩ ⋂ σ : automorphisms C, (e σ).toEquiv ⁻¹' N
  have hW : IsOpen W := (hO.preimage (continuous_extraMarkClass hC h)).inter
    (isOpen_iInter_of_finite fun σ => hN.preimage (e σ).mdifferentiable_toFun.continuous)
  have hWmem : C.mark i ∈ W := by
    refine ⟨by rwa [mem_preimage, ← h0], mem_iInter.2 fun σ => ?_⟩
    rw [mem_preimage, ← (he σ).2 i]
    refine ⟨hΨ.mem, ?_⟩
    rw [mem_preimage, mem_preimage, hΨ.apply_mark]
    exact mem_ball_self (half_pos hρ)
  obtain ⟨y, hyW, hyF⟩ := ((infinite_of_isOpen_mem hW hWmem).sdiff
    (finite_iUnion fun σ : automorphisms C => hF.preimage (e σ).toEquiv.injective.injOn)).nonempty
  simp only [mem_iUnion, mem_preimage, not_exists] at hyF
  set x := extraMarkClass C y
  have hyN : ∀ σ, (e σ).toEquiv y ∈ N := fun σ => mem_iInter.1 hyW.2 σ
  have hnm : ∀ σ, (e σ).toEquiv y ∉ range C.mark := fun σ hy => hyF σ (hmarks hy)
  have hyx : ∀ σ, extraMarkClass C ((e σ).toEquiv y) = x := fun σ =>
    extraMarkClass_apply_automorphism hC h (he σ) fun ⟨j, hj⟩ =>
      hnm σ ⟨j, by rw [← hj, ← (he σ).2 j]⟩
  -- its preimages
  set w : automorphisms C → ℂ := fun σ => (Ψ (B.incl (ballCentre d) ((e σ).toEquiv y))).1
  have hbmem : ∀ σ, ‖(Fin.cons (w σ / ρ) 0 : Fin (d + 1) → ℂ)‖ ≤ 1 / 2 := fun σ => by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
    induction j using Fin.cases with
    | zero =>
      have := mem_ball_zero_iff.1 (hyN σ).2
      rw [Fin.cons_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        div_le_iff₀ hρ]
      linarith
    | succ j => simp
  set bσ : automorphisms C → BallBase (d + 1) := fun σ =>
    ⟨Fin.cons (w σ / ρ) 0, mem_ball_zero_iff.2 ((hbmem σ).trans_lt one_half_lt_one)⟩
  have hpt : ∀ σ, Ψ.symm (markPoint d ρ (bσ σ)) = B.incl (ballCentre d) ((e σ).toEquiv y) :=
    fun σ => by
      rw [← Ψ.left_inv (hyN σ).1]
      refine congrArg Ψ.symm (Prod.ext ?_ ?_)
      · show (ρ : ℂ) * (Fin.cons (w σ / ρ) 0 : Fin (d + 1) → ℂ) 0 = w σ
        rw [Fin.cons_zero, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
      · rw [hΨ.snd _ (hyN σ).1, B.proj_incl]
        show (ρ : ℂ) • Fin.tail (Fin.cons (w σ / ρ) 0 : Fin (d + 1) → ℂ) = _
        rw [Fin.tail_cons, smul_zero]
  have hval : ∀ σ, markBall B Ψ ρ (bσ σ) = x := fun σ => by
    rw [markBall, hpt, B.extraMarkMap_incl]
    exact hyx σ
  have hbinj : Injective bσ := fun σ τ hστ => by
    have h1 : (e σ).toEquiv y = (e τ).toEquiv y :=
      (B.isFibre_incl _).2.1 (by rw [← hpt, ← hpt, hστ])
    have hid := hfix (biholTrans (biholSymm (e τ)) (e σ)) ((he τ).symm.trans (he σ))
      ((e τ).toEquiv y) (hyF τ) (by simpa [biholTrans, biholSymm] using h1)
    refine Subtype.ext ((hσe σ).symm.trans (Eq.trans (Equiv.ext fun z => ?_) (hσe τ)))
    simpa [biholTrans, biholSymm] using hid ((e τ).toEquiv z)
  have hweight1 : weight x = 1 := by
    obtain ⟨D, hD0, hD, hxD⟩ := exists_presented_extraMark hC (hnm 1) h
    rw [← hyx 1, hxD, hweight D hD0, automorphismCount_eq_card hD0, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun σ τ => ?_⟩, ⟨1⟩⟩
    obtain ⟨f, -, hf⟩ := hD
    have key : ∀ σ : automorphisms D, σ = 1 := by
      rintro ⟨_, a, ha, rfl⟩
      have hiso : IsNodalIso C C (biholTrans f (biholTrans a (biholSymm f))) := by
        refine ⟨by simp [nodePairs_eq_empty hC], fun j => ?_⟩
        have := ha.2 j.castSucc
        rw [hf, Fin.snoc_castSucc] at this
        show C.mark j = f.toEquiv.symm (a.toEquiv (f.toEquiv (C.mark j)))
        rw [← this, Equiv.symm_apply_apply]
      have hpt' := ha.2 (Fin.last (m + 1))
      rw [hf, Fin.snoc_last] at hpt'
      have hid := hfix _ hiso ((e 1).toEquiv y) (hyF 1)
        (show f.toEquiv.symm (a.toEquiv (f.toEquiv _)) = _ by
          rw [← hpt', Equiv.symm_apply_apply])
      refine Subtype.ext (Equiv.ext fun z => ?_)
      have := congrArg f.toEquiv (hid (f.toEquiv.symm z))
      simpa [biholTrans, biholSymm] using this
    exact (key σ).trans (key τ).symm
  have := Fintype.ofFinite (automorphisms C)
  refine ⟨x, hyW.1, Finset.univ.image bσ, fun b => ⟨fun hb => ?_, fun hb => ?_⟩, ?_, ?_⟩
  · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨hval σ, hbmem σ⟩
  · -- every preimage comes from an automorphism
    have ht : Fin.tail b.1 = 0 := htail b (by rw [hb.1, forgetClass_extraMarkClass hC h])
    have hp2 : (markPoint d ρ b).2 = 0 := by
      show (ρ : ℂ) • Fin.tail b.1 = 0
      rw [ht, smul_zero]
    have hproj : B.proj (Ψ.symm (markPoint d ρ b)) = ((ballCentre d : BallBase d) : Fin d → ℂ) := by
      rw [← hΨ.snd _ (Ψ.map_target (hu b)), Ψ.right_inv (hu b), hp2]
    obtain ⟨y', hy'⟩ := (B.isFibre_incl (ballCentre d)).2.2.2.1.superset hproj
    have hxy' : extraMarkClass C y' = x := by
      rw [← B.extraMarkMap_incl, hy']
      exact hb.1
    obtain ⟨D, hD0, hD, hxD⟩ := exists_presented_extraMark hC (hnm 1) h
    rw [hyx 1] at hxD
    have hy'm : y' ∉ range C.mark := by
      rintro ⟨j, rfl⟩
      rw [extraMarkClass_mark C j q, hxD] at hxy'
      exact nodes_ne_zero_of_mk_eq_moduliSection hxy'.symm hD0
    obtain ⟨D', -, hD', hxD'⟩ := exists_presented_extraMark hC hy'm h
    have hP := hD'.of_mk_eq ((hxD'.symm.trans hxy').trans hxD)
    obtain ⟨f, -, hf⟩ := hD
    obtain ⟨f', -, hf'⟩ := hP
    have hiso : IsNodalIso C C (biholTrans f (biholSymm f')) := by
      refine ⟨by simp [nodePairs_eq_empty hC], fun j => ?_⟩
      have := (hf j.castSucc).symm.trans (hf' j.castSucc)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
      show C.mark j = f'.toEquiv.symm (f.toEquiv (C.mark j))
      rw [this, Equiv.symm_apply_apply]
    have hlast := (hf (Fin.last (m + 1))).symm.trans (hf' (Fin.last (m + 1)))
    rw [Fin.snoc_last, Fin.snoc_last] at hlast
    obtain ⟨τ, hτ⟩ : ∃ τ : automorphisms C, (τ : Equiv.Perm C.carrier) y = y' := by
      refine ⟨⟨_, mem_automorphisms.2 ⟨_, (he 1).trans hiso, rfl⟩⟩, ?_⟩
      show f'.toEquiv.symm (f.toEquiv ((e 1).toEquiv y)) = y'
      rw [hlast, Equiv.symm_apply_apply]
    refine Finset.mem_image.2 ⟨τ, Finset.mem_univ _, Subtype.ext ?_⟩
    have h1 : markPoint d ρ (bσ τ) = markPoint d ρ b := by
      refine Ψ.symm.injOn (hu _) (hu b) ?_
      rw [hpt, hσe, hτ, hy']
    refine funext fun j => Fin.cases ?_ (fun j => ?_) j
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (congrArg Prod.fst h1)
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (congrFun (congrArg Prod.snd h1) j)
  · rw [hweight1, mul_one, Finset.card_image_of_injective _ hbinj, Finset.card_univ,
      ← Nat.card_eq_fintype_card, automorphismCount_eq_card hC]
  -- the sheets
  intro b hb
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨r, hr, hsubr, P, Φ, η, hP, hP0, hη, hΦmem, hΦ0, hΦsnd, hΦd, -, -, hPc⟩ :=
    exists_isLocalFamily_extraMark h hd B hφ (hnm σ) (hfix · · _ (hyF σ))
  obtain ⟨U, f, hUb, hU, hU0, hf, hfs, hfe⟩ := hlift _ _ hP
  have hcentre : StableNodalCurve.Moduli.mk (P.curve ⟨0, mem_ball_self one_pos⟩) = x := by
    rw [← hyx σ, mk_eq_mk_iff.2 hP0]
    refine (extraMarkClass_eq_mk ?_).symm
    have := isPresented_self (extraMark C hC _ (hnm σ))
    rwa [nodePairs_eq_empty (show (extraMark C hC _ (hnm σ)).nodes = 0 from hC)] at this
  rw [hcentre] at hfs hfe
  set κ : (Fin (d + 1) → ℂ) → Fin (d + 1) → ℂ := fun v =>
    appendEquiv d 1 ((r : ℂ)⁻¹ • (markPoint d ρ v).2,
      fun _ => (η : ℂ)⁻¹ * (Φ (Ψ.symm (markPoint d ρ v))).1)
  set V₀ := ball (0 : Fin (d + 1) → ℂ) 1 ∩
    (fun v => Ψ.symm (markPoint d ρ v)) ⁻¹' Φ.source with hV₀
  have hsymm : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (fun v => Ψ.symm (markPoint d ρ v)) (ball 0 1) :=
    hΨ.mdifferentiableOn_symm.comp
      ((differentiable_markPoint d ρ).mdifferentiable.mdifferentiableOn) fun v hv => hu ⟨v, hv⟩
  have hV₀o : IsOpen V₀ := hsymm.continuousOn.isOpen_inter_preimage isOpen_ball Φ.open_source
  have hκd : DifferentiableOn ℂ κ V₀ := by
    refine (appendEquiv d 1).differentiable.comp_differentiableOn
      (DifferentiableOn.prodMk ?_ (differentiableOn_pi.2 fun _ => DifferentiableOn.const_mul ?_ _))
    · exact fun v _ => ((differentiable_snd.comp (differentiable_markPoint d ρ)).differentiableAt
        (x := v) |>.const_smul ((r : ℂ)⁻¹)).differentiableWithinAt
    · exact differentiableOn_fst.comp (mdifferentiableOn_iff_differentiableOn.1
        (hΦd.comp (hsymm.mono inter_subset_left) fun v hv => hv.2)) (mapsTo_univ _ _)
  set V := V₀ ∩ κ ⁻¹' U
  have hV : IsOpen V := hκd.continuousOn.isOpen_inter_preimage hV₀o hU
  have hκb : κ (bσ σ) = 0 := by
    have h2 : (markPoint d ρ (bσ σ)).2 = 0 := by
      show (ρ : ℂ) • Fin.tail (Fin.cons (w σ / ρ) 0 : Fin (d + 1) → ℂ) = 0
      rw [Fin.tail_cons, smul_zero]
    simp only [κ, hpt, hΦ0, h2, smul_zero, mul_zero]
    exact map_zero _
  have hkey : ∀ v (hv : v ∈ V), markBall B Ψ ρ ⟨v, hv.1.1⟩ =
      StableNodalCurve.Moduli.mk (P.curve ⟨κ v, hUb hv.2⟩) := by
    intro v hv
    obtain ⟨z, hz, hPz, hzi⟩ := hPc ⟨κ v, hUb hv.2⟩
    set pt := Ψ.symm (markPoint d ρ v)
    have hco : Φ.symm ((η : ℂ) * (baseSnd ⟨κ v, hUb hv.2⟩ : Fin 1 → ℂ) 0,
        (r : ℂ) • (baseFst ⟨κ v, hUb hv.2⟩ : Fin d → ℂ)) = pt := by
      have hptm : pt ∈ Φ.source := hv.1.2
      rw [← Φ.left_inv hptm]
      refine congrArg Φ.symm (Prod.ext ?_ ?_)
      · show (η : ℂ) * κ v (Fin.natAdd d 0) = _
        simp [κ, pt, appendEquiv_apply, hη.ne']
      · rw [hΦsnd _ hptm, ← hΨ.snd _ (Ψ.map_target (hu ⟨v, hv.1.1⟩)), Ψ.right_inv (hu ⟨v, hv.1.1⟩)]
        funext j
        show (r : ℂ) * κ v (Fin.castAdd 1 j) = _
        simp [κ, appendEquiv_apply, hr.ne']
    rw [markBall, hPz, show Ψ.symm (markPoint d ρ v) = _ from hco.symm, ← hzi,
      B.extraMarkMap_incl]
    refine extraMarkClass_eq_mk ?_
    have := isPresented_self (extraMark _ (B.nodes_eq _) z hz)
    rwa [nodePairs_eq_empty (show (extraMark _ (B.nodes_eq _) z hz).nodes = 0 from B.nodes_eq _)]
      at this
  have hVb : V ⊆ ball 0 1 := fun v hv => hv.1.1
  have hκinj : InjOn κ V := fun v hv v' hv' hvv' => by
    have h1 := (appendEquiv d 1).injective hvv'
    rw [Prod.mk.injEq] at h1
    have hfst : (Φ (Ψ.symm (markPoint d ρ v))).1 = (Φ (Ψ.symm (markPoint d ρ v'))).1 :=
      mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 hη.ne')) (congrFun h1.2 0)
    have hsnd : (markPoint d ρ v).2 = (markPoint d ρ v').2 :=
      smul_right_injective _ (inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')) h1.1
    have hm : markPoint d ρ v = markPoint d ρ v' := by
      refine Ψ.symm.injOn (hu ⟨v, hv.1.1⟩) (hu ⟨v', hv'.1.1⟩) (Φ.injOn hv.1.2 hv'.1.2
        (Prod.ext hfst ?_))
      rw [hΦsnd _ hv.1.2, hΦsnd _ hv'.1.2, ← hΨ.snd _ (Ψ.map_target (hu ⟨v, hv.1.1⟩)),
        ← hΨ.snd _ (Ψ.map_target (hu ⟨v', hv'.1.1⟩)), Ψ.right_inv (hu ⟨v, hv.1.1⟩),
        Ψ.right_inv (hu ⟨v', hv'.1.1⟩), hsnd]
    refine funext fun j => Fin.cases ?_ (fun j => ?_) j
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (congrArg Prod.fst hm)
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (congrFun (congrArg Prod.snd hm) j)
  refine ⟨V, hVb, hV, ⟨⟨(bσ σ).2, by
      show Ψ.symm (markPoint d ρ (bσ σ)) ∈ Φ.source
      rw [hpt]; exact hΦmem⟩, by rw [mem_preimage, hκb]; exact hU0⟩, ?_,
    f ∘ κ, hf.comp (hκd.mono inter_subset_left) fun v hv => hv.2, fun v hv => hfs hv.2,
    fun v hv => (hfe _ hv.2).trans (hkey v hv).symm⟩
  have hκemb : IsOpenEmbedding fun v : V => (⟨κ v, hUb v.2.2⟩ : BallBase (d + 1)) :=
    .of_continuous_injective_isOpenMap
      ((hκd.continuousOn.comp_continuous continuous_subtype_val fun v => v.2.1).subtype_mk _)
      (fun v v' hvv' => Subtype.ext (hκinj v.2 v'.2 (congrArg Subtype.val hvv'))) fun S hS' => by
        rw [isOpen_ball.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image,
          ← image_image κ Subtype.val]
        exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
          (hV.isOpenMap_subtype_val S hS')
          ((hκd.continuousOn.mono inter_subset_left).mono (Subtype.coe_image_subset _ _))
          (hκinj.mono (Subtype.coe_image_subset _ _))
  exact (funext fun v : V => (hkey v v.2).symm : (fun v : V =>
    StableNodalCurve.Moduli.mk (P.curve ⟨κ v, hUb v.2.2⟩)) = _) ▸ hP.1.comp hκemb

end StableMappingClass.Recon
