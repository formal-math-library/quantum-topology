/-
Smooth surfaces that cannot be compressed, and fundamental groups.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.CylinderChart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideDisc

/-!
# Smooth surfaces that cannot be compressed

A smooth two-sided surface in a compact 3-manifold that is not injective on fundamental groups has a
smooth compressing disc with a product neighbourhood.

## Main result

* `Published3.Links.CompressibleSurface.isCompressibleSurface_of_not_isPi1Injective`
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CompressibleSurface

/-- A smooth change of coordinates that maps the cylinder of radius two and height one into a thin
neighbourhood of the round disc, keeps the unit circle and maps no other point to the cylinder
over it. -/
theorem exists_cylinderScale {a : ℝ} (ha : 0 < a) :
    ∃ R : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) (ℂ × ℝ),
      R.source = ball 0 2 ×ˢ Ioo (-1) 1 ∧ ContDiffOn ℝ ∞ R R.source ∧
      ContDiffOn ℝ ∞ R.symm R.target ∧ MapsTo R R.source (ball 0 (1 + a) ×ˢ Ioo (-a) a) ∧
      (∀ p, ‖(R p).1‖ = 1 ↔ ‖p.1‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
        R (x, 0) = (Complex.orthonormalBasisOneI.repr.symm x, 0) := by
  set L := Complex.orthonormalBasisOneI.repr.symm
  set k : ℝ := (√((1 + a) ^ 2 - 1))⁻¹
  have hk0 : 0 < (1 + a) ^ 2 - 1 := by nlinarith
  have hk : 0 < k := inv_pos.2 (Real.sqrt_pos.2 hk0)
  have hkk : ((1 + a) ^ 2 - 1) * k ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hk0.le, mul_inv_cancel₀ hk0.ne']
  set b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 (1 + a)
  have hb : ∀ y, b y = ((1 + a) * (√(1 + ‖y‖ ^ 2))⁻¹) • y := fun y => by
    simp only [b, OpenPartialHomeomorph.univBall, dif_pos (show (0 : ℝ) < 1 + a by linarith)]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.trans',
      OpenPartialHomeomorph.univUnitBall, mul_assoc]
  let s : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₜ (ℂ × ℝ) :=
    (L.toHomeomorph.trans (Homeomorph.smulOfNeZero k hk.ne')).prodCongr
      (Homeomorph.smulOfNeZero a ha.ne')
  let R₀ := s.toOpenPartialHomeomorph.trans (b.prod (OpenPartialHomeomorph.refl ℝ))
  have hR : ∀ p, R₀ p = (b (k • L p.1), a * p.2) := fun p => rfl
  have hn : ∀ x : EuclideanSpace ℝ (Fin 2), ‖k • L x‖ = k * ‖x‖ := fun x => by
    rw [norm_smul, L.norm_map, Real.norm_of_nonneg hk.le]
  have hscale : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖b (k • L x)‖ = (1 + a) * (k * ‖x‖) / √(1 + (k * ‖x‖) ^ 2) := fun x => by
    rw [hb, norm_smul, hn, Real.norm_of_nonneg (by positivity)]
    ring
  have hroot : √(1 + (k * 1) ^ 2) = (1 + a) * (k * 1) := by
    rw [← Real.sqrt_sq (show 0 ≤ (1 + a) * (k * 1) by positivity)]
    congr 1
    linear_combination -hkk
  refine ⟨R₀.restrOpen (ball 0 2 ×ˢ Ioo (-1) 1) (isOpen_ball.prod isOpen_Ioo), ?_, ?_, ?_,
    fun p hp => ?_, fun p => ?_, fun x hx => ?_⟩
  · simp [R₀, b, OpenPartialHomeomorph.univBall_source]
  · have hbs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
    change ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (b (k • L q.1), a • q.2)) _
    exact ((hbs.comp ((L.contDiff.comp contDiff_fst).const_smul k)).prodMk
      (contDiff_snd.const_smul a)).contDiffOn
  · have hbs : ContDiffOn ℝ ∞ b.symm (ball 0 (1 + a)) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm
    change ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => (L.symm (k⁻¹ • b.symm q.1), a⁻¹ • q.2)) _
    refine (L.symm.contDiff.comp_contDiffOn ((hbs.comp contDiff_fst.contDiffOn
      fun q hq => ?_).const_smul _)).prodMk (contDiff_snd.const_smul _).contDiffOn
    have := hq.1.1.1
    rwa [OpenPartialHomeomorph.univBall_target _ (by linarith)] at this
  · obtain ⟨h1, h2⟩ : p.2 ∈ Ioo (-1 : ℝ) 1 := hp.2.2
    refine ⟨OpenPartialHomeomorph.univBall_target (0 : ℂ) (show (0 : ℝ) < 1 + a by linarith) ▸
      b.map_source (by simp [b, OpenPartialHomeomorph.univBall_source]), ?_⟩
    change a * p.2 ∈ Ioo (-a) a
    constructor <;> nlinarith
  · change ‖b (k • L p.1)‖ = 1 ↔ _
    rw [hscale, div_eq_one_iff_eq (by positivity)]
    refine ⟨fun h => ?_, fun h => by rw [h, hroot]⟩
    have h1 := congrArg (· ^ 2) h
    simp only [Real.sq_sqrt (show 0 ≤ 1 + (k * ‖p.1‖) ^ 2 by positivity)] at h1
    have h2 : ‖p.1‖ ^ 2 = 1 := by linear_combination h1 - ‖p.1‖ ^ 2 * hkk
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · change (b (k • L x), a * 0) = _
    rw [mul_zero, hb, hn, hx, smul_smul, hroot]
    congr 1
    convert one_smul ℝ (L x) using 2
    field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- **Smooth compressing discs.**  A smooth two-sided surface in a compact 3-manifold that is not
injective on fundamental groups can be compressed along a smooth disc in the interior that has a
product neighbourhood. -/
theorem isCompressibleSurface_of_not_isPi1Injective (hS : IsSmoothTwoSidedSurface S)
    (hinj : ¬ IsPi1Injective S) : IsCompressibleSurface S := by
  obtain ⟨N, _, _, _, _, ι, W, H, F, hι, he, hrange, hW, hH, hzero, hreg, hF, hFW, γ, hγ, hγn⟩ :=
    hS.exists_sideDisc_boundaryless hinj
  obtain ⟨e, c, hes, hes', hsrc, heW, hcyl, hrim, hcn⟩ :=
    CylinderChart.exists_cylinderChart hW hH hreg hF hFW γ hγ hγn
  obtain ⟨a, ha, hbox⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open e.open_source hsrc
  obtain ⟨R, hRs, hR, hR', hRbox, hRn, hRu⟩ := exists_cylinderScale ha
  have hRe : MapsTo R R.source e.source := fun p hp => hbox (by
    obtain ⟨h1, h2⟩ := hRbox hp
    rw [add_comm, ← thickening_closedBall ha zero_le_one, mem_thickening_iff] at h1
    obtain ⟨z, hz, hzp⟩ := h1
    exact mem_thickening_iff.2 ⟨(z, 0), ⟨hz, rfl⟩, max_lt hzp (by
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.2 h2)⟩)
  have : Nonempty N := ⟨F 0⟩
  let i := he.toOpenPartialHomeomorph ι
  have hi : ∀ y, i.symm (ι y) = y := fun y => i.left_inv (x := y) trivial
  have hiS : ∀ y, ι y ∈ S ↔ y ∈ W ∧ H y = 0 := fun y => (Set.ext_iff.1 hzero y).symm
  have hE : (R.trans (e.trans i)).source = R.source := by
    ext p
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨fun h => h.1, fun h => ⟨h, hRe h, trivial⟩⟩
  have hmem : ∀ y ∈ (R.trans (e.trans i)).target, ∃ p ∈ R.source, ι (e (R p)) = y := fun y hy =>
    ⟨_, hE ▸ (R.trans (e.trans i)).map_target hy, (R.trans (e.trans i)).right_inv hy⟩
  refine Or.inl ⟨R.trans (e.trans i), hE.trans hRs, fun y hy => ?_, ?_, ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := hmem y hy
    exact hrange ▸ mem_range_self _
  · rw [hE]
    exact hι.contMDiff.comp_contMDiffOn (hes.comp hR.contMDiffOn hRe)
  · have hinv : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ i.symm (range ι) := by
      rintro _ ⟨y, rfl⟩
      refine ((hι _).contMDiffAt_of_comp_o (i.continuousAt_symm (i.map_source (x := y) trivial))
        (contMDiffAt_id.congr_of_eventuallyEq ?_)).contMDiffWithinAt
      filter_upwards [he.isOpen_range.mem_nhds ⟨y, rfl⟩]
      rintro _ ⟨z, rfl⟩
      exact congrArg ι (hi z)
    refine hR'.contMDiffOn.comp (hes'.comp (hinv.mono fun y hy => ?_) fun y hy => ?_) fun y hy => ?_
    · obtain ⟨p, -, rfl⟩ := hmem y hy
      exact mem_range_self _
    · obtain ⟨p, hp, rfl⟩ := hmem y hy
      change i.symm (ι (e (R p))) ∈ e.target
      rw [hi]
      exact e.map_source (hRe hp)
    · obtain ⟨p, hp, rfl⟩ := hmem y hy
      change e.symm (i.symm (ι (e (R p)))) ∈ R.target
      rw [hi, e.left_inv (hRe hp)]
      exact R.map_source hp
  · have hp' := hRe (hE ▸ hp)
    change ι (e (R p)) ∈ S ↔ _
    rw [hiS, ← hRn, ← hcyl _ hp']
    exact and_iff_right (heW (e.map_source hp'))
  -- the rim is essential in the interior part of the surface
  let L := Complex.orthonormalBasisOneI.repr
  let θ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun u => ⟨L u, mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe u))⟩,
      (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let θ' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun p => ⟨L.symm p, mem_sphere_zero_iff_norm.2
      ((L.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 p.2))⟩,
      (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hθ : ∀ u, θ' (θ u) = u := fun u => Subtype.ext (L.symm_apply_apply _)
  let m : C({x // x ∈ W ∧ H x = 0}, ↥(S ∩ (𝓡∂ 3).interior M)) :=
    ⟨fun x => ⟨ι x, (hiS _).2 x.2, hrange ▸ mem_range_self _⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hback : ∀ x : ↥(S ∩ (𝓡∂ 3).interior M), ι (i.symm x) = x := fun x => by
    obtain ⟨y, hy⟩ := hrange.superset x.2.2
    rw [← hy, hi]
  let m' : C(↥(S ∩ (𝓡∂ 3).interior M), {x // x ∈ W ∧ H x = 0}) :=
    ⟨fun x => ⟨i.symm x, (hiS _).1 (by rw [hback]; exact x.2.1)⟩,
      (he.isInducing.continuous_iff.2 (by
        rw [show ι ∘ (fun x : ↥(S ∩ (𝓡∂ 3).interior M) => i.symm x) = Subtype.val from
          funext hback]
        exact continuous_subtype_val)).subtype_mk _⟩
  have hess : ¬ ((m.comp c).comp θ').Nullhomotopic := fun hn => hcn (by
    convert (hn.comp_left θ).comp_right m' using 1
    ext u
    change (c u : N) = i.symm (ι (c (θ' (θ u))))
    rw [hθ, hi])
  convert hS.not_boundsDiscIn_of_not_nullhomotopic _ hess using 2
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, rfl : t = 0⟩, rfl⟩
    obtain ⟨u, hu⟩ := hrim.superset ⟨L.symm x, mem_sphere_zero_iff_norm.2
      ((L.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 hx)), rfl⟩
    refine ⟨θ u, ?_⟩
    change ι (c (θ' (θ u))) = ι (e (R (x, 0)))
    rw [hθ, hRu x (mem_sphere_zero_iff_norm.1 hx)]
    exact congrArg ι hu
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hrim.subset ⟨θ' z, rfl⟩
    have hLw : ‖L w‖ = 1 := (L.norm_map _).trans (mem_sphere_zero_iff_norm.1 hw)
    refine ⟨(L w, 0), ⟨mem_sphere_zero_iff_norm.2 hLw, rfl⟩, ?_⟩
    change ι (e (R (L w, 0))) = ι (c (θ' z))
    rw [hRu _ hLw]
    exact congrArg ι ((congrArg (fun v => e (v, 0)) (L.symm_apply_apply w)).trans hwz)

end Published3.Links.CompressibleSurface
