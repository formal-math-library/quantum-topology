import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.SectionCovering
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# Pieces with a sphere in the edge are balls

A sphere component of the edge of a compact side in which spheres bound balls is moved a little
into the side and bounds a ball there. The ball and the shell between the two spheres are open and
closed in the side, and squeezing the shell into the ball makes the piece a ball.

## Main results

* `Canon.Chartwise.IsCompactSide.nonempty_homeomorph_closedBall`
* `Canon.Chartwise.IsCompactSide.isBallExhausted_of_sphere_mem_edge`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {x₀ : N}

/-- A component of a compact side in which spheres bound balls is a ball if one of the components
of its edge is a sphere. -/
theorem IsCompactSide.nonempty_homeomorph_closedBall (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hx₀ : h x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | h x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Nonempty (connectedComponentIn {x | 0 ≤ h x} x₀ ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  obtain ⟨a, c, ha, hc, hct, hc0⟩ := hh.exists_slab
  obtain ⟨δ, hδ, hside⟩ := hh.exists_pos_sub isOpen_univ (subset_univ _)
  obtain ⟨t₀, ht₀, ht₀', ht₀δ⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ a * t₀ ≤ δ :=
    ⟨min (1 / 2) (δ / a), lt_min one_half_pos (div_pos hδ ha),
      (min_le_left _ _).trans_lt one_half_lt_one,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')⟩
  -- the sphere and its part of the slab
  have hM := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hh.isCompact_zeros
  have := hM.locallyPathConnectedSpace
  have : CompactSpace {x | h x = 0} := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  set Z : Set {x | h x = 0} := connectedComponent ⟨x₀, hx₀⟩
  have hZo : IsOpen Z := isOpen_connectedComponent
  have hZc : IsCompact Z := isClosed_connectedComponent.isCompact
  let q₀ : Ioo (-1 : ℝ) 1 := ⟨t₀, by linarith, ht₀'⟩
  set slabPart : Set ℝ → Set N := fun s => c '' (Z ×ˢ (Subtype.val ⁻¹' s))
  have hspc : ∀ {s : Set ℝ}, IsCompact s → s ⊆ Ioo (-1 : ℝ) 1 → IsCompact (slabPart s) :=
    fun hs hsub => (hZc.prod (IsInducing.subtypeVal.isCompact_preimage' hs
      (by rwa [Subtype.range_coe]))).image hc.continuous
  have hspp : ∀ {s : Set ℝ}, s.OrdConnected → s ⊆ Ioo (-1 : ℝ) 1 → IsPreconnected (slabPart s) :=
    fun hs hsub => ((isConnected_connectedComponent (x := (⟨x₀, hx₀⟩ : {x | h x = 0}))
      ).isPreconnected.prod (IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
        exact isPreconnected_iff_ordConnected.2 hs))).image _ hc.continuous.continuousOn
  set U := slabPart univ
  have hU : IsOpen U := hc.isOpenMap _ (hZo.prod (by simp))
  -- the sphere moved into the side bounds a ball
  have hlev : IsCompactSide fun x => h x - a * t₀ := (hside _ (by positivity) ht₀δ).1
  have hZ₁ : {y | y ∈ U ∧ h y - a * t₀ = 0} = range fun s : Z => c (s, q₀) := by
    ext y
    constructor
    · rintro ⟨⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, hy⟩
      rw [hct, sub_eq_zero] at hy
      exact ⟨⟨s, hs⟩, by rw [show q₀ = t from Subtype.ext (mul_left_cancel₀ ha.ne' hy).symm]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨mem_image_of_mem _ ⟨s.2, trivial⟩, by rw [hct]; exact sub_self _⟩
  obtain ⟨Φ, -, -, hΦt, hΦS, hΦB⟩ := hb U (fun x => h x - a * t₀) hU
    (hlev.contMDiff.contMDiffOn) (fun x _ => hlev.regular x)
    (fun y hy => by
      have : h y = a * t₀ := sub_eq_zero.1 hy.2
      show 0 < h y
      rw [this]; positivity)
    (by
      obtain ⟨ψ⟩ := hsph
      refine ⟨(Homeomorph.setCongr hZ₁).trans ((IsEmbedding.toHomeomorph ?_).symm.trans
        (((IsEmbedding.subtypeVal.homeomorphImage Z).trans (Homeomorph.setCongr ?_)).trans ψ))⟩
      · exact hc.isEmbedding.comp ((isEmbedding_prodMkLeft q₀).comp IsEmbedding.subtypeVal)
      · exact (connectedComponentIn_eq_image (show x₀ ∈ {x | h x = 0} from hx₀)).symm)
  set B := Φ.symm '' closedBall 0 1
  set Bo := Φ.symm '' ball 0 1
  have hsrc : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ Φ.target := fun s => hΦt ▸ subset_univ s
  have hBc : IsCompact B :=
    (isCompact_closedBall _ _).image_of_continuousOn (Φ.continuousOn_symm.mono (hsrc _))
  have hBo : IsOpen Bo := Φ.symm.isOpen_image_of_subset_source isOpen_ball (hsrc _)
  have hBsplit : ∀ y ∈ B, y ∈ Bo ∨ y ∈ slabPart {t₀} := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← ball_union_sphere] at hp
    rcases hp with hp | hp
    · exact Or.inl (mem_image_of_mem _ hp)
    · obtain ⟨s, hs⟩ := hZ₁.subset (hΦS.superset (mem_image_of_mem _ hp))
      exact Or.inr ⟨(s, q₀), ⟨s.2, rfl⟩, hs⟩
  have hmemS : ∀ s ∈ Z, c (s, q₀) ∈ Φ.symm '' sphere 0 1 := fun s hs =>
    hΦS.subset (hZ₁.superset ⟨⟨s, hs⟩, rfl⟩)
  have hoff : ∀ {s : Set ℝ}, t₀ ∉ s → Disjoint (slabPart s) (Φ.symm '' sphere 0 1) := fun hs => by
    rw [← hΦS, hZ₁]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨s', he⟩
    exact hs (show t₀ ∈ _ by
      rw [show t₀ = (p.2 : ℝ) from congrArg (fun q => (q.2 : ℝ)) (hc.injective he)]
      exact hp.2)
  have hxZ : (⟨x₀, hx₀⟩ : {x | h x = 0}) ∈ Z := mem_connectedComponent
  -- below the sphere the slab is outside the ball, above it inside
  have hL : slabPart (Ioo (-1) t₀) ⊆ Bᶜ := by
    rcases subset_ball_or_compl_closedBall hΦt (hspp ordConnected_Ioo (Ioo_subset_Ioo le_rfl
      ht₀'.le)) (hoff (fun ht => lt_irrefl _ ht.2)) with hs | hs
    · have hmem : x₀ ∈ slabPart (Ioo (-1) t₀) :=
        ⟨(⟨x₀, hx₀⟩, ⟨0, by simp⟩), ⟨hxZ, by simp [ht₀]⟩, hc0 _⟩
      exact absurd (hΦB (image_mono ball_subset_closedBall (hs hmem)))
        (show ¬ 0 < h x₀ by rw [hx₀]; exact lt_irrefl 0)
    · exact hs
  have hR : slabPart (Ioo t₀ 1) ⊆ Bo := by
    rcases subset_ball_or_compl_closedBall hΦt (hspp ordConnected_Ioo (Ioo_subset_Ioo
      (by linarith) le_rfl)) (hoff (fun ht => lt_irrefl _ ht.1)) with hs | hs
    · exact hs
    exfalso
    obtain ⟨p, hp, hpz⟩ := hmemS _ hxZ
    have hev : ∀ᶠ r in 𝓝 (1 : ℝ), Φ.symm (r • p) ∈ U := by
      have hcont : ContinuousAt (fun r : ℝ => Φ.symm (r • p)) 1 :=
        (Φ.continuousAt_symm (hsrc univ trivial)).comp (by fun_prop : Continuous
          fun r : ℝ => r • p).continuousAt
      refine hcont.preimage_mem_nhds (hU.mem_nhds ?_)
      rw [one_smul, hpz]
      exact mem_image_of_mem _ ⟨hxZ, trivial⟩
    obtain ⟨r, hrU, hr⟩ := (((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists : ∃ r, Φ.symm (r • p) ∈ U ∧ r ∈ Ioo (0 : ℝ) 1)
    have hball : r • p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hp, mul_one,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    obtain ⟨⟨s, t⟩, ⟨hsZ, -⟩, he⟩ := hrU
    rcases lt_trichotomy (t : ℝ) t₀ with htt | htt | htt
    · exact hL ⟨(s, t), ⟨hsZ, t.2.1, htt⟩, rfl⟩
        (he ▸ image_mono ball_subset_closedBall (mem_image_of_mem _ hball))
    · obtain ⟨w, hw, hwe⟩ := hmemS s hsZ
      rw [show q₀ = t from Subtype.ext htt.symm, he] at hwe
      have := Φ.symm.injOn (hsrc univ trivial) (hsrc univ trivial) hwe
      exact (mem_ball_zero_iff.1 hball).ne (mem_sphere_zero_iff_norm.1 (this ▸ hw))
    · exact hs ⟨(s, t), ⟨hsZ, htt, t.2.2⟩, rfl⟩
        (he ▸ image_mono ball_subset_closedBall (mem_image_of_mem _ hball))
  -- the shell and the ball make up the component
  set X := slabPart (Icc 0 t₀) ∪ B
  have hIcc : ∀ {t : ℝ}, t < 1 → Icc (0 : ℝ) t ⊆ Ioo (-1) 1 := fun ht s hs =>
    ⟨by linarith [hs.1], hs.2.trans_lt ht⟩
  have hXc : IsCompact X := (hspc isCompact_Icc (hIcc ht₀')).union hBc
  have hXnn : X ⊆ {x | 0 ≤ h x} := by
    rintro y (⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ | hy)
    · show 0 ≤ h (c (s, t))
      rw [hct]
      exact mul_nonneg ha.le ht.1
    · have hpos : 0 < h y := hΦB hy
      exact hpos.le
  have hxX : x₀ ∈ X :=
    Or.inl ⟨(⟨x₀, hx₀⟩, ⟨0, by simp⟩), ⟨hxZ, by simp [ht₀.le]⟩, hc0 _⟩
  have hP : connectedComponentIn {x | 0 ≤ h x} x₀ = X := by
    refine Subset.antisymm ?_ (IsPreconnected.subset_connectedComponentIn ?_ hxX hXnn)
    · have hopen : {x | 0 ≤ h x} ∩ (U ∪ Bo) ⊆ X := by
        rintro y ⟨hy, hyU | hyB⟩
        · obtain ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ := hyU
          have ht : (0 : ℝ) ≤ t := nonneg_of_mul_nonneg_right (hct s t ▸ hy) ha
          rcases le_or_gt (t : ℝ) t₀ with htt | htt
          · exact Or.inl ⟨(s, t), ⟨hs, ht, htt⟩, rfl⟩
          · exact Or.inr (image_mono ball_subset_closedBall
              (hR ⟨(s, t), ⟨hs, htt, t.2.2⟩, rfl⟩))
        · exact Or.inr (image_mono ball_subset_closedBall hyB)
      rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn
        (U ∪ Bo) Xᶜ (hU.union hBo) hXc.isClosed.isOpen_compl
        (fun y hy => or_iff_not_imp_right.2 fun hyX => by
          rcases not_not.1 hyX with hy' | hy'
          · exact Or.inl (image_mono (prod_mono subset_rfl (preimage_mono (subset_univ _))) hy')
          · exact (hBsplit y hy').elim Or.inr fun h' =>
              Or.inl (image_mono (prod_mono subset_rfl (preimage_mono (subset_univ _))) h'))
        (eq_empty_of_forall_notMem fun y hy => hy.2.2
          (hopen ⟨connectedComponentIn_subset _ _ hy.1, hy.2.1⟩)) with h' | h'
      · exact fun y hy => hopen ⟨connectedComponentIn_subset _ _ hy, h' hy⟩
      · exact absurd hxX (h' (mem_connectedComponentIn (hXnn hxX)))
    · refine IsPreconnected.union' ⟨c (⟨x₀, hx₀⟩, q₀),
        ⟨(⟨x₀, hx₀⟩, q₀), ⟨hxZ, show t₀ ∈ Icc 0 t₀ from right_mem_Icc.2 ht₀.le⟩, rfl⟩,
        image_mono sphere_subset_closedBall (hmemS _ hxZ)⟩
        (hspp ordConnected_Icc (hIcc ht₀')) ?_
      exact ((convex_closedBall _ _).isPreconnected.image _ (Φ.continuousOn_symm.mono (hsrc _)))
  -- squeeze the shell into the ball
  obtain ⟨t₁, ht₀₁, ht₁⟩ : ∃ t₁, t₀ < t₁ ∧ t₁ < 1 :=
    ⟨(t₀ + 1) / 2, by linarith, by linarith⟩
  have ht₁0 : 0 < t₁ := ht₀.trans ht₀₁
  set k := (t₁ - t₀) / t₁ with hkdef
  have hk : 0 < k := div_pos (sub_pos.2 ht₀₁) ht₁0
  have hk₁ : t₀ + k * t₁ = t₁ := by rw [hkdef, div_mul_cancel₀ _ ht₁0.ne']; ring
  have hφmem : ∀ t : Ioo (-1 : ℝ) 1, max (t : ℝ) (t₀ + k * t) ∈ Ioo (-1 : ℝ) 1 := fun t => by
    refine ⟨t.2.1.trans_le (le_max_left _ _), max_lt t.2.2 ?_⟩
    rcases le_or_gt (t : ℝ) t₁ with h' | h'
    · linarith [mul_le_mul_of_nonneg_left h' hk.le]
    · have hk' : k < 1 := by
        rw [hkdef, div_lt_one ht₁0]
        linarith
      nlinarith [t.2.2]
  let φ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t => ⟨_, hφmem t⟩
  have hφc : Continuous φ := by fun_prop
  have hφlt : ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) ≤ t₁ → (φ t : ℝ) = t₀ + k * t := fun t ht => by
    refine max_eq_right ?_
    have hk' : k ≤ 1 := by
      rw [hkdef, div_le_one ht₁0]
      linarith
    nlinarith
  let Ψ : N → N := Function.extend c (fun p => if p.1 ∈ Z then c (p.1, φ p.2) else c p) id
  have hΨc : ∀ s t, s ∈ Z → Ψ (c (s, t)) = c (s, φ t) := fun s t hs =>
    (hc.injective.extend_apply _ _ _).trans (if_pos hs)
  have hΨid : ∀ y, y ∉ slabPart (Iio t₁) → Ψ y = y := fun y hy => by
    by_cases hyr : ∃ p, c p = y
    · obtain ⟨⟨s, t⟩, rfl⟩ := hyr
      by_cases hs : s ∈ Z
      · have ht : t₁ ≤ (t : ℝ) := not_lt.1 fun ht => hy ⟨(s, t), ⟨hs, ht⟩, rfl⟩
        rw [hΨc s t hs, show φ t = t from Subtype.ext (max_eq_left ?_)]
        have hk' : k ≤ 1 := by
          rw [hkdef, div_le_one ht₁0]
          linarith
        nlinarith
      · exact (hc.injective.extend_apply _ _ _).trans (if_neg hs)
    · exact extend_apply' _ _ _ hyr
  set A := slabPart (Icc 0 t₁)
  set R := X \ slabPart (Iio t₁)
  have hXA : ∀ y ∈ X, y ∈ slabPart (Iio t₁) → y ∈ A := by
    rintro _ hy ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨(s, t), ⟨hs, nonneg_of_mul_nonneg_right (hct s t ▸ hXnn hy) ha, ht.le⟩, rfl⟩
  have hcover : X ⊆ A ∪ R := fun y hy =>
    (em (y ∈ slabPart (Iio t₁))).imp (hXA y hy) fun h' => ⟨hy, h'⟩
  have hΨcont : ContinuousOn Ψ X := by
    refine (ContinuousOn.union_of_isClosed ?_ ?_ (hspc isCompact_Icc (hIcc ht₁)).isClosed
      ?_).mono hcover
    · have hU' : ContinuousOn Ψ U := by
        have hcomp : Continuous fun p : {x | h x = 0} × Ioo (-1 : ℝ) 1 => c (p.1, φ p.2) :=
          hc.continuous.comp (by fun_prop)
        intro y hy
        obtain ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ := hy
        refine ContinuousAt.continuousWithinAt ?_
        rw [← hc.continuousAt_iff (g := Ψ)]
        refine hcomp.continuousAt.congr ?_
        filter_upwards [(hZo.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩] with p hp
        exact (hΨc p.1 p.2 hp.1).symm
      exact hU'.mono (image_mono (prod_mono subset_rfl (preimage_mono (subset_univ _))))
    · exact continuousOn_id.congr fun y hy => hΨid y hy.2
    · exact hXc.isClosed.sdiff (hc.isOpenMap _ (hZo.prod (isOpen_Iio.preimage (by fun_prop))))
  have hmaps : MapsTo Ψ X B := fun y hy => by
    by_cases hyl : y ∈ slabPart (Iio t₁)
    · obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hyl
      have ht0 : (0 : ℝ) ≤ t := nonneg_of_mul_nonneg_right (hct s t ▸ hXnn hy) ha
      rw [hΨc s t hs]
      have hval := hφlt t ht.le
      rcases ht0.eq_or_lt with h0 | h0
      · rw [show φ t = q₀ from Subtype.ext (by rw [hval, ← h0, mul_zero, add_zero])]
        exact image_mono sphere_subset_closedBall (hmemS s hs)
      · exact image_mono ball_subset_closedBall (hR ⟨(s, φ t), ⟨hs, by
          show (φ t : ℝ) ∈ Ioo t₀ 1
          exact ⟨by rw [hval]; linarith [mul_pos hk h0], (φ t).2.2⟩⟩, rfl⟩)
    · rw [hΨid y hyl]
      rcases hy with ⟨p, hp, rfl⟩ | hy
      · exact absurd ⟨p, ⟨hp.1, show (p.2 : ℝ) < t₁ from hp.2.2.trans_lt ht₀₁⟩, rfl⟩ hyl
      · exact hy
  have hΨlt : ∀ s (t : Ioo (-1 : ℝ) 1), s ∈ Z → (t : ℝ) < t₁ →
      Ψ (c (s, t)) ∈ slabPart (Iio t₁) := fun s t hs ht => by
    rw [hΨc s t hs]
    refine ⟨(s, φ t), ⟨hs, show (φ t : ℝ) < t₁ from ?_⟩, rfl⟩
    rw [hφlt t ht.le]
    linarith [mul_lt_mul_of_pos_left ht hk]
  have hinj : InjOn Ψ X := fun y hy z hz he => by
    by_cases hyl : y ∈ slabPart (Iio t₁) <;> by_cases hzl : z ∈ slabPart (Iio t₁)
    · obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hyl
      obtain ⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩ := hzl
      rw [hΨc s t hs, hΨc s' t' hs'] at he
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 (hc.injective he)
      have he₃ := congrArg Subtype.val he₂
      simp only [hφlt t ht.le, hφlt t' ht'.le] at he₃
      exact congrArg c (Prod.ext he₁ (Subtype.ext (mul_left_cancel₀ hk.ne' (add_left_cancel he₃))))
    · obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hyl
      exact absurd (hΨid z hzl ▸ he ▸ hΨlt s t hs ht) hzl
    · obtain ⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩ := hzl
      exact absurd (hΨid y hyl ▸ he.symm ▸ hΨlt s' t' hs' ht') hyl
    · rwa [hΨid y hyl, hΨid z hzl] at he
  have hsurj : SurjOn Ψ X B := fun y hy => by
    by_cases hyl : y ∈ slabPart (Iio t₁)
    · obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hyl
      have ht' : t₀ ≤ (t : ℝ) := not_lt.1 fun h' => hL ⟨(s, t), ⟨hs, t.2.1, h'⟩, rfl⟩ hy
      have hτ₀ : 0 ≤ ((t : ℝ) - t₀) / k := div_nonneg (sub_nonneg.2 ht') hk.le
      have hτ₁ : ((t : ℝ) - t₀) / k ≤ t₁ := by
        rw [div_le_iff₀ hk]
        have hlt : (t : ℝ) < t₁ := ht
        linarith
      let τ : Ioo (-1 : ℝ) 1 := ⟨_, by linarith, hτ₁.trans_lt ht₁⟩
      refine ⟨c (s, τ), ?_, ?_⟩
      · rcases le_or_gt (τ : ℝ) t₀ with h' | h'
        · exact Or.inl ⟨(s, τ), ⟨hs, hτ₀, h'⟩, rfl⟩
        · exact Or.inr (image_mono ball_subset_closedBall (hR ⟨(s, τ), ⟨hs, h', τ.2.2⟩, rfl⟩))
      · rw [hΨc s τ hs, show φ τ = t from Subtype.ext ?_]
        rw [hφlt τ hτ₁, show k * (τ : ℝ) = t - t₀ from mul_div_cancel₀ _ hk.ne']
        ring
    · exact ⟨y, Or.inr hy, hΨid y hyl⟩
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let eX : X ≃ₜ B := Continuous.homeoOfEquivCompactToT2
    (f := BijOn.equiv Ψ ⟨hmaps, hinj, hsurj⟩) (hΨcont.mapsToRestrict hmaps)
  let eB : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ B := Continuous.homeoOfEquivCompactToT2
    (f := BijOn.equiv Φ.symm ⟨mapsTo_image _ _, Φ.symm.injOn.mono (hsrc _), surjOn_image _ _⟩)
    ((Φ.continuousOn_symm.mono (hsrc _)).mapsToRestrict (mapsTo_image _ _))
  exact ⟨(Homeomorph.setCongr hP).trans (eX.trans eB.symm)⟩

/-- The universal covers of a component with a sphere in its edge are exhausted by balls. -/
theorem IsCompactSide.isBallExhausted_of_sphere_mem_edge (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) (hx₀ : h x₀ = 0)
    (hsph : Nonempty (connectedComponentIn {x | h x = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {V : Type*} [TopologicalSpace V] {q : V → connectedComponentIn {x | 0 ≤ h x} x₀}
    (hq : IsUniversalCover q) : IsBallExhausted 3 (univ : Set V) := by
  obtain ⟨e⟩ := hh.nonempty_homeomorph_closedBall hb hx₀ hsph
  have hcv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := convex_closedBall _ _
  have := hcv.contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have := hcv.locallyPathConnectedSpace
  have := hq.simplyConnectedSpace
  have hcov := hq.isCoveringMap.homeomorph_comp e
  let b := (hcov.isLocalHomeomorph.toHomeomorphOfBijective
    hcov.bijective_of_simplyConnected).symm
  exact fun C _ _ => ⟨b, b.isEmbedding, subset_univ _, fun y _ => b.surjective y⟩

end Canon.Chartwise

end
