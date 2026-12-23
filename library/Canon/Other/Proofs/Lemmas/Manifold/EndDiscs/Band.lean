import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A band round each end of a surface

The smooth curve cutting an end off is the core of a band which lies in the coordinate of the end.
Half of the band is in the disc round the puncture, and the other half is outside it.

## Main results

* `exists_endBand`: the band.
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- The part of an end lying over the image of `s` under the parameter `G` of a disc round the
puncture. -/
def endSet {F : Type*} (q : {z : ℂ // z ≠ 0} → F) (G : ℂ → ℂ) (s : Set ℂ) : Set F :=
  q '' (Subtype.val ⁻¹' (G '' s))

/-- A band with a reparametrised second coordinate. -/
theorem IsAnnularBand.comp_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hd : ∀ s, deriv φ s ≠ 0) :
    IsAnnularBand I fun q => e (q.1, φ q.2) := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, φ q.2) :=
    contDiff_fst.prodMk (hφ.comp contDiff_snd)
  refine ⟨he.contMDiff.comp hg.contMDiff, fun x s => he.periodic x (φ s), fun p q h => ?_,
    fun q => ?_⟩
  · obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ _ h
    exact ⟨hinj h₂, m, h₁⟩
  · rw [show (fun q : ℝ × ℝ => e (q.1, φ q.2)) = e ∘ fun q : ℝ × ℝ => (q.1, φ q.2) from rfl,
      mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (he.bijective_mfderiv _).comp ?_
    have hd' := hasFDerivAt_fst (𝕜 := ℝ) (p := q) |>.prodMk
      (((hφ.differentiable (by simp) q.2).hasDerivAt).hasFDerivAt.comp q
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    show Bijective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, φ q.2)) q)
    rw [show fderiv ℝ (fun q : ℝ × ℝ => (q.1, φ q.2)) q = _ from hd'.fderiv]
    refine ⟨fun a b h => ?_, fun w => ⟨(w.1, w.2 / deriv φ q.2), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact Prod.ext (by simpa using h1) (by simpa [hd q.2] using h2)
    · ext <;> simp [div_mul_cancel₀ _ (hd q.2)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- A band round an end given by the coordinate `q`, with a parameter `G` of the disc that its core
bounds round the puncture: the upper half of the band is in the disc, the lower half outside. -/
structure IsEndBand (q : {z : ℂ // z ≠ 0} → F) (e : ℝ × ℝ → F) (G : ℂ → ℂ) : Prop where
  isAnnularBand : IsAnnularBand (𝓡 2) e
  range_subset : range e ⊆ range q
  continuousOn : ContinuousOn G (closedBall 0 1)
  injOn : InjOn G (closedBall 0 1)
  apply_zero : G 0 = 0
  isOpen_image_ball : IsOpen (G '' ball 0 1)
  image_core : e '' {x | x.2 = 0} = endSet q G (sphere 0 1)
  image_upper : e '' {x | 0 < x.2} ⊆ endSet q G (ball 0 1)
  disjoint_lower : Disjoint (e '' {x | x.2 < 0}) (endSet q G (closedBall 0 1))

/-- An end is cut off by the core of a band in its coordinate, whose upper half is in the disc
round the puncture and whose lower half is outside it. -/
theorem exists_endBand (o : ManifoldOrientation (𝓡 2) F) {q : {z : ℂ // z ≠ 0} → F}
    (hq : IsEndCoordinate q) : ∃ (e : ℝ × ℝ → F) (G : ℂ → ℂ), IsEndBand q e G := by
  obtain ⟨γ, G, hGc, hGi, hG0, hGo, hγ⟩ := exists_endCircle o hq
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨hfin⟩
  obtain ⟨e₀, he₀, hcore, -⟩ :=
    γ.exists_band o (Module.finBasis ℝ (ℝ × ℝ)).orientation
  have hqo := hq.isOpenEmbedding.isOpen_range
  -- shrink the band into the coordinate
  have hcq : ∀ t, e₀ (t, 0) ∈ range q := fun t =>
    image_subset_range _ _ (hγ.ge (hcore t ▸ mem_range_self t))
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := (0 : ℝ))) (hqo.preimage he₀.contMDiff.continuous)
    (fun p ⟨_, (hp : p.2 = 0)⟩ => by
      rw [mem_preimage, show p = (p.1, 0) from Prod.ext rfl hp]
      exact hcq p.1)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo 0 (hV rfl)
  set φ : ℝ → ℝ := fun s => ε / 2 * Real.arctan s with hφ
  have hφd : ∀ s, deriv φ s ≠ 0 := fun s => by
    rw [hφ, ((Real.hasDerivAt_arctan s).const_mul (ε / 2)).deriv]
    positivity
  let e : ℝ × ℝ → F := fun x => e₀ (x.1, φ x.2)
  have hemono : StrictMono φ := fun a b hab =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hab) (half_pos hε)
  have he : IsAnnularBand (𝓡 2) e :=
    he₀.comp_height (contDiff_const.mul Real.contDiff_arctan) hemono.injective hφd
  have hcore' : ∀ t, e (t, 0) = γ t := fun t => by simp [e, φ, hcore]
  have hrange : range e ⊆ range q := by
    rintro _ ⟨⟨t, s⟩, rfl⟩
    show e₀ (t, φ s) ∈ range q
    rw [← Int.fract_add_floor t, he₀.apply_add_int]
    refine hUV (mk_mem_prod (hU ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩) (hεV ?_))
    have h : |Real.arctan s| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two s, Real.pi_le_four]⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hφ, abs_mul, abs_of_pos (half_pos hε)]
    calc ε / 2 * |Real.arctan s| < ε / 2 * 2 := mul_lt_mul_of_pos_left h (half_pos hε)
      _ = ε := by ring
  have hqi := hq.isOpenEmbedding.injective
  have hc0 : e '' {x | x.2 = 0} = γ.range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, s⟩, (hs : s = 0), rfl⟩
      exact ⟨t, by rw [hs]; exact (hcore' t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(t, 0), rfl, hcore' t⟩
  -- the inner part and the outer part of the coordinate
  set A := endSet q G (ball 0 1) with hA
  set B := q '' (Subtype.val ⁻¹' (G '' closedBall 0 1)ᶜ) with hB
  have hclosed : IsClosed (G '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hGc).isClosed
  have hAo : IsOpen A := hq.isOpenEmbedding.isOpenMap _ (hGo.preimage continuous_subtype_val)
  have hBo : IsOpen B :=
    hq.isOpenEmbedding.isOpenMap _ (hclosed.isOpen_compl.preimage continuous_subtype_val)
  have hAB : Disjoint A B := (Disjoint.preimage _ (disjoint_compl_right.mono_left
    (image_mono ball_subset_closedBall))).image hqi.injOn (subset_univ _) (subset_univ _)
  have hBD : Disjoint B (endSet q G (closedBall 0 1)) :=
    ((disjoint_compl_left.mono_left Subset.rfl).preimage _).image hqi.injOn (subset_univ _)
      (subset_univ _)
  have hAγ : Disjoint A γ.range := by
    rw [hA, ← hγ]
    refine (Disjoint.preimage _ ?_).image hqi.injOn (subset_univ _) (subset_univ _)
    exact ((disjoint_left.2 fun x hx hx' => (mem_ball_zero_iff.1 hx).ne
      (mem_sphere_zero_iff_norm.1 hx')).image hGi ball_subset_closedBall sphere_subset_closedBall)
  have hcover : ∀ x : ℝ × ℝ, x.2 ≠ 0 → e x ∈ A ∪ B := fun x hx => by
    obtain ⟨z, hz⟩ := hrange (mem_range_self x)
    by_cases h : (z : ℂ) ∈ G '' closedBall 0 1
    · obtain ⟨w, hw, hwz⟩ := h
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
      · exact Or.inl ⟨z, ⟨w, mem_ball_zero_iff.2 hlt, hwz⟩, hz⟩
      · have hmem : e x ∈ γ.range := hγ.le ⟨z, ⟨w, mem_sphere_zero_iff_norm.2 heq, hwz⟩, hz⟩
        rw [← hc0] at hmem
        obtain ⟨y, hy, hxy⟩ := hmem
        exact absurd ((he.injective_mod _ _ hxy).1.symm.trans hy) hx
    · exact Or.inr ⟨z, h, hz⟩
  have hhalf : ∀ s : Set ℝ, IsPreconnected s → 0 ∉ s →
      e '' {x | x.2 ∈ s} ⊆ A ∨ e '' {x | x.2 ∈ s} ⊆ B := fun s hs h0 => by
    have hpre : IsPreconnected {x : ℝ × ℝ | x.2 ∈ s} := by
      rw [show {x : ℝ × ℝ | x.2 ∈ s} = univ ×ˢ s by ext; simp]
      exact isPreconnected_univ.prod hs
    refine (hpre.image _ he.contMDiff.continuous.continuousOn).subset_or_subset hAo hBo hAB ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hcover x fun h => h0 (h ▸ hx)
  have hpos := hhalf (Ioi 0) isPreconnected_Ioi (by simp)
  have hneg := hhalf (Iio 0) isPreconnected_Iio (by simp)
  -- a point of the core is a limit of both parts
  have hbox : IsOpen (range e) :=
    (isLocalDiffeomorph_of_bijective_mfderiv he.contMDiff he.bijective_mfderiv).isOpen_range
  have hsplit : range e =
      e '' {x | x.2 ∈ Ioi (0 : ℝ)} ∪ e '' {x | x.2 ∈ Iio (0 : ℝ)} ∪ γ.range := by
    rw [← hc0, ← image_union, ← image_union, ← image_univ]
    refine congrArg _ (eq_univ_of_forall fun x => ?_).symm
    rcases lt_trichotomy x.2 0 with h | h | h
    exacts [Or.inl (Or.inr h), Or.inr h, Or.inl (Or.inl h)]
  obtain ⟨z, ⟨w, hw, hwz⟩, hz⟩ : γ 0 ∈ q '' (Subtype.val ⁻¹' (G '' sphere 0 1)) :=
    hγ.ge (mem_range_self 0)
  have hz' : (z : ℂ) ∈ closure (G '' ball 0 1) := by
    rw [← hwz]
    refine ContinuousWithinAt.mem_closure_image
      ((hGc w (sphere_subset_closedBall hw)).mono ball_subset_closedBall) ?_
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hw
  have hnotB : ¬(e '' {x | x.2 ∈ Ioi (0 : ℝ)} ⊆ B ∧ e '' {x | x.2 ∈ Iio (0 : ℝ)} ⊆ B) := by
    rintro ⟨h₁, h₂⟩
    have hW : IsOpen (Subtype.val '' (q ⁻¹' range e)) :=
      (isOpen_ne.isOpenEmbedding_subtypeVal).isOpenMap _
        (hbox.preimage hq.isOpenEmbedding.continuous)
    obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := mem_closure_iff.1 hz' _ hW
      ⟨z, hz ▸ hc0.ge (mem_range_self 0) |> image_subset_range e _, rfl⟩
    have hA' : q u ∈ A := ⟨u, hx, rfl⟩
    rw [mem_preimage, hsplit] at hu
    rcases hu with (h | h) | h
    exacts [disjoint_left.1 hAB hA' (h₁ h), disjoint_left.1 hAB hA' (h₂ h),
      disjoint_left.1 hAγ hA' h]
  have hnotA : ¬(e '' {x | x.2 ∈ Ioi (0 : ℝ)} ⊆ A ∧ e '' {x | x.2 ∈ Iio (0 : ℝ)} ⊆ A) := by
    rintro ⟨h₁, h₂⟩
    set W : Set ℂ := Subtype.val '' (q ⁻¹' range e)
    have hW : IsOpen W := (isOpen_ne.isOpenEmbedding_subtypeVal).isOpenMap _
      (hbox.preimage hq.isOpenEmbedding.continuous)
    have hWsub : W ⊆ G '' closedBall 0 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_preimage, hsplit] at hu
      obtain ⟨v, hv, hvu⟩ | ⟨v, hv, hvu⟩ :
          q u ∈ A ∨ q u ∈ q '' (Subtype.val ⁻¹' (G '' sphere 0 1)) := by
        rcases hu with (h | h) | h
        exacts [Or.inl (h₁ h), Or.inl (h₂ h), Or.inr (hγ.ge h)]
      · exact hqi hvu ▸ image_mono ball_subset_closedBall hv
      · exact hqi hvu ▸ image_mono sphere_subset_closedBall hv
    have hg := (continuousOn_invFunOn (isCompact_closedBall 0 1) hGc hGi).mono hWsub
    have hopen := isOpen_image_of_continuousOn_injOn hW hg
      ((invFunOn_injOn_image G (closedBall 0 1)).mono hWsub)
    have hcb : invFunOn G (closedBall 0 1) '' W ⊆ ball 0 1 := by
      rw [← interior_closedBall (0 : ℂ) one_ne_zero]
      refine hopen.subset_interior_iff.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      exact invFunOn_mem (hWsub hu)
    have hzW : (z : ℂ) ∈ W :=
      ⟨z, hz ▸ hc0.ge (mem_range_self 0) |> image_subset_range e _, rfl⟩
    have h := hcb (mem_image_of_mem _ hzW)
    rw [← hwz, hGi.leftInvOn_invFunOn (sphere_subset_closedBall hw), mem_ball_zero_iff,
      mem_sphere_zero_iff_norm.1 hw] at h
    exact lt_irrefl _ h
  rcases hpos with hpA | hpB
  · refine ⟨e, G, he, hrange, hGc, hGi, hG0, hGo, hc0.trans hγ.symm, hpA, ?_⟩
    exact hBD.mono_left (hneg.resolve_left fun h => hnotA ⟨hpA, h⟩)
  · have hnA : e '' {x | x.2 ∈ Iio (0 : ℝ)} ⊆ A := hneg.resolve_right fun h => hnotB ⟨hpB, h⟩
    refine ⟨fun x => e (x.1, -x.2), G, he.comp_height contDiff_neg neg_injective
      (fun s => by simp), (range_comp_subset_range _ e).trans hrange, hGc, hGi, hG0, hGo, ?_,
      ?_, hBD.mono_left ?_⟩
    · refine (Eq.trans ?_ (hc0.trans hγ.symm))
      ext y
      constructor
      · rintro ⟨x, (hx : x.2 = 0), rfl⟩
        exact ⟨_, show -x.2 = 0 by rw [hx, neg_zero], rfl⟩
      · rintro ⟨x, (hx : x.2 = 0), rfl⟩
        exact ⟨x, hx, congrArg e (Prod.ext rfl (by simp [hx]))⟩
    · rintro _ ⟨x, (hx : 0 < x.2), rfl⟩
      exact hnA ⟨_, show -x.2 < 0 by linarith, rfl⟩
    · rintro _ ⟨x, (hx : x.2 < 0), rfl⟩
      exact hpB ⟨_, show 0 < -x.2 by linarith, rfl⟩

end Canon
