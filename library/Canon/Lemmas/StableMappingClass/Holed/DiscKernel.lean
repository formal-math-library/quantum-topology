/-
The kernel of filling relative to the centre of the disc.
-/
import Canon.Lemmas.StableMappingClass.Bridge.FamilyGerm
import Canon.Lemmas.StableMappingClass.Bridge.DiscStraightening
import Canon.Lemmas.StableMappingClass.Gluing.Shift
import Canon.Lemmas.StableMappingClass.Holed.DiscStraighten
import Canon.Lemmas.Surface.PointPush.Basic

/-!
# The kernel of filling relative to the centre

A diffeomorphism of the surface whose extension is isotopic to the identity through
diffeomorphisms fixing the centre has the class of an integral swirl about the disc.

Route: the turning of the differential at the centre along the isotopy is undone by swirls, after
which the differentials join straight to the identity, so the family of germs is that of a family
of compactly supported diffeomorphisms of the plane and can be taken away.
The isotopy then fixes a small disc, which a radial stretch makes the whole disc, and restricts
to the surface.

## Main results

* `StableMappingClass.DiscFilling.exists_extend_eq_swirl`: the swirls on the surface.
* `StableMappingClass.DiscFilling.exists_classHom_eq_swirl`: the kernel.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- A family of swirls starting at no turn is a supported family. -/
theorem isSupportedFamily_planeSwirl {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (h0 : α 0 = 0) :
    IsSupportedFamily univ fun t => planeSwirl (α t) := by
  have hsm : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β →
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeSwirl (β p.1) p.2) :=
    fun β hβ => ContDiff.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => planeSwirl q.1 q.2)
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (β p.1, p.2)) contDiff_planeSwirl
      ((hβ.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨hsm α hα, fun z => by simp only [h0, planeSwirl_zero],
    ⟨fun t => planeSwirl (-α t), hsm (fun t => -α t) hα.neg,
      fun t z => ?_⟩,
    closedBall 0 4, isCompact_closedBall _ _, subset_univ _,
    fun t z hz => planeSwirl_of_four_le _ (le_of_lt (by simpa using hz))⟩
  simp only [← planeSwirl_add, neg_add_cancel, add_neg_cancel, planeSwirl_zero, and_self]

namespace DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o')
  [T2Space S']

/-- The isotopy by swirls. -/
theorem exists_isotopy_swirl {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (h0 : α 0 = 0) :
    ∃ P : ℝ → Surface.diffeoGroup o' (∅ : Set S'),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => (P w.1 : S' ≃ₜ S') w.2) ∧
      P 0 = 1 ∧ ∀ t y, (P t : S' ≃ₜ S') y = swirl Φ.disc (α t) y := by
  obtain ⟨P, hPs, hP0, hPd, hPfix⟩ :=
    Φ.exists_isotopy_implant (isSupportedFamily_planeSwirl hα h0)
  refine ⟨P, hPs, hP0, fun t y => ?_⟩
  by_cases hy : y ∈ range Φ.disc
  · obtain ⟨z, rfl⟩ := hy
    rw [hPd, swirl_apply Φ.injective_disc]
  · rw [hPfix t y (by rwa [image_univ]), swirl_of_notMem Φ.injective_disc _ fun h =>
      hy (image_subset_range _ _ h)]

variable [CompactSpace S]

/-- **The integral swirls about the disc** are extensions. -/
theorem exists_extend_eq_swirl (n : ℤ) :
    ∃ t : nearFixing o, ∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x) := by
  obtain ⟨P, -, -, hP⟩ := Φ.exists_isotopy_swirl (α := fun s => (n : ℝ) * s)
    (contDiff_const.mul contDiff_id) (mul_zero _)
  have hP1 : ∀ y, (P 1 : S' ≃ₜ S') y = swirl Φ.disc n y := fun y => by rw [hP, mul_one]
  have hin : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 2 →
      (P 1 : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := fun z hz => by
    rw [hP1, swirl_apply Φ.injective_disc, planeSwirl_intCast_of_le_two n hz]
  obtain ⟨t, ht⟩ := Φ.exists_extend_eq (P 1) (fun b hb => by
    have hm : Φ.map b ∈ Φ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hb
    rw [Φ.image_boundary] at hm
    rcases hm with hm | ⟨z, hz, hzb⟩
    · have hcl : IsClosed (Φ.disc '' closedBall 0 4) :=
        ((isCompact_closedBall _ _).image Φ.contMDiff_disc.continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ =>
        Φ.disc_notMem_boundary z (hz.symm ▸ hm)] with y hy
      rw [hP1, swirl_of_notMem Φ.injective_disc _ fun h => hy (image_mono ball_subset_closedBall h)]
    · rw [← hzb]
      filter_upwards [(Φ.isOpen_disc_image (isOpen_ball (x := 0) (ε := 2))).mem_nhds
        (mem_image_of_mem _ (mem_ball_zero_iff.2
            (by rw [mem_sphere_zero_iff_norm.1 hz]; norm_num)))]
        with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact hin w (le_of_lt (mem_ball_zero_iff.1 hw))) fun y hy => by
    rw [Φ.range_map, notMem_compl_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hin z ((mem_ball_zero_iff.1 hz).le.trans one_le_two)
  exact ⟨t, fun x => by rw [← hP1, ← ht, Φ.extend_map]⟩

omit [T2Space S'] [CompactSpace S] in
/-- A diffeomorphism which is the identity on a disc of the plane commutes with the diffeomorphisms
supported in that disc. -/
theorem inv_mul_mul_eq_of_supported {R : ℝ} {F M : Surface.diffeoGroup o' (∅ : Set S')}
    (hF : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      (F : S' ≃ₜ S') (Φ.disc z) = Φ.disc z)
    (hM : ∀ y ∉ Φ.disc '' ball 0 R, (M : S' ≃ₜ S') y = y) : M⁻¹ * F * M = F := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine Subtype.ext (Homeomorph.ext fun y => ?_)
  show (F : S' ≃ₜ S') ((M : S' ≃ₜ S') y) = (M : S' ≃ₜ S') ((F : S' ≃ₜ S') y)
  by_cases hy : y ∈ Φ.disc '' ball 0 R
  · have hMy : (M : S' ≃ₜ S') y ∈ Φ.disc '' ball 0 R := by
      by_contra h
      exact h (((M : S' ≃ₜ S').injective (hM _ h)).symm ▸ hy)
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨w, hw, hwe⟩ := hMy
    rw [hF z hz, ← hwe, hF w hw]
  · have hFy : (F : S' ≃ₜ S') y ∉ Φ.disc '' ball 0 R := by
      rintro ⟨z, hz, he⟩
      exact hy ⟨z, hz, (F : S' ≃ₜ S').injective ((hF z hz).trans he)⟩
    rw [hM y hy, hM _ hFy]

/-- **Isotopies fixing the centre are made to fix a small disc**, at the cost of swirls at the
end. -/
theorem exists_isotopy_fix_small_disc {k : nearFixing o}
    (h : Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.diffeoGroup o' ({Φ.centre} : Set S'))
      (Φ.extend k : S' ≃ₜ S') 1) :
    ∃ (n : ℤ) (δ : ℝ) (H : ℝ → Surface.diffeoGroup o' (∅ : Set S')), 0 < δ ∧ δ ≤ 1 ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => (H w.1 : S' ≃ₜ S') w.2) ∧
      H 0 = Φ.extend k ∧ (∀ y, (H 1 : S' ≃ₜ S') y = swirl Φ.disc n y) ∧
      ∀ s, ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < δ →
        (H s : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := by
  obtain ⟨F, hFm, hFs, hF0, hF1⟩ := h
  set F' : ℝ → Surface.diffeoGroup o' (∅ : Set S') := fun t =>
    ⟨F t, Surface.mem_diffeoGroup_empty_of_mem_singleton (hFm t)⟩ with hF'
  have hFc : ∀ t, F t (Φ.disc 0) = Φ.disc 0 := fun t =>
    Surface.apply_eq_of_mem_diffeoGroup_singleton (hFm t)
  have hin₀ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 1 → F 0 (Φ.disc z) = Φ.disc z :=
    fun z hz => by
      rw [hF0]
      exact Φ.extend_of_notMem k (by
        rw [Φ.range_map, notMem_compl_iff]
        exact ⟨z, mem_ball_zero_iff.2 hz, rfl⟩)
  -- the family read in the plane
  set W : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := {q | F q.1 (Φ.disc q.2) ∈ range Φ.disc} with hW
  set g : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => invFunOn Φ.disc univ (F q.1 (Φ.disc q.2)) with hg
  have hWo : IsOpen W := Φ.isOpen_range_disc.preimage (hFs.continuous.comp
    (continuous_fst.prodMk (Φ.contMDiff_disc.continuous.comp continuous_snd)))
  have hgW : ∀ q ∈ W, Φ.disc (g q) = F q.1 (Φ.disc q.2) := fun q hq => Φ.disc_invFun hq
  have hgd : ContDiffOn ℝ ∞ g W := fun q hq => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ).prod (𝓡∂ 2)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (q.1, Φ.disc q.2)) q :=
      (contDiff_fst.contMDiff q).prodMk ((Φ.contMDiff_disc.comp contDiff_snd.contMDiff) q)
    exact (contMDiffAt_iff_contDiffAt.1
      ((Φ.contMDiffAt_invFun_disc hq).comp q ((hFs _).comp q h1))).contDiffWithinAt
  have h0W : ∀ t, ((t, 0) : ℝ × EuclideanSpace ℝ (Fin 2)) ∈ W := fun t => ⟨0, (hFc t).symm⟩
  have hg0 : ∀ t, g (t, 0) = 0 := fun t =>
    Φ.injective_disc ((hgW _ (h0W t)).trans (hFc t))
  have hdiff : ∀ t, DifferentiableAt ℝ (fun z => g (t, z)) 0 := fun t =>
    DifferentiableAt.comp (0 : EuclideanSpace ℝ (Fin 2)) (f := fun z => (t, z)) (g := g)
      ((hgd.contDiffAt (hWo.mem_nhds (h0W t))).differentiableAt (by simp))
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hinj : ∀ t, Injective (fderiv ℝ (fun z => g (t, z)) 0) := fun t => by
    have hdet := Φ.det_fderiv_pos (F' t) (hdiff t) (hg0 t) (by
      filter_upwards [(hWo.preimage (continuous_const.prodMk continuous_id)).mem_nhds (h0W t)]
        with z hz using hgW _ hz)
    exact ((fderiv ℝ (fun z => g (t, z)) 0).toContinuousLinearEquivOfDetNeZero hdet.ne').injective
  -- at both ends the family is the identity near the centre
  have hid₀ : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < 1 → g (0, z) = z := fun z hz => by
    have hm : ((0 : ℝ), z) ∈ W := ⟨z, (hin₀ z hz).symm⟩
    exact Φ.injective_disc ((hgW _ hm).trans (hin₀ z hz))
  have hid₁ : ∀ z : EuclideanSpace ℝ (Fin 2), g (1, z) = z := fun z => by
    have h1 : F 1 (Φ.disc z) = Φ.disc z := by rw [hF1]; rfl
    have hm : ((1 : ℝ), z) ∈ W := ⟨z, h1.symm⟩
    exact Φ.injective_disc ((hgW _ hm).trans h1)
  -- the family of germs, constant near the ends
  set σ : ℝ → ℝ := SmoothReparam.step (1 / 3) (2 / 3) with hσ
  have hσs : ContDiff ℝ ∞ σ := SmoothReparam.contDiff_step _ _
  have hσ₀ : ∀ s ≤ (1 / 3 : ℝ), σ s = 0 := fun s hs =>
    SmoothReparam.step_of_le (by norm_num) hs
  have hσ₁ : ∀ s, (2 / 3 : ℝ) ≤ s → σ s = 1 := fun s hs =>
    SmoothReparam.step_of_ge (by norm_num) hs
  set W₂ : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := {q | (σ q.1, q.2) ∈ W} with hW₂
  have hW₂o : IsOpen W₂ :=
    hWo.preimage ((hσs.continuous.comp continuous_fst).prodMk continuous_snd)
  set g₁ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => g (σ q.1, q.2) with hg₁
  have hg₁d : ContDiffOn ℝ ∞ g₁ W₂ :=
    hgd.comp ((hσs.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hq => hq
  -- the correcting swirls
  obtain ⟨θ, m, hθs, hθ0, hθm, hder⟩ := exists_turning hW₂o hg₁d (fun s => h0W _)
    (fun s => hg0 _) (fun s => hinj (σ s)) one_pos (fun s z hs hz => by
      rcases hs with hs | hs
      · simp only [g₁, hσ₀ s hs]
        exact hid₀ z hz
      · simp only [g₁, hσ₁ s hs]
        exact hid₁ z)
  set α : ℝ → ℝ := fun s => -θ s with hα
  have hα0 : α 0 = 0 := by simp [α, hθ0 0 (by norm_num)]
  have hα1 : α 1 = ((-m : ℤ) : ℝ) := by simp [α, hθm 1 (by norm_num)]
  obtain ⟨Sw, hSws, hSw0, hSw⟩ := Φ.exists_isotopy_swirl (α := α) hθs.neg hα0
  set g₂ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => planeSwirl (α q.1) (g₁ q) with hg₂
  have hg₂d : ContDiffOn ℝ ∞ g₂ W₂ :=
    ContDiff.comp_contDiffOn (g := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => planeSwirl q.1 q.2)
      (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (α p.1, g₁ p)) contDiff_planeSwirl
      ((hθs.neg.comp contDiff_fst).contDiffOn.prodMk hg₁d)
  obtain ⟨Θ, Θ', δ, Cp, hδ, hδ1, hCp, hΘs, hΘ's, hinv, hout, hends, hΘg⟩ :=
    exists_family_eq_germ hW₂o hg₂d (fun s _ => h0W _) (a := 1 / 4) (b := 3 / 4)
      (by norm_num) (by norm_num) one_pos (fun s z hs hz _ => by
        rcases hs with hs | hs
        · simp only [g₂, g₁, α, hσ₀ s (by linarith), hid₀ z hz, hθ0 s (by linarith), neg_zero,
            planeSwirl_zero]
        · simp only [g₂, g₁, α, hσ₁ s (by linarith), hid₁ z, hθm s (by linarith), ← Int.cast_neg]
          exact planeSwirl_intCast_of_le_two _ (hz.le.trans one_le_two))
      fun s _ => hder s
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ : ∃ δ₁ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : EuclideanSpace ℝ (Fin 2),
      ‖z‖ < δ₁ → (s, z) ∈ W₂ := by
    obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2)))) hW₂o (by
        rintro ⟨s, z⟩ ⟨-, rfl⟩
        exact h0W _)
    obtain ⟨δ₁, hδ₁, h⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (hB0 rfl))
    exact ⟨δ₁, hδ₁, fun s hs z hz => hAB ⟨hA hs, h (mem_ball_zero_iff.2 hz)⟩⟩
  have hΘ1 : ∀ s, s ∉ Ioo (0 : ℝ) 1 → ∀ z, Θ' s z = z := fun s hs z => by
    conv_lhs => rw [← hends s hs z]
    exact (hinv s z).1
  obtain ⟨P, hPs, hP0, hPd, hPfix⟩ := Φ.exists_isotopy_implant (Θ := Θ') (O := univ)
    ⟨hΘ's, hΘ1 0 (by simp), ⟨Θ, hΘs, fun s z => (hinv s z).symm⟩, Cp, hCp, subset_univ _,
      fun s z hz => (hout s z hz).2⟩
  have hP1 : P 1 = 1 := by
    refine Subtype.ext (Homeomorph.ext fun y => ?_)
    by_cases hy : y ∈ range Φ.disc
    · obtain ⟨z, rfl⟩ := hy
      rw [hPd, hΘ1 1 (by simp)]
      rfl
    · exact hPfix 1 y (by rwa [image_univ])
  -- the isotopy fixing a small disc
  set τ : ℝ → ℝ := Real.smoothTransition with hτ
  set H : ℝ → Surface.diffeoGroup o' (∅ : Set S') := fun s =>
    P (τ s) * Sw (τ s) * F' (σ (τ s)) with hH
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hHfix : ∀ s, ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ < min δ δ₁ →
      (H s : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := fun s z hz => by
    have hW' := hδ₁W _ (hτI s) z (hz.trans_le (min_le_right _ _))
    show (P (τ s) : S' ≃ₜ S') ((Sw (τ s) : S' ≃ₜ S') (F (σ (τ s)) (Φ.disc z))) = _
    rw [← hgW _ hW', hSw, swirl_apply Φ.injective_disc, hPd,
      show planeSwirl (α (τ s)) (g (σ (τ s), z)) = Θ (τ s) z from
        (hΘg _ (hτI s) z (hz.trans_le (min_le_left _ _))).symm, (hinv _ z).1]
  have hH0 : H 0 = Φ.extend k := by
    simp only [H, τ, Real.smoothTransition.zero, hσ₀ 0 (by norm_num), hP0, hSw0, one_mul]
    exact Subtype.ext hF0
  have hH1 : H 1 = Sw 1 := by
    simp only [H, τ, Real.smoothTransition.one, hσ₁ 1 (by norm_num), hP1, one_mul]
    rw [show F' 1 = 1 from Subtype.ext hF1, mul_one]
  have hHs : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : ℝ × S' => (H w.1 : S' ≃ₜ S') w.2) := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞ fun w : ℝ × S' => τ w.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact hPs.comp (h1.prodMk (hSws.comp (h1.prodMk
      (hFs.comp ((hσs.contMDiff.comp h1).prodMk contMDiff_snd)))))
  exact ⟨-m, min δ δ₁, H, lt_min hδ hδ₁, (min_le_left _ _).trans hδ1, hHs, hH0,
    fun y => by rw [hH1, hSw, hα1], hHfix⟩

/-- The extension of a diffeomorphism which is the identity near the boundary fixes a disc of
radius more than `1`. -/
theorem exists_radius_extend_eq (k : nearFixing o) :
    ∃ R : ℝ, 1 < R ∧ R ≤ 2 ∧ ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      (Φ.extend k : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := by
  set Z : Set (EuclideanSpace ℝ (Fin 2)) :=
    interior {z | (Φ.extend k : S' ≃ₜ S') (Φ.disc z) = Φ.disc z} with hZ
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Z := fun z hz => by
    refine mem_interior_iff_mem_nhds.2 ?_
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)] with w hw
      exact Φ.extend_of_notMem k (by
        rw [Φ.range_map, notMem_compl_iff]
        exact ⟨w, hw, rfl⟩)
    · have hm : Φ.disc z ∈ Φ.map '' (𝓡∂ 2).boundary S := by
        rw [Φ.image_boundary]
        exact Or.inr ⟨z, mem_sphere_zero_iff_norm.2 heq, rfl⟩
      obtain ⟨b, hb, hbz⟩ := hm
      have hev := extendMap_eventuallyEq_id_of_boundary Φ.contMDiff_map.continuous
        Φ.injective_map (k.2.2 b hb)
      rw [hbz] at hev
      exact Φ.contMDiff_disc.continuous.continuousAt.preimage_mem_nhds hev
  obtain ⟨ε, hε, hεZ⟩ :=
    (isCompact_closedBall _ _).exists_cthickening_subset_open isOpen_interior hsub
  rw [cthickening_closedBall hε.le zero_le_one] at hεZ
  refine ⟨min (ε + 1) 2, lt_min (by linarith) one_lt_two, min_le_right _ _, fun z hz => ?_⟩
  exact (interior_subset (hεZ (closedBall_subset_closedBall (min_le_left _ _)
    (ball_subset_closedBall hz))) :)

/-- **The kernel of filling relative to the centre.**  If the extension is isotopic to the
identity through diffeomorphisms fixing the centre then the class is that of an integral swirl
about the disc. -/
theorem exists_classHom_eq_swirl {k : nearFixing o}
    (h : Surface.SmoothIsotopicThrough (𝓡∂ 2) (Surface.diffeoGroup o' ({Φ.centre} : Set S'))
      (Φ.extend k : S' ≃ₜ S') 1) :
    ∃ (n : ℤ) (t : nearFixing o), (∀ x, Φ.map ((t : S ≃ₜ S) x) = swirl Φ.disc n (Φ.map x)) ∧
      classHom o k = classHom o t := by
  obtain ⟨n, δ, H, hδ, hδ1, hHs, hH0, hH1, hHfix⟩ := Φ.exists_isotopy_fix_small_disc h
  -- both ends fix a disc of radius more than `1`
  obtain ⟨R, hR, hR2, hRk⟩ := Φ.exists_radius_extend_eq k
  set r : ℝ := δ / 2 with hr_def
  have hr : 0 < r := half_pos hδ
  obtain ⟨Θ₀, hΘ₀, hΘ₀r⟩ := exists_supportedFamily_smul (E := EuclideanSpace ℝ (Fin 2)) hr
    (by linarith) hR
  obtain ⟨Q, -, -, hQd, hQfix⟩ := Φ.exists_isotopy_implant hΘ₀
  set M := Q 1 with hMdef
  set G : ℝ → Surface.diffeoGroup o' (∅ : Set S') := fun s => M⁻¹ * H s * M with hG
  have hGfix : ∀ s, ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 →
      (G s : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := fun s z hz => by
    have hMz : (M : S' ≃ₜ S') (Φ.disc z) = Φ.disc (r • z) := by
      rw [hMdef, hQd, hΘ₀r.self_of_nhdsSet z (mem_closedBall_zero_iff.2 hz)]
    show (M : S' ≃ₜ S').symm ((H s : S' ≃ₜ S') ((M : S' ≃ₜ S') (Φ.disc z))) = _
    rw [hMz, hHfix s _ (by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr.le
        _ < δ := by rw [mul_one]; exact half_lt_self hδ),
      Homeomorph.symm_apply_eq, hMz]
  have hGs : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : ℝ × S' => (G w.1 : S' ≃ₜ S') w.2) :=
    (Surface.contMDiff_symm_of_mem_diffeoGroup M.2).comp (hHs.comp
      (contMDiff_fst.prodMk ((Surface.contMDiff_of_mem_diffeoGroup M.2).comp contMDiff_snd)))
  have hG0 : G 0 = Φ.extend k := by
    simp only [G, hH0]
    exact Φ.inv_mul_mul_eq_of_supported hRk (hQfix 1)
  have hG1 : G 1 = H 1 :=
    Φ.inv_mul_mul_eq_of_supported (fun z hz => by
      rw [hH1, swirl_apply Φ.injective_disc,
        planeSwirl_intCast_of_le_two _ ((mem_ball_zero_iff.1 hz).le.trans hR2)]) (hQfix 1)
  -- restriction to the surface
  have := Φ.nonempty
  obtain ⟨f, hfs, hfe, hf0⟩ := exists_restrictFamily Φ.contMDiff_map Φ.injective_map
    Φ.bijective_mfderiv_map hGs
    (fun s y hy => by
      rw [Φ.range_map, notMem_compl_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hGfix s z (mem_ball_zero_iff.1 hz).le)
    (fun s b hb => by
      have hm : Φ.map b ∈ Φ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hb
      rw [Φ.image_boundary] at hm
      rcases hm with hm | ⟨z, hz, hzb⟩
      · exact (G s).2.1.2 _ hm
      · rw [← hzb, hGfix s z (mem_sphere_zero_iff_norm.1 hz).le])
    (f := ⟨k, nearFixing_le k.2⟩) (fun x => by rw [hG0, Φ.extend_map])
  obtain ⟨t, ht⟩ := Φ.exists_extend_eq_swirl n
  refine ⟨n, t, ht, Surface.Mod.mk_eq_mk_iff.2
    ⟨fun s => (f s : S ≃ₜ S), fun s => (f s).2, hfs, by simp only [hf0]; rfl,
      Homeomorph.ext fun x => Φ.injective_map ?_⟩⟩
  rw [hfe, hG1, hH1]
  exact (ht x).symm

end DiscFilling

end StableMappingClass
