/-
Fields along the union of two rays.
-/
import Canon.Lemmas.Manifold3.OpenHandlebodyEnd
import Canon.Lemmas.Manifold3.PlaneZero
import Canon.Lemmas.Manifold3.RayReading

/-!
# Fields along the union of two rays

Let two open handlebodies have one boundary surface, and let trajectories of gradient-like fields of
them start at zeros of one index and meet in a point `p` of the surface.  The constant field of the
first ray is continued along the second one, so that the opposite of the second gradient-like field
is a multiple of it on the ray only.

## Main results

* `Manifold3.IsRayChart.exists_meetingField`: the continued field.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {V₂ : Type} [TopologicalSpace V₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₂]
  {e₂ : OpenPartialHomeomorph V₂ (EuclideanSpace ℝ (Fin 3))}

/-- The field of half the coordinates of a tangent vector takes it as value. -/
theorem rayField_half_smul (he : e₂ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V₂) {y : V₂}
    (hy : y ∈ e₂.source) {v : TangentSpace (𝓡 3) y} {u : EuclideanSpace ℝ (Fin 3)}
    (h : mfderiv (𝓡 3) (𝓡 3) e₂ y v = u) : rayField e₂ ((1 / 2 : ℝ) • u) y = v := by
  have h2 : (2 : ℝ) • (1 / 2 : ℝ) • u = u := by
    rw [smul_smul]
    norm_num
  exact injective_mfderiv_chart he hy ((mfderiv_rayField he hy _).trans (h2.trans h.symm))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {V₁ : Type} [TopologicalSpace V₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₁] {k₁ : S × ℝ → V₁}
  {k₂ : S × ℝ → V₂} {w₁ : ∀ y : V₁, TangentSpace (𝓡 3) y} {w₂ : ∀ y : V₂, TangentSpace (𝓡 3) y}
  {K₁ K₂ : Set S} {c₁ : V₁} {c₂ : V₂} {n : ℕ}
  {e₁ : OpenPartialHomeomorph V₁ (EuclideanSpace ℝ (Fin 3))} {p : S}

/-- **Two readings are joined.**  The readings of the fields of two rays are joined by fields on
the surface that vanish at `0` only, with components larger than one across it. -/
theorem IsRayChart.exists_joining (h₁ : IsRayChart k₁ w₁ K₁ c₁ n e₁)
    (h₂ : IsRayChart k₂ w₂ K₂ c₂ n e₂)
    (hk₁ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k₁)
    (hk₂ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k₂)
    (hw₁ : ∀ q, w₁ (k₁ q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₁ q ((0 : ℂ), (1 : ℝ)))
    (hw₂ : ∀ q, w₂ (k₂ q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₂ q ((0 : ℂ), (1 : ℝ)))
    (hp₁ : p ∈ K₁) (hp₂ : p ∈ K₂) :
    ∃ δ > 0, ball (0 : ℂ) δ ⊆ planeDomain p ∧ ∃ (Z : ℂ × ℝ → ℂ) (α : ℂ × ℝ → ℝ),
      ContinuousOn Z (ball 0 δ ×ˢ Icc (-1) 0) ∧ ContinuousOn α (ball 0 δ ×ˢ Icc (-1) 0) ∧
      (∀ z ∈ ball (0 : ℂ) δ, ∀ t ∈ Icc (-1 : ℝ) 0, (Z (z, t) = 0 → z = 0) ∧ 1 < α (z, t)) ∧
      ∀ z ∈ ball (0 : ℂ) δ,
        (planeEnd k₁ p (z, 0) ∈ e₁.source ∧
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k₁ p) (z, 0) (Z (z, 0), α (z, 0)) =
            rayField e₁ (e₁ (k₁ (p, 0))) (planeEnd k₁ p (z, 0))) ∧
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k₂ p) (z, -1) (Z (z, -1), -α (z, -1)) =
          -rayField e₂ (e₂ (k₂ (p, 0))) (planeEnd k₂ p (z, -1)) := by
  obtain ⟨Z₁, α₁, L₁, hr₁, hZ₁, hα₁, hL₁, hd₁⟩ := h₁.exists_reading hk₁ hw₁ hp₁ le_rfl
  obtain ⟨Z₂, α₂, L₂, hr₂, hZ₂, hα₂, hL₂, hd₂⟩ :=
    h₂.exists_reading hk₂ hw₂ hp₂ (T := -1) (by norm_num)
  have hdet : 0 < L₁.det * (-L₂).det := by
    have e : (-L₂).det = L₂.det := by
      have e := LinearMap.det_smul (-1 : ℝ) (L₂ : ℂ →ₗ[ℝ] ℂ)
      rw [Complex.finrank_real_complex, neg_one_sq, one_mul, neg_one_smul] at e
      exact e
    have h := mul_pos hd₁ hd₂
    rw [mul_mul_mul_comm] at h
    rw [e]
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  obtain ⟨δ₀, hδ₀, F, hF, hF01, hF0⟩ := exists_joining_field hZ₁ (F₁ := fun z => -Z₂ z)
    (by simp [hZ₂]) hL₁ hL₂.neg hdet (hr₁.mono fun z h => h.2.1) (hr₂.mono fun z h => h.2.1.neg)
  have hg₁ := hr₁.self_of_nhds.2.2.1.eventually (lt_mem_nhds hα₁)
  have hg₂ := hr₂.self_of_nhds.2.2.1.eventually (lt_mem_nhds hα₂)
  have hpl : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ planeDomain p ∧ z ∈ ball (0 : ℂ) δ₀ :=
    ((isOpen_planeDomain p).eventually_mem (zero_mem_planeDomain p)).and (ball_mem_nhds _ hδ₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hr₁.and hr₂).and ((hg₁.and hg₂).and hpl))
  refine ⟨δ, hδ, fun z hz => (hball z hz).2.2.1, fun q => F (-q.2) q.1,
    fun q => (1 + q.2) * α₁ q.1 + -q.2 * α₂ q.1, ?_, ?_, fun z hz t ht => ⟨fun h => ?_, ?_⟩,
    fun z hz => ⟨⟨(hball z hz).1.1.1, ?_⟩, ?_⟩⟩
  · refine hF.comp (f := fun q : ℂ × ℝ => (-q.2, q.1)) (by fun_prop) fun q hq => ?_
    have := hq.2
    exact ⟨⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, (hball _ hq.1).2.2.2⟩
  · have c₁ : ContinuousOn (fun q : ℂ × ℝ => α₁ q.1) (ball 0 δ ×ˢ Icc (-1) 0) :=
      ContinuousOn.comp (g := α₁) (fun z hz => (hball z hz).1.1.2.2.1.continuousWithinAt)
        continuousOn_fst fun q hq => hq.1
    have c₂ : ContinuousOn (fun q : ℂ × ℝ => α₂ q.1) (ball 0 δ ×ˢ Icc (-1) 0) :=
      ContinuousOn.comp (g := α₂) (fun z hz => (hball z hz).1.2.2.2.1.continuousWithinAt)
        continuousOn_fst fun q hq => hq.1
    exact ((continuousOn_const.add continuousOn_snd).mul c₁).add (continuousOn_snd.neg.mul c₂)
  · exact (hF0 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ z (hball z hz).2.2.2).1 h
  · have g₁ := (hball z hz).2.1.1
    have g₂ := (hball z hz).2.1.2
    dsimp only
    obtain h | h := ht.1.eq_or_lt
    · rw [← h]
      linarith
    · nlinarith [mul_pos (neg_lt_iff_pos_add'.1 h) (sub_pos.2 g₁),
        mul_nonneg (neg_nonneg.2 ht.2) (sub_pos.2 g₂).le]
  · have e := (hball z hz).1.1.2.2.2
    simpa [(hF01 z (hball z hz).2.2.2).1] using e
  · have e := (hball z hz).1.2.2.2.2
    simp only [neg_neg, (hF01 z (hball z hz).2.2.2).2, add_neg_cancel, zero_mul, one_mul, zero_add]
    rw [← e]
    exact map_neg (show ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k₂ p) (z, -1)) (Z₂ z, α₂ z)

variable [CompactSpace S] [IsManifold (𝓡 3) ∞ V₁] [IsManifold (𝓡 3) ∞ V₂] [T2Space V₂]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV₁ : Manifold.Orientation (𝓡 3) V₁}
  {oV₂ : Manifold.Orientation (𝓡 3) V₂} {d : ℕ} {a b : Fin d → Circle → S}

/-- **Continuing the field of a ray.**  Near the second ray there is a field that continues the
field of the first ray, and the opposite of the gradient-like field is a multiple of it, with a
factor between zero and one, on the ray only. -/
theorem IsRayChart.exists_meetingField (h₁ : IsRayChart k₁ w₁ K₁ c₁ n e₁)
    (h₂ : IsRayChart k₂ w₂ K₂ c₂ n e₂) (hV₁ : IsOpenHandlebody oS oV₁ a k₁)
    (hV₂ : IsOpenHandlebody oS oV₂ b k₂)
    (hw₁ : ∀ q, w₁ (k₁ q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₁ q ((0 : ℂ), (1 : ℝ)))
    (hw₂ : ∀ q, w₂ (k₂ q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₂ q ((0 : ℂ), (1 : ℝ)))
    (hp₁ : p ∈ K₁) (hp₂ : p ∈ K₂) :
    ∃ (Ω : Set V₂) (U : ∀ y : V₂, TangentSpace (𝓡 3) y), IsOpen Ω ∧
      ray e₂ (e₂ (k₂ (p, 0))) ⊆ Ω ∧
      ContinuousOn (fun y => (⟨y, U y⟩ : TangentBundle (𝓡 3) V₂))
        (Ω ∩ (k₂ '' (univ ×ˢ Ioi 0))ᶜ) ∧
      (∀ q, k₂ (q, 0) ∈ Ω → k₁ (q, 0) ∈ e₁.source ∧ ∃ (Z : ℂ) (α : ℝ),
        rayField e₁ (e₁ (k₁ (p, 0))) (k₁ (q, 0)) =
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₁ (q, 0) (Z, α) ∧
        U (k₂ (q, 0)) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₂ (q, 0) (Z, -α)) ∧
      ∀ y ∈ Ω, y ∈ (k₂ '' (univ ×ˢ Ioi 0))ᶜ → ∀ g ∈ Icc (0 : ℝ) 1, -w₂ y = g • U y →
        y ∈ ray e₂ (e₂ (k₂ (p, 0))) ∧ g < 1 := by
  classical
  have hk₁ := hV₁.isLocalDiffeomorph
  have hk₂ := hV₂.isLocalDiffeomorph
  have hm₂ := h₂.mem_maximalAtlas
  have hemb := hV₂.isOpenEmbedding
  have hD := hV₂.isClosed_image_Ici (-1)
  obtain ⟨δ, hδ, hball, Z, α, hZ, hα, hZα, hread⟩ := h₁.exists_joining h₂ hk₁ hk₂ hw₁ hw₂ hp₁ hp₂
  obtain ⟨P, hPs, hP⟩ := exists_eq_planeEnd hemb p
  have hsub : ball (0 : ℂ) δ ×ˢ univ ⊆ P.source := hPs ▸ prod_mono hball subset_rfl
  have hsymm : ∀ z ∈ ball (0 : ℂ) δ, ∀ t, P.symm (planeEnd k₂ p (z, t)) = (z, t) :=
    fun z hz t => by rw [← hP, P.left_inv (hsub ⟨hz, trivial⟩)]
  set D := k₂ '' (univ ×ˢ Ici (-1)) with hDdef
  set C := P '' (ball (0 : ℂ) δ ×ˢ univ) with hCdef
  have hmemD : ∀ q, k₂ q ∈ D ↔ -1 ≤ q.2 := fun q => by
    simp [hDdef, hemb.injective.mem_set_image]
  have hC : IsOpen C := P.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_univ) hsub
  let x := e₂ (k₂ (p, 0))
  let f : V₂ → EuclideanSpace ℝ (Fin 3) := fun y => (1 / 2 : ℝ) •
    fderiv ℝ (e₂ ∘ planeEnd k₂ p) (P.symm y) (Z (P.symm y), -α (P.symm y))
  have hf : ∀ z ∈ ball (0 : ℂ) δ, ∀ t, planeEnd k₂ p (z, t) ∈ e₂.source →
      rayField e₂ (f (planeEnd k₂ p (z, t))) (planeEnd k₂ p (z, t)) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k₂ p) (z, t) (Z (z, t), -α (z, t)) := by
    intro z hz t ht
    refine rayField_half_smul hm₂ ht ?_
    rw [hsymm z hz t]
    exact (fderiv_comp_planeEnd hk₂ (hball hz) hm₂ ht _).symm
  have hE : ∀ y ∈ C, y ∈ D → y ∉ k₂ '' (univ ×ˢ Ioi 0) →
      ∃ z ∈ ball (0 : ℂ) δ, ∃ t ∈ Icc (-1 : ℝ) 0, planeEnd k₂ p (z, t) = y := by
    rintro _ ⟨⟨z, t⟩, hz, rfl⟩ h h'
    rw [hP] at h h' ⊢
    exact ⟨z, hz.1, t, ⟨(hmemD _).1 h, not_lt.1 fun h0 => h' ⟨(surfacePoint p z, t), ⟨trivial, h0⟩,
      rfl⟩⟩, rfl⟩
  have hinj : ∀ q, Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₂ q) := fun q =>
    ((hk₂ q).mfderivToContinuousLinearEquiv (by simp)).injective
  have hneg : ∀ y, rayField e₂ (-x) y = -rayField e₂ x y := fun y => by
    rw [rayField, rayField, ← smul_neg]
    exact congrArg ((2 : ℝ) • ·) (map_neg (mfderiv (𝓡 3) (𝓡 3) e₂ y).inverse x)
  refine ⟨e₂.source ∩ (Dᶜ ∪ C), fun y => rayField e₂ (if y ∈ D then f y else -x) y,
    e₂.open_source.inter (hD.isOpen_compl.union hC), fun y hy => ?_, ?_, fun q hq => ?_,
    fun y hy hy' g hg hgy => ?_⟩
  · obtain rfl | ⟨t, ht, rfl⟩ := (h₂.mem_ray_iff hp₂).1 hy
    · refine ⟨h₂.mem_source, .inl ?_⟩
      rintro ⟨q, -, rfl⟩
      have h0 := rayField_half_smul hm₂ h₂.mem_source (v := w₂ (k₂ q)) (u := 0)
        ((h₂.apply_field _ h₂.mem_source).trans (by rw [h₂.apply_center, map_zero]))
      have h0' := rayField_half_smul hm₂ h₂.mem_source (u := 0) (map_zero _)
      have h1 := hinj q (((hw₂ q).symm.trans (h0.symm.trans h0')).trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.snd h1)
    · exact ⟨h₂.end_mem_source p hp₂ t (ht.trans zero_le_one), .inr ⟨(0, t), ⟨mem_ball_self hδ,
        trivial⟩, by rw [hP]; simp [planeEnd, surfacePoint]⟩⟩
  · refine (continuousOn_rayField hm₂).comp (ContinuousOn.prodMk ?_ continuousOn_id)
      fun y hy => ⟨trivial, hy.1.1⟩
    refine ContinuousOn.if (fun y hy => ?_) ?_ continuousOn_const
    · have hyD : y ∈ D := hD.frontier_subset hy.2
      obtain ⟨z, hz, t, ht, rfl⟩ := hE y (hy.1.1.2.resolve_left (not_not.2 hyD)) hyD hy.1.2
      obtain rfl : t = -1 := by
        by_contra h
        exact hy.2.2 (interior_maximal (image_mono (prod_mono_right Ioi_subset_Ici_self))
          (hemb.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
          ⟨(surfacePoint p z, t), ⟨trivial, ht.1.lt_of_ne' h⟩, rfl⟩)
      have h1 := (hf z hz (-1) hy.1.1.1).trans ((hread z hz).2.trans (hneg _).symm)
      have h2 := (mfderiv_rayField hm₂ hy.1.1.1 _).symm.trans ((congrArg _ h1).trans
        (mfderiv_rayField hm₂ hy.1.1.1 _))
      exact smul_right_injective _ two_ne_zero h2
    · have hT : ∀ y ∈ (e₂.source ∩ (Dᶜ ∪ C) ∩ (k₂ '' (univ ×ˢ Ioi 0))ᶜ) ∩ D,
          y ∈ P.target ∧ P.symm y ∈ ball (0 : ℂ) δ ×ˢ Icc (-1 : ℝ) 0 ∧
            planeEnd k₂ p (P.symm y) ∈ e₂.source := fun y hy => by
        obtain ⟨z, hz, t, ht, rfl⟩ := hE y (hy.1.1.2.resolve_left (not_not.2 hy.2)) hy.2 hy.1.2
        rw [hsymm z hz t]
        exact ⟨hP _ ▸ P.map_source (hsub ⟨hz, trivial⟩), ⟨hz, ht⟩, hy.1.1.1⟩
      rw [ofPred_mem_eq, hD.closure_eq]
      have hF : ContinuousOn (fun q => (1 / 2 : ℝ) • fderiv ℝ (e₂ ∘ planeEnd k₂ p) q (Z q, -α q))
          (ball (0 : ℂ) δ ×ˢ Icc (-1 : ℝ) 0 ∩ {q | planeEnd k₂ p q ∈ e₂.source}) := by
        refine ContinuousOn.const_smul (ContinuousOn.clm_apply (f := fderiv ℝ (e₂ ∘ planeEnd k₂ p))
          (fun q hq => ?_) ((hZ.prodMk hα.neg).mono inter_subset_left)) (1 / 2 : ℝ)
        have h := contDiffAt_comp_planeEnd hk₂ (t := q.2) (hball hq.1.1) hm₂ hq.2
        exact (h.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
      exact hF.comp (P.continuousOn_symm.mono fun y hy => (hT y hy).1) fun y hy => (hT y hy).2
  · have hqD : k₂ (q, 0) ∈ D := (hmemD _).2 (by norm_num)
    obtain ⟨z, hz, t, ht, h⟩ := hE _ (hq.2.resolve_left (not_not.2 hqD)) hqD
      (by simp [hemb.injective.mem_set_image])
    obtain ⟨rfl, rfl⟩ : surfacePoint p z = q ∧ t = 0 := by simpa using hemb.injective h
    refine ⟨(hread z hz).1.1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (surfacePoint p) z (Z (z, 0)), α (z, 0),
      ?_, ?_⟩
    · exact (hread z hz).1.2.symm.trans (mfderiv_planeEnd hk₁ (hball hz) _ _)
    · simp only [hqD, if_true]
      exact (hf z hz 0 hq.1).trans (mfderiv_planeEnd hk₂ (hball hz) _ _)
  · by_cases hyD : y ∈ D
    · obtain ⟨z, hz, t, ht, rfl⟩ := hE y (hy.2.resolve_left (not_not.2 hyD)) hyD hy'
      simp only [hyD, if_true] at hgy
      have h1 : w₂ (planeEnd k₂ p (z, t)) =
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeEnd k₂ p) (z, t) ((0 : ℂ), (1 : ℝ)) := by
        refine (hw₂ _).trans ((mfderiv_planeEnd hk₂ (hball hz) 0 1).trans ?_).symm
        exact congrArg (fun v : ℂ => mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k₂ (surfacePoint p z, t)
          (v, (1 : ℝ))) (map_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (surfacePoint p) z))
      have h2 := injective_mfderiv_planeEnd hk₂ (hball hz) t
        (((map_neg _ ((0 : ℂ), (1 : ℝ))).trans (congrArg Neg.neg h1.symm)).trans
          ((hgy.trans (congrArg (g • ·) (hf z hz t hy.1))).trans (map_smul _ _ _).symm))
      have h3 : -1 = g * -α (z, t) := congrArg Prod.snd h2
      have h4 : g ≠ 0 := by
        rintro rfl
        simp at h3
      have h5 : 0 = g • Z (z, t) := neg_zero.symm.trans (congrArg Prod.fst h2)
      have h6 : Z (z, t) = 0 := (smul_eq_zero.1 h5.symm).resolve_left h4
      obtain rfl := (hZα z hz t ht).1 h6
      refine ⟨(h₂.mem_ray_iff hp₂).2 (.inr ⟨t, ht.2, by simp [planeEnd, surfacePoint]⟩), ?_⟩
      nlinarith [(hZα _ hz t ht).2, hg.1]
    · simp only [hyD, if_false] at hgy
      refine h₂.lt_one_of_apply_eq hp₂ hy.1 hy' hg.1 (neg_injective (hgy.trans ?_))
      rw [← smul_neg]
      exact congrArg (g • ·) (hneg y)

end Manifold3
