/-
The fields of a slide off the sleeve of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingLine

/-!
# The sleeve of a slide

A line slides in the neck of a handle. So its fields change in the sleeve of this handle only, which
does not meet the cores. They have no further zeros, because the slide carries their lines to each
other.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.sleeve`: a handle without its core.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_vector_eq_smul_mfderiv`: an isotopy carries the
  lines of a field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillAt.field_eq`: off the sleeve nothing moves.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillAt.field_ne_zero`: there are no further zeros.
-/

open Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- If sets are large near each place of a slide, then one of them contains all places and speeds
near a given place, at one distance. -/
theorem exists_pos_forall_exists_mem {V : ℝ → Set (ℝ × ℝ)}
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, V s ∈ 𝓝 (s, 0)) : ∃ κ > 0, ∀ s₀ ∈ Icc (0 : ℝ) 1,
      ∃ s ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, |p.1 - s₀| ≤ κ ∧ |p.2| ≤ κ → p ∈ V s := by
  obtain ⟨W, hW, h1⟩ := lebesgue_number_lemma_nhds' (K := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})
    (U := fun p _ => V p.1) (isCompact_Icc.prod isCompact_singleton) (by
      rintro ⟨s, r⟩ ⟨hs, rfl : r = 0⟩
      exact hV s hs)
  obtain ⟨κ, hκ, hκW⟩ := Metric.mem_uniformity_dist.1 hW
  refine ⟨κ / 2, half_pos hκ, fun s₀ hs₀ => ?_⟩
  obtain ⟨y, h2⟩ := h1 (s₀, 0) ⟨hs₀, rfl⟩
  refine ⟨y.1.1, y.2.1, fun p hp => h2 (hκW ?_)⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm, zero_sub, abs_neg]
  exact ⟨hp.1.trans_lt (half_lt_self hκ), hp.2.trans_lt (half_lt_self hκ)⟩

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The fields are continuous in the place and the speed. -/
theorem IsSpeedFamily.continuous_field {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {a b η : ℝ} {Γ : ℝ → ℝ → ExactField o}
    (h : IsSpeedFamily K Θ Z n a b η Γ) :
    Continuous fun q : (ℝ × ℝ) × M => (Γ q.1.1 q.1.2).field q.2 := by
  have h1 := (LargeField.isFrameFamily_const (W := ℝ × ℝ) (K 0).isFrame).frameCurl
    (he := fun _ => (K 0).isFrame) (c := fun p => formField (K 0).frame (Γ p.1 p.2).form)
      h.contMDiff_form
  refine h1.continuous.congr fun q => funext fun k => ?_
  refine (frameCurl_formField (K 0).isFrame (Γ q.1.1 q.1.2).isSmoothForm k q.2).trans ?_
  rw [ExactField.field_apply, h.frame_eq]
  rfl

/-- **An isotopy carries the lines** of a field to those of the fields whose one-form it carries. -/
theorem ExactField.exists_vector_eq_smul_mfderiv [T2Space M] {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΘ : IsCompactlySupportedIsotopy (𝓡 3) Θ) {G K : ExactField o} {s : ℝ}
    (h : pullback (𝓡 3) (𝓡 3) (Θ s) K.form = G.form) (y : M) :
    ∃ k : ℝ, 0 < k ∧ K.vector (K.field (Θ s y)) (Θ s y) =
      k • mfderiv (𝓡 3) (𝓡 3) (Θ s) y (G.vector (G.field y) y) := by
  obtain ⟨C, -, -, hC, -⟩ := G.exists_copies hΘ
  have h1 : (C s).form = K.form := by
    funext x
    obtain ⟨y, rfl⟩ := (Θ s).surjective x
    ext v
    obtain ⟨u, hu⟩ := ((Θ s).mfderivToContinuousLinearEquiv (by simp) y).surjective (v 0)
    obtain rfl : (fun _ => mfderiv (𝓡 3) (𝓡 3) (Θ s) y u) = v :=
      funext fun i => hu.trans (congrArg v (Subsingleton.elim 0 i))
    exact ((hC s).form_apply y u).trans (congrArg (fun η => η y fun _ => u) h).symm
  obtain ⟨k, hk, h2⟩ := exists_vector_eq_smul_vector (F := C s) (N := K) (x := Θ s y) (by rw [h1])
  exact ⟨k, hk, h2.trans (congrArg (k • ·) ((hC s).mfderiv_field y).symm)⟩

end

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)

/-- The handle `j` without its core. Lines slide here. -/
def sleeve : Set M := closure (N.handle j '' (ball 0 B \ ball 0 (H.radius 0)))

variable {N j}

theorem sleeve_subset (hA : IsClosed A) : N.sleeve j ⊆ A :=
  closure_minimal (image_subset_iff.2 fun _ hp => N.handle_subset j
    ((N.handle j).map_source ((N.isScaled j).source_eq ▸ hp.1))) hA

/-- The sleeve of a handle does not meet the zeros. -/
theorem handle_zero_notMem_sleeve (hB : H.radius 0 < B) (i : Fin g ⊕ Fin g) :
    N.handle i 0 ∉ N.sleeve j := by
  have hR := H.radius_pos (le_refl (0 : ℝ))
  have hs (i : Fin g ⊕ Fin g) : (N.handle i).source = ball 0 B := (N.isScaled i).source_eq
  obtain rfl | hij := eq_or_ne i j
  · refine disjoint_left.1 (Disjoint.closure_right ?_
      ((N.handle i).isOpen_image_of_subset_source isOpen_ball (hs i ▸ ball_subset_ball hB.le)))
        ⟨0, mem_ball_self hR, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have h1 := (N.handle i).injOn (hs i ▸ hq.1) (hs i ▸ ball_subset_ball hB.le hp) hqp
    exact hq.2 (h1 ▸ hp)
  · refine disjoint_left.1 (Disjoint.closure_right ?_ (N.handle i).open_target)
      ((N.handle i).map_source (hs i ▸ mem_ball_self (hR.trans hB)))
    refine (N.disjoint hij).mono subset_union_left (subset_union_of_subset_left ?_ _)
    rintro _ ⟨p, hp, rfl⟩
    exact (N.handle j).map_source (hs j ▸ hp.1)

variable {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- Near the plane of the neck the moving part of the line lies in the sleeve. -/
theorem IsSlide.eventually_image_subset (h : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B) :
    ∀ᶠ ζ in 𝓝[>] 0, (fun p : ℂ × ℝ => N.neck j (p.1 + E.curve (0, p.2), p.2)) ''
      (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
        N.handle j '' (ball 0 B \ ball 0 (H.radius 0)) := by
  have hR0 := H.radius_pos (le_refl (0 : ℝ))
  have h0 : 0 < π * H.radius 0 ^ 2 / (|w| + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT h0, Ioc_mem_nhdsGT one_pos] with ζ hζ hζ1
  rintro _ ⟨p, ⟨hp, ht⟩, rfl⟩
  set q := neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2) with hq
  have h1 := H.strictMono_radius.monotone (show 0 ≤ p.2 by linarith [ht.1, hζ1.2, h.isFlat.one_le])
  have h2 := H.strictMono_radius (show p.2 < d + 1 by linarith [ht.2, hζ1.2, h.isFlat.le_sub])
  have hR := hR0.trans_le h1
  have h3 : |q 2| ≤ 1 := by
    have h3 : q 2 = w * p.1.im / (π * H.radius p.2 ^ 2) := by
      rw [hq, neckPoint_eq]
      simp
    have h4 := (Complex.abs_im_le_norm p.1).trans (mem_closedBall_zero_iff.1 hp)
    rw [h3, abs_div, abs_mul, abs_of_pos (by positivity : 0 < π * H.radius p.2 ^ 2)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    have h5 := (le_div_iff₀ (by positivity)).1 hζ.2
    have h6 : |w| * |p.1.im| ≤ |w| * (ζ / 2) := mul_le_mul_of_nonneg_left h4 (abs_nonneg w)
    have h7 : π * H.radius 0 ^ 2 ≤ π * H.radius p.2 ^ 2 := by gcongr
    nlinarith [abs_nonneg w, hζ.1]
  have h4 : ‖q‖ ^ 2 = H.radius p.2 ^ 2 + q 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neckPoint_sq_add_sq]
  refine ⟨q, ⟨mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_), fun h5 => ?_⟩, rfl⟩
  · nlinarith [abs_le.1 h3]
  · exact (mem_ball_zero_iff.1 h5).not_ge (h1.trans (le_of_sq_le_sq (by linarith [sq_nonneg (q 2)])
      (norm_nonneg q)))

/-- **Off the sleeve nothing moves**, and the frame is that of the aligned field. -/
theorem IsSlide.eq_of_notMem_sleeve (hK : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B) {y : M}
    (hy : y ∉ N.sleeve j) : (∀ s, Θ s y = y) ∧ ∀ k, (K 0).frame k y = N.frame k y := by
  refine hK.eq_of_notMem y fun ⟨p, ⟨hp, hp2⟩, hpy⟩ => hy (subset_closure ⟨p, ?_, hpy⟩)
  have hR0 := H.radius_pos (le_refl (0 : ℝ))
  have h1 := H.strictMono_radius.monotone (show (0 : ℝ) ≤ E.first by linarith [hK.isFlat.one_le])
  have h2 := H.strictMono_radius (show E.last < d + 1 by linarith [hK.isFlat.le_sub])
  have h3 : ‖p‖ ^ 2 = √(p 0 ^ 2 + p 1 ^ 2) ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
  have h4 := h1.trans hp.1
  refine ⟨mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by linarith [hp.2]) ?_), fun h5 => ?_⟩
  · nlinarith [hp.2, abs_le.1 hp2]
  · exact (mem_ball_zero_iff.1 h5).not_ge (h4.trans (le_of_sq_le_sq (by linarith [sq_nonneg (p 2)])
      (norm_nonneg p)))

/-- The slide from one place to another one rests there, too. -/
theorem IsSlide.apply_symm_eq (hK : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B) {y : M}
    (hy : y ∉ N.sleeve j) (s s' : ℝ) : Θ s ((Θ s').symm y) = y := by
  have h1 := (hK.eq_of_notMem_sleeve hB hy).1
  have h2 : (Θ s').symm y = y := by
    conv_lhs => rw [← h1 s']
    exact (Θ s').symm_apply_apply y
  rw [h2, h1 s]

variable {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o}

/-- There the one-forms do not change, for all places and speeds. -/
theorem IsSlide.form_eq (hK : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B)
    (hn : n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0)))
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ) (s r : ℝ) {y : M} (hy : y ∉ N.sleeve j) :
    (Γ s r).form y = (K 0).form y := by
  have h1 := hΓ.form_eq s r y fun h => hy (subset_closure (hn h))
  rw [(hK.eq_of_notMem_sleeve hB hy).1 s] at h1
  rw [h1, ← hK.pullback_form s]
  refine ((pullback_eq_of_eventuallyEq (g := fun y => y) _ ?_).trans (pullback_id_at _ y)).symm
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
    using (hK.eq_of_notMem_sleeve hB hz).1 s

variable {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o} {s₁ : ℝ}

/-- **Off the sleeve** the fields of a slide are the static field that it passes. -/
theorem IsStillAt.field_eq (hKG : N.IsStillAt j E K x x' G s₁) (hK : N.IsSlide j E Θ K)
    (hB : H.radius (d + 1) + 1 ≤ B)
    (hn : n '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
      N.handle j '' (ball 0 B \ ball 0 (H.radius 0)))
    (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ) (s r : ℝ) {y : M} (hy : y ∉ N.sleeve j) :
    (Γ s r).field y = G.field y := by
  have hcalm : y ∈ N.calm x x' j := by
    by_cases h1 : y ∈ (N.handle j).target
    · refine .inl (.inr ⟨(N.handle j).symm y, ?_, (N.handle j).right_inv h1⟩)
      by_contra h2
      exact hy (subset_closure ⟨_, ⟨(N.isScaled j).source_eq ▸ (N.handle j).map_target h1,
        fun h3 => h2 (ball_subset_closedBall h3)⟩, (N.handle j).right_inv h1⟩)
    · exact .inr h1
  refine (ExactField.field_eq_of_eventually (G := K s₁) ?_ fun k => by
    rw [hΓ.frame_eq, hK.frame_eq s₁]).trans (hKG.eventually_eq.self_of_nhdsSet y hcalm).1
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
  rw [hK.form_eq hB hn hΓ s r hz, ← hΓ.eq_static s₁, hK.form_eq hB hn hΓ s₁ 0 hz]

/-- The slide carries the lines of its fields to each other. -/
theorem IsSlide.exists_vector_eq_smul [T2Space M] (hK : N.IsSlide j E Θ K) (s s' : ℝ) (y : M) :
    ∃ k : ℝ, 0 < k ∧ (K s).vector ((K s).field (Θ s ((Θ s').symm y))) (Θ s ((Θ s').symm y)) =
      k • mfderiv (𝓡 3) (𝓡 3) ((Θ s').symm.trans (Θ s)) y ((K s').vector ((K s').field y) y) := by
  obtain ⟨z, hz⟩ : ∃ z, Θ s' z = y := (Θ s').surjective y
  subst hz
  obtain ⟨k, hk, h1⟩ :=
    ExactField.exists_vector_eq_smul_mfderiv hK.isIsotopy (hK.pullback_form s) z
  obtain ⟨k₁, hk₁, h2⟩ :=
    ExactField.exists_vector_eq_smul_mfderiv hK.isIsotopy (hK.pullback_form s') z
  have h3 : (Θ s').symm.trans (Θ s) ∘ Θ s' = Θ s :=
    funext fun y => congrArg (Θ s) ((Θ s').symm_apply_apply y)
  have h4 := mfderiv_comp z (((Θ s').symm.trans (Θ s)).contMDiff.mdifferentiableAt (by simp))
    ((Θ s').contMDiff.mdifferentiableAt (by simp))
  rw [h3] at h4
  let V (w : M) : EuclideanSpace ℝ (Fin 3) := (K s).vector ((K s).field w) w
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) ((Θ s').symm.trans (Θ s)) (Θ s' z)
  refine ⟨k / k₁, div_pos hk hk₁, (congrArg V (congrFun h3 z)).trans (h1.trans ?_)⟩
  let v : EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (Θ s') z ((K 0).vector ((K 0).field z) z)
  rw [h4]
  refine Eq.symm ((congrArg (fun v => (k / k₁) • D v) h2).trans ?_)
  change (k / k₁) • D (k₁ • v) = k • D v
  rw [map_smul, smul_smul, div_mul_cancel₀ _ hk₁.ne']

/-- **The fields of a slide have no further zeros.** -/
theorem IsStillAt.field_ne_zero [T2Space M] (hKG : N.IsStillAt j E K x x' G s₁)
    (hK : N.IsSlide j E Θ K) (hB : H.radius (d + 1) + 1 ≤ B)
    (hG : ∀ y, G.field y = 0 → N.field y = 0) (s : ℝ) {y : M} (hy : N.field y ≠ 0) :
    (K s).field y ≠ 0 := fun h0 => by
  have hB0 : H.radius 0 < B := by
    have h1 := hK.isFlat
    linarith [H.strictMono_radius (show 0 < d + 1 by linarith [h1.one_le, h1.lt, h1.le_sub])]
  obtain ⟨z, hz⟩ : ∃ z, (Θ s₁).symm.trans (Θ s) z = y := ((Θ s₁).symm.trans (Θ s)).surjective y
  subst hz
  obtain ⟨k, hk, h1⟩ := hK.exists_vector_eq_smul s s₁ z
  have h2 : (K s).vector ((K s).field (Θ s ((Θ s₁).symm z))) (Θ s ((Θ s₁).symm z)) = 0 := by
    rw [show (K s).field (Θ s ((Θ s₁).symm z)) = 0 from h0]
    simp [ExactField.vector]
  have h3 : (K s₁).field z = 0 := by
    have h3 := (smul_eq_zero.1 (h1.symm.trans h2)).resolve_left hk.ne'
    have h4 := (((Θ s₁).symm.trans (Θ s)).mfderivToContinuousLinearEquiv (by simp)
      z).map_eq_zero_iff.1 h3
    rw [← (K s₁).coord_vector z ((K s₁).field z), h4, map_zero]
  have h4 : N.field z = 0 := hG z (hKG.eq_zero z 1 (by simp) (by simp [h3]))
  obtain ⟨i, rfl⟩ := N.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hB0) h4
  exact hy ((congrArg N.field
    (hK.apply_symm_eq hB (handle_zero_notMem_sleeve hB0 i) s s₁)).trans h4)

end AlignedField

end SeibergWitten.HeegaardPlug
