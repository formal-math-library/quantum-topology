/-
Straightening an arc of the plane.
-/
import Canon.Lemmas.Jordan.Access
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Topology.RadialExtension
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.SphereCharts

/-!
# Straightening an arc of the plane

An arc of the plane which can be continued a little beyond both of its end points is carried
onto a straight segment by a homeomorphism of the plane.  The continuation gives access to the
two end points from the complement of the arc; since an arc does not separate the plane, the end
points are joined by a second arc which meets the first one in the end points only.  The two
arcs form a Jordan curve, and by the Schoenflies theorem a homeomorphism of a Jordan curve onto
the unit circle extends to the plane.

## Main statements

* `Jordan.IsJordanCurve.exists_homeomorph_eqOn`: the Schoenflies theorem for the plane, with
  prescribed values on the curve.
* `Jordan.IsArc.exists_isArc_inter_eq`: an arc inside a longer arc lies on a Jordan curve.
* `MarkedSurface.exists_homeomorph_image_eq_segment`: the straightening.
* `MarkedSurface.planarAt_of_isArc`: an arc of the plane is locally a line at its inner points.
-/

open Set Metric Topology

noncomputable section

namespace Jordan

/-! ### The Schoenflies theorem for the plane -/

/-- **The Schoenflies theorem for the plane.**  A homeomorphism of a Jordan curve of the plane
onto the unit circle extends to a homeomorphism of the plane. -/
theorem IsJordanCurve.exists_homeomorph_eqOn {J : Set ℂ} (hJ : IsJordanCurve J) {k : ℂ → ℂ}
    (hk : ContinuousOn k J) (hinj : InjOn k J) (himg : k '' J = sphere (0 : ℂ) 1) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G k J := by
  obtain ⟨γ, hγ, hγinj, rfl⟩ := hJ
  -- a closed disc inside the curve; move its centre to the origin
  obtain ⟨z₀, hz₀⟩ := (isConnected_inside_range hγ hγinj).nonempty
  obtain ⟨a, ha, hball⟩ :=
    Metric.isOpen_iff.1 (Jordan.isOpen_inside (isCompact_range hγ).isClosed) z₀ hz₀
  set τ : ℂ ≃ₜ ℂ := Homeomorph.addRight (-z₀) with hτ
  have hγ₁ : Continuous (τ ∘ γ) := τ.continuous.comp hγ
  have hinj₁ : Function.Injective (τ ∘ γ) := τ.injective.comp hγinj
  have hin : closedBall (0 : ℂ) (a / 2) ⊆ inside (range (τ ∘ γ)) := by
    intro z hz
    rw [range_comp, inside_image]
    refine ⟨z + z₀, hball ?_, by simp [hτ]⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.1 hz).trans_lt (by linarith)
  obtain ⟨b, hb⟩ := (isCompact_range hγ₁).isBounded.subset_ball 0
  obtain ⟨K, -, -, hK, -⟩ := exists_isotopy_sphere hγ₁ hinj₁ (half_pos ha) hin hb
  set ρ : ℝ := 17 * (a / 2) / 18
  have hρ0 : 0 < ρ := by positivity
  -- the curve is carried onto the unit circle
  set Ψ : ℂ ≃ₜ ℂ := τ.trans ((K 1).trans (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ0.ne')))
  have hΨapp : ∀ z, Ψ z = ρ⁻¹ • K 1 (τ z) := fun z => rfl
  have hto : ∀ z ∈ range γ, Ψ z ∈ sphere (0 : ℂ) 1 := by
    rintro _ ⟨ζ, rfl⟩
    have h1 : K 1 (τ (γ ζ)) ∈ sphere (0 : ℂ) ρ := hK ▸ mem_image_of_mem _ ⟨ζ, rfl⟩
    rw [mem_sphere_zero_iff_norm] at h1 ⊢
    rw [hΨapp, norm_smul, h1, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ0),
      inv_mul_cancel₀ hρ0.ne']
  have hfrom : ∀ w ∈ sphere (0 : ℂ) 1, Ψ.symm w ∈ range γ := by
    intro w hw
    have h1 : ρ • w ∈ K 1 '' range (τ ∘ γ) := by
      rw [hK, mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hw,
        Real.norm_eq_abs, abs_of_pos hρ0, mul_one]
    obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := h1
    have h2 : Ψ (γ ζ) = w := by
      rw [hΨapp]
      show ρ⁻¹ • K 1 ((τ ∘ γ) ζ) = w
      rw [hζ, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    rw [← h2, Homeomorph.symm_apply_apply]
    exact ⟨ζ, rfl⟩
  -- the homeomorphism of the unit circle induced by `k`
  have hmem : ∀ x : sphere (0 : ℂ) 1, k (Ψ.symm x) ∈ sphere (0 : ℂ) 1 := fun x =>
    himg.subset (mem_image_of_mem k (hfrom x x.2))
  have hφc : Continuous fun x : sphere (0 : ℂ) 1 => (⟨k (Ψ.symm x), hmem x⟩ : sphere (0 : ℂ) 1) :=
    (hk.comp_continuous (Ψ.symm.continuous.comp continuous_subtype_val)
      fun x => hfrom x x.2).subtype_mk _
  have hφb : Function.Bijective
      fun x : sphere (0 : ℂ) 1 => (⟨k (Ψ.symm x), hmem x⟩ : sphere (0 : ℂ) 1) := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 := hinj (hfrom x x.2) (hfrom y y.2) (congrArg Subtype.val hxy)
      exact Subtype.ext (Ψ.symm.injective h1)
    · obtain ⟨z, hz, hzy⟩ : (y : ℂ) ∈ k '' range γ := himg.superset y.2
      refine ⟨⟨Ψ z, hto z hz⟩, Subtype.ext ?_⟩
      simp only [Homeomorph.symm_apply_apply]
      exact hzy
  set φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hφb) hφc
  refine ⟨Ψ.trans (Homeomorph.radialExtension φ), fun z hz => ?_⟩
  show Homeomorph.radialExtension φ (Ψ z) = k z
  have h1 := Homeomorph.radialExtension_of_mem_sphere φ ⟨Ψ z, hto z hz⟩
  rw [h1]
  show k (Ψ.symm (Ψ z)) = k z
  rw [Homeomorph.symm_apply_apply]

/-! ### An arc inside a longer arc lies on a Jordan curve -/

section Arc

variable {X : Type*} [TopologicalSpace X]

/-- An arc without its first end point is connected. -/
theorem IsArc.isPreconnected_diff_left {A : Set X} {p q : X} (h : IsArc A p q) :
    IsPreconnected (A \ {p}) := by
  refine h.isPreconnected_diff.subset_closure (sdiff_subset_sdiff_right (by simp)) ?_
  rintro x ⟨hx, hxp⟩
  by_cases hxq : x = q
  · rw [hxq]
    exact h.right_mem_closure_diff
  · exact subset_closure ⟨hx, fun hmem => hmem.elim hxp hxq⟩

/-- An arc from `p` which lies in the union of two closed sets with the only common point `p`,
and ends in the second set, lies in the second set. -/
theorem IsArc.subset_of_subset_union {A B₁ B₂ : Set X} {p q : X} (h : IsArc A p q)
    (h₁ : IsClosed B₁) (h₂ : IsClosed B₂) (hsub : A ⊆ B₁ ∪ B₂) (hint : B₁ ∩ B₂ = {p})
    (hq : q ∈ B₂) : A ⊆ B₂ := by
  have hp : p ∈ B₁ ∩ B₂ := hint ▸ mem_singleton p
  have hcover : A \ {p} ⊆ B₂ᶜ ∪ B₁ᶜ := by
    rintro x ⟨-, hxp⟩
    by_cases hx₂ : x ∈ B₂
    · exact Or.inr fun hx₁ => hxp (hint ▸ (⟨hx₁, hx₂⟩ : x ∈ B₁ ∩ B₂))
    · exact Or.inl hx₂
  have hdisj : A \ {p} ∩ (B₂ᶜ ∩ B₁ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx, -⟩, hx₂, hx₁⟩
    exact (hsub hx).elim hx₁ hx₂
  have hqp : q ∈ A \ {p} := ⟨h.right_mem, h.ne.symm⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 h.isPreconnected_diff_left B₂ᶜ B₁ᶜ
    h₂.isOpen_compl h₁.isOpen_compl hcover hdisj with hc | hc
  · exact absurd hq (hc hqp)
  · intro x hx
    by_cases hxp : x = p
    · rw [hxp]
      exact hp.2
    · exact (hsub hx).resolve_left (hc ⟨hx, hxp⟩)

/-- **Access to the end of an arc.**  If an arc lies in a longer arc, off its end points, then
its first end point is the end of an arc which begins outside of it and does not meet it
again. -/
theorem IsArc.exists_isArc_subset_compl_union [T2Space X] {A A' : Set X} {p q p' q' : X}
    (h : IsArc A p q) (h' : IsArc A' p' q') (hsub : A ⊆ A' \ {p', q'}) :
    ∃ x ∈ Aᶜ, ∃ B, IsArc B x p ∧ B ⊆ Aᶜ ∪ {p} := by
  have hp := hsub h.left_mem
  have hpp' : p ≠ p' := fun e => hp.2 (Or.inl e)
  have hpq' : p ≠ q' := fun e => hp.2 (Or.inr e)
  obtain ⟨A₁, A₂, h₁, h₂, hun, hint⟩ := h'.exists_split hp.1 hpp' hpq'
  have hA : A ⊆ A₁ ∪ A₂ := hun ▸ fun x hx => (hsub hx).1
  have hp'A : p' ∉ A := fun hx => (hsub hx).2 (Or.inl rfl)
  have hq'A : q' ∉ A := fun hx => (hsub hx).2 (Or.inr rfl)
  rcases hA h.right_mem with hq | hq
  · -- the arc lies in the first part of the longer arc: the second part gives access
    have hA₁ : A ⊆ A₁ :=
      h.subset_of_subset_union h₂.isClosed h₁.isClosed (by rwa [union_comm])
        (by rwa [inter_comm]) hq
    refine ⟨q', hq'A, A₂, h₂.symm, fun x hx => ?_⟩
    by_cases hxA : x ∈ A
    · exact Or.inr (hint ▸ (⟨hA₁ hxA, hx⟩ : x ∈ A₁ ∩ A₂))
    · exact Or.inl hxA
  · have hA₂ : A ⊆ A₂ := h.subset_of_subset_union h₁.isClosed h₂.isClosed hA hint hq
    refine ⟨p', hp'A, A₁, h₁, fun x hx => ?_⟩
    by_cases hxA : x ∈ A
    · exact Or.inr (hint ▸ (⟨hx, hA₂ hxA⟩ : x ∈ A₁ ∩ A₂))
    · exact Or.inl hxA

end Arc

/-- **An arc inside a longer arc lies on a Jordan curve.**  If an arc of the plane lies in a
longer arc, off its end points, then its end points are joined by a second arc which meets it
in the end points only. -/
theorem IsArc.exists_isArc_inter_eq {A A' : Set ℂ} {p q p' q' : ℂ} (h : IsArc A p q)
    (h' : IsArc A' p' q') (hsub : A ⊆ A' \ {p', q'}) :
    ∃ L, IsArc L p q ∧ A ∩ L = {p, q} := by
  obtain ⟨L, hL, hLsub⟩ := exists_isArc_subset_union_pair h.isClosed.isOpen_compl
    h.isPreconnected_compl h.ne (fun hp => hp h.left_mem)
    (h.exists_isArc_subset_compl_union h' hsub)
    (h.symm.exists_isArc_subset_compl_union h' hsub)
  refine ⟨L, hL, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxA, hxL⟩
    exact (hLsub hxL).resolve_left fun hx => hx hxA
  · rintro x (rfl | rfl)
    · exact ⟨h.left_mem, hL.left_mem⟩
    · exact ⟨h.right_mem, hL.right_mem⟩

end Jordan

namespace MarkedSurface

open Complex

/-! ### The two halves of the unit circle -/

/-- The homeomorphism of the plane which moves every point upwards by `√(1 - x ^ 2)`, where `x`
is its real part: it lifts the segment from `-1` to `1` onto the upper half of the unit circle,
and its inverse lowers the segment onto the lower half. -/
def circleLift : ℂ ≃ₜ ℂ where
  toFun z := z + (Real.sqrt (1 - z.re ^ 2) : ℂ) * I
  invFun z := z - (Real.sqrt (1 - z.re ^ 2) : ℂ) * I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem circleLift_apply (z : ℂ) : circleLift z = z + (Real.sqrt (1 - z.re ^ 2) : ℂ) * I := rfl

theorem circleLift_symm_apply (z : ℂ) :
    circleLift.symm z = z - (Real.sqrt (1 - z.re ^ 2) : ℂ) * I := rfl

theorem circleLift_neg_one : circleLift (-1) = -1 := by simp [circleLift_apply]

theorem circleLift_one : circleLift 1 = 1 := by simp [circleLift_apply]

/-- The points of the segment from `-1` to `1` of the plane are the real numbers of absolute
value at most `1`. -/
theorem mem_segment_neg_one_one {z : ℂ} :
    z ∈ segment ℝ (-1 : ℂ) 1 ↔ ∃ x : ℝ, |x| ≤ 1 ∧ z = x := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b - a, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    simp only [real_smul, ofReal_sub]
    ring
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    refine ⟨(1 - x) / 2, (1 + x) / 2, by linarith, by linarith, by ring, ?_⟩
    simp only [real_smul, ofReal_div, ofReal_sub, ofReal_add, ofReal_one, ofReal_ofNat]
    ring

theorem circleLift_symm_neg_one : circleLift.symm (-1) = -1 :=
  circleLift.symm_apply_eq.2 circleLift_neg_one.symm

theorem circleLift_symm_one : circleLift.symm 1 = 1 :=
  circleLift.symm_apply_eq.2 circleLift_one.symm

/-- The lifted segment, the upper half of the unit circle, is an arc from `-1` to `1`. -/
theorem isArc_circleLift_image :
    Jordan.IsArc (circleLift '' segment ℝ (-1 : ℂ) 1) (-1) 1 := by
  have h := (Jordan.isArc_segment (x := (-1 : ℂ)) (y := 1) (by norm_num)).image
    circleLift.continuous.continuousOn circleLift.injective.injOn
  rwa [circleLift_neg_one, circleLift_one] at h

/-- The lowered segment, the lower half of the unit circle, is an arc from `-1` to `1`. -/
theorem isArc_circleLift_symm_image :
    Jordan.IsArc (circleLift.symm '' segment ℝ (-1 : ℂ) 1) (-1) 1 := by
  have h := (Jordan.isArc_segment (x := (-1 : ℂ)) (y := 1) (by norm_num)).image
    circleLift.symm.continuous.continuousOn circleLift.symm.injective.injOn
  rwa [circleLift_symm_neg_one, circleLift_symm_one] at h

private theorem norm_ofReal_add_sqrt_mul_I {x : ℝ} (hx : |x| ≤ 1) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖(x : ℂ) + ((σ * Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * I‖ = 1 := by
  have h0 : 0 ≤ 1 - x ^ 2 := by
    have := abs_le.1 hx
    nlinarith
  rw [Complex.norm_add_mul_I, mul_pow, hσ, one_mul, Real.sq_sqrt h0]
  norm_num

/-- The lifted and the lowered segment make up the unit circle. -/
theorem circleLift_image_union_symm_image :
    circleLift '' segment ℝ (-1 : ℂ) 1 ∪ circleLift.symm '' segment ℝ (-1 : ℂ) 1 =
      sphere (0 : ℂ) 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_segment_neg_one_one.1 hw
      have h := norm_ofReal_add_sqrt_mul_I hx 1 (by norm_num)
      rwa [one_mul] at h
    · obtain ⟨x, hx, rfl⟩ := mem_segment_neg_one_one.1 hw
      have h := norm_ofReal_add_sqrt_mul_I hx (-1) (by norm_num)
      rw [circleLift_symm_apply, ofReal_re, sub_eq_add_neg, ← neg_mul, ← ofReal_neg]
      rwa [neg_one_mul] at h
  · intro hz
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at h
      nlinarith
    have hx : |z.re| ≤ 1 := hz ▸ Complex.abs_re_le_norm z
    have hmem : (z.re : ℂ) ∈ segment ℝ (-1 : ℂ) 1 := mem_segment_neg_one_one.2 ⟨z.re, hx, rfl⟩
    have hs : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    rcases le_total 0 z.im with him | him
    · refine Or.inl ⟨z.re, hmem, ?_⟩
      rw [circleLift_apply, ofReal_re, hs, abs_of_nonneg him]
      exact Complex.re_add_im z
    · refine Or.inr ⟨z.re, hmem, ?_⟩
      rw [circleLift_symm_apply, ofReal_re, hs, abs_of_nonpos him, ofReal_neg, neg_mul,
        sub_neg_eq_add]
      exact Complex.re_add_im z

/-- The lifted and the lowered segment meet in the points `-1` and `1` only. -/
theorem circleLift_image_inter_symm_image :
    circleLift '' segment ℝ (-1 : ℂ) 1 ∩ circleLift.symm '' segment ℝ (-1 : ℂ) 1 = {-1, 1} := by
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, w', hw', h⟩
    obtain ⟨x, hx, rfl⟩ := mem_segment_neg_one_one.1 hw
    obtain ⟨x', hx', rfl⟩ := mem_segment_neg_one_one.1 hw'
    rw [circleLift_apply, circleLift_symm_apply, ofReal_re, ofReal_re] at h
    have hre : x' = x := by simpa using congrArg Complex.re h
    subst hre
    have him : -Real.sqrt (1 - x' ^ 2) = Real.sqrt (1 - x' ^ 2) := by
      simpa using congrArg Complex.im h
    have h0 : Real.sqrt (1 - x' ^ 2) = 0 := by linarith
    have hle : 1 - x' ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 h0
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    have hx1 : (x' - 1) * (x' + 1) = 0 := by nlinarith
    rw [circleLift_apply, ofReal_re, h0, ofReal_zero, zero_mul, add_zero]
    rcases mul_eq_zero.1 hx1 with e | e
    · right
      have : x' = 1 := by linarith
      rw [mem_singleton_iff, this, ofReal_one]
    · left
      have : x' = -1 := by linarith
      rw [this, ofReal_neg, ofReal_one]
  · rintro (rfl | rfl)
    · exact ⟨⟨-1, left_mem_segment ℝ _ _, circleLift_neg_one⟩,
        ⟨-1, left_mem_segment ℝ _ _, circleLift_symm_neg_one⟩⟩
    · exact ⟨⟨1, right_mem_segment ℝ _ _, circleLift_one⟩,
        ⟨1, right_mem_segment ℝ _ _, circleLift_symm_one⟩⟩

/-! ### Straightening -/

/-- **Straightening an arc.**  An arc of the plane which lies in a longer arc, off its end
points, is carried onto the segment from `-1` to `1` by a homeomorphism of the plane. -/
theorem exists_homeomorph_image_eq_segment {γ γ' : Set ℂ} {c d c' d' : ℂ}
    (hγ : Jordan.IsArc γ c d) (hγ' : Jordan.IsArc γ' c' d') (hsub : γ ⊆ γ' \ {c', d'}) :
    ∃ h : ℂ ≃ₜ ℂ, h c = -1 ∧ h d = 1 ∧ h '' γ = segment ℝ (-1 : ℂ) 1 := by
  -- the arc lies on a Jordan curve
  obtain ⟨L, hL, hint⟩ := hγ.exists_isArc_inter_eq hγ' hsub
  have hJ : Jordan.IsJordanCurve (γ ∪ L) := hγ.isJordanCurve_union hL.symm hint
  -- a homeomorphism of the curve onto the unit circle, the arc going to the upper half
  obtain ⟨g₁, hg₁c, hg₁i, hg₁img, hg₁p, hg₁q⟩ := hγ.exists_map isArc_circleLift_image
  obtain ⟨g₂, hg₂c, hg₂i, hg₂img, hg₂p, hg₂q⟩ := hL.exists_map isArc_circleLift_symm_image
  have heq : EqOn g₁ g₂ (γ ∩ L) := by
    rw [hint]
    rintro x (rfl | rfl)
    · rw [hg₁p, hg₂p]
    · rw [hg₁q, hg₂q]
  have hsep : g₁ '' γ ∩ g₂ '' L ⊆ g₁ '' (γ ∩ L) := by
    rw [hg₁img, hg₂img, circleLift_image_inter_symm_image, hint]
    rintro x (rfl | rfl)
    · exact ⟨c, Or.inl rfl, hg₁p⟩
    · exact ⟨d, Or.inr rfl, hg₁q⟩
  obtain ⟨k, hkc, hkinj, hk₁, hk₂⟩ := Jordan.exists_glue_of_isClosed hγ.isClosed hL.isClosed
    hg₁c hg₂c hg₁i hg₂i heq hsep
  have himg : k '' (γ ∪ L) = sphere (0 : ℂ) 1 := by
    rw [image_union, hk₁.image_eq, hk₂.image_eq, hg₁img, hg₂img,
      circleLift_image_union_symm_image]
  -- extend it to the plane, then lower the upper half of the circle onto the segment
  obtain ⟨G, hG⟩ := hJ.exists_homeomorph_eqOn hkc hkinj himg
  have hGγ : EqOn G g₁ γ := fun x hx => (hG (Or.inl hx)).trans (hk₁ hx)
  refine ⟨G.trans circleLift.symm, ?_, ?_, ?_⟩
  · show circleLift.symm (G c) = -1
    rw [hGγ hγ.left_mem, hg₁p, circleLift_symm_neg_one]
  · show circleLift.symm (G d) = 1
    rw [hGγ hγ.right_mem, hg₁q, circleLift_symm_one]
  · show (circleLift.symm ∘ G) '' γ = segment ℝ (-1 : ℂ) 1
    rw [image_comp, hGγ.image_eq, hg₁img, Homeomorph.image_symm, Homeomorph.preimage_image]

/-- **An arc is locally a line.**  An arc of the plane is locally a line at each of its points
other than the end points: a shorter arc around the point is straightened, and the rest of the
arc is closed and misses the point. -/
theorem planarAt_of_isArc {γ : Set ℂ} {c d z : ℂ} (hγ : Jordan.IsArc γ c d) (hz : z ∈ γ)
    (hzc : z ≠ c) (hzd : z ≠ d) : PlanarAt γ z {w | w.im = 0} := by
  obtain ⟨f, hf, hfinj, rfl, rfl, rfl⟩ := hγ
  obtain ⟨t₀, ht₀, rfl⟩ := hz
  have h0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h => hzc (by rw [← h])
  have h1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h => hzd (by rw [h])
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a shorter arc around the point
  set a : ℝ := t₀ / 2 with ha
  set b : ℝ := (t₀ + 1) / 2 with hb
  have ha0 : 0 < a := by positivity
  have hat : a < t₀ := by linarith
  have htb : t₀ < b := by linarith
  have hb1 : b < 1 := by linarith
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0.le hb1.le
  have haI : a ∈ Icc (0 : ℝ) 1 := hsubI (left_mem_Icc.2 (hat.trans htb).le)
  have hbI : b ∈ Icc (0 : ℝ) 1 := hsubI (right_mem_Icc.2 (hat.trans htb).le)
  have harc : Jordan.IsArc (f '' Icc a b) (f a) (f b) :=
    Jordan.IsArc.of_Icc (hat.trans htb) (hf.mono hsubI) (hfinj.mono hsubI)
  have hsub : f '' Icc a b ⊆ f '' Icc 0 1 \ {f 0, f 1} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨t, hsubI ht, rfl⟩, ?_⟩
    rintro (h | h)
    · have := hfinj (hsubI ht) h01 h
      linarith [ht.1]
    · have := hfinj (hsubI ht) h11 h
      linarith [ht.2]
  obtain ⟨h, hha, hhb, himg⟩ :=
    exists_homeomorph_image_eq_segment harc ⟨f, hf, hfinj, rfl, rfl, rfl⟩ hsub
  -- the point goes to a real number of absolute value less than `1`
  obtain ⟨x₀, hx₀, hzx⟩ : ∃ x : ℝ, |x| ≤ 1 ∧ h (f t₀) = x :=
    mem_segment_neg_one_one.1 (himg.subset ⟨f t₀, ⟨t₀, ⟨hat.le, htb.le⟩, rfl⟩, rfl⟩)
  have hx₀lt : |x₀| < 1 := by
    refine lt_of_le_of_ne hx₀ fun habs => ?_
    rcases (abs_eq zero_le_one).1 habs with e | e
    · have h2 : h (f t₀) = h (f b) := by rw [hzx, e, hhb, ofReal_one]
      have := hfinj ht₀ hbI (h.injective h2)
      linarith
    · have h2 : h (f t₀) = h (f a) := by rw [hzx, e, hha, ofReal_neg, ofReal_one]
      have := hfinj ht₀ haI (h.injective h2)
      linarith
  -- the rest of the arc is closed and misses the point
  have hCsub : Icc 0 a ∪ Icc b 1 ⊆ Icc (0 : ℝ) 1 :=
    union_subset (Icc_subset_Icc le_rfl haI.2) (Icc_subset_Icc hbI.1 le_rfl)
  have hCcl : IsClosed (f '' (Icc 0 a ∪ Icc b 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hf.mono hCsub)).isClosed
  have hzC : f t₀ ∉ f '' (Icc 0 a ∪ Icc b 1) := by
    rintro ⟨t, ht, htz⟩
    have := hfinj (hCsub ht) ht₀ htz
    rcases ht with ht | ht
    · linarith [ht.2]
    · linarith [ht.1]
  -- the chart
  have hV : IsOpen ((f '' (Icc 0 a ∪ Icc b 1))ᶜ ∩ h ⁻¹' ball (x₀ : ℂ) (1 - |x₀|)) :=
    hCcl.isOpen_compl.inter (isOpen_ball.preimage h.continuous)
  have hzV : f t₀ ∈ (f '' (Icc 0 a ∪ Icc b 1))ᶜ ∩ h ⁻¹' ball (x₀ : ℂ) (1 - |x₀|) :=
    ⟨hzC, by rw [mem_preimage, hzx]; exact mem_ball_self (by linarith)⟩
  refine exists_chart_plane hV hzV (h.trans (Homeomorph.addRight (-(x₀ : ℂ)))) ?_ ?_
  · show h (f t₀) + -(x₀ : ℂ) = 0
    rw [hzx, add_neg_cancel]
  · rintro w ⟨hwC, hwball⟩
    have him : (h w + -(x₀ : ℂ)).im = (h w).im := by simp
    show w ∈ f '' Icc 0 1 ↔ (h w + -(x₀ : ℂ)).im = 0
    rw [him]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hta : a < t := by
        by_contra hcon
        exact hwC ⟨t, Or.inl ⟨ht.1, not_lt.1 hcon⟩, rfl⟩
      have htb' : t < b := by
        by_contra hcon
        exact hwC ⟨t, Or.inr ⟨not_lt.1 hcon, ht.2⟩, rfl⟩
      obtain ⟨x, -, hx⟩ := mem_segment_neg_one_one.1
        (himg.subset ⟨f t, ⟨t, ⟨hta.le, htb'.le⟩, rfl⟩, rfl⟩)
      rw [hx, ofReal_im]
    · intro hw0
      have hre : h w = ((h w).re : ℂ) := Complex.ext (by simp) (by simp [hw0])
      have hdist : |(h w).re - x₀| < 1 - |x₀| := by
        have h3 : dist (h w) (x₀ : ℂ) < 1 - |x₀| := hwball
        rw [hre, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
        exact h3
      have habs : |(h w).re| ≤ 1 := by
        have h4 := abs_sub_abs_le_abs_sub (h w).re x₀
        linarith
      have hmem : h w ∈ h '' (f '' Icc a b) :=
        himg.superset (mem_segment_neg_one_one.2 ⟨(h w).re, habs, hre⟩)
      obtain ⟨_, ⟨t, ht, rfl⟩, htw⟩ := hmem
      rw [← h.injective htw]
      exact ⟨t, hsubI ht, rfl⟩

end MarkedSurface
