/-
Arcs in an annulus and the pieces into which they cut it.
-/
import Canon.Lemmas.ComplementaryLemmas.CutSurface.AnnulusCollar
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Arcs in an annulus

The annulus `Circle × [-1, 1]` is seen in the plane, where arcs do not separate and two compact sets
with connected intersection separate no more than each of them does (Janiszewski's theorem).

## Main results

* `Sutured.TraceClass.isPreconnected_strip_sdiff`: an arc between the two edges does not separate
  the annulus.
* `Sutured.TraceClass.not_isPreconnected_strip_sdiff`: an arc with both ends in one edge separates
  it.
-/

open Set Function Filter Topology Metric Jordan

noncomputable section

namespace Sutured.TraceClass

/-- The cylinder in the plane. -/
def toPlane (p : Circle × ℝ) : ℂ := ComplementaryLemmas.Annulus.polar p

theorem isEmbedding_toPlane : IsEmbedding toPlane :=
  Units.isEmbedding_val₀.comp ComplementaryLemmas.Annulus.polar.isEmbedding

theorem norm_toPlane (p : Circle × ℝ) : ‖toPlane p‖ = Real.exp p.2 := by
  show ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- An arc between the edges of an annulus does not separate it. -/
theorem isPreconnected_strip_sdiff {a : Set (Circle × ℝ)} {p q : Circle × ℝ} (ha : IsArc a p q)
    (hp : ∀ x ∈ a, x.2 = -1 → x = p) (hq : ∀ x ∈ a, x.2 = 1 → x = q) :
    IsPreconnected ({x : Circle × ℝ | x.2 ∈ Icc (-1 : ℝ) 1} \ a) := by
  have hP := isEmbedding_toPlane
  have ha' := ha.image hP.continuous.continuousOn hP.injective.injOn
  set V : Set (Circle × ℝ) := univ ×ˢ Ioo (-1 : ℝ) 1
  have hV : IsPreconnected V := isPreconnected_univ.prod isPreconnected_Ioo
  have hVs : ∀ {t : ℝ}, t = -1 ∨ t = 1 → toPlane '' V ⊆ (sphere 0 (Real.exp t))ᶜ := fun ht => by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ h
    rw [mem_sphere_zero_iff_norm, norm_toPlane, Real.exp_eq_exp] at h
    rcases ht with rfl | rfl
    exacts [hx.1.ne' h, hx.2.ne h]
  have hone : ∀ {t : ℝ} {z : Circle × ℝ}, (∀ x ∈ a, x.2 = t → x = z) →
      (toPlane '' a ∩ sphere 0 (Real.exp t)).Subsingleton := fun {t z} h => by
    have : ∀ w ∈ toPlane '' a ∩ sphere 0 (Real.exp t), w = toPlane z := by
      rintro _ ⟨⟨x, hx, rfl⟩, hw⟩
      rw [mem_sphere_zero_iff_norm, norm_toPlane, Real.exp_eq_exp] at hw
      rw [h x hx hw]
    exact fun w hw w' hw' => (this w hw).trans (this w' hw').symm
  -- the open annulus
  have key : IsPreconnected (V \ a) := by
    rcases (V \ a).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]
      exact isPreconnected_empty
    suffices hsub : V \ a ⊆ connectedComponentIn (V \ a) x by
      rw [hsub.antisymm (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    intro y hy
    have h1 : toPlane y ∈ connectedComponentIn (toPlane '' a)ᶜ (toPlane x) :=
      ha'.isPreconnected_compl.subset_connectedComponentIn
        (fun h => hx.2 (hP.injective.mem_set_image.1 h)) Subset.rfl
        (fun h => hy.2 (hP.injective.mem_set_image.1 h))
    have h2 : ∀ {t : ℝ}, t = -1 ∨ t = 1 →
        toPlane y ∈ connectedComponentIn (sphere 0 (Real.exp t))ᶜ (toPlane x) := fun ht =>
      (hV.image _ hP.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hx.1) (hVs ht) (mem_image_of_mem _ hy.1)
    have h3 := mem_connectedComponentIn_union ha'.isCompact (isCompact_sphere _ _)
      (hone hp).isPreconnected h1 (h2 (.inl rfl))
    have h4 := mem_connectedComponentIn_union (ha'.isCompact.union (isCompact_sphere _ _))
      (isCompact_sphere _ _) (Subsingleton.isPreconnected ?_) h3 (h2 (.inr rfl))
    · set D := connectedComponentIn (toPlane '' a ∪ sphere 0 (Real.exp (-1)) ∪
        sphere 0 (Real.exp 1))ᶜ (toPlane x)
      have hD : IsPreconnected D := isPreconnected_connectedComponentIn
      have hDs : D ⊆ (toPlane '' a ∪ sphere 0 (Real.exp (-1)) ∪ sphere 0 (Real.exp 1))ᶜ :=
        connectedComponentIn_subset _ _
      have hxD : toPlane x ∈ D :=
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h4⟩)
      have hDP : D ⊆ toPlane '' (V \ a) := fun w hw => by
        have ho := (hD.image norm continuous_norm.continuousOn).ordConnected
        have hn : ∀ t : ℝ, t = -1 ∨ t = 1 → Real.exp t ∉ norm '' D := by
          rintro t ht ⟨w, hw, hwt⟩
          rcases ht with rfl | rfl
          · exact hDs hw (.inl (.inr (mem_sphere_zero_iff_norm.2 hwt)))
          · exact hDs hw (.inr (mem_sphere_zero_iff_norm.2 hwt))
        have hx1 : ‖toPlane x‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) := by
          rw [norm_toPlane]
          exact ⟨Real.exp_lt_exp.2 hx.1.2.1, Real.exp_lt_exp.2 hx.1.2.2⟩
        have hw1 : Real.exp (-1) < ‖w‖ := by
          by_contra! h
          exact hn _ (.inl rfl) (ho.out (mem_image_of_mem _ hw) (mem_image_of_mem _ hxD)
            ⟨h, hx1.1.le⟩)
        have hw2 : ‖w‖ < Real.exp 1 := by
          by_contra! h
          exact hn _ (.inr rfl) (ho.out (mem_image_of_mem _ hxD) (mem_image_of_mem _ hw)
            ⟨hx1.2.le, h⟩)
        obtain ⟨z, hz⟩ := ComplementaryLemmas.Annulus.polar.surjective
          (Units.mk0 w (norm_pos_iff.1 ((Real.exp_pos _).trans hw1)))
        obtain rfl : toPlane z = w := congrArg Units.val hz
        rw [norm_toPlane, Real.exp_lt_exp] at hw1 hw2
        exact mem_image_of_mem _ ⟨⟨mem_univ _, hw1, hw2⟩,
          fun h => hDs hw (.inl (.inl (mem_image_of_mem _ h)))⟩
      refine IsPreconnected.subset_connectedComponentIn (s := toPlane ⁻¹' D) ?_ hxD (fun z hz => ?_)
        h4
      · rwa [← hP.isInducing.isPreconnected_image, image_preimage_eq_of_subset
          (hDP.trans (image_subset_range _ _))]
      · exact hP.injective.mem_set_image.1 (hDP hz)
    · refine (hone hq).anti fun w hw => ⟨hw.1.resolve_right fun h => ?_, hw.2⟩
      have := (mem_sphere_zero_iff_norm.1 h).symm.trans (mem_sphere_zero_iff_norm.1 hw.2)
      rw [Real.exp_eq_exp] at this
      norm_num at this
  -- the edges
  refine key.subset_closure (sdiff_subset_sdiff_left fun x hx => ⟨hx.2.1.le, hx.2.2.le⟩)
    fun x hx => ?_
  have hcl : x ∈ closure V := by
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    exact ⟨mem_univ _, hx.1⟩
  have := ha.isClosed.isOpen_compl.inter_closure ⟨hx.2, hcl⟩
  rwa [inter_comm] at this

/-- An arc with both ends in the upper edge of an annulus separates it. -/
theorem not_isPreconnected_strip_sdiff {a : Set (Circle × ℝ)} {p q : Circle × ℝ} (ha : IsArc a p q)
    (hp : p.2 = 1) (hq : q.2 = 1) (h : ∀ x ∈ a, x ≠ p → x ≠ q → x.2 < 1) :
    ¬ IsPreconnected ({x : Circle × ℝ | x.2 ∈ Icc (-1 : ℝ) 1} \ a) := fun hc => by
  have hP := isEmbedding_toPlane
  have hR : 0 < Real.exp 1 := Real.exp_pos 1
  have ha' := ha.image hP.continuous.continuousOn hP.injective.injOn
  have hJ := isJordanCurve_sphere hR
  have hmem : ∀ {x : Circle × ℝ}, toPlane x ∈ sphere (0 : ℂ) (Real.exp 1) ↔ x.2 = 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm, norm_toPlane, Real.exp_eq_exp]
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs (hmem.2 hp) (hmem.2 hq) ha'.ne
  obtain ⟨hJ₁, hJ₂, hd, hin⟩ := inside_eq_union_of_crosscut hJ h₁ h₂ hun hint ha' (by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxp : x = p
    · exact .inr (.inl (hxp ▸ rfl))
    by_cases hxq : x = q
    · exact .inr (.inr (hxq ▸ rfl))
    refine .inl ?_
    rw [inside_sphere hR, mem_ball_zero_iff, norm_toPlane]
    exact Real.exp_lt_exp.2 (h x hx hxp hxq))
  -- the pieces
  have hT := hc.image _ hP.continuous.continuousOn
  set T := toPlane '' ({x : Circle × ℝ | x.2 ∈ Icc (-1 : ℝ) 1} \ a)
  have hTa : ∀ w ∈ T, w ∉ toPlane '' a := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx.2 (hP.injective.mem_set_image.1 h)
  have hsub : T ⊆ closure (inside (J₁ ∪ toPlane '' a)) ∪ closure (inside (J₂ ∪ toPlane '' a)) := by
    rw [hJ₁.closure_inside, hJ₂.closure_inside]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.2.eq_or_lt with h1 | h1
    · rcases hun.superset (hmem.2 h1) with h2 | h2
      exacts [.inl (.inr (.inl h2)), .inr (.inr (.inl h2))]
    · have : toPlane x ∈ inside (sphere 0 (Real.exp 1)) := by
        rw [inside_sphere hR, mem_ball_zero_iff, norm_toPlane]
        exact Real.exp_lt_exp.2 h1
      rw [hin] at this
      rcases this with (h2 | h2) | h2
      exacts [.inl (.inl h2), .inr (.inl h2), absurd h2.1 (hTa _ (mem_image_of_mem _ hx))]
  have hne : ∀ {J' : Set ℂ}, IsArc J' (toPlane p) (toPlane q) →
      J' ⊆ sphere 0 (Real.exp 1) → (T ∩ J').Nonempty := fun {J'} hA hJ' => by
    obtain ⟨w, hw, hwp, hwq⟩ := hA.exists_mem_ne
    have hw0 : w ≠ 0 := by
      rintro rfl
      have := hJ' hw
      rw [mem_sphere_zero_iff_norm, norm_zero] at this
      exact hR.ne this
    obtain ⟨x, hx⟩ := ComplementaryLemmas.Annulus.polar.surjective (Units.mk0 w hw0)
    obtain rfl : toPlane x = w := congrArg Units.val hx
    have hx1 := hmem.1 (hJ' hw)
    exact ⟨_, mem_image_of_mem _ ⟨⟨by rw [hx1]; norm_num, hx1.le⟩, fun hxa => (h x hxa
      (fun e => hwp (e ▸ rfl)) fun e => hwq (e ▸ rfl)).ne hx1⟩, hw⟩
  obtain ⟨w, hw, h3, h4⟩ := isPreconnected_closed_iff.1 hT _ _ isClosed_closure isClosed_closure
    hsub
    ((hne h₁ (hun ▸ subset_union_left)).mono (inter_subset_inter_right _ (by
      rw [hJ₁.closure_inside]
      exact subset_union_left.trans subset_union_right)))
    ((hne h₂ (hun ▸ subset_union_right)).mono (inter_subset_inter_right _ (by
      rw [hJ₂.closure_inside]
      exact subset_union_left.trans subset_union_right)))
  have hwa := hTa w hw
  rw [hJ₁.closure_inside] at h3
  rw [hJ₂.closure_inside] at h4
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4
  · exact hd.ne_of_mem h3 h4 rfl
  · exact (hin.superset (.inl (.inl h3))).1 (hun ▸ .inr h4)
  · exact hwa h4
  · exact (hin.superset (.inl (.inr h4))).1 (hun ▸ .inl h3)
  · rcases hint.subset ⟨h3, h4⟩ with e | e
    exacts [hwa (e ▸ ha'.left_mem), hwa (e ▸ ha'.right_mem)]
  all_goals exact hwa (by assumption)

end Sutured.TraceClass
