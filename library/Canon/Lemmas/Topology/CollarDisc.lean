/-
The disc made of the closed unit disc and a collar of the unit circle outside it.
-/
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Gluing a collar to the closed unit disc

Let `f` be a continuous injective map of the cylinder `Circle × [0, 1]` into the plane which
maps the circle at level `0` onto the unit circle and takes its values outside the open unit
disc: a closed collar of the unit circle, on the outside.  The closed unit disc and the collar
together make a closed disc: the image of the closed unit disc under a continuous injective map
`e`, which is `z ↦ 2z` on the disc of radius `1 / 2` and runs through the collar on the rest, so
that the unit circle is mapped onto the circle at level `1` of the collar.

* `Jordan.exists_disc_of_collar`: the statement.
-/

open Set Metric

namespace Jordan

/-- **The closed unit disc with a collar is a disc.**  Let `f` be a continuous injective map of
`Circle × [0, 1]` into the plane that maps the circle at level `0` onto the unit circle and has
no value in the open unit disc.  Then there is a continuous injective map `e` of the closed unit
disc, with `e 0 = 0`, whose image is the union of the closed unit disc and the image of `f`, and
which maps the unit circle onto the image of the circle at level `1`. -/
theorem exists_disc_of_collar {f : Circle × ℝ → ℂ} (hf : ContinuousOn f (univ ×ˢ Icc 0 1))
    (hinj : InjOn f (univ ×ˢ Icc 0 1)) (h0 : f '' (univ ×ˢ {0}) = sphere 0 1)
    (hn : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, 1 ≤ ‖f p‖) :
    ∃ e : ℂ → ℂ, e 0 = 0 ∧ ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
      e '' closedBall 0 1 = closedBall 0 1 ∪ f '' (univ ×ˢ Icc 0 1) ∧
      e '' sphere 0 1 = f '' (univ ×ˢ {1}) := by
  classical
  have hmem0 : ∀ ζ : Circle, (ζ, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun ζ =>
    ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
  -- the circle at level `0` is a homeomorphism of the circle
  have hsph : ∀ ζ : Circle, f (ζ, 0) ∈ sphere (0 : ℂ) 1 := fun ζ =>
    h0 ▸ mem_image_of_mem f ⟨mem_univ _, rfl⟩
  set h : Circle → Circle := fun ζ => ⟨f (ζ, 0), hsph ζ⟩ with hh
  have hhc : Continuous h :=
    (hf.comp_continuous (continuous_id.prodMk continuous_const) hmem0).subtype_mk _
  have hhi : Function.Injective h := fun ζ ξ hζξ =>
    (Prod.ext_iff.1 (hinj (hmem0 ζ) (hmem0 ξ) (congrArg Subtype.val hζξ))).1
  have hhs : Function.Surjective h := fun ξ => by
    have hξ : (ξ : ℂ) ∈ f '' (univ ×ˢ {0}) := by
      rw [h0]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe ξ)
    obtain ⟨⟨ζ, t⟩, ⟨-, ht⟩, hζ⟩ := hξ
    have ht0 : t = 0 := ht
    subst ht0
    exact ⟨ζ, Circle.ext hζ⟩
  let H : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hhi, hhs⟩) hhc
  have hH : ∀ ξ : Circle, f (H.symm ξ, 0) = ξ := fun ξ =>
    congrArg Subtype.val (H.apply_symm_apply ξ)
  have hHh : ∀ ζ : Circle, H.symm (h ζ) = ζ := fun ζ => H.symm_apply_apply ζ
  -- the map: twice the point on the disc of radius `1 / 2`, the collar beyond
  set e : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 / 2 then 2 * z else f (H.symm (dir z), 2 * ‖z‖ - 1)
    with he
  have he₁ : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → e z = 2 * z := fun z hz => if_pos hz
  have he₂ : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → e z = f (H.symm (dir z), 2 * ‖z‖ - 1) := fun z hz => by
    rcases hz.eq_or_lt with hz' | hz'
    · have hz0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hz'
        norm_num at hz'
      rw [he₁ z hz'.ge, ← hz', show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hH, coe_dir hz0,
        ← hz']
      push_cast
      ring
    · exact if_neg (not_le.2 hz')
  have hmaps : MapsTo (fun z : ℂ => (H.symm (dir z), 2 * ‖z‖ - 1))
      {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (univ ×ˢ Icc 0 1) := fun z hz =>
    ⟨mem_univ _, by constructor <;> linarith [hz.1, hz.2]⟩
  -- continuity
  have hcov : closedBall (0 : ℂ) 1 =
      closedBall 0 (1 / 2) ∪ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    ext z
    simp only [mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
    constructor
    · intro hz
      rcases le_total ‖z‖ (1 / 2) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hz⟩
    · rintro (h1 | ⟨-, h1⟩)
      · linarith
      · exact h1
  have hc₁ : ContinuousOn e (closedBall 0 (1 / 2)) :=
    (continuous_const.mul continuous_id).continuousOn.congr fun z hz =>
      he₁ z (mem_closedBall_zero_iff.1 hz)
  have hc₂ : ContinuousOn e {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    have hne : {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ {0}ᶜ := fun z hz hz0 => by
      rw [mem_singleton_iff.1 hz0, mem_ofPred_eq, norm_zero] at hz
      norm_num at hz
    have h1 : ContinuousOn (fun z : ℂ => (H.symm (dir z), 2 * ‖z‖ - 1))
        {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (H.symm.continuous.comp_continuousOn (continuousOn_dir.mono hne)).prodMk
        ((continuous_const.mul continuous_norm).sub continuous_const).continuousOn
    exact (hf.comp h1 hmaps).congr fun z hz => he₂ z hz.1
  have hcont : ContinuousOn e (closedBall 0 1) := by
    rw [hcov]
    exact hc₁.union_of_isClosed hc₂ isClosed_closedBall
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  -- beyond the level `0` the collar is outside the closed unit disc
  have hout : ∀ (ζ : Circle) (t : ℝ), 0 < t → t ≤ 1 → 1 < ‖f (ζ, t)‖ := by
    intro ζ t ht ht1
    have hmem : (ζ, t) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, ht.le, ht1⟩
    refine lt_of_le_of_ne (hn _ hmem) fun h1 => ?_
    have h2 : f (ζ, t) ∈ f '' (univ ×ˢ {0}) := by
      rw [h0]
      exact mem_sphere_zero_iff_norm.2 h1.symm
    obtain ⟨⟨ξ, s⟩, ⟨-, hs⟩, hξ⟩ := h2
    have hs0 : s = 0 := hs
    subst hs0
    exact ht.ne (Prod.ext_iff.1 (hinj (hmem0 ξ) hmem hξ)).2
  have hlt : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ ≤ 1 → 1 < ‖e z‖ := fun z hz hz1 => by
    rw [he₂ z hz.le]
    exact hout _ _ (by linarith) (by linarith)
  have hle : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖e z‖ ≤ 1 := fun z hz => by
    rw [he₁ z hz, norm_mul, Complex.norm_ofNat]
    linarith
  have hinjE : InjOn e (closedBall 0 1) := by
    intro z hz w hw hzw
    rw [mem_closedBall_zero_iff] at hz hw
    rcases le_or_gt ‖z‖ (1 / 2) with hz1 | hz1 <;> rcases le_or_gt ‖w‖ (1 / 2) with hw1 | hw1
    · rw [he₁ z hz1, he₁ w hw1] at hzw
      exact mul_left_cancel₀ two_ne_zero hzw
    · exact absurd (hzw ▸ hle z hz1) (not_le.2 (hlt w hw1 hw))
    · exact absurd (hzw ▸ hle w hw1) (not_le.2 (hlt z hz1 hz))
    · rw [he₂ z hz1.le, he₂ w hw1.le] at hzw
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hinj (hmaps ⟨hz1.le, hz⟩) (hmaps ⟨hw1.le, hw⟩) hzw)
      have hnz : ‖z‖ = ‖w‖ := by
        have h6 : 2 * ‖z‖ - 1 = 2 * ‖w‖ - 1 := h5
        linarith
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      have hd : dir z = dir w := H.symm.injective h4
      rw [← norm_mul_dir hz0, ← norm_mul_dir hw0, hnz, hd]
  refine ⟨e, ?_, hcont, hinjE, ?_, ?_⟩
  · rw [he₁ 0 (by rw [norm_zero]; norm_num), mul_zero]
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz
      rcases le_or_gt ‖z‖ (1 / 2) with hz1 | hz1
      · exact Or.inl (mem_closedBall_zero_iff.2 (hle z hz1))
      · rw [he₂ z hz1.le]
        exact Or.inr (mem_image_of_mem f (hmaps ⟨hz1.le, hz⟩))
    · rintro w (hw | ⟨⟨ζ, t⟩, ⟨-, ht⟩, rfl⟩)
      · rw [mem_closedBall_zero_iff] at hw
        have hw2 : ‖w / 2‖ ≤ 1 / 2 := by
          rw [norm_div, Complex.norm_ofNat]
          linarith
        refine ⟨w / 2, mem_closedBall_zero_iff.2 (by linarith), ?_⟩
        rw [he₁ _ hw2]
        ring
      · have hr : 0 < (1 + t) / 2 := by linarith [ht.1]
        have hzn : ‖(((1 + t) / 2 : ℝ) : ℂ) * (h ζ : ℂ)‖ = (1 + t) / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
        refine ⟨(((1 + t) / 2 : ℝ) : ℂ) * (h ζ : ℂ), mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [hzn]
          linarith [ht.2]
        · rw [he₂ _ (by rw [hzn]; linarith [ht.1]), dir_ofReal_mul hr, hHh, hzn,
            show 2 * ((1 + t) / 2) - 1 = t by ring]
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [he₂ z (by rw [hz]; norm_num), hz, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
      exact mem_image_of_mem f ⟨mem_univ _, rfl⟩
    · rintro _ ⟨⟨ζ, t⟩, ⟨-, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst ht1
      have hd : dir (h ζ : ℂ) = h ζ := by
        have h1 := dir_ofReal_mul one_pos (h ζ)
        rwa [Complex.ofReal_one, one_mul] at h1
      refine ⟨(h ζ : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
      rw [he₂ _ (by rw [Circle.norm_coe]; norm_num), Circle.norm_coe, hd, hHh,
        show (2 : ℝ) * 1 - 1 = 1 by norm_num]

end Jordan
