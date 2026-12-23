import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscModels

/-!
# Two discs that share an arc

Two discs that meet exactly in an arc of both rims form a disc, whose rim is the rest of the two
rims. So do a disc and any finite family of disjoint discs on arcs of its rim.

## Main results

* `Canon.Sutured.IsBigon.exists_union`, `Canon.IsDiscMap.exists_union`
* `Canon.IsDiscMap.exists_union_star`
-/

noncomputable section

open Set Metric Function
open scoped Real

namespace Canon

namespace Sutured

/-- Two bigons that meet exactly along their first arcs, where their parameters agree, form a
disc with the second arcs as rim. -/
theorem IsBigon.exists_union {X : Type*} [TopologicalSpace X] [T2Space X] {A B A' B' : Set X}
    {f g : ℂ → X} (hf : IsBigon A B f) (hg : IsBigon A' B' g)
    (heq : ∀ s ∈ Icc (0 : ℝ) 1, f (Circle.exp (π * s)) = g (Circle.exp (π * s)))
    (hinter : f '' closedBall 0 1 ∩ g '' closedBall 0 1 ⊆
      (fun s => f (Circle.exp (π * s))) '' Icc (0 : ℝ) 1) :
    ∃ h : ℂ → X, IsDiscMap h ∧
      h '' closedBall 0 1 = f '' closedBall 0 1 ∪ g '' closedBall 0 1 ∧
      h '' sphere 0 1 = f '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∪ g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
  classical
  obtain ⟨P₁, P₂, ⟨hc₁, hi₁, -⟩, ⟨hc₂, hi₂, -⟩, hK, hI, hP⟩ := exists_halves
  set D := closedBall (0 : ℂ) 1
  have hcb : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ D := fun t =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  let F : ℂ → X := fun x => if x ∈ P₁ '' D then f (invFunOn P₁ D x) else g (invFunOn P₂ D x)
  have h₁ : ∀ z ∈ D, F (P₁ z) = f z := fun z hz => by
    simp only [F, if_pos (mem_image_of_mem P₁ hz), hi₁.leftInvOn_invFunOn hz]
  have h₂ : ∀ z ∈ D, F (P₂ z) = g z := fun z hz => by
    by_cases h : P₂ z ∈ P₁ '' D
    · obtain ⟨s, hs, e⟩ := hI ⟨h, mem_image_of_mem _ hz⟩
      have hz₂ : z = Circle.exp (π * s) := hi₂ hz (hcb _) (e.symm.trans (hP s hs).1.2.symm)
      have e₁ : P₂ z = P₁ (Circle.exp (π * s)) := e.symm.trans (hP s hs).1.1.symm
      rw [e₁, h₁ _ (hcb _), hz₂, heq s hs]
    · simp only [F, if_neg h, hi₂.leftInvOn_invFunOn hz]
  have himage : F '' D = f '' D ∪ g '' D := by
    conv_lhs => rw [← hK]
    rw [image_union, ← image_comp, ← image_comp]
    exact congrArg₂ _ (image_congr fun z hz => h₁ z hz) (image_congr fun z hz => h₂ z hz)
  -- the lower semicircles make the circle
  have hlow : {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} =
      (fun s : ℝ => (Circle.exp (π * (1 + s)) : ℂ)) '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ : 0 ≤ (-z).arg ∧ (-z).arg ≤ π :=
        ⟨Complex.arg_nonneg_iff.2 (by simpa using h2), Complex.arg_le_pi _⟩
      refine ⟨(-z).arg / π, ⟨div_nonneg h3 Real.pi_pos.le, (div_le_one Real.pi_pos).2 h4⟩, ?_⟩
      simp only
      rw [mul_add, mul_one, mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp, Complex.ofReal_add,
        add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      have he := Complex.norm_mul_exp_arg_mul_I (-z)
      rw [norm_neg, h1, Complex.ofReal_one, one_mul] at he
      rw [he]
      ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Circle.norm_coe _, ?_⟩
      simp only
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, mul_add, mul_one, add_comm π,
        Real.sin_add_pi, neg_nonpos]
      exact Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hs.1,
        mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
  have hsphere : sphere (0 : ℂ) 1 =
      P₁ '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∪ P₂ '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
    have hP₂ : P₂ '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
      conv_rhs => rw [hlow]
      rw [hlow, image_image]
      exact image_congr fun s hs => (hP s hs).2.2
    have hP₁ : P₁ '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = starRingEnd ℂ '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
      rw [hlow, image_image, image_image]
      refine image_congr fun s hs => ?_
      rw [(hP s hs).2.1, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I,
        show ((π * (1 + s) : ℝ) : ℂ) * -Complex.I =
          (π * (1 - s) : ℝ) * Complex.I - 2 * π * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hP₁, hP₂]
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · rcases le_total 0 z.im with h | h
      · exact .inl ⟨starRingEnd ℂ z, ⟨by simpa using hz, by simpa using h⟩, by simp⟩
      · exact .inr ⟨mem_sphere_zero_iff_norm.1 hz, h⟩
    · rintro (⟨w, hw, rfl⟩ | hz)
      exacts [by simpa using hw.1, mem_sphere_zero_iff_norm.2 hz.1]
  have hlD : {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0} ⊆ D := fun z hz => mem_closedBall_zero_iff.2 hz.1.le
  refine ⟨F, ⟨?_, ?_⟩, himage, ?_⟩
  · show ContinuousOn F D
    rw [← hK]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isCompact_closedBall _ _).image_of_continuousOn hc₁).isClosed
      ((isCompact_closedBall _ _).image_of_continuousOn hc₂).isClosed
    · refine (hf.isDiscMap.continuousOn.comp (continuousOn_invFunOn (isCompact_closedBall _ _)
        hc₁ hi₁) fun x hx => invFunOn_mem hx).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [h₁ z hz, comp_apply, hi₁.leftInvOn_invFunOn hz]
    · refine (hg.isDiscMap.continuousOn.comp (continuousOn_invFunOn (isCompact_closedBall _ _)
        hc₂ hi₂) fun x hx => invFunOn_mem hx).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [h₂ z hz, comp_apply, hi₂.leftInvOn_invFunOn hz]
  · show InjOn F D
    rw [← hK]
    have cross : ∀ z ∈ D, ∀ w ∈ D, f z = g w → P₁ z = P₂ w := fun z hz w hw e => by
      obtain ⟨s, hs, hes⟩ := hinter ⟨mem_image_of_mem f hz, e ▸ mem_image_of_mem g hw⟩
      obtain rfl := hf.isDiscMap.injOn (hcb _) hz hes
      obtain rfl := hg.isDiscMap.injOn (hcb _) hw ((heq s hs).symm.trans e)
      rw [(hP s hs).1.1, (hP s hs).1.2]
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) e
    · rw [h₁ z hz, h₁ w hw] at e
      rw [hf.isDiscMap.injOn hz hw e]
    · exact cross z hz w hw (by rw [← h₁ z hz, e, h₂ w hw])
    · exact (cross w hw z hz (by rw [← h₁ w hw, ← e, h₂ z hz])).symm
    · rw [h₂ z hz, h₂ w hw] at e
      rw [hg.isDiscMap.injOn hz hw e]
  · rw [hsphere, image_union, image_image, image_image]
    exact congrArg₂ _ (image_congr fun z hz => h₁ z (hlD hz))
      (image_congr fun z hz => h₂ z (hlD hz))

end Sutured

/-- Two discs that meet only in the upper half of the rim of the second, which lies on the rim of
the first, form a disc whose rim is the rest of the two rims. -/
theorem IsDiscMap.exists_union {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (hf : IsDiscMap f) (hg : IsDiscMap g)
    (hrim : g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ⊆ f '' sphere 0 1)
    (hinter : f '' closedBall 0 1 ∩ g '' closedBall 0 1 ⊆ g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}) :
    ∃ h : ℂ → X, IsDiscMap h ∧
      h '' closedBall 0 1 = f '' closedBall 0 1 ∪ g '' closedBall 0 1 ∧
      h '' sphere 0 1 = f '' sphere 0 1 \ g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ∪
        g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} := by
  classical
  set α : ℂ → ℂ := fun w => invFunOn f (sphere 0 1) (g (starRingEnd ℂ w))
  have hmaps : MapsTo (fun w : ℂ => g (starRingEnd ℂ w)) lowerArc (f '' sphere 0 1) := fun w hw =>
    by
    obtain ⟨h1, h2⟩ := mem_lowerArc_iff.1 hw
    exact hrim ⟨starRingEnd ℂ w, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
  have hlow : MapsTo (starRingEnd ℂ) lowerArc (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.2 (by simpa using (mem_lowerArc_iff.1 hw).1.le)
  have hαc : ContinuousOn α lowerArc :=
    (continuousOn_invFunOn (isCompact_sphere _ _)
      (hf.continuousOn.mono sphere_subset_closedBall)
      (hf.injOn.mono sphere_subset_closedBall)).comp
      (hg.continuousOn.comp Complex.continuous_conj.continuousOn hlow) hmaps
  have hαi : InjOn α lowerArc := fun v hv w hw e => by
    have e' := congrArg f e
    simp only [α, invFunOn_eq (hmaps hv), invFunOn_eq (hmaps hw)] at e'
    exact (starRingEnd ℂ).injective (hg.injOn (hlow hv) (hlow hw) e')
  obtain ⟨R, hR, hRα⟩ := exists_homeomorph_extend_lowerArc hαc hαi fun w hw =>
    mem_sphere_zero_iff_norm.1 (invFunOn_mem (hmaps hw))
  set ρ : ℂ ≃ₜ ℂ := Complex.conjCAE.toHomeomorph.trans R
  have hρ : ∀ z, ‖ρ z‖ = ‖z‖ := fun z => by simp [ρ, hR]
  obtain ⟨-, -, hρD⟩ := image_ball_of_norm_eq hρ
  have hρm : MapsTo ρ (closedBall 0 1) (closedBall 0 1) := fun z hz => by simpa [hρ] using hz
  have hup : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → f (ρ z) = g z := fun z h1 h2 => by
    have hz : starRingEnd ℂ z ∈ lowerArc :=
      mem_lowerArc_iff.2 ⟨by simpa using h1, by simpa using h2⟩
    show f (R (starRingEnd ℂ z)) = g z
    rw [hRα hz]
    show f (invFunOn f (sphere 0 1) (g (starRingEnd ℂ (starRingEnd ℂ z)))) = g z
    rw [invFunOn_eq (hmaps hz)]
    simp
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, f (ρ (Circle.exp (π * s))) = g (Circle.exp (π * s)) :=
    fun s hs => hup _ (Circle.norm_coe _) (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hs.1,
        mul_le_of_le_one_right Real.pi_pos.le hs.2⟩)
  obtain ⟨h, hh, himg, hsph⟩ := Sutured.IsBigon.exists_union
    (A := univ) (B := univ) (A' := univ) (B' := univ) (f := f ∘ ρ) (g := g)
    ⟨hf.comp ⟨ρ.continuous.continuousOn, ρ.injective.injOn⟩ hρm, mapsTo_univ _ _, mapsTo_univ _ _⟩
    ⟨hg, mapsTo_univ _ _, mapsTo_univ _ _⟩ heq (by
      rw [image_comp, hρD]
      intro x hx
      obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := hinter hx
      have ha := Complex.arg_nonneg_iff.2 h2
      have hmem : z.arg / π ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha Real.pi_pos.le, (div_le_one Real.pi_pos).2 (Complex.arg_le_pi z)⟩
      refine ⟨_, hmem, (heq _ hmem).trans (congrArg g ?_)⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
      simpa [h1] using Complex.norm_mul_exp_arg_mul_I z)
  refine ⟨h, hh, by rw [himg, image_comp, hρD], hsph.trans (Subset.antisymm ?_ ?_)⟩
  · rintro x (⟨z, hz, rfl⟩ | hx)
    · refine (em ((f ∘ ρ) z ∈ g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im})).elim (fun ⟨w, hw, he⟩ => .inr ?_)
        fun hn => .inl ⟨⟨ρ z, mem_sphere_zero_iff_norm.2 ((hρ z).trans hz.1), rfl⟩, hn⟩
      have hzw : w = z := ρ.injective (hf.injOn
        (hρm (mem_closedBall_zero_iff.2 hw.1.le)) (hρm (mem_closedBall_zero_iff.2 hz.1.le))
        ((hup w hw.1 hw.2).trans he))
      exact ⟨w, ⟨hw.1, hzw.symm ▸ hz.2⟩, he⟩
    · exact .inr hx
  · rintro x (⟨⟨y, hy, rfl⟩, hn⟩ | hx)
    · have hy1 : ‖ρ.symm y‖ = 1 := by
        rw [← hρ (ρ.symm y), ρ.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 hy
      refine .inl ⟨ρ.symm y, ⟨hy1, not_lt.1 fun hlt => hn ⟨_, ⟨hy1, hlt.le⟩, ?_⟩⟩,
        congrArg f (ρ.apply_symm_apply y)⟩
      rw [← hup _ hy1 hlt.le, ρ.apply_symm_apply]
    · exact .inr hx

/-- A disc and finitely many disjoint discs, each meeting it in exactly the upper half of its rim,
which lies on the rim of the first, form a disc, whose rim keeps off the shared open arcs. -/
theorem IsDiscMap.exists_union_star {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℂ → X}
    (hg : IsDiscMap g) {ι : Type*} [Finite ι] {h : ι → ℂ → X} (hh : ∀ i, IsDiscMap (h i))
    (hrim : ∀ i, h i '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ g '' sphere 0 1)
    (hinter : ∀ i, g '' closedBall 0 1 ∩ h i '' closedBall 0 1 ⊆
      h i '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hd : Pairwise fun i j => Disjoint (h i '' closedBall 0 1) (h j '' closedBall 0 1)) :
    ∃ f : ℂ → X, IsDiscMap f ∧
      f '' closedBall 0 1 = g '' closedBall 0 1 ∪ ⋃ i, h i '' closedBall 0 1 ∧
      f '' sphere 0 1 = (g '' sphere 0 1 \ ⋃ i, h i '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∪
        ⋃ i, h i '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices key : ∀ t : Finset ι, ∃ f : ℂ → X, IsDiscMap f ∧
      f '' closedBall 0 1 = g '' closedBall 0 1 ∪ ⋃ i ∈ t, h i '' closedBall 0 1 ∧
      f '' sphere 0 1 = (g '' sphere 0 1 \ ⋃ i ∈ t, h i '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}) ∪
        ⋃ i ∈ t, h i '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} by
    simpa using key Finset.univ
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨g, hg, by simp, by simp⟩
  | insert a t ha ih =>
    obtain ⟨f, hf, hfc, hfs⟩ := ih
    set U : ι → Set X := fun i => h i '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}
    set L : ι → Set X := fun i => h i '' {w | ‖w‖ = 1 ∧ w.im ≤ 0}
    have hUb : ∀ i, U i ⊆ h i '' closedBall 0 1 := fun i =>
      image_mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le
    have hLb : ∀ i, L i ⊆ h i '' closedBall 0 1 := fun i =>
      image_mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le
    have hne : ∀ i ∈ t, ∀ x ∈ h i '' closedBall 0 1, x ∉ h a '' closedBall 0 1 := fun i hi x hx =>
      disjoint_left.1 (hd (fun e : i = a => ha (e.symm ▸ hi) : i ≠ a)) hx
    obtain ⟨f', hf', hf'c, hf's⟩ := hf.exists_union (hh a) (fun x hx => by
      rw [hfs]
      refine .inl ⟨hrim a hx, fun hm => ?_⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hm
      exact hne i hi x (hUb i hxi) (hUb a hx))
      (by
        rw [hfc]
        rintro x ⟨hx | hx, hxa⟩
        · exact hinter a ⟨hx, hxa⟩
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
          exact absurd hxa (hne i hi x hxi))
    refine ⟨f', hf', ?_, ?_⟩
    · rw [hf'c, hfc, Finset.set_biUnion_insert, union_assoc, union_comm (⋃ i ∈ t, _)]
    · have hdis : Disjoint (⋃ i ∈ t, L i) (U a) := disjoint_left.2 fun x hx hxa => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact hne i hi x (hLb i hxi) (hUb a hxa)
      rw [hf's, hfs, Finset.set_biUnion_insert, Finset.set_biUnion_insert, union_sdiff_distrib,
        Set.sdiff_sdiff, hdis.sdiff_eq_left, union_assoc, union_comm (⋃ i ∈ t, L i),
        union_comm (U a)]

end Canon

end
