/-
The value of an arc in a smooth family of bands.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcBand
import Canon.Lemmas.Skein.RogerYang.Classical.ArcEnds

/-!
# The value of an arc in a smooth family

A smooth family of rectangles between punctures keeps its two punctures, its cores lift to the
upper half-plane as a whole, and near each end the lifts follow one translate of the model of the
end.  So the end vectors are two fixed vectors times the signs of the frames at the ends, and the
square of frames of the family shows that the value does not change.

## Main statements

* `Skein.RogerYang.Classical.exists_isArcData_family`: end vectors along a family.
* `Skein.RogerYang.Classical.exists_isArcData`: every arc has end vectors.
* `Skein.RogerYang.Classical.arcBandValue_eq_of_family`: smooth families.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}
  {h : Puncture ι → ℝ} {E : ∀ v, EndModel ι j N p Γ v (h v)}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The core of a rectangle lies over a puncture exactly at its ends. -/
theorem core_fst_mem_iff {β : ℝ × ℝ → Sbar × ℝ} {V : Set Sbar}
    (hβ : IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (β (t, 0)).1 ∈ V ↔ t = 0 ∨ t = 1 := by
  obtain ⟨-, -, -, -, -, hV, -⟩ := hβ
  exact hV 0 _ (core_mem_bandRect ht)

/-- **End vectors along a family.**  Along a smooth family of rectangles the punctures stay, and
the end vectors of the lifts of the cores, for any turn and any slope, are two vectors times the
signs of the frames of these angles and slopes.  The angles and the slopes of the velocities at
the ends are continuous. -/
theorem exists_isArcData_family [T2Space Sbar] (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ) {B : ℝ → ℝ × ℝ → Sbar × ℝ}
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ bandRect))
    (hlink : ∀ r ∈ Icc (0 : ℝ) 1, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => B r)) :
    ∃ (v₀ v₁ : Puncture ι) (θ₀ θ₁ : ℝ → ℝ) (M₀ M₁ : SL(2, ℝ)),
      ContinuousOn θ₀ (Icc 0 1) ∧ ContinuousOn θ₁ (Icc 0 1) ∧
      ContinuousOn (fun r => endSlope (B r) 0) (Icc 0 1) ∧
      ContinuousOn (fun r => endSlope (B r) 1) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        v₀.1 = (B r (0, 0)).1 ∧ v₁.1 = (B r (1, 0)).1 ∧
        (∃ α : ℝ → ℍ, ContinuousOn α (Ioo 0 1) ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (B r (t, 0)).1) ∧
          (∀ φ a, (E v₀).HasEndVec α φ a
            (((punctureSign j N v₀.1 (E v₀).coord (θ₀ r + φ) a : ℤˣ) : ℤ) •
              mobVec M₀ (E v₀).vec)) ∧
          ∀ φ a, (E v₁).HasEndVec (fun t => α (1 - t)) φ a
            (((punctureSign j N v₁.1 (E v₁).coord (θ₁ r + φ) a : ℤˣ) : ℤ) •
              mobVec M₁ (E v₁).vec)) ∧
        rectFrame (thickenedParallelization (𝓡 2) j N) (B r) (0, 0) =
          punctureFrame j N v₀.1 (E v₀).coord (θ₀ r + 0) (endSlope (B r) 0) ∧
        rectFrame (thickenedParallelization (𝓡 2) j N) (B r) (1, 0) =
          punctureFrame j N v₁.1 (E v₁).coord (θ₁ r + Real.pi) (endSlope (B r) 1) := by
  have hk : ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c → MapsTo c (Icc 0 1) (Icc 0 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : ℝ × ℝ => (B q.1 (c q.2, 0)).1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun c hc hm =>
    (contMDiff_fst.comp_contMDiffOn (hB.comp (f := fun q : ℝ × ℝ => ((q.1, c q.2, 0) : ℝ × ℝ × ℝ))
      (contDiff_fst.prodMk ((hc.comp contDiff_snd).prodMk contDiff_const)).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, core_mem_bandRect (hm hq.2)⟩))
  have hid : MapsTo (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) := mapsTo_id _
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  -- the punctures stay
  have hconst : ∀ t ∈ ({0, 1} : Set ℝ), ∃ v : Puncture ι,
      ∀ r ∈ Icc (0 : ℝ) 1, (B r (t, 0)).1 = v.1 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (B r (t, 0)).1 ∈ (range ι)ᶜ := fun r hr =>
      (core_fst_mem_iff (hlink r hr) htI).2 ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    refine ⟨⟨(B 0 (t, 0)).1, hmem 0 h0⟩, fun r hr => ?_⟩
    have hc : ContinuousOn (fun r => (B r (t, 0)).1) (Icc 0 1) :=
      (hk id contDiff_id hid).continuousOn.comp
        (Continuous.continuousOn (f := fun r : ℝ => ((r, t) : ℝ × ℝ)) (by fun_prop))
        fun r hr => ⟨hr, htI⟩
    by_contra hne
    exact (IsPreconnected.infinite_of_nontrivial (isPreconnected_Icc.image _ hc)
      ⟨_, mem_image_of_mem _ hr, _, mem_image_of_mem _ h0, hne⟩)
      (hfin.subset (image_subset_iff.2 hmem))
  obtain ⟨v₀, hv₀⟩ := hconst 0 (Or.inl rfl)
  obtain ⟨v₁, hv₁⟩ := hconst 1 (Or.inr rfl)
  -- the lift of all cores, with the interior times read on the whole line
  set σ : ℝ → ℝ := fun x => Real.exp x / (1 + Real.exp x)
  set ψ : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t)
  have hσ : ∀ x, σ x ∈ Ioo (0 : ℝ) 1 := fun x => by
    have := Real.exp_pos x
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hσψ : ∀ t ∈ Ioo (0 : ℝ) 1, σ (ψ t) = t := fun t ht => by
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    simp only [σ, ψ, Real.exp_sub, Real.exp_log ht.1, Real.exp_log (sub_pos.2 ht.2)]
    field_simp
    ring
  have hψc : ContinuousOn ψ (Ioo 0 1) := (continuousOn_id.log fun t ht => ht.1.ne').sub
    ((Continuous.continuousOn (by fun_prop)).log fun t ht => (sub_pos.2 ht.2).ne')
  have hclamp : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmemU : ∀ q : ℝ × ℝ, (B (max 0 (min 1 q.1)) (σ q.2, 0)).1 ∈ range ι := fun q => by
    by_contra hn
    rcases (core_fst_mem_iff (hlink _ (hclamp q.1)) (Ioo_subset_Icc_self (hσ q.2))).1 hn with e | e
    · exact (hσ q.2).1.ne' e
    · exact (hσ q.2).2.ne e
  choose F hF using hmemU
  have hFc : Continuous F := hι.continuous_iff.2 <| by
    rw [show ι ∘ F = fun q : ℝ × ℝ => (B (max 0 (min 1 q.1)) (σ q.2, 0)).1 from funext hF]
    refine (hk id contDiff_id hid).continuousOn.comp_continuous
      (f := fun q : ℝ × ℝ => ((max 0 (min 1 q.1), σ q.2) : ℝ × ℝ)) ?_
      fun q => ⟨hclamp q.1, Ioo_subset_Icc_self (hσ q.2)⟩
    exact (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      ((Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
        fun x => (add_pos one_pos (Real.exp_pos x)).ne').comp continuous_snd)
  have hU := hΓ.isUniformization
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  obtain ⟨z, hz⟩ := hU.2.1.surjective (F (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨F, hFc⟩ (0, 0) z hz
  set α : ℝ × ℝ → ℍ := fun q => L (q.1, ψ q.2)
  have hα : ContinuousOn α (univ ×ˢ Ioo 0 1) :=
    L.continuous.comp_continuousOn (continuousOn_fst.prodMk
      (hψc.comp continuousOn_snd fun q hq => hq.2))
  have hαp : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α (r, t))) = (B r (t, 0)).1 :=
    fun r hr t ht => by
      rw [show p (α (r, t)) = F (r, ψ t) from congrFun hL _, hF, min_eq_right hr.2,
        max_eq_right hr.1, hσψ t ht]
  have hhalf : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  have hhalf' : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- the derivatives of the cores at the ends, in the charts at the punctures
  have hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin
      (fun s => chartAt (EuclideanSpace ℝ (Fin 2)) v₀.1 (B r (s, 0)).1) (Icc 0 1) 0 =
        (coreVelocity (B r) 0).1 := fun r hr => by
    have h := hasDerivWithinAt_chart_core (contMDiffOn_slice hB r) (c := id)
      (hasDerivWithinAt_id _ _) hid
    simp only [id_eq, one_smul, hv₀ r hr] at h
    exact h.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.2 zero_le_one))
  have hd₁ : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin
      (fun s => chartAt (EuclideanSpace ℝ (Fin 2)) v₁.1 (B r (1 - s, 0)).1) (Icc 0 1) 0 =
        -(coreVelocity (B r) 1).1 := fun r hr => by
    have h := hasDerivWithinAt_chart_core (contMDiffOn_slice hB r) (c := fun s => 1 - s)
      ((hasDerivWithinAt_id (0 : ℝ) _).const_sub 1) hrev
    simp only [sub_zero, hv₁ r hr] at h
    rw [neg_one_smul] at h
    exact h.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.2 zero_le_one))
  have hne₀ : ∀ r ∈ Icc (0 : ℝ) 1, (coreVelocity (B r) 0).1 ≠ 0 := fun r hr =>
    (hlink r hr).fst_mfderivWithin_end_ne_zero 0 (Or.inl rfl) (by norm_num)
  have hne₁ : ∀ r ∈ Icc (0 : ℝ) 1, (coreVelocity (B r) 1).1 ≠ 0 := fun r hr =>
    (hlink r hr).fst_mfderivWithin_end_ne_zero 0 (Or.inr rfl) (by norm_num)
  obtain ⟨θ₀, M₀, -, hθ₀, hs₀, he₀⟩ := (E v₀).exists_hasEndVec_family hΓ hι.injective
    (k := fun q => (B q.1 (q.2, 0)).1) (hk id contDiff_id hid) hv₀
    (fun r hr => by rw [hd₀ r hr]; exact hne₀ r hr) one_half_pos
    (hα.mono fun q hq => ⟨mem_univ _, hhalf q.2 hq.2⟩)
    fun q hq => hαp q.1 hq.1 q.2 (hhalf q.2 hq.2)
  obtain ⟨θ₁, M₁, -, hθ₁, hs₁, he₁⟩ := (E v₁).exists_hasEndVec_family hΓ hι.injective
    (k := fun q => (B q.1 (1 - q.2, 0)).1)
    (hk (fun t => 1 - t) (contDiff_const.sub contDiff_id) hrev)
    (fun r hr => by simpa using hv₁ r hr)
    (fun r hr => by rw [hd₁ r hr]; exact neg_ne_zero.2 (hne₁ r hr))
    (α := fun q => α (q.1, 1 - q.2)) one_half_pos
    (hα.comp (Continuous.continuousOn (f := fun q : ℝ × ℝ => ((q.1, 1 - q.2) : ℝ × ℝ))
      (by fun_prop)) fun q hq => ⟨mem_univ _, hhalf' q.2 hq.2⟩)
    fun q hq => hαp q.1 hq.1 (1 - q.2) (hhalf' q.2 hq.2)
  refine ⟨v₀, v₁, θ₀, θ₁, M₀, M₁, hθ₀, hθ₁,
    continuousOn_endSlope hB (left_mem_Icc.2 zero_le_one) hv₀ hne₀,
    continuousOn_endSlope hB (right_mem_Icc.2 zero_le_one) hv₁ hne₁, fun r hr => ?_⟩
  refine ⟨(hv₀ r hr).symm, (hv₁ r hr).symm, ⟨fun t => α (r, t),
    hα.comp (Continuous.continuousOn (f := fun t : ℝ => ((r, t) : ℝ × ℝ)) (by fun_prop))
      (fun t ht => ⟨mem_univ _, ht⟩), hαp r hr, he₀ r hr, he₁ r hr⟩, ?_, ?_⟩
  · obtain ⟨s, hs, e⟩ := hs₀ r hr
    rw [hd₀ r hr] at e
    rw [rectFrame_end (hlink r hr) (Or.inl rfl) hs (ψ := θ₀ r + 0)
      (by rw [add_zero]; exact e), hv₀ r hr]
  · obtain ⟨s, hs, e⟩ := hs₁ r hr
    rw [hd₁ r hr, neg_eq_iff_eq_neg] at e
    rw [rectFrame_end (hlink r hr) (Or.inr rfl) hs (ψ := θ₁ r + Real.pi)
      (by rw [e, planeDir_add_pi, smul_neg]), hv₁ r hr]

/-- **Every arc has end vectors.** -/
theorem exists_isArcData [T2Space Sbar] (hι : IsEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hΓ : IsSpinGroup ι j N p Γ) {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β)) : ∃ u, IsArcData E β u := by
  obtain ⟨-, -, hs, -⟩ := id hβ
  obtain ⟨v₀, v₁, θ₀, θ₁, M₀, M₁, -, -, -, -, H⟩ :=
    exists_isArcData_family (E := E) hι hfin hΓ (B := fun _ => β)
      ((hs 0).comp (f := fun q : ℝ × ℝ × ℝ => q.2) contDiff_snd.contMDiff.contMDiffOn
        fun q hq => hq.2) fun _ _ => hβ
  obtain ⟨e₀, e₁, ⟨α, hα, hp, h₀, h₁⟩, -⟩ := H 0 (left_mem_Icc.2 zero_le_one)
  exact ⟨(_, _), α, v₀, v₁, e₀, e₁, hα, hp, h₀ _ _, h₁ _ _⟩

/-- **The value of an arc is constant in a smooth family.** -/
theorem arcBandValue_eq_of_family [T2Space Sbar] (hι : IsEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (B : ℝ → ℝ × ℝ → Sbar × ℝ)
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ bandRect))
    (hlink : ∀ r ∈ Icc (0 : ℝ) 1, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => B r)) :
    arcBandValue E (B 0) = arcBandValue E (B 1) := by
  obtain ⟨v₀, v₁, θ₀, θ₁, M₀, M₁, hθ₀, hθ₁, ha₀, ha₁, H⟩ :=
    exists_isArcData_family (E := E) hι hfin hΓ hB hlink
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set τ := thickenedParallelization (𝓡 2) j N
  set G : ℝ × ℝ → Frame := fun q => rectFrame τ (B q.2) (q.1, 0)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hG : ContinuousOn G (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) := by
    rw [hI]
    refine continuousOn_rectFrame hτ hB fun r hr t ht => ?_
    obtain ⟨-, -, -, hinj, -⟩ := hlink r hr
    exact hinj 0 _ (core_mem_bandRect ht)
  have hsq := segValue_square (φ := spin) (η := spider) hG
  -- the two sides are the changes of the signs at the ends
  set c₀ : ℝ → ℝ × ℝ := fun r => (θ₀ r + 0, endSlope (B r) 0)
  set c₁ : ℝ → ℝ × ℝ := fun r => (θ₁ r + Real.pi, endSlope (B r) 1)
  have hl := punctureSign_mul_seg (hj v₀.1) (hN v₀.1) (κ := (E v₀).coord) (c := c₀)
    ((hθ₀.add continuousOn_const).prodMk ha₀)
  have hr := punctureSign_mul_seg (hj v₁.1) (hN v₁.1) (κ := (E v₁).coord) (c := c₁)
    ((hθ₁.add continuousOn_const).prodMk ha₁)
  have el : seg (fun r => G (0, r)) 0 1 =
      seg (fun r => punctureFrame j N v₀.1 (E v₀).coord (c₀ r).1 (c₀ r).2) 0 1 :=
    segValue_congr fun r hr => (H r (hI ▸ hr)).2.2.2.1
  have er : seg (fun r => G (1, r)) 0 1 =
      seg (fun r => punctureFrame j N v₁.1 (E v₁).coord (c₁ r).1 (c₁ r).2) 0 1 :=
    segValue_congr fun r hr => (H r (hI ▸ hr)).2.2.2.2
  change seg (fun t => G (t, 0)) 0 1 * seg (fun r => G (1, r)) 0 1 =
    seg (fun r => G (0, r)) 0 1 * seg (fun t => G (t, 1)) 0 1 at hsq
  rw [el, er] at hsq
  obtain ⟨e₀, e₁, ⟨α, hα, hp, g₀, g₁⟩, -⟩ := H 0 h0
  obtain ⟨e₀', e₁', ⟨α', hα', hp', g₀', g₁'⟩, -⟩ := H 1 h1
  rw [arcBandValue_eq (u := (_, _)) hΓ hι.injective hj hN
      ⟨α, v₀, v₁, e₀, e₁, hα, hp, g₀ 0 (endSlope (B 0) 0), g₁ Real.pi (endSlope (B 0) 1)⟩,
    arcBandValue_eq (u := (_, _)) hΓ hι.injective hj hN
      ⟨α', v₀, v₁, e₀', e₁', hα', hp', g₀' 0 (endSlope (B 1) 0), g₁' Real.pi (endSlope (B 1) 1)⟩]
  set l := seg (fun r => punctureFrame j N v₀.1 (E v₀).coord (c₀ r).1 (c₀ r).2) 0 1
  set m := seg (fun r => punctureFrame j N v₁.1 (E v₁).coord (c₁ r).1 (c₁ r).2) 0 1
  have key : seg (fun t => G (t, 0)) 0 1 *
      punctureSign j N v₀.1 (E v₀).coord (c₀ 0).1 (c₀ 0).2 *
        punctureSign j N v₁.1 (E v₁).coord (c₁ 0).1 (c₁ 0).2 =
      seg (fun t => G (t, 1)) 0 1 * punctureSign j N v₀.1 (E v₀).coord (c₀ 1).1 (c₀ 1).2 *
        punctureSign j N v₁.1 (E v₁).coord (c₁ 1).1 (c₁ 1).2 := by
    rw [← hl, ← hr]
    set a := seg (fun t => G (t, 0)) 0 1
    set b := seg (fun t => G (t, 1)) 0 1
    set x := punctureSign j N v₀.1 (E v₀).coord (c₀ 0).1 (c₀ 0).2
    set y := punctureSign j N v₁.1 (E v₁).coord (c₁ 0).1 (c₁ 0).2
    rw [show b * (x * l) * (y * m) = x * y * (l * b * m) by ac_rfl, ← hsq, mul_assoc a m m,
      Int.units_mul_self, mul_one, mul_comm (x * y) a, mul_assoc]
  have hdet : ∀ (a b : ℤˣ) (x y : ℝ × ℝ),
      vecDet ((a : ℤ) • x) ((b : ℤ) • y) = ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) * vecDet x y :=
    fun a b x y => by
      rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
        simp [vecDet] <;> ring
  simp only [hdet, Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul]
  exact congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ) * _) key

end Skein.RogerYang.Classical
