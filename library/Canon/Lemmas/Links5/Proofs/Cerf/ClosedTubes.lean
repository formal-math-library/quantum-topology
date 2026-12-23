/-
Families of closed solid tori in a level of a four-manifold and open tubes about them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.ShrinkTubes
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Skein.BandPerturbation
import Canon.Published5.Cerf.AttachingLink

/-!
# Closed solid tori and open tubes

The solid tori of an attaching link are closed: its maps are embeddings only over the closed unit
disc.  The tubes of the proof are embeddings of `S¹ × ℂ`.  A smooth family of closed solid tori over
a compact interval is embedded over one larger disc, and a squeeze of the plane into that disc which
fixes the closed unit disc makes open tubes of it.

## Main results

* `Links5.Cerf.isTubeFamily_comp_normals`: solid tori in other parametrisations.
* `Links5.Cerf.exists_radius`, `Links5.Cerf.exists_squeeze`: the larger disc and the squeeze.
-/

open Set Filter Metric Function Manifold Published5.Cerf HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- A map of the line times the plane is smooth for the product models when it is smooth on the
vector space. -/
theorem contMDiff_prod_iff {f : ℝ × ℂ → M} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ f ↔ ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ f := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- The same for families. -/
theorem contMDiff_family_iff {f : ℝ × ℝ × ℂ → M} :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞ f ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞ f := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    ← chartedSpaceSelf_prod]

/-- The differential for the product models is that on the vector space. -/
theorem mfderiv_prod_eq (f : ℝ × ℂ → M) (p : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) f p = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) f p := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- Every angle has a representative in one period. -/
theorem exists_sub_period_mem (t : ℝ) : ∃ k : ℤ, t - k * (2 * π) ∈ Icc 0 (2 * π) := by
  have h : 0 < 2 * π := Real.two_pi_pos
  refine ⟨⌊t / (2 * π)⌋, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * π))) h.le
    rw [div_mul_cancel₀ _ h.ne'] at this
    linarith
  · have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (t / (2 * π))).le h.le
    rw [div_mul_cancel₀ _ h.ne', add_mul, one_mul] at this
    linarith

/-- The differential of a periodic map is injective at all representatives of a point. -/
theorem injective_mfderiv_sub_period {T : ℝ × ℂ → M}
    (hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T) (hper : ∀ t w, T (t + 2 * π, w) = T (t, w)) (k : ℤ)
    {t : ℝ} {w : ℂ} (h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) T (t - k * (2 * π), w))) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) T (t, w)) := by
  set c : ℝ × ℂ := (k * (2 * π), 0)
  have e : T = T ∘ fun q => q - c := funext fun q => by
    have := apply_add_int hper (-k) q.1 q.2
    push_cast at this
    rw [neg_mul, ← sub_eq_add_neg] at this
    exact this.symm.trans (congrArg T (Prod.ext rfl (sub_zero _).symm))
  have hc : ((t, w) : ℝ × ℂ) - c = (t - k * (2 * π), w) := Prod.ext rfl (sub_zero _)
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => q - c) (t, w)
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id _).sub_const c).hasMFDerivAt
  have hT' := HasMFDerivAt.comp (g := T) (f := fun q : ℝ × ℂ => q - c) (t, w)
    (hT.mdifferentiable (by simp) (((t, w) : ℝ × ℂ) - c)).hasMFDerivAt hd
  rw [e, hT'.mfderiv]
  rw [← hc] at h
  exact h

variable {h : M → ℝ} {n : ℕ}

/-- Solid tori read in shifted or reflected angles and in an embedding of the closed unit disc into
itself. -/
theorem isTubeFamily_comp_normals {T : Fin n → ℝ × ℂ → M} (hT : IsTubeFamily h T) (a : Fin n → ℝ)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {g : Fin n → ℂ → ℂ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hinj : ∀ i, InjOn (g i) (closedBall 0 1))
    (hd : ∀ i w, ‖w‖ ≤ 1 → Injective (fderiv ℝ (g i) w)) (hm : ∀ i w, ‖w‖ ≤ 1 → ‖g i w‖ ≤ 1) :
    IsTubeFamily h fun i p => T i (a i + ε i * p.1, g i p.2) := by
  have hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (a i + ε i * p.1, g i p.2) := fun i =>
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk ((hg i).comp contDiff_snd)
  refine ⟨fun i => (hT.contMDiff i).comp (contMDiff_prod_of_contDiff (hG i)), fun i t w => ?_,
    fun i p => hT.apply_eq_zero i _, fun i t w hw => ?_, fun i j s t w w' hw hw' e => ?_⟩
  · rcases hε i with h | h
    · simpa [h, add_assoc] using hT.periodic i (a i + t) (g i w)
    · have := hT.periodic i (a i - (t + 2 * π)) (g i w)
      simp only [h]
      rw [show a i + -1 * t = a i - (t + 2 * π) + 2 * π by ring, this]
      ring_nf
  · have h1 := (hT.contMDiff i).mdifferentiable (by simp) (a i + ε i * t, g i w)
    have h2 := (contMDiff_prod_of_contDiff (hG i)).mdifferentiable (by simp) (t, w)
    show Injective (mfderiv _ _ (T i ∘ fun p : ℝ × ℂ => (a i + ε i * p.1, g i p.2)) (t, w))
    rw [mfderiv_comp (t, w) h1 h2]
    refine (hT.mfderiv_injective i _ _ (hm i w hw)).comp ?_
    rw [mfderiv_prod_eq_fderiv]
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => (a i + ε i * q.1, g i q.2))
        ((ε i • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ (g i) w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, w) :=
      ((hasFDerivAt_fst.const_mul (ε i)).const_add (a i)).prodMk
        (((hg i).differentiable (by simp) w).hasFDerivAt.comp _ hasFDerivAt_snd)
    rw [h3.fderiv]
    intro u v e
    have hε0 : ε i ≠ 0 := by rcases hε i with h | h <;> simp [h]
    exact Prod.ext (mul_left_cancel₀ hε0 (congrArg Prod.fst e)) (hd i w hw (congrArg Prod.snd e))
  · obtain ⟨rfl, e2, k, hk⟩ := hT.injective i j _ _ _ _ (hm i w hw) (hm j w' hw') e
    refine ⟨rfl, hinj i (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hw') e2, ?_⟩
    rcases hε i with h | h
    · exact ⟨k, by simp [h] at hk; linarith⟩
    · exact ⟨-k, by simp [h] at hk; push_cast; linarith⟩

variable [T2Space M] [IsManifold (𝓡 4) ∞ M]

/-- A smooth family of closed solid tori over the unit interval is embedded over one larger
disc. -/
theorem exists_radius {F : ℝ → Fin n → ℝ × ℂ → M}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun p : ℝ × ℝ × ℂ => F p.1 i p.2)
    (hF : ∀ s, IsTubeFamily h (F s)) :
    ∃ b : ℝ, 1 < b ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i t w, ‖w‖ < b → Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (F s i) (t, w))) ∧
      ∀ i j t t' w w', ‖w‖ < b → ‖w'‖ < b → F s i (t, w) = F s j (t', w') →
        i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
  have hs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞ fun p : ℝ × ℝ × ℂ => F p.1 i p.2 :=
    fun i => contMDiff_family_iff.1 (hs i)
  have hd : ∀ s i t w, ‖w‖ ≤ 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (F s i) (t, w)) := fun s i t w hw => by
    rw [← mfderiv_prod_eq]
    exact (hF s).mfderiv_injective i t w hw
  have hper : ∀ s i t w (k : ℤ), F s i (t + k * (2 * π), w) = F s i (t, w) := fun s i t w k =>
    apply_add_int ((hF s).periodic i) k t w
  set D := closedBall (0 : ℂ) 1
  set J := Icc 0 (2 * π)
  -- the differentials stay injective near the closed tori
  obtain ⟨δ₁, hδ₁, h1⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ J ×ˢ D)).exists_thickening_subset_open
    (isOpen_interior (s := {x : ℝ × ℝ × ℂ | ∀ i,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (F x.1 i) x.2)})) fun x hx => by
    rw [mem_interior_iff_mem_nhds]
    exact eventually_all.2 fun i => Skein.eventually_injective_mfderiv_slice_prod (hs' i)
      (hd x.1 i x.2.1 x.2.2 (mem_closedBall_zero_iff.1 hx.2.2))
  -- points of two closed tori stay apart
  obtain ⟨δ₂, hδ₂, h2⟩ := (isCompact_Icc.prod ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ (J ×ˢ D) ×ˢ (J ×ˢ D))).exists_thickening_subset_open
    (isOpen_interior (s := {x : ℝ × (ℝ × ℂ) × (ℝ × ℂ) | ∀ i j,
      F x.1 i x.2.1 = F x.1 j x.2.2 → i = j ∧ x.2.1.2 = x.2.2.2 ∧
        ∃ k : ℤ, x.2.1.1 - x.2.2.1 = k * (2 * π)})) fun x hx => by
    rw [mem_interior_iff_mem_nhds]
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    obtain ⟨s₀, ⟨t₀, w₀⟩, ⟨t₁, w₁⟩⟩ := x
    obtain ⟨-, ⟨-, hw₀⟩, -, hw₁⟩ := hx
    rw [mem_closedBall_zero_iff] at hw₀ hw₁
    set l := 𝓝 ((s₀, (t₀, w₀), (t₁, w₁)) : ℝ × (ℝ × ℂ) × (ℝ × ℂ))
    have e₀ : Tendsto (fun x : ℝ × (ℝ × ℂ) × (ℝ × ℂ) => ((x.1, x.2.1) : ℝ × ℝ × ℂ)) l
        (𝓝 (s₀, t₀, w₀)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have e₁ : Tendsto (fun x : ℝ × (ℝ × ℂ) × (ℝ × ℂ) => ((x.1, x.2.2) : ℝ × ℝ × ℂ)) l
        (𝓝 (s₀, t₁, w₁)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    by_cases he : F s₀ i (t₀, w₀) = F s₀ j (t₁, w₁)
    swap
    · have c₀ := ((hs' i).continuous.tendsto _).comp e₀
      have c₁ := ((hs' j).continuous.tendsto _).comp e₁
      exact ((c₀.prodMk_nhds c₁).eventually (isClosed_diagonal.isOpen_compl.mem_nhds he)).mono
        fun x hx hx' => absurd hx' hx
    · obtain ⟨rfl, rfl, k, hk⟩ := (hF s₀).injective i j t₀ t₁ w₀ w₁ hw₀ hw₁ he
      obtain ⟨U, hU, hUi⟩ := Skein.exists_nhds_injOn_prodMk_of_injective_mfderiv_slice_prod (hs' i)
        (x₀ := (s₀, t₀, w₀)) (hd s₀ i t₀ w₀ hw₀)
      have e₂ : Tendsto (fun x : ℝ × (ℝ × ℂ) × (ℝ × ℂ) =>
          ((x.1, x.2.2.1 + k * (2 * π), x.2.2.2) : ℝ × ℝ × ℂ)) l (𝓝 (s₀, t₀, w₀)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp [← hk])
      filter_upwards [e₀ hU, e₂ hU] with x h₀ h₁ hx
      have := hUi h₀ h₁ (Prod.ext rfl (hx.trans (hper x.1 i x.2.2.1 x.2.2.2 k).symm))
      simp only [Prod.ext_iff] at this
      exact ⟨rfl, this.2.2, k, by linarith [this.2.1]⟩
  have hnear : ∀ {δ : ℝ} (w : ℂ), ‖w‖ < 1 + δ → 0 < δ → ∃ w₀ ∈ D, dist w w₀ < δ :=
    fun {δ} w hw hδ => mem_thickening_iff.1 (by
      rw [thickening_closedBall hδ zero_le_one, mem_ball_zero_iff]
      linarith)
  refine ⟨1 + min δ₁ δ₂, by linarith [lt_min hδ₁ hδ₂], fun s hs => ⟨fun i t w hw => ?_,
    fun i j t t' w w' hw hw' he => ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_sub_period_mem t
    obtain ⟨w₀, hw₀, hd₀⟩ := hnear w (hw.trans_le (by linarith [min_le_left δ₁ δ₂])) hδ₁
    rw [mfderiv_prod_eq]
    refine injective_mfderiv_sub_period (contMDiff_prod_iff.1 ((hF s).contMDiff i))
      ((hF s).periodic i) k ?_
    refine interior_subset (h1 (show ((s, t - k * (2 * π), w) : ℝ × ℝ × ℂ) ∈ _ from
      mem_thickening_iff.2 ⟨(s, t - k * (2 * π), w₀), ⟨hs, hk, hw₀⟩, ?_⟩)) i
    simpa [Prod.dist_eq] using hd₀
  · obtain ⟨k, hk⟩ := exists_sub_period_mem t
    obtain ⟨k', hk'⟩ := exists_sub_period_mem t'
    obtain ⟨w₀, hw₀, hd₀⟩ := hnear w (hw.trans_le (by linarith [min_le_right δ₁ δ₂])) hδ₂
    obtain ⟨w₁, hw₁, hd₁⟩ := hnear w' (hw'.trans_le (by linarith [min_le_right δ₁ δ₂])) hδ₂
    have hsub : ∀ i t w (k : ℤ), F s i (t - k * (2 * π), w) = F s i (t, w) := fun i t w k => by
      have := hper s i t w (-k)
      push_cast at this
      rwa [neg_mul, ← sub_eq_add_neg] at this
    obtain ⟨rfl, e, m, hm⟩ := interior_subset (h2 (show
      ((s, (t - k * (2 * π), w), (t' - k' * (2 * π), w')) : ℝ × (ℝ × ℂ) × (ℝ × ℂ)) ∈ _ from
        mem_thickening_iff.2 ⟨(s, (t - k * (2 * π), w₀), (t' - k' * (2 * π), w₁)),
          ⟨hs, ⟨hk, hw₀⟩, hk', hw₁⟩, by simp [Prod.dist_eq, hd₀, hd₁]⟩)) i j
      (by simp only [hsub, he])
    exact ⟨rfl, e, m + k - k', by push_cast; linarith⟩

/-- A squeeze of the plane which fixes the closed unit disc makes open tubes of the members of a
smooth family of closed solid tori over the unit interval. -/
theorem exists_squeeze {F : ℝ → Fin n → ℝ × ℂ → M}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun p : ℝ × ℝ × ℂ => F p.1 i p.2)
    (hF : ∀ s, IsTubeFamily h (F s)) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ (∀ w, ‖w‖ ≤ 1 → ψ w = w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsTubeSystem {x | h x = 0} fun i p => F s i (p.1, ψ p.2) := by
  obtain ⟨b, hb, H⟩ := exists_radius hs hF
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one hb
  have hd : ∀ w, Injective (fderiv ℝ ψ w) := fun w => injective_fderiv_of_leftInverse
    ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)) (hψ.differentiable (by simp) w) (Eventually.of_forall hσψ)
  refine ⟨ψ, hψ, hψ1, fun s hs => ⟨fun i => ?_, fun i t w => (hF s).periodic i t _, fun i p => ?_,
    fun i j t t' w w' e => ?_, fun i p => (hF s).apply_eq_zero i _⟩⟩
  · exact ((hF s).contMDiff i).comp
      (contMDiff_prod_of_contDiff (contDiff_fst.prodMk (hψ.comp contDiff_snd)))
  · have h1 := ((hF s).contMDiff i).mdifferentiable (by simp) (p.1, ψ p.2)
    have h2 := (contMDiff_prod_of_contDiff (Ψ := fun q => (q.1, ψ q.2))
      (contDiff_fst.prodMk (hψ.comp contDiff_snd))).mdifferentiable (by simp) p
    rw [show (fun p => F s i (p.1, ψ p.2)) = F s i ∘ fun q : ℝ × ℂ => (q.1, ψ q.2) from rfl,
      mfderiv_comp p h1 h2]
    refine ((H s hs).1 i p.1 (ψ p.2) (hψb _)).comp ?_
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, ψ q.2)) _ p := hasFDerivAt_fst.prodMk
      ((hψ.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    rw [mfderiv_prod_eq_fderiv]
    show Injective (fderiv ℝ (fun q : ℝ × ℂ => (q.1, ψ q.2)) p)
    rw [h3.fderiv]
    intro u v e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Prod.ext e1 (hd p.2 e2)
  · obtain ⟨rfl, e, hk⟩ := (H s hs).2 i j t t' _ _ (hψb w) (hψb w') e
    exact ⟨rfl, by rw [← hσψ w, e, hσψ], hk⟩

end Links5.Cerf
