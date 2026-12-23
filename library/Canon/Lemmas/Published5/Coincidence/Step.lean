/-
One step of a homotopy, with a small correction that keeps all coincidences regular.
-/
import Canon.Lemmas.Published5.Coincidence.Ball

/-!
# One step of a homotopy

When `f` is changed inside a ball to a map `f'`, the coincidences of `f'` and `g` need not have
signs.  By Sard's theorem a small translation of `g` in a chart gives them signs, and it keeps the
signed numbers that were there before.

## Main results

* `Published5.exists_null_coincidence`: almost all translations do.
* `Published5.exists_coincidence_step`: the step.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Metric Manifold MeasureTheory

noncomputable section

namespace Published5

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oX : Manifold.Orientation IX X} {oN : Manifold.Orientation IN N} {f f' f₁ g : X → N}
  {ψ : EX → X} {χ : EN → N} {V K : Set EX} {c : EX} {ρ : ℝ}

/-- **Generic translations**: outside a null set, the vectors `w` translate `g` in a chart to maps
whose coincidences with `f` in a parametrised ball all have signs, and avoid its boundary. -/
theorem exists_null_coincidence [MeasurableSpace EX] [BorelSpace EX] (μ : Measure EX)
    [μ.IsAddHaarMeasure] (oX : Manifold.Orientation IX X) (oN : Manifold.Orientation IN N)
    (L : EN ≃L[ℝ] EX)
    (hf : ContMDiff IX IN ∞ f) (hg : ContMDiff IX IN ∞ g) (hρ : 0 < ρ)
    (hψ : ∀ z ∈ closedBall c ρ, IsLocalDiffeomorphAt 𝓘(ℝ, EX) IX ∞ ψ z)
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ) (hχi : Injective χ)
    (hO : MapsTo (fun z => f (ψ z)) (closedBall c ρ) (range χ))
    (hOg : MapsTo (fun z => g (ψ z)) (closedBall c ρ) (χ '' ball 0 1))
    {T : EN → N ≃ₘ⟮IN, IN⟯ N} (hT : ∀ v, ‖v‖ ≤ 1 → ∀ q, ‖q‖ ≤ 1 → T v (χ q) = χ (q + v)) :
    ∃ Z : Set EX, μ Z = 0 ∧ ∀ w ∉ Z, ‖L.symm w‖ ≤ 1 →
      (∀ z ∈ sphere c ρ, f (ψ z) ≠ T (L.symm w) (g (ψ z))) ∧
        ∀ z ∈ ball c ρ, f (ψ z) = T (L.symm w) (g (ψ z)) →
          coincidenceSign oX oN f (fun x => T (L.symm w) (g x)) (ψ z) ≠ 0 := by
  have hρ' := ball_subset_closedBall (x := c) (ε := ρ)
  obtain ⟨σ, hσ, hsign⟩ := exists_coincidenceSign_eq oX oN hχ hχi (convex_ball c ρ).isPreconnected
    (fun z hz => hψ z (hρ' hz)) L
  let D : EX → EX := fun z => L (invFun χ (f (ψ z)) - invFun χ (g (ψ z)))
  have hDs : ∀ z ∈ closedBall c ρ, ContDiffAt ℝ ∞ D z := by
    intro z hz
    have h : ∀ l : X → N, ContMDiff IX IN ∞ l → l (ψ z) ∈ range χ →
        ContDiffAt ℝ ∞ (fun z => invFun χ (l (ψ z))) z := fun l hl hlz =>
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_invFun_of_isLocalDiffeomorph hχ hχi hlz).comp z
        ((hl _).comp z (hψ z hz).contMDiffAt))
    exact L.contDiff.contDiffAt.comp z
      ((h f hf (hO hz)).sub (h g hg (image_subset_range _ _ (hOg hz))))
  -- a coincidence of the translated map is a point over `w`
  have hTg : ∀ v : EN, ‖v‖ ≤ 1 → ∀ z ∈ closedBall c ρ,
      invFun χ (T v (g (ψ z))) = invFun χ (g (ψ z)) + v := by
    intro v hv z hz
    obtain ⟨q, hq, hqz⟩ : g (ψ z) ∈ χ '' ball 0 1 := hOg hz
    rw [← hqz, hT v hv q (mem_ball_zero_iff.1 hq).le, leftInverse_invFun hχi,
      leftInverse_invFun hχi]
  have hD : ∀ w : EX, ‖L.symm w‖ ≤ 1 → ∀ z ∈ closedBall c ρ,
      f (ψ z) = T (L.symm w) (g (ψ z)) → D z = w := by
    intro w hw z hz he
    simp only [D]
    rw [he, hTg _ hw z hz, add_sub_cancel_left, L.apply_symm_apply]
  refine ⟨D '' sphere c ρ ∪ D '' {z ∈ ball c ρ | (fderiv ℝ D z).det = 0}, measure_union_null ?_ ?_,
    fun w hwZ hw => ⟨fun z hz he => ?_, fun z hz he => ?_⟩⟩
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (fun z hz =>
      ((hDs z (sphere_subset_closedBall hz)).differentiableAt (by simp)).differentiableWithinAt)
      (Measure.addHaar_sphere_of_ne_zero μ c hρ.ne')
  · exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (fun z hz =>
      ((hDs z (hρ' hz.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      fun z hz => hz.2
  · exact hwZ (Or.inl ⟨z, hz, hD w hw z (sphere_subset_closedBall hz) he⟩)
  · have hdet : (fderiv ℝ D z).det ≠ 0 := fun h0 =>
      hwZ (Or.inr ⟨z, ⟨hz, h0⟩, hD w hw z (hρ' hz) he⟩)
    have hfd : fderiv ℝ (fun y => L (invFun χ (f (ψ y)) - invFun χ (T (L.symm w) (g (ψ y))))) z =
        fderiv ℝ D z := by
      have : (fun y => L (invFun χ (f (ψ y)) - invFun χ (T (L.symm w) (g (ψ y))))) =ᶠ[𝓝 z]
          fun y => D y - w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        rw [hTg _ hw y (hρ' hy), ← sub_sub, map_sub, L.apply_symm_apply]
      rw [this.fderiv_eq, fderiv_sub_const]
    rw [hsign f (fun x => T (L.symm w) (g x)) z hz (hf.mdifferentiableAt (by simp))
      (((T (L.symm w)).contMDiff.comp hg).mdifferentiableAt (by simp)) he (hO (hρ' hz)), hfd]
    refine mul_ne_zero hσ ?_
    rcases hdet.lt_or_gt with h | h
    · rw [sign_neg h]; decide
    · rw [sign_pos h]; decide

/-- The coincidences in a compact set are finitely many if they are interior points and have
signs. -/
theorem finite_setOf_coincidence [IX.Boundaryless] [T2Space X] [T2Space N]
    (hdim : finrank ℝ EX = finrank ℝ EN) (hf : ContMDiff IX IN ∞ f) (hg : ContMDiff IX IN ∞ g)
    {C : Set X} (hC : IsCompact C)
    (h₀ : ∀ x ∈ C, f x = g x → x ∈ interior C ∧ coincidenceSign oX oN f g x ≠ 0) :
    {x ∈ C | f x = g x}.Finite :=
  (eventually_coincidence (P := ℝ) (Q := fun _ => g) (p₀ := 0) hdim (hf.of_le (by simp))
    ((hg.comp contMDiff_snd).of_le (by simp)) hC h₀).self_of_nhds.2.1

/-- **One step**: `f` is changed in a ball to `f'`, and `g` is moved a little to a map `g'`, such
that `f'` has as many signed coincidences with `g'` as `f` with `g`; a third map `f₁` keeps its own
number, and a property of `g` which is stable in families can be kept. -/
theorem exists_coincidence_step [IX.Boundaryless] [T2Space X] [T2Space N] (L : EN ≃L[ℝ] EX)
    (hf : ContMDiff IX IN ∞ f) (hf' : ContMDiff IX IN ∞ f') (hf₁ : ContMDiff IX IN ∞ f₁)
    (hg : ContMDiff IX IN ∞ g) {C : Set X} (hC : IsCompact C) (hρ : 0 < ρ)
    (hψ : ∀ z ∈ closedBall c ρ, IsLocalDiffeomorphAt 𝓘(ℝ, EX) IX ∞ ψ z)
    (hψi : InjOn ψ (closedBall c ρ)) (hψC : MapsTo ψ (closedBall c ρ) C)
    (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) (heq : ∀ x ∉ ψ '' K, f' x = f x)
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ) (hχi : Injective χ)
    (hO : MapsTo (fun z => f (ψ z)) (closedBall c ρ) (range χ))
    (hO' : MapsTo (fun z => f' (ψ z)) (closedBall c ρ) (range χ))
    (hOg : MapsTo (fun z => g (ψ z)) (closedBall c ρ) (χ '' ball 0 1))
    (hreg : ∀ x ∈ C, f x = g x → x ∈ interior C ∧ coincidenceSign oX oN f g x ≠ 0)
    (hreg₁ : ∀ x ∈ C, f₁ x = g x → x ∈ interior C ∧ coincidenceSign oX oN f₁ g x ≠ 0)
    {P : (X → N) → Prop} (hP : ∀ Q : EN → X → N, ContMDiff (𝓘(ℝ, EN).prod IX) IN ∞ (uncurry Q) →
      Q 0 = g → ∀ᶠ v in 𝓝 0, P (Q v)) :
    ∃ g' : X → N, ContMDiff IX IN ∞ g' ∧ P g' ∧
      (∀ x ∈ C, f' x = g' x → x ∈ interior C ∧ coincidenceSign oX oN f' g' x ≠ 0) ∧
      ∑ᶠ x ∈ C, coincidenceSign oX oN f' g' x = ∑ᶠ x ∈ C, coincidenceSign oX oN f g x ∧
      (∀ x ∈ C, f₁ x = g' x → x ∈ interior C ∧ coincidenceSign oX oN f₁ g' x ≠ 0) ∧
      ∑ᶠ x ∈ C, coincidenceSign oX oN f₁ g' x = ∑ᶠ x ∈ C, coincidenceSign oX oN f₁ g x := by
  have hρ' := ball_subset_closedBall (x := c) (ε := ρ)
  have hdim : finrank ℝ EX = finrank ℝ EN := L.toLinearEquiv.finrank_eq.symm
  let : MeasurableSpace EX := borel EX
  have : BorelSpace EX := ⟨rfl⟩
  obtain ⟨T, hT, hT0, hTq⟩ := exists_chartTranslations (I := IN) hχ hχi 1
  let Q : EN → X → N := fun v x => T v (g x)
  have hQ : ContMDiff (𝓘(ℝ, EN).prod IX) IN ∞ (uncurry Q) :=
    hT.comp (contMDiff_fst.prodMk (hg.comp contMDiff_snd))
  have hQ0 : Q 0 = g := funext fun x => hT0 (g x)
  obtain ⟨Z, hZ, hZw⟩ := exists_null_coincidence (Measure.addHaar (G := EX)) oX oN L hf' hg hρ hψ hχ
    hχi hO' hOg hTq
  have hQ1 : ContMDiff (𝓘(ℝ, EN).prod IX) IN 1 (uncurry Q) := hQ.of_le (by simp)
  have hstable := (eventually_coincidence (p₀ := 0) hdim (hf.of_le (by simp)) hQ1 hC
    (by rw [hQ0]; exact hreg)).and ((eventually_coincidence (p₀ := 0) hdim (hf₁.of_le (by simp)) hQ1
      hC (by rw [hQ0]; exact hreg₁)).and ((hP Q hQ hQ0).and
        (closedBall_mem_nhds (0 : EN) one_pos)))
  have hev : ∀ᶠ w in 𝓝 (0 : EX), _ :=
    (L.symm.continuous.tendsto' 0 0 (map_zero _)).eventually hstable
  obtain ⟨w, ⟨⟨h1, -, h2⟩, ⟨h3, -, h4⟩, hPw, hw⟩, hwZ⟩ : ∃ w ∈ {w : EX | _}, w ∉ Z := by
    by_contra hall
    push Not at hall
    exact (Measure.measure_pos_of_mem_nhds Measure.addHaar hev).ne' (measure_mono_null hall hZ)
  obtain ⟨hsphere, hball⟩ := hZw w hwZ (mem_closedBall_zero_iff.1 hw)
  rw [hQ0] at h2 h4
  set g' : X → N := Q (L.symm w) with hg'def
  have hg' : ContMDiff IX IN ∞ g' := (T (L.symm w)).contMDiff.comp hg
  -- off the compact part of the ball nothing changes
  have hKc : IsCompact (ψ '' K) := hK.image_of_continuousOn fun z hz =>
    (hψ z (hρ' (hKρ hz))).contMDiffAt.continuousAt.continuousWithinAt
  have hoff : ∀ x ∉ ψ '' K, f' =ᶠ[𝓝 x] f := fun x hx =>
    Filter.eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hx) heq
  have hBC : ψ '' ball c ρ ⊆ C := image_subset_iff.2 fun z hz => hψC (hρ' hz)
  have hint : ∀ z ∈ ball c ρ, ψ z ∈ interior C := fun z hz => by
    have h := (show IsLocalDiffeomorphOn 𝓘(ℝ, EX) IX ∞ ψ (closedBall c ρ) from
      fun z => hψ z z.2).isLocalHomeomorphOn.map_nhds_eq (hρ' hz)
    exact mem_interior_iff_mem_nhds.2 (mem_of_superset (h ▸ image_mem_map (isOpen_ball.mem_nhds hz))
      hBC)
  have hreg' : ∀ x ∈ C, f' x = g' x → x ∈ interior C ∧ coincidenceSign oX oN f' g' x ≠ 0 := by
    intro x hx he
    by_cases hxK : x ∈ ψ '' K
    · obtain ⟨z, hz, rfl⟩ := hxK
      exact ⟨hint z (hKρ hz), hball z (hKρ hz) he⟩
    · rw [coincidenceSign_congr (hoff x hxK) EventuallyEq.rfl]
      exact h1 x hx ((heq x hxK).symm.trans he)
  have hB : ∑ᶠ x ∈ ψ '' ball c ρ, coincidenceSign oX oN f g' x =
      ∑ᶠ x ∈ ψ '' ball c ρ, coincidenceSign oX oN f' g' x := by
    refine finsum_coincidenceSign_eq_of_eqOn_compl L hf hf' hg' subset_rfl hψ hψi hK hKρ heq hχ hχi
      hO hO' (fun z hz => ?_) (fun z hz he => ?_)
      (fun z hz he => (h1 _ (hψC (hρ' hz)) he).2) hball
    · obtain ⟨q, hq, hqz⟩ : g (ψ z) ∈ χ '' ball 0 1 := hOg hz
      refine ⟨q + L.symm w, ?_⟩
      rw [← hTq _ (mem_closedBall_zero_iff.1 hw) q (mem_ball_zero_iff.1 hq).le, hqz]
    · refine hsphere z hz ((heq _ ?_).trans he)
      rintro ⟨y, hy, hye⟩
      obtain rfl := hψi (hρ' (hKρ hy)) (sphere_subset_closedBall hz) hye
      exact (mem_ball.1 (hKρ hy)).ne (mem_sphere.1 hz)
  have hfin : ∀ k : X → N, ContMDiff IX IN ∞ k →
      (∀ x ∈ C, k x = g' x → x ∈ interior C ∧ coincidenceSign oX oN k g' x ≠ 0) →
      (C ∩ support (coincidenceSign oX oN k g')).Finite := fun k hk hkr =>
    (finite_setOf_coincidence hdim hk hg' hC hkr).subset fun x hx =>
      ⟨hx.1, by_contra fun h => hx.2 (coincidenceSign_of_ne h)⟩
  refine ⟨g', hg', hPw, hreg', ?_, h3, h4⟩
  rw [← h2, ← finsum_mem_add_sdiff' hBC (hfin f' hf' hreg'),
    ← finsum_mem_add_sdiff' hBC (hfin f hf h1), hB]
  congr 1
  refine finsum_mem_congr rfl fun x hx => coincidenceSign_congr (hoff x fun h => hx.2 ?_)
    EventuallyEq.rfl
  exact image_mono hKρ h

end Published5
