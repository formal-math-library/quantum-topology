/-
A puncture loop at a puncture where arcs end.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Model
import Canon.Lemmas.Skein.RogerYang.Quantum.EndMotion
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Lemmas.Skein.RogerYang.Quantum.SideLoop

/-!
# The puncture relation at a puncture where arcs end

A loop around a puncture at which arcs end is, up to isotopy, a small loop beside one end: the
loop shrinks inside its ball, in the coordinates of this ball the end next to it in height is made
straight, and end and loop fit in one ball with the line over the puncture as axis.  So the
puncture relation follows from the crossing relations among links with as many arcs.

## Main statement

* `Skein.RogerYang.Quantum.single_punctureLoop_sub_mem`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein.RogerYang.Straighten Skein.RogerYang.Merge

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [T2Space Sbar] in
/-- The middle plane of a puncture ball gives a chart centred at the puncture. -/
theorem exists_ballChart (hB : IsPunctureBall o V v φ) :
    ∃ χ : OpenPartialHomeomorph Sbar ℂ, IsEndChart V χ v ∧
      ∀ w : ℂ, |w.re| ≤ 3 / 2 → |w.im| ≤ 3 / 2 →
        w ∈ χ.target ∧ φ !₂[w.re, w.im, 0] = (χ.symm w, (φ !₂[0, 0, 0]).2) := by
  obtain ⟨⟨hsm, hpres, hinj⟩, ψ, h, -, hψ0, hval, hmem⟩ := hB
  set ι : ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun w => !₂[squashLine w.re, squashLine w.im, 0] with hι
  have hιd : ContDiff ℝ ∞ ι := by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k
    · simpa [hι, Function.comp_def] using contDiff_squashLine.comp Complex.reCLM.contDiff
    · simpa [hι, Function.comp_def] using contDiff_squashLine.comp Complex.imCLM.contDiff
    · simpa [hι] using contDiff_const (c := (0 : ℝ))
  have hιball : ∀ w, ι w ∈ standardBall := fun w k => by
    fin_cases k
    · simpa [hι] using (abs_squashLine_lt w.re).le.trans (by norm_num)
    · simpa [hι] using (abs_squashLine_lt w.im).le.trans (by norm_num)
    · simp [hι]
  have hιinj : ∀ w w', ι w = ι w' → w = w' := fun w w' e =>
    Complex.ext (squashLine_strictMono.injective (by simpa [hι] using congrArg (fun p => p 0) e))
      (squashLine_strictMono.injective (by simpa [hι] using congrArg (fun p => p 1) e))
  set g : ℂ → Sbar := fun w => (φ (ι w)).1 with hg
  have hgsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ g := contMDiff_fst.comp (hsm.comp hιd.contMDiff)
  have hφι : ∀ w, φ (ι w) = (g w, h 0) := fun w =>
    Prod.ext rfl (by rw [hval]; simp [hι])
  have hgi : ∀ w, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g w) := fun w => by
    have hd : Injective (fderiv ℝ ι w) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      have hι' := (hιd.differentiable (by simp) w).hasFDerivAt
      have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp w hι').unique
        (((contDiff_squashLine.differentiable (by simp) w.re).hasDerivAt.comp_hasFDerivAt
          (f := Complex.reCLM) w Complex.reCLM.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun q => by simp [hι]))
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp w hι').unique
        (((contDiff_squashLine.differentiable (by simp) w.im).hasDerivAt.comp_hasFDerivAt
          (f := Complex.imCLM) w Complex.imCLM.hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun q => by simp [hι]))
      have e0 := DFunLike.congr_fun h0 z
      have e1 := DFunLike.congr_fun h1 z
      simp [hz, (deriv_squashLine_pos _).ne'] at e0 e1
      exact Complex.ext e0 e1
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h1 := mfderiv_comp w (hsm.mdifferentiableAt (by simp))
      (hιd.contMDiff.mdifferentiableAt (x := w) (by simp))
    rw [show φ ∘ ι = fun w => (g w, h 0) from funext hφι, mfderiv_eq_fderiv,
      mfderiv_prodMk (hgsm.mdifferentiableAt (x := w) (by simp))
        (mdifferentiableAt_const (c := h 0) :
          MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun _ => h 0) w), mfderiv_const] at h1
    have h2 := DFunLike.congr_fun h1 z
    have h3 : fderiv ℝ ι w z = 0 := injective_mfderiv_of_preserves hpres (ι w)
      (h2.symm.trans ((show (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g w z, (0 : ℝ)) = 0 from
        Prod.ext hz rfl).trans (map_zero _).symm))
    exact hd (h3.trans (map_zero _).symm)
  have hginj : Injective g := fun w w' e =>
    hιinj w w' (hinj (hιball w) (hιball w') (by rw [hφι, hφι, e]))
  have hgb : ∀ w, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g w) := fun w =>
    ⟨hgi w, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g w).toLinearMap)
      (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 (hgi w)⟩
  have hemb : Topology.IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap hgsm.continuous hginj
      (Manifold.isOpenMap_of_bijective_mfderiv (hgsm.of_le (by simp)) hgb)
  set E := hemb.toOpenPartialHomeomorph g with hEdef
  have hE : ⇑E = g := hemb.toOpenPartialHomeomorph_apply g
  have hEs : E.source = univ := hemb.toOpenPartialHomeomorph_source g
  have hEt : E.target = range g := hemb.toOpenPartialHomeomorph_target g
  have hEsm : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E.symm E.target := fun y hy =>
    (E.contMDiffAt_symm_of_bijective_mfderiv hy (by simp) (hE.symm ▸ hgsm.contMDiffAt)
      (hE.symm ▸ hgb _)).contMDiffWithinAt
  have hι0 : ι 0 = !₂[0, 0, 0] := by simp [hι]
  have hg0 : g 0 = v := by
    rw [hg]
    simp only [hι0, hval]
    simpa using hψ0
  refine ⟨E.symm, ⟨by simpa [hEt] using ⟨0, hg0⟩, ?_, hEsm, ?_, ?_⟩, fun w hre him =>
    ⟨by simp [hEs], ?_⟩⟩
  · rw [← hg0, ← hE]
    exact E.left_inv (by simp [hEs])
  · rw [E.symm_symm, hE]
    exact hgsm.contMDiffOn
  · rintro x ⟨hx, hxV⟩
    rw [E.symm_source, hEt] at hx
    obtain ⟨w, rfl⟩ := hx
    have h0 := (hmem _ (hιball w)).1 hxV
    simp [hι, squashLine_eq_zero_iff] at h0
    rw [show w = 0 from Complex.ext h0.1 h0.2, hg0]
    rfl
  · rw [E.symm_symm, hE, ← hι0, hφι, show !₂[w.re, w.im, 0] = ι w by
      simp [hι, squashLine_of_abs_le, hre, him], hφι]

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Of the ends at `v`, which miss the heights `[α, β]`, one is next to this interval. -/
theorem exists_nextEnd (hP : IsLinkParam V c a) {q₀ : Fin m × Bool}
    (hq₀ : endPoint (a q₀.1) q₀.2 = v) {α β : ℝ} (hαβ : α ≤ β)
    (hmiss : ∀ r : Fin m × Bool, endPoint (a r.1) r.2 = v → ∀ s ∈ Icc (-1 : ℝ) 1,
      (a r.1 (endFlip r.2 (0, s))).2 ∉ Icc α β) :
    ∃ (q : Fin m × Bool) (A B : ℝ), endPoint (a q.1) q.2 = v ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, (a q.1 (endFlip q.2 (0, s))).2 ∈ Ioo A B) ∧
      (β ≤ A ∨ B ≤ α) ∧
      ∀ r : Fin m × Bool, r ≠ q → endPoint (a r.1) r.2 = v → ∀ s ∈ Icc (-1 : ℝ) 1,
        (a r.1 (endFlip r.2 (0, s))).2 ∉ Icc (min A α) (max B β) := by
  classical
  set y : Fin m × Bool → ℝ → ℝ := fun r s => (a r.1 (endFlip r.2 (0, s))).2 with hy
  have hc : ∀ r, ContinuousOn (y r) (Icc (-1 : ℝ) 1) := fun r =>
    continuous_snd.comp_continuousOn ((hP.2.2.1 r.1).continuousOn.comp
      ((contDiff_endFlip r.2).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun s hs => endFlip_zero_mem_bandRect r.2 hs)
  have hside : ∀ r, endPoint (a r.1) r.2 = v →
      (∀ s ∈ Icc (-1 : ℝ) 1, β < y r s) ∨ ∀ s ∈ Icc (-1 : ℝ) 1, y r s < α := by
    intro r hr
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨s₁, hs₁, h₁⟩, s₂, hs₂, h₂⟩ := hcon
    have hlo : y r s₁ < α := not_le.1 fun h => hmiss r hr s₁ hs₁ ⟨h, h₁⟩
    obtain ⟨s, hs, hse⟩ := isPreconnected_Icc.intermediate_value hs₁ hs₂ (hc r)
      (show α ∈ Icc (y r s₁) (y r s₂) from ⟨hlo.le, h₂⟩)
    exact hmiss r hr s hs (show y r s ∈ Icc α β by rw [hse]; exact ⟨le_rfl, hαβ⟩)
  set S : Finset (Fin m × Bool) := Finset.univ.filter fun r =>
    endPoint (a r.1) r.2 = v ∧ ∀ s ∈ Icc (-1 : ℝ) 1, β < y r s
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  by_cases hS : S.Nonempty
  · -- the lowest end above
    obtain ⟨q, hqS, hmin⟩ := S.exists_min_image (fun r => endCentre (a r.1) r.2) hS
    obtain ⟨-, hqv, hqβ⟩ := Finset.mem_filter.1 hqS
    have hlt : ∀ r ∈ S, r ≠ q → y q 1 < y r (-1) := fun r hr hne => by
      obtain ⟨-, hrv, -⟩ := Finset.mem_filter.1 hr
      exact height_lt_height hP (hqv.trans hrv.symm) (lt_of_le_of_ne (hmin r hr) fun e =>
        hne (eq_of_endCentre_eq hP (hqv.trans hrv.symm) e).symm) h1 hm1
    have hev : ∀ᶠ B in 𝓝[>] y q 1, y q 1 < B ∧ ∀ r : Fin m × Bool,
        r ∈ S → r ≠ q → B < y r (-1) := by
      refine eventually_mem_nhdsWithin.and (eventually_all.2 fun r => ?_)
      by_cases hr : r ∈ S ∧ r ≠ q
      · filter_upwards [Ioo_mem_nhdsGT (hlt r hr.1 hr.2)] with B hB _ _
        exact hB.2
      · exact Eventually.of_forall fun B h h' => absurd ⟨h, h'⟩ hr
    obtain ⟨B, hB, hBr⟩ := hev.exists
    refine ⟨q, β, B, hqv, fun s hs => ⟨hqβ s hs, lt_of_le_of_lt ?_ hB⟩, Or.inl le_rfl,
      fun r hne hrv s hs hmem => ?_⟩
    · exact (height_mem_segment hP q hs).2.trans_eq (by simp [y, endCentre, endHalfWidth]; ring)
    rw [min_eq_right hαβ, max_eq_left ((hqβ 1 h1).trans hB).le] at hmem
    rcases hside r hrv with hr | hr
    · have hrS : r ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hrv, hr⟩
      have h3 : y r (-1) ≤ y r s := le_trans
        (le_of_eq (by simp [y, endCentre, endHalfWidth]; ring)) (height_mem_segment hP r hs).1
      exact absurd hmem.2 (not_le.2 ((hBr r hrS hne).trans_le h3))
    · exact absurd hmem.1 (not_le.2 (hr s hs))
  · -- the highest end below
    have hbelow : ∀ r, endPoint (a r.1) r.2 = v → ∀ s ∈ Icc (-1 : ℝ) 1, y r s < α := fun r hr =>
      (hside r hr).resolve_left fun h =>
        hS ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, h⟩⟩
    set T : Finset (Fin m × Bool) := Finset.univ.filter fun r => endPoint (a r.1) r.2 = v
    obtain ⟨q, hqT, hmax⟩ := T.exists_max_image (fun r => endCentre (a r.1) r.2)
      ⟨q₀, by simp [T, hq₀]⟩
    obtain ⟨-, hqv⟩ := Finset.mem_filter.1 hqT
    have hlt : ∀ r ∈ T, r ≠ q → y r 1 < y q (-1) := fun r hr hne => by
      obtain ⟨-, hrv⟩ := Finset.mem_filter.1 hr
      exact height_lt_height hP (hrv.trans hqv.symm) (lt_of_le_of_ne (hmax r hr) fun e =>
        hne (eq_of_endCentre_eq hP (hrv.trans hqv.symm) e)) h1 hm1
    have hev : ∀ᶠ A in 𝓝[<] y q (-1), A < y q (-1) ∧ ∀ r : Fin m × Bool,
        r ∈ T → r ≠ q → y r 1 < A := by
      refine eventually_mem_nhdsWithin.and (eventually_all.2 fun r => ?_)
      by_cases hr : r ∈ T ∧ r ≠ q
      · filter_upwards [Ioo_mem_nhdsLT (hlt r hr.1 hr.2)] with A hA _ _
        exact hA.1
      · exact Eventually.of_forall fun A h h' => absurd ⟨h, h'⟩ hr
    obtain ⟨A, hA, hAr⟩ := hev.exists
    refine ⟨q, A, α, hqv, fun s hs => ⟨hA.trans_le ?_, hbelow q hqv s hs⟩, Or.inr le_rfl,
      fun r hne hrv s hs hmem => ?_⟩
    · exact le_trans (le_of_eq (by simp [y, endCentre, endHalfWidth]; ring))
        (height_mem_segment hP q hs).1
    rw [min_eq_left (hA.le.trans (hbelow q hqv _ hm1).le), max_eq_right hαβ] at hmem
    have h3 : y r s ≤ y r 1 :=
      (height_mem_segment hP r hs).2.trans_eq (by simp [y, endCentre, endHalfWidth]; ring)
    exact absurd hmem.1 (not_le.2 (h3.trans_lt (hAr r (by simp [T, hrv]) hne)))

/-- **An end beside a loop.**  In a chart with a straight end at the height `μ` and nothing else
of the link between the heights `lo` and `hi`, small balls with the line over the puncture as
axis have the end as the strand of height `e` and a given height at the level `-e`. -/
theorem exists_sideBalls (o : Manifold.Orientation (𝓡 2) Sbar) (hP : IsLinkParam V c a)
    {χ : OpenPartialHomeomorph Sbar ℂ} (hχ : IsEndChart V χ v) (hv : v ∈ V)
    {σ r : ℝ} {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} (hb : IsBaseBall o χ σ r φ₀)
    {j : Fin m} {b : Bool} {δ μ w : ℝ}
    (hend : IsStraightEnd χ (a j ∘ endFlip b) δ (-(turnDir σ r 0)) μ w)
    {H : ℝ → ℝ} (hH : TangleB.IsIncrDiffeo H) {e : ℝ} (he : |e| = 1)
    (hHe : ∀ s ∈ Icc (-1 : ℝ) 1, H (e + s / 4) = μ + w * s)
    {lo hi : ℝ} (hrange : ∀ z ∈ Icc (-3 : ℝ) 3, H z ∈ Icc lo hi)
    (hcons : ∀ k, ∀ p ∈ bandRect, (a k p).1 = v → (a k p).2 ∈ Icc lo hi →
      k = j ∧ (endFlip b p).1 = 0) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), ∃ φ' : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ, IsAxisBall o V v φ' ∧
      bandSystemSet c a ∩ φ' '' standardBall = φ' '' (sideStrand e ∩ standardBall) ∧
      ∀ p ∈ standardBall, φ' p = (χ.symm ⟨r * σ * (k * p 0), r * (k * p 1)⟩, H (p 2)) := by
  obtain ⟨hδ, -, -, hend⟩ := hend
  obtain ⟨ε, hε, havoid⟩ := exists_box_avoid hP hχ hv (e₁ := b) (e₂ := b) hδ.1 hδ.1
    fun k p hp h1 h2 => Or.inl (hcons k p hp h1 h2)
  have hr := hb.radius_pos
  have hσ := hb.abs_sign
  have hσ0 := hb.sign_ne_zero
  obtain ⟨e1, e2⟩ := abs_le.1 he.le
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (3 / 8) (min (δ / 4) (ε / (7 * r))) by
    have := hδ.1; positivity)] with k hk
  simp only [mem_Ioo, lt_min_iff] at hk
  obtain ⟨hk0, hk8, hkδ, hkε⟩ := hk
  have hd : IsTurnData (blend k k) (blend 0 0) H :=
    isTurnData_blend 0 0 ⟨hk0, hk8.le⟩ ⟨hk0, hk8.le⟩ hH.1 hH.2.1
  set φ' := chartBall φ₀ (blend k k) (blend 0 0) H with hφ'
  have hform : ∀ p ∈ standardBall, (⟨r * σ * (k * p 0), r * (k * p 1)⟩ : ℂ) ∈ χ.target ∧
      φ' p = (χ.symm ⟨r * σ * (k * p 0), r * (k * p 1)⟩, H (p 2)) := by
    intro p hp
    have h36 : p 0 ^ 2 + p 1 ^ 2 ≤ 36 := by
      have := (sq_le_sq.2 ((hp 0).trans_eq (abs_of_pos (by norm_num : (0 : ℝ) < 3)).symm))
      have := (sq_le_sq.2 ((hp 1).trans_eq (abs_of_pos (by norm_num : (0 : ℝ) < 3)).symm))
      linarith
    obtain ⟨h0, h1⟩ := hd.abs_apply_le p
    obtain ⟨ht, heq⟩ := hb.apply_eq _ h0 h1
    rw [axisSquash_of_le h36] at ht heq
    simp [axisTurn, blend] at ht heq
    exact ⟨ht, by simpa [hφ', chartBall, axisSquash_of_le h36, axisTurn, blend] using heq⟩
  refine ⟨φ', hb.isAxisBall_chartBall hd hχ hv, ?_, fun p hp => (hform p hp).2⟩
  apply Subset.antisymm
  · rintro _ ⟨hx, p, hp, rfl⟩
    obtain ⟨ht, heq⟩ := hform p hp
    have hnorm : ‖(⟨r * σ * (k * p 0), r * (k * p 1)⟩ : ℂ)‖ < ε := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [abs_mul, hσ, abs_of_pos hr, abs_of_pos hk0, mul_one]
      rw [lt_div_iff₀ (by positivity)] at hkε
      nlinarith [hp 0, hp 1, mul_pos hr hk0]
    obtain ⟨hc, harc⟩ := havoid _ (H (p 2)) hnorm (hrange _ (abs_le.1 (hp 2)))
    rw [heq] at hx
    refine mem_image_of_mem φ' ⟨?_, hp⟩
    rcases hx with hx | hx
    · exact absurd hx hc
    obtain ⟨i, q, hq, hqe⟩ := mem_iUnion.1 hx
    obtain ⟨rfl, hlt⟩ : i = j ∧ (endFlip b q).1 < δ := by
      rcases harc i q hq hqe with h | h <;> exact h
    have hq' := mapsTo_endFlip b hq
    obtain ⟨ht', he'⟩ := hend (endFlip b q) ⟨⟨hq'.1.1, hlt.le⟩, hq'.2⟩
    rw [comp_apply, endFlip_endFlip, hqe] at he'
    obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.1 he'
    have hw := χ.symm.injOn ht ht' hfst
    simp only [straightFst, turnDir] at hw
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    simp at hre him
    have hp1 : p 1 = 0 := by
      rcases him with h | h | h
      · exact absurd h hr.ne'
      · exact absurd h hk0.ne'
      · exact h
    refine ⟨hp1, ?_, ?_⟩
    · have : k * p 0 = -(endFlip b q).1 := by
        apply mul_left_cancel₀ (mul_ne_zero hr.ne' hσ0)
        linarith [hre]
      nlinarith [hq'.1.1]
    · have hz : p 2 = e + (endFlip b q).2 / 4 := (strictMono_of_deriv_pos hH.2.1).injective
        (by simpa [straightSnd, hHe _ hq'.2] using hsnd)
      rw [hz, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_le.2 ⟨hq'.2.1, hq'.2.2⟩]
  · rintro _ ⟨p, ⟨⟨hp1, hp0, hp2⟩, hp⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem φ' hp⟩
    obtain ⟨h21, h22⟩ := abs_le.1 hp2
    have hs : 4 * (p 2 - e) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hq : ((-(k * p 0), 4 * (p 2 - e)) : ℝ × ℝ) ∈ endRect δ :=
      ⟨⟨by nlinarith, by nlinarith [(abs_le.1 (hp 0)).1]⟩, hs⟩
    obtain ⟨-, he'⟩ := hend _ hq
    refine Or.inr (mem_iUnion.2 ⟨j, endFlip b (-(k * p 0), 4 * (p 2 - e)),
      mapsTo_endFlip b (endRect_subset_bandRect hδ.2.le hq), ?_⟩)
    rw [comp_apply] at he'
    rw [he', (hform p hp).2]
    refine Prod.ext (congrArg χ.symm ?_) ?_
    · simp only [straightFst, turnDir, hp1]
      apply Complex.ext <;> simp <;> ring
    · have h := hHe _ hs
      rw [show e + 4 * (p 2 - e) / 4 = p 2 by ring] at h
      simpa [straightSnd] using h.symm

/-- The flat ring of radii `ρ` and `2 ρ` around the axis. -/
def flatRing (ρ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ρ • (sideRing 1 0 q + !₂[0, 0, 1])

theorem isLoopBand_flatRing {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    IsLoopBand standardBall (flatRing ρ) := by
  have h := isLoopBand_sideRing (e := 1) abs_one (left_mem_Icc.2 zero_le_one)
  have hmem : ∀ x t, |t| ≤ 1 → flatRing ρ (x, t) ∈ standardBall := fun x t ht k => by
    have h2 := sideRing_radius_mem (left_mem_Icc.2 zero_le_one) ht
    obtain ⟨a0, a1⟩ := abs_westPolarPoint_le (r := (1 - 0) * (3 / 2 + t / 2) + 0 / 2)
      (by linarith [h2.1]) (2 * Real.pi * x) (-1)
    have hle : ∀ y, |y| ≤ 2 → |ρ * y| ≤ 3 := fun y hy => by
      rw [abs_mul, abs_of_pos hρ.1]
      nlinarith [hρ.2, abs_nonneg y]
    fin_cases k
    · simpa [flatRing, sideRing] using hle _ (a0.trans h2.2)
    · simpa [flatRing, sideRing] using hle _ (a1.trans h2.2)
    · simp [flatRing, sideRing]
  refine ⟨(h.contDiff.add contDiff_const).const_smul ρ,
    fun x t => by simp [flatRing, h.periodic], fun x t ht => ⟨hmem x t ht, hmem x t ht⟩,
    fun x t x' t' ht ht' e => h.inj x t x' t' ht ht' (add_right_cancel
      (smul_right_injective _ hρ.1.ne' e)), fun x t ht => ?_, fun x t ht hax => ?_⟩
  · rw [show flatRing ρ = ρ • fun q => sideRing 1 0 q + !₂[0, 0, 1] from rfl,
      fderiv_const_smul_field, Pi.smul_apply, fderiv_add_const]
    exact (smul_right_injective _ hρ.1.ne').comp (h.injective_fderiv x t ht)
  · refine h.ne_axis x t ht ?_
    simpa [flatRing, hρ.1.ne'] using hax

theorem image_flatRing (ρ : ℝ) :
    flatRing ρ '' (univ ×ˢ Icc (-1 : ℝ) 1) = (fun p => ρ • p) '' standardAnnulus := by
  have h : standardAnnulus = (fun p => p + !₂[(0 : ℝ), 0, 1]) '' sideLoop 1 := by
    ext q
    constructor
    · rintro ⟨h2, h3, h4⟩
      refine ⟨!₂[q 0, q 1, -1], ⟨rfl, by simpa using h3, by simpa using h4⟩, ?_⟩
      ext k
      fin_cases k <;> simp [h2]
    · rintro ⟨p, ⟨h2, h3, h4⟩, rfl⟩
      exact ⟨by simp [h2], by simpa using h3, by simpa using h4⟩
  rw [h, ← image_sideRing_zero, image_image, image_image]
  rfl

variable [SigmaCompactSpace Sbar]

/-- **The puncture relation where arcs end.**  If `L'` is `L` with a loop around a puncture `v`
at which arcs of `L` end, then `L' = (q + q⁻¹) L` modulo the crossing relations among links with
fewer than `N` arcs, for `N` above the number of arcs of `L`. -/
theorem single_punctureLoop_sub_mem (hV : V.Finite) (o : Manifold.Orientation (𝓡 2) Sbar)
    (R : Type*) [CommRing R] (s : Rˣ) (v : V) {L L' : Link V}
    (h : IsPunctureLoopUnion o v.1 L L') (hv : 0 < endsIn L {v.1}) {N : ℕ}
    (hN : HasArcsBelow N L) :
    Finsupp.single (LinkClass.mk L') 1 -
        (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • Finsupp.single (LinkClass.mk L) 1 ∈
      Submodule.span R (crossingRelatorsBelow o R s N) := by
  classical
  obtain ⟨φ, hball, hdisj, hset⟩ := h
  obtain ⟨⟨hsm, hpres, hinj⟩, ψ, η, hη, hψ0, hval, hmem⟩ := id hball
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Fin m × Bool, endPoint (a q₀.1) q₀.2 = v.1 := by
    rw [endsIn_eq hP hL (singleton_subset_iff.2 v.2)] at hv
    obtain ⟨⟨q₀, hq₀⟩⟩ := (Nat.card_pos_iff.1 hv).1
    exact ⟨q₀, hq₀⟩
  -- the heights of the ball on the line
  have hz : ∀ z : ℝ, φ !₂[0, 0, z] = (v.1, η z) := fun z => by
    rw [hval]; simpa using hψ0
  have hηc : Continuous η := by
    refine (continuous_snd.comp (hsm.continuous.comp (?_ : Continuous fun z : ℝ =>
      (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))))).congr fun z => by simp [hz]
    fun_prop
  have hzball : ∀ z ∈ Icc (-3 : ℝ) 3, (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    fun z hz' k => by fin_cases k <;> simp [abs_le.2 hz']
  obtain ⟨q, A, B, hqv, hqAB, hside, hothers⟩ := exists_nextEnd hP hq₀
    (hη.monotone (show (-3 : ℝ) ≤ 3 by norm_num)) fun r hrv t ht hmem' => by
      obtain ⟨z, hz', hze⟩ := intermediate_value_Icc (by norm_num) hηc.continuousOn hmem'
      refine hdisj.le_bot ⟨⟨_, hzball z hz', rfl⟩, hL ▸ Or.inr (mem_iUnion.2
        ⟨r.1, endFlip r.2 (0, t), endFlip_zero_mem_bandRect r.2 ht, ?_⟩)⟩
      rw [hz, hze, ← hrv, ← fst_apply_end hP r ht]
  -- the straight end
  obtain ⟨χ, hχ, hχφ⟩ := exists_ballChart hball
  obtain ⟨σ, r₀, hr₀, hbase⟩ := exists_isBaseBall o hχ v.2
  obtain ⟨φ₀, hb⟩ := hbase r₀ ⟨hr₀, le_rfl⟩
  have hζ : -(turnDir σ r₀ 0) ≠ 0 := fun h => by
    simpa [turnDir, hb.sign_ne_zero, hr₀.ne'] using congrArg Complex.re h
  obtain ⟨Ξ, hΞ, hfix, δ, hst⟩ := exists_motion_straightEnd hP q.1 q.2 (hqv.symm ▸ hχ) hζ
    (O := χ.source ×ˢ Ioo A B) (χ.open_source.prod isOpen_Ioo) fun t ht =>
      ⟨by rw [fst_apply_end hP q ht, hqv]; exact hχ.mem_source, hqAB t ht⟩
  have hηmem : ∀ p ∈ standardBall, (φ p).2 ∈ Icc (η (-3)) (η 3) := fun p hp => by
    rw [hval]
    exact ⟨hη.monotone (abs_le.1 (hp 2)).1, hη.monotone (abs_le.1 (hp 2)).2⟩
  have hfixball : ∀ t, ∀ p ∈ standardBall, Ξ t (φ p) = φ p := fun t p hp => hfix t _ fun hO => by
    rcases hside with h | h
    · exact absurd hO.2.1 (not_lt.2 ((hηmem p hp).2.trans h))
    · exact absurd hO.2.2 (not_lt.2 (h.trans (hηmem p hp).1))
  obtain ⟨L₁, hL₁, hmk₁, hN₁⟩ := hΞ.exists_link L
  obtain ⟨L₁', hL₁', hmk₁', -⟩ := hΞ.exists_link L'
  set c₁ : Fin n → ℝ × ℝ → Sbar × ℝ := fun i => Ξ 1 ∘ c i
  set a₁ : Fin m → ℝ × ℝ → Sbar × ℝ := fun k => Ξ 1 ∘ a k
  have hP₁ : IsLinkParam V c₁ a₁ := IsLinkParam.comp_motion hP hΞ 1
  have hset₁ : L₁.1 = bandSystemSet c₁ a₁ := by
    rw [hL₁, hL]
    exact (TangleStack.bandSystemSet_comp (Ξ 1) c a).symm
  have hset₁' : L₁'.1 = L₁.1 ∪ φ '' standardAnnulus := by
    rw [hL₁', hset, image_union, ← hL₁, image_image]
    exact congrArg _ (image_congr fun p hp => hfixball 1 p (standardAnnulus_subset_standardBall hp))
  have hdisj₁ : Disjoint (bandSystemSet c₁ a₁) (φ '' standardBall) := by
    rw [← hset₁, hL₁, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, hpe⟩
    exact hdisj.le_bot ⟨⟨p, hp, (Ξ 1).injective ((hfixball 1 p hp).trans hpe)⟩, hx⟩
  -- the heights of the side ball
  set μ := endCentre (a q.1) q.2
  set w := endHalfWidth (a q.1) q.2
  have hwpos : 0 < w := hst.2.2.1
  have hend1 : μ + w = (a q.1 (endFlip q.2 (0, 1))).2 ∧
      μ - w = (a q.1 (endFlip q.2 (0, -1))).2 := by
    simp only [μ, w, endCentre, endHalfWidth]
    constructor <;> ring
  have hm1 := hqAB (-1) (by norm_num)
  have hp1 := hqAB 1 (by norm_num)
  have hlo : η (-3) < η 0 := hη (by norm_num)
  have hhi : η 0 < η 3 := hη (by norm_num)
  set w' := min (η 0 - η (-3)) (η 3 - η 0) / 2 with hw'def
  have hw' : 0 < w' := div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hw'1 : η (-3) < η 0 - w' := by
    rw [hw'def]; linarith [min_le_left (η 0 - η (-3)) (η 3 - η 0)]
  have hw'2 : η 0 + w' < η 3 := by
    rw [hw'def]; linarith [min_le_right (η 0 - η (-3)) (η 3 - η 0)]
  obtain ⟨e, H, he, hH, hHe, hH0, hrange⟩ : ∃ (e : ℝ) (H : ℝ → ℝ), (e = 1 ∨ e = -1) ∧
      TangleB.IsIncrDiffeo H ∧ (∀ t ∈ Icc (-1 : ℝ) 1, H (e + t / 4) = μ + w * t) ∧
      H (-e) = η 0 ∧ ∀ z ∈ Icc (-3 : ℝ) 3, H z ∈ Icc (min A (η (-3))) (max B (η 3)) := by
    rcases hside with h | h
    · obtain ⟨H, hH, hu, hd, hm⟩ := exists_heightScale (lo := min A (η (-3))) (hi := max B (η 3))
        hwpos hw' ((min_le_right _ _).trans_lt hw'1)
        (by linarith [hend1.2, hm1.1])
        ((hend1.1.trans_lt hp1.2).trans_le (le_max_left _ _))
      exact ⟨1, H, Or.inl rfl, hH, hu, by simpa using hd 0 (by norm_num), hm⟩
    · obtain ⟨H, hH, hu, hd, hm⟩ := exists_heightScale (lo := min A (η (-3))) (hi := max B (η 3))
        hw' hwpos ((min_le_left _ _).trans_lt (hm1.1.trans_eq hend1.2.symm))
        (by linarith [hend1.1, hp1.2])
        (hw'2.trans_le (le_max_right _ _))
      exact ⟨-1, H, Or.inr rfl, hH, hd, by simpa using hu 0 (by norm_num), hm⟩
  have hea : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hcons : ∀ k, ∀ p ∈ bandRect, (a₁ k p).1 = v.1 →
      (a₁ k p).2 ∈ Icc (min A (η (-3))) (max B (η 3)) → k = q.1 ∧ (endFlip q.2 p).1 = 0 := by
    intro k p hp h1 h2
    have hxV : (a k p).1 ∈ V := (hΞ.fst_mem_iff 1 _).1 (h1 ▸ v.2)
    have hxv : (a k p).1 = v.1 := (hΞ.fst_apply 1 _ hxV).symm.trans h1
    obtain ⟨b, hpb, hpv⟩ := exists_end_of_mem hP hp hxV
    by_cases hkb : (k, b) = q
    · subst hkb
      refine ⟨rfl, ?_⟩
      rw [hpb, endFlip_endFlip]
    · refine absurd h2 ?_
      have hout := hothers (k, b) hkb (hpv.symm.trans hxv) p.2 hp.2
      simp only [← hpb] at hout
      have hfixp : Ξ 1 (a k p) = a k p := hfix 1 _ fun hO =>
        hout ⟨(min_le_left _ _).trans hO.2.1.le, hO.2.2.le.trans (le_max_left _ _)⟩
      simpa [a₁, hfixp] using hout
  -- the small side ball
  obtain ⟨k, ⟨φ', hφ', hint, hform⟩, hk0, hk1⟩ :=
    ((exists_sideBalls o hP₁ hχ v.2 hb hst hH hea hHe hrange hcons).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (3 / 4 / r₀) by positivity))).exists
  rw [lt_min_iff] at hk1
  set ρ := r₀ * k with hρdef
  have hρ0 : 0 < ρ := mul_pos hr₀ hk0
  have hρ1 : ρ ≤ 3 / 4 := by
    have := (lt_div_iff₀ hr₀).1 hk1.2
    rw [hρdef, mul_comm]
    linarith
  have hloop : φ' '' sideLoop e = φ '' ((fun p => ρ • p) '' standardAnnulus) := by
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hb.abs_sign, one_mul]
    have hbd : ∀ x y : ℝ, x * x + y * y ≤ 4 → |x| ≤ 2 := fun x y h => abs_le.2
      ⟨by nlinarith [mul_self_nonneg y], by nlinarith [mul_self_nonneg y]⟩
    have key : ∀ x y : ℝ, x * x + y * y ≤ 4 →
        φ' !₂[x, y, -e] = φ (ρ • !₂[σ * x, y, 0]) := by
      intro x y hxy
      have hx := hbd x y hxy
      have hy := hbd y x (by linarith)
      obtain ⟨ea, eb⟩ := abs_le.1 hea.le
      have hball' : (!₂[x, y, -e] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun i => by
        fin_cases i <;> simp <;> linarith
      have hx' : |r₀ * σ * (k * x)| ≤ 3 / 2 := by
        rw [abs_mul, abs_mul, hb.abs_sign, abs_mul, abs_of_pos hr₀, abs_of_pos hk0]
        nlinarith [abs_nonneg x]
      have hy' : |r₀ * (k * y)| ≤ 3 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hr₀, abs_of_pos hk0]
        nlinarith [abs_nonneg y]
      obtain ⟨-, hw⟩ := hχφ ⟨r₀ * σ * (k * x), r₀ * (k * y)⟩ hx' hy'
      rw [hform _ hball']
      simp only [hz] at hw
      have harg : ρ • (!₂[σ * x, y, 0] : EuclideanSpace ℝ (Fin 3)) =
          !₂[r₀ * σ * (k * x), r₀ * (k * y), 0] := by
        ext i
        fin_cases i <;> simp [hρdef] <;> ring
      rw [harg, hw]
      simp [hH0]
    ext x
    constructor
    · rintro ⟨p, ⟨h2, h3, h4⟩, rfl⟩
      refine ⟨ρ • !₂[σ * p 0, p 1, 0], mem_image_of_mem _ ⟨rfl, ?_, ?_⟩, ?_⟩
      · simp; nlinarith
      · simp; nlinarith
      · rw [← key _ _ h4]
        congr 1
        ext i
        fin_cases i <;> simp [h2]
    · rintro ⟨_, ⟨p, ⟨h2, h3, h4⟩, rfl⟩, rfl⟩
      refine ⟨!₂[σ * p 0, p 1, -e], ⟨rfl, ?_, ?_⟩, ?_⟩
      · simp; nlinarith
      · simp; nlinarith
      · rw [key _ _ (by nlinarith)]
        congr 2
        ext i
        fin_cases i <;> simp [h2, ← mul_assoc, hσσ]
  -- shrinking the loop in its ball
  set R' : ℝ → ℝ := fun t => 1 - Real.smoothTransition t * (1 - ρ) with hR'
  have hR'mem : ∀ t, R' t ∈ Ioc (0 : ℝ) 1 := fun t => by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    constructor <;> simp only [hR'] <;> nlinarith
  have hax : ∀ p ∈ standardBall, (φ p).1 ∈ V → p 0 = 0 ∧ p 1 = 0 := fun p hp => (hmem p hp).1
  have hℓ : ∀ t, IsLoopBand standardBall (flatRing (R' t)) := fun t =>
    isLoopBand_flatRing (hR'mem t)
  have hlink := fun t => exists_isLinkParam_loop hP₁ hball.1 hax hdisj₁ (hℓ t)
  set Lτ : ℝ → Link V := fun t => ⟨_, _, _, _, _, (hlink t).1, rfl⟩ with hLτ
  have hfam := mk_eq_of_loops hP₁ hball.1 hax hdisj₁ (ℓ := fun t => flatRing (R' t))
    ((contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).smul (((contDiff_sideRing 1).comp
        (contDiff_const.prodMk contDiff_snd)).add contDiff_const)) hℓ Lτ fun t => (hlink t).2
  have hL0 : Lτ 0 = L₁' := Subtype.ext <| (hlink 0).2.trans <| by
    rw [hset₁', hset₁, image_flatRing]
    simp [hR', Real.smoothTransition.zero]
  have hL1 : (Lτ 1).1 = L₁.1 ∪ φ' '' sideLoop e := (hlink 1).2.trans <| by
    rw [hloop, hset₁, image_flatRing]
    simp [hR', Real.smoothTransition.one]
  have hmain := single_sideLoop_sub_mem s hV hφ' he (hset₁ ▸ hint) hL1 (hN₁ N hN)
  rwa [← hfam, hL0, ← hmk₁, ← hmk₁'] at hmain

end Skein.RogerYang.Quantum
