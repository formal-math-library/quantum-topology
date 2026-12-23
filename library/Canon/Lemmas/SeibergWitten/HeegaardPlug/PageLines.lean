/-
The lines through the pages near the curves of a diagram.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CoordinateForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ProductLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm

/-!
# The lines through the edges of the pages

Near the curves of the diagram the lines through the pages of an aligned field are coordinates along
the field. There we compute the static one-form of a barrier, and the one-forms that vanish on the
surface of a holomorphic disc.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.isLineMap_pageLine`: the coordinates.
* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.form_pageLine`: the static one-form.
* `SeibergWitten.HeegaardPlug.AlignedField.relativeForm_eq`: the one-forms near the surface.
-/

open Complex EmbeddedContact.Flat Filter HeegaardFloer Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- In the pages the strips have a constant width. -/
theorem collarHeight_of_nonpos {f : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : t ≤ 0) :
    collarHeight μ f t = f 0 := by
  have h1 : 32 * t / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
  rw [collarHeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- Near the edge the one-forms are not cut off. -/
theorem smoothTransition_eq_one {y r : ℝ} (hr : |y| ≤ r) :
    Real.smoothTransition (2 - (y / r) ^ 2) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : |y / r| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ (hr.trans (le_abs_self r)) (abs_nonneg r)
  linarith [(sq_le_one_iff_abs_le_one _).2 h1]

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {η ℓ ℓ' : ℝ}

/-- Near the curves the lines through the pages are the lines behind them. -/
theorem eventually_pageLine_eq (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    {p : ℂ × ℝ} (hz : |p.1.im| < δ) (ht : p.2 ∈ Ioo (-δ) (μ / 16)) :
    N.pageLine j =ᶠ[𝓝 p] N.line j := by
  filter_upwards [(isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop)
    continuous_const).mem_nhds hz, (isOpen_Ioo.preimage continuous_snd).mem_nhds ht] with p hz ht
    using (N.line_eq_page j p.1 p.2 hz ht).symm

private theorem zeroSign_eq_or (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
  cases j <;> simp [zeroSign]

/-- The lines near the curves do not meet the pages further away. -/
theorem IsBarrier.line_ne_pageLine (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ)
    (hd : 0 < d) (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hℓδ : 4 * ℓ ≤ min δ ℓ₁)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hηκ : ∀ j, (η * N.height j 0) ^ 2 ≤ κ) {j : Fin g ⊕ Fin g} {z : ℂ} {t : ℝ} (hz : |z.im| < δ₁)
    (ht : t ∈ Ioo (-ℓ') 0) (hz' : η * N.height j 0 ≤ |z.im|) (i : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ N.collar η ℓ i) (hpt : p.2 < N.delay i - μ) : N.line i p ≠ N.pageLine j (z, t) := by
  intro hx
  have h1 := hℓδ.trans (min_le_left _ _)
  have h2 := hℓδ.trans (min_le_right _ _)
  have hℓ0 : 0 < ℓ := by linarith [ht.1, ht.2]
  have hp1 := hD i (a := p) ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hp2 : p ∈ lineDomain δ μ (-δ) (N.delay i) := ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp1.2⟩
  have ht' : t ∈ Icc (-ℓ₁) (μ / 64) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq := (hb.page_mem_back j z hz t ht').1
  have hqA := hF _ hq (by
    rw [edgePoint]
    rcases zeroSign_eq_or j with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2])
  rcases le_or_gt p.2 0 with h3 | h3
  · have hpδ : |p.1.im| < δ := hp1.2.trans_le (mul_exp_max_le (by linarith) hμ _)
    have hpt' : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨hp2.1.1, by linarith⟩
    have hx1 := hx
    rw [show p = (p.1, p.2) from rfl, N.line_eq_page i _ _ hpδ hpt', pageLine] at hx1
    have h4 := congrArg Prod.snd (F.page.injOn (N.page_mem i _ _ hpδ hpt') hq hx1)
    obtain ⟨h5, h6⟩ : p.2 = t ∧ zeroSign i = zeroSign j := by
      dsimp only [edgePoint] at h4
      rcases zeroSign_eq_or i with h | h <;> rcases zeroSign_eq_or j with h' | h' <;>
        rw [h, h'] at h4 ⊢ <;> refine ⟨?_, ?_⟩ <;> linarith [hp.1.1, ht.1]
    have h7 : p.1.im ^ 2 = e z.im := by
      have h7 := (hb.function_line i p ⟨⟨by linarith [hp.1.1], hpt⟩, hp1.2⟩).symm.trans
        ((congrArg h hx).trans (hb.function_page j z hz t ht'))
      have h8 : 0 < 4 * μ / (4 * μ - t) := div_pos (by linarith) (by linarith [ht.2])
      rw [hb.factor_eq i _ h3, hb.factor_eq j t ht.2.le, h5, h6, mul_assoc, mul_assoc] at h7
      refine mul_left_cancel₀ h8.ne' (mul_left_cancel₀ (a := -zeroSign j) ?_ h7)
      rcases zeroSign_eq_or j with h | h <;> simp [h]
    have h8 : |p.1.im| < η * N.height i 0 := by
      rw [← collarHeight_of_nonpos (f := N.height i) hμ h3]
      exact hp.2
    have h9 : e z.im < κ := by
      rw [← h7, ← sq_abs]
      exact (pow_lt_pow_left₀ h8 (abs_nonneg _) two_ne_zero).trans_le (hηκ i)
    have h10 : |p.1.im| = |z.im| := by
      rw [← sq_eq_sq_iff_abs_eq_abs, h7]
      exact hb.square_eq _ (not_lt.1 fun h => h9.not_ge (hb.le_square _ h.le))
    have h11 : N.pageLine j (z, t) = N.line j (z, t) :=
      (N.eventually_pageLine_eq j (p := (z, t)) (h10 ▸ hpδ) ⟨by linarith [ht.1], by
        linarith [ht.2]⟩).self_of_nhds
    obtain rfl | hij := eq_or_ne i j
    · linarith
    · refine disjoint_left.1 (N.disjoint hij) (.inr ⟨p, hp2, rfl⟩) (.inr ⟨(z, t), ?_, ?_⟩)
      · have hD0 : 0 < N.delay j := (by positivity : 0 < μ * (d + 2)).trans (N.lt_delay j)
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h10 ▸ h5 ▸ hp2.2⟩
      · rw [hx, h11]
  · exact hqA (show N.pageLine j (z, t) ∈ A from hx ▸ N.line_mem i p hp2 h3)

/-- The pages near their edges are in the flat balls. -/
theorem IsBarrier.pageLine_mem (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ)
    (hℓ₁ : ℓ' ≤ ℓ₁) {j : Fin g ⊕ Fin g} {z : ℂ} {t : ℝ} (hz : |z.im| < δ₁) (ht : t ∈ Ioo (-ℓ') 0) :
    N.pageLine j (z, t) ∈ N.back r ℓ' φ ∧ N.pageLine j (z, t) ∈ N.back r ℓ₁ φ := by
  obtain ⟨hs, ⟨i, q, hq, hqx⟩, h1⟩ := hb.page_mem_back j z hz t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 := hq.trans (by nlinarith [sq_nonneg r])
  refine ⟨⟨⟨i, q, h2, hqx⟩, fun q' hq' ht' h3 => ?_⟩, ⟨i, q, h2, hqx⟩, h1⟩
  rw [F.page.injOn hq' hs h3, edgePoint] at ht'
  rcases zeroSign_eq_or j with h | h <;> rw [h] at ht' <;> linarith [ht'.1, ht'.2, ht.1, ht.2]

variable {δ₀ : ℝ} (hδ₁ : δ₁ ≤ δ₀)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))

include hδ₁ hP

/-- The derivatives of the lines through the pages. -/
theorem IsBarrier.mfderiv_pageLine (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hz : |p.1.im| < δ₁) (ht : p.2 ∈ Icc (-ℓ₁) (μ / 64)) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) p ∧ ∀ v : ℂ × ℝ,
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) p v) =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j p.1) p.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) p.1 v.1, -(zeroSign j * v.2)) := by
  have hs := (hb.page_mem_back j p.1 hz p.2 ht).1
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) p.1 := (hP j).1.contMDiffOn.contMDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hz.trans_le hδ₁))
  have h2 := F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hs)
  let m (p : ℂ × ℝ) : S × ℝ := N.edgePoint j (P j p.1) p.2
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ m p :=
    (h1.comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
      (contDiff_const.sub (contDiff_const.mul
        (contDiff_const.add contDiff_snd))).contMDiff.contMDiffAt
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) p.1
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) m p
      ((A.comp (.fst ℝ ℂ ℝ)).prod (-(zeroSign j • .snd ℝ ℂ ℝ))) :=
    ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.hasMFDerivAt).prodMk
        ((((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.const_add _).const_mul
          (zeroSign j)).const_sub (3 / 2)).hasMFDerivAt
  exact ⟨ContMDiffAt.comp p h2 h3, DFunLike.congr_fun
    (HasMFDerivAt.comp p (h2.mdifferentiableAt (by simp)).hasMFDerivAt h4).mfderiv⟩

/-- The static one-form on the lines through the pages. -/
theorem IsBarrier.form_pageLine (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hz : |p.1.im| < δ₁) (ht : p.2 ∈ Icc (-ℓ₁) (μ / 64))
    (v : ℂ × ℝ) :
    β (N.pageLine j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) p v) =
      -p.1.im * v.1.re :=
  (congrArg (fun u => β (N.pageLine j p) fun _ => u) ((hb.mfderiv_pageLine hδ₁ hP hz ht).2 v)).trans
    (hb.form_page j p.1 hz p.2 ht v.1 (-(zeroSign j * v.2)))

/-- The lines through the pages are coordinates along the field. -/
theorem IsBarrier.isLineMap_pageLine (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    (hμ : 0 < μ) (hεℓ : ε + 2 * ℓ < 1 / 2) (hℓ₁ : ℓ ≤ ℓ₁)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) (hB : H.radius 0 < B)
    {j : Fin g ⊕ Fin g} {z : ℂ} {t : ℝ} (hz : |z.im| < δ₁) (ht : t ∈ Ioo (-ℓ) 0) :
    N.IsLineMap (-zeroSign j) (ν j (z, 0)) (N.pageLine j) (z, t) := by
  have ht' : t ∈ Icc (-ℓ₁) (μ / 64) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs := (hb.page_mem_back j z hz t ht').1
  have hqt : (N.edgePoint j (P j z) t).2 ∈ Ioo (1 + ε) (2 - ε) := by
    rw [edgePoint]
    rcases zeroSign_eq_or j with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]
  have hm := hb.mfderiv_pageLine (p := (z, t)) (j := j) hδ₁ hP hz ht'
  have he : N.edgePoint j (P j z) t = (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t) :=
    Prod.ext rfl (by simp only [edgePoint]; ring)
  -- near the point the field is that of the plug
  have hA (y : M) (hy : y ∉ A) (i : Fin g ⊕ Fin g) : y ∉ N.handle i '' closedBall 0 H.core := by
    rintro ⟨p, hp, rfl⟩
    exact hy (N.handle_subset i ((N.handle i).map_source ((N.isScaled i).source_eq ▸
      closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))
  have hxA := (hF _ hs hqt).1
  have h1 : ∀ᶠ y in 𝓝 (F.page (N.edgePoint j (P j z) t)), N.form y = F.form y := by
    filter_upwards [(F.page.isOpen_image_source_inter
      (isOpen_Ioo.preimage continuous_snd)).mem_nhds ⟨_, ⟨hs, hqt⟩, rfl⟩]
    rintro _ ⟨q, hq, rfl⟩
    exact N.form_eq _ (hA _ (hF q hq.1 hq.2).1)
  have h2 := ExactField.field_eq_of_eventually h1 (N.frame_eq _ hxA)
  have h3 : N.IsProductAt F.height F.page (N.edgePoint j (P j z) t) := by
    have h3 := (hF _ hs hqt).2
    refine ⟨h3.contMDiffAt, h3.mfderiv_apply.trans ?_, fun w => ?_⟩
    · simp only [ExactField.vector, h2, N.frame_eq _ hxA]
    · exact (DFunLike.congr_fun (leftMul_congr (N.frame_eq _ hxA) h2) _).trans (h3.leftMul_apply w)
  have h4 : ∀ᶠ y in 𝓝 z, F.height (P j y) = 0 := by
    filter_upwards [(isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop)
      continuous_const).mem_nhds hz] with y hy using hh j y hy
  -- the two-form
  have h5 : extDeriv (𝓡 3) N.form (N.pageLine j (z, t))
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t) ((1 : ℂ), (0 : ℝ)),
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t) (I, (0 : ℝ))] = 1 := by
    have hα : IsSmoothFunctionFamily fun _ : ℝ => formField N.frame β :=
      (contMDiff_formField N.isFrame hb.isSmoothForm).comp contMDiff_snd
    have h5 := apply_ofOneForm (N := N.toExactField) (n := N.pageLine j) (p := (z, t)) (s := 0)
      (φ := fun _ _ => 0) (α := fun _ => β) (f := fun _ => ((0, 0), 0)) contMDiff_const hα
      (differentiableAt_const _) (by
        filter_upwards [(isOpen_lt (f := fun p : ℝ × ℂ × ℝ => |p.2.1.im|) (by fun_prop)
          continuous_const).mem_nhds hz, (isOpen_Ioo.preimage (f := fun p : ℝ × ℂ × ℝ => p.2.2)
            (by fun_prop)).mem_nhds (show t ∈ Ioo (-ℓ₁) (μ / 64) from
              ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with p h1 h2
        refine ⟨rfl, fun u => (hb.form_pageLine hδ₁ hP h1 (Ioo_subset_Icc_self h2) u).trans ?_⟩
        ring) hm.1 (0, (1, 0)) (0, (I, 0))
    have h6 : VortexSurface.curlField N.frame β = N.field :=
      curlField_eq_of_extDeriv_apply fun x a b => by
        rw [hb.extDeriv_eq]
        exact N.extDeriv_apply x a b
    set x := N.pageLine j (z, t)
    refine (congrArg₂ (fun u v => extDeriv (𝓡 3) N.form x ![u, v]) (N.vector_coord x _)
      (N.vector_coord x _)).symm.trans ((N.extDeriv_apply x _ _).trans ?_)
    change 0 * _ - 0 * _ + VortexSurface.curlField N.frame β x ⬝ᵥ (N.coord x _ ⨯₃ N.coord x _) =
      _ at h5
    rw [h6, zero_mul, zero_mul, sub_zero, zero_add] at h5
    refine h5.trans ?_
    simp [timeFormDeriv]
  have h6 (v : ℂ) : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page
        (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v, (0 : ℝ))) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t) (v, (0 : ℝ)) := by
    refine Eq.trans ?_ (hm.2 (v, 0)).symm
    rw [he, mul_zero, neg_zero]
  rw [he] at h3 hs hxA
  refine h3.isLineMap ((hP j).1.contMDiffOn.contMDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hz.trans_le hδ₁)))
    (F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hs)) ?_
    (N.dotProduct_self _ (hA _ hxA)) h4 ((hP j).2.mfderiv_apply z 0 (hz.trans_le hδ₁) (by norm_num))
    (.of_forall fun p => ?_)
  · refine (congrArg₂ (fun u v => extDeriv (𝓡 3) N.form (F.page (P j z, 3 / 2 -
      zeroSign j * (1 / 2 - ε) - zeroSign j * t)) ![u, v]) (h6 1) (h6 I)).trans ?_
    rw [← he]
    exact h5
  · rw [pageLine]
    congr 2
    ring

variable {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {κ₀ ℓ₀ B₀ : ℝ} {C₀ : ℕ → ℝ}

omit hδ₁ in
/-- Near the edges of the pages the one-forms are those of a holomorphic curve. -/
theorem relativeForm_eq (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {j : Fin g ⊕ Fin g} (hf : IsEdge (zeroSign j) κ₀ ℓ₀ C₀ (ν j) (f j)) {s t : ℝ}
    (ht : t ∈ Ioc (μ - ℓ₀) 0) (hξ : |((N.guide j (f j)).curve (s, t)).im| < δ₀) (z : ℂ) :
    let ξ := (N.guide j (f j)).curve
    let χ := Real.smoothTransition (2 - (z.im / (η * N.height j 0 / 2)) ^ 2)
    let R := N.relativeForm B₀ η K (m j) j (f j) (s, z, t)
    R.1.1 = χ * (ξ (s, t)).im ∧
      R.2 = χ * (z - ξ (s, t)).im * (fderiv ℝ ξ (s, t) (1, 0)).re + zeroSign j *
        (m j t / (2 * K) * (z.im - χ * (ξ (s, t)).im) ^ 2 -
          collarWeight B₀ μ d (N.delay j) (N.height j) t * χ *
            (1 - Real.cos (2 * π * (z - ξ (s, t)).re / w))) := by
  intro ξ χ R
  have h1 : (N.guide j (f j)).vector (s, t) = (0, 1) := by
    have h1 := N.curve_guide hμ j (f j) s (t := t) (by linarith [ht.2])
    obtain ⟨-, h2, h3⟩ := (hP j).2.fderiv_edgeGuide_curve (d := d) (D := N.delay j)
      (h := N.height j) (hP j).1.injective_mfderiv hf hμ (x := (s, t)) ht.1 (by linarith [ht.2])
      (h1 ▸ hξ)
    refine Guide.vector_eq ?_ h2 h3
    change zeroSign j ^ 2 = 1
    rcases zeroSign_eq_or j with h | h <;> rw [h] <;> norm_num
  have h2 : χ * z.im - χ * 1 * (z - ξ (s, t)).im = χ * (ξ (s, t)).im := by
    rw [sub_im]
    ring
  have h3 : (N.guide j (f j)).sign = zeroSign j := rfl
  have h4 : (N.guide j (f j)).period = w := rfl
  simp only [R, relativeForm, Guide.edgeRelativeForm, Guide.relativeForm, h1,
    collarHeight_of_nonpos hμ ht.2, h3, h4]
  rw [← h2]
  simp only [χ, mul_one]
  exact ⟨rfl, rfl⟩

end AlignedField

end SeibergWitten.HeegaardPlug
