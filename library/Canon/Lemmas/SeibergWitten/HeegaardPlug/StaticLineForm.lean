/-
One-forms near the lines of a static field, from those behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedLineForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSlide

/-!
# Static one-forms near the lines of a generator

Behind the pages of an aligned field there are a function that falls along a static field and a
primitive that is small where it falls slowly. They are continued to the pages near the edges, and
to those over the points of a generator: there the lines run from the one edge to the other.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.exists_isLineForm`
-/

open Manifold Set SeibergWitten.MovingPath SeibergWitten.VortexSurface Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₀ δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ℓ' : ℝ}

omit [RiemannSurface S] in
/-- Maps that move the points of the pages to the times `Θ₁` and `Θ₂`, and a map that does the first
before the time `3 / 2`, and the second after it. -/
private theorem PlugField.exists_slides (F : PlugField o ι a b c thin T L) (Θ₁ Θ₂ : ℝ → ℝ) :
    ∃ s₀ s₁ s₂ : M → M, (∀ q ∈ F.page.source, s₁ (F.page q) = F.page (q.1, Θ₁ q.2) ∧
      s₂ (F.page q) = F.page (q.1, Θ₂ q.2) ∧ (q.2 < 3 / 2 → s₀ (F.page q) = s₁ (F.page q)) ∧
        (3 / 2 < q.2 → s₀ (F.page q) = s₂ (F.page q))) ∧ ∀ y ∉ F.page.target, s₀ y = y := by
  classical
  let s₁ (y : M) : M := F.page ((F.page.symm y).1, Θ₁ (F.page.symm y).2)
  let s₂ (y : M) : M := F.page ((F.page.symm y).1, Θ₂ (F.page.symm y).2)
  refine ⟨fun y => if y ∈ F.page.target then
    if (F.page.symm y).2 < 3 / 2 then s₁ y else s₂ y else y, s₁, s₂,
    fun q hq => ⟨?_, ?_, fun h => ?_, fun h => ?_⟩, fun y hy => if_neg hy⟩
  · simp only [s₁, F.page.left_inv hq]
  · simp only [s₂, F.page.left_inv hq]
  · simp only [F.page.map_source hq, F.page.left_inv hq, h, if_true]
  · simp only [F.page.map_source hq, F.page.left_inv hq, h.not_gt, if_true, if_false]

omit [IsManifold (𝓡 3) ∞ M] in
/-- One-forms pulled back by maps that agree near a point. -/
private theorem pullback_eq_of_eventuallyEq {s s' : M → M} {x : M} (hs : s =ᶠ[𝓝 x] s')
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    pullback (𝓡 3) (𝓡 3) s α x = pullback (𝓡 3) (𝓡 3) s' α x := by
  ext u
  let W (x : M) (u : Fin 1 → EuclideanSpace ℝ (Fin 3)) : ℝ := α x u
  let D (s : M → M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) s x
  have h1 : D s = D s' := hs.mfderiv_eq
  change W (s x) (fun i => D s (u i)) = W (s' x) fun i => D s' (u i)
  rw [h1, hs.self_of_nhds]

/-- A change of the depth in the pages that is slow from the depth `ℓ` on. -/
private theorem exists_slowDepth {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ ϑ : ℝ → ℝ, ContDiff ℝ ∞ ϑ ∧
    (∀ t ≥ -ℓ / 2, ϑ t = t) ∧ (∀ t < 0, ϑ t < 0) ∧ (∀ t ≥ -1, -ℓ < ϑ t) ∧
      ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t, deriv ϑ t ∈ Icc c 1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (ℓ / 4) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have hcℓ : c ≤ ℓ / 4 := hc ▸ min_le_right _ _
  let φ (u : ℝ) : ℝ := 1 - (1 - c) * Real.smoothTransition ((-u - ℓ / 2) / (ℓ / 8))
  have h1 : ContDiff ℝ ∞ φ := contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))
  have h2 (u : ℝ) : φ u ∈ Icc c 1 := by
    have h3 := Real.smoothTransition.nonneg ((-u - ℓ / 2) / (ℓ / 8))
    have h4 := Real.smoothTransition.le_one ((-u - ℓ / 2) / (ℓ / 8))
    constructor <;> simp only [φ] <;> nlinarith
  have h3 (u : ℝ) (hu : -ℓ / 2 ≤ u) : φ u = 1 := by
    have h4 : (-u - ℓ / 2) / (ℓ / 8) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp only [φ, Real.smoothTransition.zero_of_nonpos h4, mul_zero, sub_zero]
  have h4 (u : ℝ) (hu : u ≤ -(5 * ℓ / 8)) : φ u = c := by
    have h4 : 1 ≤ (-u - ℓ / 2) / (ℓ / 8) := (le_div_iff₀ (by positivity)).2 (by linarith)
    simp only [φ, Real.smoothTransition.one_of_one_le h4, mul_one, sub_sub_cancel]
  have h5 (t : ℝ) : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, φ u) (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (h1.continuous.intervalIntegrable _ _)
      (h1.continuous.stronglyMeasurableAtFilter _ _) h1.continuous.continuousAt
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ → ℝ, ∀ t, ϑ t = ∫ u in (0 : ℝ)..t, φ u := ⟨_, fun _ => rfl⟩
  rw [← funext hϑ] at h5
  have h6 : deriv ϑ = φ := funext fun t => (h5 t).deriv
  have h7 : StrictMono ϑ := strictMono_of_deriv_pos fun t => h6 ▸ hc0.trans_le (h2 t).1
  have h0 : ϑ 0 = 0 := by simp [hϑ]
  refine ⟨ϑ, contDiff_infty_iff_deriv.2 ⟨fun t => (h5 t).differentiableAt, h6 ▸ h1⟩, fun t ht => ?_,
    fun t ht => h0 ▸ h7 ht, fun t ht => ?_, c, ⟨hc0, hc1⟩, fun t => h6 ▸ h2 t⟩
  · have h8 : ∫ u in (0 : ℝ)..t, φ u = ∫ u in (0 : ℝ)..t, 1 :=
      intervalIntegral.integral_congr fun u hu => h3 u (by
        rcases le_total 0 t with h | h
        · rw [uIcc_of_le h] at hu
          linarith [hu.1]
        · rw [uIcc_of_ge h] at hu
          linarith [hu.1])
    rw [hϑ, h8]
    simp
  · obtain ⟨a, ha⟩ : ∃ a, a = -(5 * ℓ / 8) := ⟨_, rfl⟩
    have h8 : a ≤ ϑ a := by
      have h8 : ∫ u in a..0, φ u ≤ ∫ u in a..0, 1 := intervalIntegral.integral_mono_on
        (by linarith) (h1.continuous.intervalIntegrable _ _) (by simp)
          fun u _ => (h2 u).2
      rw [hϑ, intervalIntegral.integral_symm]
      simp at h8
      linarith
    rcases le_total a t with h9 | h9
    · linarith [h7.monotone h9]
    · have h10 : ϑ t = ϑ a + ∫ u in a..t, φ u := by
        rw [hϑ, hϑ, intervalIntegral.integral_add_adjacent_intervals] <;>
          exact h1.continuous.intervalIntegrable _ _
      have h11 : ∫ u in a..t, φ u = ∫ u in a..t, c := intervalIntegral.integral_congr fun u hu =>
        h4 u (by rw [uIcc_of_ge h9] at hu; exact hu.2.trans_eq ha)
      rw [h10, h11, intervalIntegral.integral_const, smul_eq_mul]
      nlinarith

/-- **One-forms from behind the pages** are continued to the pages near their edges, and to those
over an open set: there the function `f` is larger at the lower edge than at the upper one, and the
difference of the primitives is the differential of `k`. -/
theorem AlignedField.IsBarrier.exists_isLineForm (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    (hδ₁ : δ₁ ≤ δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 16)) (hℓ' : ℓ' ∈ Ioo 0 (1 / 16)) (hℓ₁ : ℓ' ≤ ℓ₁)
    (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) (hB : H.radius 0 < B)
    {G : ExactField o} (hG : G.frame = N.frame) (hGA : ∀ y ∉ A, G.form y = N.form y)
    {X : Set M} {C₁ : ℝ} {f : M → ℝ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hα : IsSmoothForm (𝓡 3) α) (hd : ∀ x, extDeriv (𝓡 3) α x = extDeriv (𝓡 3) G.form x)
    (hC₁ : 0 < C₁) (hfα : ∀ x ∈ N.back r ℓ' φ,
      |f x| + ‖formField G.frame α x‖ ≤ C₁ * (G.field x ⬝ᵥ G.field x) ∧
      G.gradient f x ⬝ᵥ G.gradient f x + formField G.frame α x ⬝ᵥ formField G.frame α x +
        |formField G.frame α x ⬝ᵥ G.field x| ≤ -(C₁ * (G.gradient f x ⬝ᵥ G.field x)) ∧
      (x ∉ X → G.gradient f x ⬝ᵥ G.field x < 0))
    (hX : ∀ j z, |z.im| < δ₁ → ∀ t ∈ Ioo (-(1 - 2 * ε)) 0, ∀ t' ∈ Ioo (-(1 - 2 * ε)) 0,
      N.pageLine j (z, t) ∈ X → N.pageLine j (z, t') ∈ X)
    (hαP : ∀ j z, |z.im| < δ₁ → ∀ t ∈ Ioo (-ℓ') 0, ∀ v : ℂ × ℝ, α (N.pageLine j (z, t))
      (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t) v) = -z.im * v.1.re)
    {W : Set M} (hW : IsOpen W) (hWb : W ⊆ N.back r (ℓ' / 2) φ) {O : Set S} (hO : IsOpen O)
    {k : S → ℝ} (hk : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k O)
    (hOk : ∀ p ∈ O, ∃ i j : Fin g, ∃ z z' : ℂ, |z.im| < δ₁ ∧ |z'.im| < δ₁ ∧ P (.inl i) z = p ∧
      P (.inr j) z' = p ∧ (∀ t ∈ Ioo (-ℓ') 0, ∀ t' ∈ Ioo (-ℓ') 0,
        |k p| ≤ f (N.pageLine (.inl i) (z, t)) - f (N.pageLine (.inr j) (z', t'))) ∧
      ∀ v : ℂ, ∃ u u' : ℂ,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z u) = v ∧
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) z' u') = v ∧
        (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) k p v) = z.im * u.re - z'.im * u'.re) :
    ∃ V K' f' α', 0 < K' ∧ IsLineForm G.frame V X K' f' α' ∧
      (∀ x ∈ V, extDeriv (𝓡 3) α' x = extDeriv (𝓡 3) G.form x) ∧
      (∀ x ∈ W, x ∈ V ∧ f' x = f x) ∧ V ∩ A ⊆ W ∧
      (∀ p ∈ O, ∀ t ∈ Ioo (1 + ε) (2 - ε), F.page (p, t) ∈ V) ∧
      ∀ j z t, |z.im| < δ₁ → t ∈ Ioo (-1 / 3) 0 → N.pageLine j (z, t) ∈ V := by
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hℓ0, hℓ'1⟩ := hℓ'
  have hεℓ : ε + 2 * ℓ' < 1 / 2 := by linarith
  obtain ⟨ϑ, hϑ, hϑ1, hϑ2, hϑ3, c₀, hc₀, hϑ'⟩ := exists_slowDepth hℓ0
  -- the points of the pages near the curves
  have hsrc {j : Fin g ⊕ Fin g} {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ} (ht : t ∈ Ioo (1 + ε) (2 - ε)) :
      (P j z, t) ∈ F.page.source := by
    have h1 := (hb.page_mem_back j z hz (-ℓ' / 2) ⟨by linarith, by linarith⟩).1
    rw [F.page_source] at h1
    exact F.mem_page_source_of_mem_Ioo (fun h2 => h1.1 h2)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hϑt {t : ℝ} (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) : ϑ t ∈ Ioo (-ℓ') 0 :=
    ⟨hϑ3 t (by linarith [ht.1]), hϑ2 t ht.2⟩
  -- the slides
  obtain ⟨s₀, s₁, s₂, hs, hs₀⟩ := F.exists_slides (fun u => 1 + ε - ϑ (1 + ε - u))
    fun u => 2 - ε + ϑ (u - (2 - ε))
  have hl (i : Fin g) (p : S) (u : ℝ) : N.edgePoint (.inl i) p u = (p, 1 + ε - u) :=
    Prod.ext rfl (by simp only [AlignedField.edgePoint, zeroSign, Sum.elim_inl]; ring)
  have hr (i : Fin g) (p : S) (u : ℝ) : N.edgePoint (.inr i) p u = (p, 2 - ε + u) :=
    Prod.ext rfl (by simp only [AlignedField.edgePoint, zeroSign, Sum.elim_inr]; ring)
  have hs₁ (i : Fin g) (p : S) (u : ℝ) (hp : N.edgePoint (.inl i) p u ∈ F.page.source) :
      s₁ (F.page (N.edgePoint (.inl i) p u)) = F.page (N.edgePoint (.inl i) p (ϑ u)) := by
    rw [hl] at hp
    rw [hl, hl, (hs _ hp).1]
    simp
  have hs₂ (i : Fin g) (p : S) (u : ℝ) (hp : N.edgePoint (.inr i) p u ∈ F.page.source) :
      s₂ (F.page (N.edgePoint (.inr i) p u)) = F.page (N.edgePoint (.inr i) p (ϑ u)) := by
    rw [hr] at hp
    rw [hr, hr, (hs _ hp).2.1]
    simp
  -- near the edges, and behind them
  let J : Fin g ⊕ Fin g → Set ℝ :=
    Sum.elim (fun _ => Ioo (1 + ε) (4 / 3 + ε)) fun _ => Ioo (5 / 3 - ε) (2 - ε)
  let Q (j : Fin g ⊕ Fin g) : Set (S × ℝ) :=
    F.page.source ∩ (P j '' {z | |z.im| < δ₁}) ×ˢ J j
  have hJ (j) : IsOpen (J j) := by
    cases j
    exacts [isOpen_Ioo, isOpen_Ioo]
  have hQ (j) (q) (hq : q ∈ Q j) : ∃ z t, |z.im| < δ₁ ∧ t ∈ Ioo (-1 / 3) 0 ∧
      N.edgePoint j (P j z) t = q := by
    obtain ⟨-, ⟨z, hz, hzq⟩, hq⟩ := hq
    rcases j with i | i
    · exact ⟨z, 1 + ε - q.2, hz, ⟨by linarith [hq.2], by linarith [hq.1]⟩, by
        rw [hl, hzq, sub_sub_cancel]⟩
    · exact ⟨z, q.2 - (2 - ε), hz, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by
        rw [hr, hzq, add_sub_cancel]⟩
  have hW₀ (y : M) (hy : y ∈ W) : s₀ y = y := by
    by_cases hyt : y ∈ F.page.target
    · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ F.page.source, F.page q = y :=
        ⟨_, F.page.map_target hyt, F.page.right_inv hyt⟩
      have h1 : q.2 ∉ Ioo (1 + ε + ℓ' / 2) (2 - ε - ℓ' / 2) := fun h => (hWb hy).2 q hq h rfl
      obtain ⟨h2, h3, h4, h5⟩ := hs q hq
      rcases lt_or_ge q.2 (3 / 2) with h6 | h6
      · have h7 : q.2 ≤ 1 + ε + ℓ' / 2 := not_lt.1 fun h => h1 ⟨h, by linarith⟩
        rw [h4 h6, h2, hϑ1 _ (by linarith), sub_sub_cancel]
      · have h7 : 2 - ε - ℓ' / 2 ≤ q.2 := not_lt.1 fun h => h1 ⟨by linarith, h⟩
        rw [h5 (by linarith), h3, hϑ1 _ (by linarith), add_sub_cancel]
    · exact hs₀ y hyt
  obtain ⟨V₁, hV₁⟩ : ∃ V₁, V₁ = W ∪ ⋃ j, F.page '' Q j := ⟨_, rfl⟩
  have hV₁o : IsOpen V₁ := hV₁ ▸ hW.union (isOpen_iUnion fun j =>
    F.page.isOpen_image_source_inter ((((hP j).1.mono hδ₁).isOpen_image).prod (hJ j)))
  have hV₁s (x : M) (hx : x ∈ V₁) : (x ∈ N.back r ℓ' φ ∧ ∀ᶠ y in 𝓝 x, s₀ y = y) ∨
      ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-(1 - 2 * ε)) 0 ∧ ϑ t ∈ Ioo (-ℓ') 0 ∧
        N.pageLine j (z, t) = x ∧ ∀ᶠ u in 𝓝 t, ∀ p, N.edgePoint j p u ∈ F.page.source →
          s₀ (F.page (N.edgePoint j p u)) = F.page (N.edgePoint j p (ϑ u)) := by
    rw [hV₁] at hx
    rcases hx with hx | hx
    · refine .inl ⟨⟨(hWb hx).1, fun q hq h => (hWb hx).2 q hq ⟨?_, ?_⟩⟩, ?_⟩
      · linarith [h.1]
      · linarith [h.2]
      · filter_upwards [hW.mem_nhds hx] with y hy using hW₀ y hy
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, t, hz, ht, rfl⟩ := hQ j q hq
      have ht' : t ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith [ht.1], ht.2⟩
      refine .inr ⟨j, z, t, hz, ht', hϑt ht', rfl, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu p hp
      have h1 := hs _ hp
      rcases j with i | i
      · rw [← hs₁ i p u hp]
        refine h1.2.2.1 ?_
        rw [hl]
        change 1 + ε - u < 3 / 2
        linarith [hu.1]
      · rw [← hs₂ i p u hp]
        refine h1.2.2.2 ?_
        rw [hr]
        change 3 / 2 < 2 - ε + u
        linarith [hu.1]
  obtain ⟨h1, -, h2⟩ := hb.isLineForm_slide hδ₁ hP hμ hε0 hℓ0 hεℓ hℓ₁ hF hh hB hG hGA hc₀ hϑ hϑ' hf
    hα hd hC₁ hfα hX hV₁o hV₁s
  -- over the points of the generator
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = F.page '' (F.page.source ∩ O ×ˢ Ioo (1 + ε) (2 - ε)) := ⟨_, rfl⟩
  have hZo : IsOpen Z := hZ ▸ F.page.isOpen_image_source_inter (hO.prod isOpen_Ioo)
  obtain ⟨h3, -, h5⟩ := hb.isLineForm_slide hδ₁ hP hμ hε0 hℓ0 hεℓ hℓ₁ hF hh hB hG hGA hc₀ hϑ hϑ' hf
    hα hd hC₁ hfα hX hZo (s := s₁) fun x hx => by
      rw [hZ] at hx
      obtain ⟨q, ⟨-, hqO, hq⟩, rfl⟩ := hx
      obtain ⟨i, j, z, z', hz, hz', h3, h4, -⟩ := hOk _ hqO
      have ht : 1 + ε - q.2 ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
      refine .inr ⟨.inl i, z, 1 + ε - q.2, hz, ht, hϑt ht, ?_,
        .of_forall fun u p hp => hs₁ i p u hp⟩
      refine congrArg F.page ((hl i (P (.inl i) z) _).trans ?_)
      rw [h3, sub_sub_cancel]
  have hα₁ : IsSmoothFormOn (𝓡 3) Z (pullback (𝓡 3) (𝓡 3) s₁ α) := by
    refine (hα.isSmoothFormOn univ).pullback hZo (fun x hx => ?_) (mapsTo_univ _ _)
    rw [hZ] at hx
    obtain ⟨q, ⟨-, hqO, hq⟩, rfl⟩ := hx
    obtain ⟨i, j, z, z', hz, hz', h3, h4, -⟩ := hOk _ hqO
    have ht : 1 + ε - q.2 ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have h5 : N.pageLine (.inl i) (z, 1 + ε - q.2) = F.page q := by
      refine congrArg F.page ((hl i (P (.inl i) z) _).trans ?_)
      rw [h3, sub_sub_cancel]
    obtain ⟨h6, -⟩ := hb.isSlideAt (s := s₁) (j := .inl i) hδ₁ hP hμ hε0 hℓ0 hεℓ hℓ₁ hF hh hB hG hGA
      hc₀ hϑ hϑ' hz ht (hϑt ht) (.of_forall fun u p hp => hs₁ i p u hp)
    rw [← h5]
    exact h6
  obtain ⟨h6, -, h7⟩ := hb.isLineForm_slide hδ₁ hP hμ hε0 hℓ0 hεℓ hℓ₁ hF hh hB hG hGA hc₀ hϑ hϑ' hf
    hα hd hC₁ hfα hX hZo (s := s₂) fun x hx => by
      rw [hZ] at hx
      obtain ⟨q, ⟨-, hqO, hq⟩, rfl⟩ := hx
      obtain ⟨i, j, z, z', hz, hz', h3, h4, -⟩ := hOk _ hqO
      have ht : q.2 - (2 - ε) ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
      refine .inr ⟨.inr j, z', q.2 - (2 - ε), hz', ht, hϑt ht, ?_,
        .of_forall fun u p hp => hs₂ j p u hp⟩
      refine congrArg F.page ((hr j (P (.inr j) z') _).trans ?_)
      rw [h4, add_sub_cancel]
  have hval {s : M → M} {j : Fin g ⊕ Fin g}
      (hsj : ∀ p u, N.edgePoint j p u ∈ F.page.source →
        s (F.page (N.edgePoint j p u)) = F.page (N.edgePoint j p (ϑ u)))
      {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ} (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) {q : S × ℝ}
      (hq : N.edgePoint j (P j z) t = q) (hqs : q ∈ F.page.source) :
      s (F.page q) = N.pageLine j (z, ϑ t) ∧ ∀ (v u : ℂ) (r : ℝ),
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z u) = v →
          pullback (𝓡 3) (𝓡 3) s α (F.page q)
            (fun _ => mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q (v, r)) = -z.im * u.re := by
    subst hq
    have hσσ : (zeroSign j : ℝ) * zeroSign j = 1 := by cases j <;> simp [zeroSign]
    obtain ⟨-, h8, -, -, -, h9⟩ := hb.isSlideAt hδ₁ hP hμ hε0 hℓ0 hεℓ hℓ₁ hF hh hB hG hGA hc₀ hϑ hϑ'
      hz ht (hϑt ht) (.of_forall fun u p hp => hsj p u hp)
    refine ⟨h8, fun v u r hu => ?_⟩
    have h10 := (N.mfderiv_pageLine (p := (z, t)) ((hP j).1.contMDiffOn.contMDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hz.trans_le hδ₁))) hqs).2
        (u, -(zeroSign j * r))
    have h11 : -(zeroSign j * -(zeroSign j * r)) = r := by linear_combination r * hσσ
    rw [h11] at h10
    let W (x : M) (u : EuclideanSpace ℝ (Fin 3)) : ℝ := α x fun _ => u
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) s (N.pageLine j (z, t))
    let E (t : ℝ) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) (z, t)
    let E' : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j z) t)
    change W (s (N.pageLine j (z, t))) (D (E' (v, r))) = _
    have h12 : E t (u, -(zeroSign j * r)) = E' (v, r) := hu ▸ h10
    have h13 : D (E t (u, -(zeroSign j * r))) = E (ϑ t) (u, deriv ϑ t * -(zeroSign j * r)) := h9 _
    rw [← h12, h13, h8]
    exact hαP j z hz _ (hϑt ht) _
  -- one after the other over the points of the generator
  obtain ⟨K₂, hK₂, f₂, α₂, h8, h9, h10⟩ := F.exists_isLineForm_join (G := G) (t₀ := 1 + ε)
    (t₁ := 7 / 5) (t₂ := 8 / 5) (t₃ := 2 - ε) (by linarith) (by norm_num) (by linarith) hO
    (fun p hp => by
      obtain ⟨i, j, z, z', hz, -, rfl, -⟩ := hOk p hp
      exact hh _ z hz) hZ (fun q hq _ ht => by
      obtain ⟨h8, h9⟩ := hF q hq ht
      obtain ⟨h10, h11⟩ := N.field_eq_of_notMem hA hB h8
      refine ⟨h9, fun k => by rw [hG]; exact N.frame_eq _ h8 k, ?_, h11⟩
      rw [← h10]
      exact ExactField.field_eq_of_eventually (by
        filter_upwards [hA.isOpen_compl.mem_nhds h8] with y hy using hGA y hy) fun k => by rw [hG])
    (div_pos (mul_pos two_pos hC₁) hc₀.1) h5 h7 hα₁ (fun y hy => ⟨h3 y hy, h6 y hy⟩) hk
    fun q hq hqO ht => by
      obtain ⟨i, j, z, z', hz, hz', h8, h9, h10, h11⟩ := hOk _ hqO
      have ht₁ : 1 + ε - q.2 ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have ht₂ : q.2 - (2 - ε) ∈ Ioo (-(1 - 2 * ε)) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨h12, h13⟩ := hval (s := s₁) (hs₁ i) hz ht₁ (q := q)
        ((hl i _ _).trans (by rw [h8, sub_sub_cancel])) hq
      obtain ⟨h14, h15⟩ := hval (s := s₂) (hs₂ j) hz' ht₂ (q := q)
        ((hr j _ _).trans (by rw [h9, add_sub_cancel])) hq
      refine ⟨?_, fun v r => ?_⟩
      · change _ ≤ f (s₁ (F.page q)) - f (s₂ (F.page q))
        rw [h12, h14]
        exact h10 _ (hϑt ht₁) _ (hϑt ht₂)
      · obtain ⟨u, u', hu, hu', h16⟩ := h11 v
        intro w
        refine (congrArg₂ (· - ·) (h15 v u' r hu') (h13 v u r hu)).trans (Eq.trans ?_ h16.symm)
        ring
  -- on both sets
  obtain ⟨f', α', h11, h12, h13⟩ := h2.exists_union h8 (div_pos (mul_pos two_pos hC₁) hc₀.1) hK₂ (by
    rintro y ⟨hyV, hyZ⟩
    rw [hZ] at hyZ
    obtain ⟨q, ⟨hq, hqO, ht⟩, rfl⟩ := hyZ
    obtain ⟨h11, h12⟩ := h10 q hq hqO ht
    have h13 : q.2 < 7 / 5 ∨ 8 / 5 < q.2 := by
      rw [hV₁] at hyV
      rcases hyV with hy | hy
      · by_contra h
        rw [not_or, not_lt, not_lt] at h
        exact (hWb hy).2 q hq ⟨by linarith [h.1], by linarith [h.2]⟩ rfl
      · obtain ⟨j, q', hq', h13⟩ := mem_iUnion.1 hy
        obtain rfl := F.page.injOn hq'.1 hq h13
        have h14 := hq'.2.2
        rcases j with i | i
        · exact .inl (by linarith [h14.2])
        · exact .inr (by linarith [h14.1])
    have h14 {s : M → M} {I : Set ℝ} (hI : IsOpen I) (hqI : q.2 ∈ I)
        (hs : ∀ q ∈ F.page.source, q.2 ∈ I → s₀ (F.page q) = s (F.page q)) :
        s₀ =ᶠ[𝓝 (F.page q)] s := by
      filter_upwards [(F.page.isOpen_image_source_inter (hI.preimage continuous_snd)).mem_nhds
        ⟨q, ⟨hq, hqI⟩, rfl⟩]
      rintro _ ⟨q', hq', rfl⟩
      exact hs q' hq'.1 hq'.2
    rcases h13 with h13 | h13
    · obtain ⟨h15, h16⟩ := h11 h13
      have h17 := h14 (s := s₁) isOpen_Iio (show q.2 < 3 / 2 by linarith) fun q hq hqI =>
        (hs q hq).2.2.1 hqI
      rw [h15, h16, pullback_eq_of_eventuallyEq h17]
      exact ⟨congrArg f h17.self_of_nhds, rfl⟩
    · obtain ⟨h15, h16⟩ := h12 h13
      have h17 := h14 (s := s₂) isOpen_Ioi (show 3 / 2 < q.2 by linarith) fun q hq hqI =>
        (hs q hq).2.2.2 hqI
      rw [h15, h16, pullback_eq_of_eventuallyEq h17]
      exact ⟨congrArg f h17.self_of_nhds, rfl⟩)
  refine ⟨V₁ ∪ Z, _, f', α', (hK₂.trans_le (le_max_right _ _)), h11, ?_, fun x hx => ?_, ?_,
    fun p hp t ht => .inr ?_, fun j z t hz ht => .inl ?_⟩
  · rintro x (hx | hx)
    · refine Eq.trans ?_ (h1 x hx)
      exact extDeriv_congr_of_eventuallyEq ((hV₁o.eventually_mem hx).mono fun y hy => (h12 y hy).2)
    · refine Eq.trans ?_ (h9 x hx)
      exact extDeriv_congr_of_eventuallyEq ((hZo.eventually_mem hx).mono fun y hy => (h13 y hy).2)
  · have hx' : x ∈ V₁ := hV₁ ▸ .inl hx
    exact ⟨.inl hx', (h12 x hx').1.trans (congrArg f (hW₀ x hx))⟩
  · rintro x ⟨hx | hx, hxA⟩
    · rw [hV₁] at hx
      refine hx.resolve_right fun hx => ?_
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
      refine (hF q hq.1 ?_).1 hxA
      have h14 := hq.2.2
      rcases j with i | i
      · exact ⟨h14.1, by linarith [h14.2]⟩
      · exact ⟨by linarith [h14.1], h14.2⟩
    · rw [hZ] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact absurd hxA (hF q hq.1 hq.2.2).1
  · rw [hZ]
    obtain ⟨i, j, z, z', hz, -, rfl, -⟩ := hOk p hp
    exact ⟨_, ⟨hsrc hz ht, hp, ht⟩, rfl⟩
  · rw [hV₁]
    refine .inr (mem_iUnion.2 ⟨j, N.edgePoint j (P j z) t, ?_, rfl⟩)
    rcases j with i | i
    · rw [hl]
      exact ⟨hsrc hz ⟨by linarith [ht.2], by linarith [ht.1]⟩, mem_image_of_mem _ hz,
        by linarith [ht.2], by linarith [ht.1]⟩
    · rw [hr]
      exact ⟨hsrc hz ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_image_of_mem _ hz,
        by linarith [ht.1], by linarith [ht.2]⟩

end SeibergWitten.HeegaardPlug
