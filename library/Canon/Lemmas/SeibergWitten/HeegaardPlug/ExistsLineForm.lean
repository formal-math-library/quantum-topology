/-
One-forms near the lines of the static fields of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BackPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsPositiveForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorCorners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OpenBack
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticJoinedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLineForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide

/-!
# Existence of static line forms

For a fine aligned field, the static field of a generator has a function that falls along it and a
primitive that is small where the function falls slowly. They are given behind the pages, near the
edges of the pages, and over the points of the generator. In the necks the function falls at least
like the square of the distance from the lines, from the neck time `3 / 4` on.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isLineForm`
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open SeibergWitten.MovingPath
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

section

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {d : ℝ}
  {H : Handle w d} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {r δ₀ δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ℓ' : ℝ}

omit [T2Space M] [CompactSpace M] [RiemannSurface S] in
/-- The strips become narrower. -/
private theorem AlignedField.height_le_collarHeight (N : AlignedField F A H P ν ε δ μ B)
    (hμ : 0 < μ) (j : Fin g ⊕ Fin g) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ t ≤ N.delay j - μ * (d + 1), N.height j t = k * Real.exp (-2 * t / μ)) (hd : 0 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) : N.height j t ≤ collarHeight μ (N.height j) t := by
  rcases le_or_gt (μ / 16) t with h2 | h2
  · exact (collarHeight_eq hμ h2).ge
  · have h4 := N.lt_delay j
    have h5 := mul_nonneg hμ.le hd
    have h5 : N.height j t ≤ N.height j 0 := by
      rw [h t (by linarith), h 0 (by linarith)]
      have h5 : -2 * t / μ ≤ -2 * 0 / μ := div_le_div_of_nonneg_right (by linarith) hμ.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) hk
    have h6 := Real.smoothTransition.le_one (32 * t / μ - 1)
    rw [collarHeight]
    nlinarith

/-- An aligned field with joined one-forms behind the pages has static line forms. In the necks
their functions fall at least like the square of the distance from the lines, from the neck time
`3 / 4` on. -/
theorem AlignedField.IsJoinedForm.exists_isLineForm {B₁ η γ K' κ' ℓ : ℝ}
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o} {φ' : ℝ → M → ℝ}
    {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₁ η (2 * ℓ') K m h β (fun j _ => x' j) φ' α)
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hδ₁ : δ₁ ≤ δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hδ : 0 < δ) (hK : 0 < K) (hC : 0 < C) (hB₁ : 0 < B₁)
    (hη : 0 < η) (hε : ε ∈ Ioo 0 (1 / 16)) (hℓ' : ℓ' ∈ Ioo 0 (1 / 16)) (hℓ₁ : ℓ' ≤ ℓ₁)
    (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) (hB : H.radius 1 < B)
    (hD : ∀ j, N.collar η (4 * (2 * ℓ')) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hN : ∀ j, ∀ t ∈ Ioo 0 (N.delay j), N.height j t ≤ collarHeight μ (N.height j) t)
    (hG : N.IsStill η x' G) (hG' : let f j (_ : ℝ × ℝ) : ℂ := x' j
      N.IsGuided K' κ' ℓ η (fun _ => x) (fun _ => G) (fun j => (N.guide j (f j)).curve) fun j =>
        curlField (N.edgeForm η j (f j)))
    (hℓ : 0 < ℓ) (hγ : 0 < γ) (hU : IsClosed (N.back r ℓ' φ)) :
    let ξ j := (N.guide j fun _ => (x' j : ℂ)).curve
    let X r := {y | (0, y) ∈ N.surface (fun _ => x) ξ ∪ N.planes (H.radius r)}
    (∀ k, |k| ≤ γ → ∀ y ∈ N.back r ℓ' φ, let θ := PathForm.ofSlowForm N.frame (fun _ => k) φ' α
      IsPositiveAt (G.field y) (θ.1 0 y) (θ.2 0 y) ∧
        (y ∉ X 1 → IsStrictlyPositiveAt (G.field y) (θ.1 0 y) (θ.2 0 y))) →
    ∀ {W : Set M}, IsOpen W → W ⊆ N.back r (ℓ' / 2) φ → ∀ {O : Set S}, IsOpen O →
    ∀ {k : S → ℝ}, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k O →
    (∀ p ∈ O, ∃ i j : Fin g, ∃ z z' : ℂ, |z.im| < δ₁ ∧ |z'.im| < δ₁ ∧ P (.inl i) z = p ∧
      P (.inr j) z' = p ∧ (∀ t ∈ Ioo (-ℓ') 0, ∀ t' ∈ Ioo (-ℓ') 0,
        |k p| ≤ φ' 0 (N.pageLine (.inl i) (z, t)) - φ' 0 (N.pageLine (.inr j) (z', t'))) ∧
      ∀ v : ℂ, ∃ u u' : ℂ,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z u) = v ∧
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) z' u') = v ∧
        (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) k p v) = z.im * u.re - z'.im * u'.re) →
    ∃ (V : Set M) (K : ℝ) (f : M → ℝ) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ), 0 < K ∧
      IsLineForm G.frame V (X (3 / 4)) K f α ∧
      (∀ y ∈ V, extDeriv (𝓡 3) α y = extDeriv (𝓡 3) G.form y) ∧ W ⊆ V ∧
      (∀ p ∈ O, ∀ t ∈ Ioo (1 + ε) (2 - ε), F.page (p, t) ∈ V) ∧
      (∀ j z t, |z.im| < δ₁ → t ∈ Ioo (-1 / 3) 0 → N.pageLine j (z, t) ∈ V) ∧
      ∃ k > 0, ∀ j z t, t ∈ Ioo 0 (N.delay j - 3 / 4 * μ) → |z.im| ≤ η * N.height j t / 2 →
        |(z - ξ j (0, t)).re| ≤ w / 2 → N.line j (z, t) ∈ V → k * ‖z - ξ j (0, t)‖ ^ 2 ≤
          -(G.gradient f (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t))) := by
  intro ξ X hpos W hW hWb O hO k hk hOk
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hℓ0, hℓ1⟩ := hℓ'
  have hA' (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (1 + ε) (2 - ε)) :
      F.page q ∉ A := (hF q hq ht).1
  -- the static one-form behind the pages
  obtain ⟨C₅, hC₅, hfα⟩ := hJ.exists_static (X := X 1) hb hd hμ hℓ0 hD hG hG' hγ hpos
  obtain ⟨k₄, hk₄, hneck⟩ := hb.exists_mul_sq_le hw hd hμ hδ hK hC hB₁ hη
    (ℓ := 2 * ℓ') (by linarith) (fun j p hp => hD j ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩)
    hN hG' (hJ.smooth_function.contMDiff 0) fun j p hp ht => (hJ.line j 0 p hp ht).1
  obtain ⟨f, hf, hfA, ⟨C₆, hC₆, hfα⟩, k₅, hk₅, hneck⟩ := hG'.exists_neck_fall hw hd hμ hη hℓ hB
    ⟨hε0, by linarith⟩ hA' hU (hJ.smooth_function.contMDiff 0) hC₅ hk₄ hfα hneck
  have hGA (y : M) (hy : y ∉ A) : G.form y = N.form y :=
    hG'.form_eq 0 y fun j p hp _ h => hy (h ▸ N.line_mem j p
      (hG'.mem_lineDomain j p hp.1 hp.2.le) hp.1.1)
  have hα₁ := G.isSmoothForm.sub N.isSmoothForm
  have hdα : ∀ y, extDeriv (𝓡 3) (fun y => β y + (G.form y - N.form y)) y =
      extDeriv (𝓡 3) G.form y := by
    have h2 := extDeriv_add N.isSmoothForm hα₁
    rw [add_sub_cancel] at h2
    have h3 := extDeriv_add hb.isSmoothForm hα₁
    rw [funext hb.extDeriv_eq, ← h2] at h3
    exact congrFun h3
  have hX {j : Fin g ⊕ Fin g} {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ} (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) :=
    hG'.pageLine_mem_iff hb hμ ⟨hε0, by linarith⟩ (by linarith) hA' hh (by linarith)
      ((H.strictMono_radius one_pos).trans hB) (R := H.radius (3 / 4))
      ((H.strictMono_radius (by norm_num)).trans hB) (j := j) hz ht
  obtain ⟨V, K', f', α', hK', hline, hd', hWV, hVA, hOV, hPV⟩ := hb.exists_isLineForm hδ₁ hP hμ
    ⟨hε0, hε1⟩ ⟨hℓ0, hℓ1⟩ hℓ₁ hA hF hh ((H.strictMono_radius one_pos).trans hB) hG.frame_eq hGA
    hf (hb.isSmoothForm.add hα₁) hdα hC₆ hfα
    (fun j z hz t ht t' ht' h => (hX hz ht').2 ((hX hz ht).1 h))
    (fun j z hz t ht v => by
      obtain ⟨h2, h3⟩ := hb.edgePoint_mem hμ hε0 (by linarith) (j := j) hz (t := t)
        ⟨by linarith [ht.1], ht.2⟩
      have h4 : G.form (N.pageLine j (z, t)) = N.form (N.pageLine j (z, t)) := hGA _ (hA' _ h2 h3)
      have h5 := hb.form_pageLine hδ₁ hP (j := j) (p := (z, t)) hz
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ v
      have h6 : (β + (G.form - N.form)) (N.pageLine j (z, t)) = β (N.pageLine j (z, t)) := by
        change β (N.pageLine j (z, t)) + (G.form (N.pageLine j (z, t)) -
          N.form (N.pageLine j (z, t))) = _
        rw [h4, sub_self, add_zero]
      rw [h6]
      exact h5) hW hWb hO hk fun p hp => by
        obtain ⟨i, j, z, z', hz, hz', h2, h3, h4, h5⟩ := hOk p hp
        refine ⟨i, j, z, z', hz, hz', h2, h3, fun t ht t' ht' => ?_, h5⟩
        have h6 {j z t} (hz : |z.im| < δ₁) (ht : t ∈ Ioo (-ℓ') 0) :
            f (N.pageLine j (z, t)) = φ' 0 (N.pageLine j (z, t)) := by
          obtain ⟨h7, h8⟩ := hb.edgePoint_mem hμ hε0 (by linarith) (j := j) hz (t := t)
            ⟨by linarith [ht.1], ht.2⟩
          exact hfA _ (hA' _ h7 h8)
        rw [h6 hz ht, h6 hz' ht']
        exact h4 t ht t' ht'
  refine ⟨V, K', f', α', hK', hline, hd', fun y hy => (hWV y hy).1, hOV, hPV, ?_⟩
  -- in the necks
  refine ⟨k₅, hk₅, fun j z t ht hz hξ hV => ?_⟩
  have h2 : N.line j (z, t) ∈ W := hVA ⟨hV, N.line_mem j _ (hG'.mem_lineDomain j (z, t)
    ⟨ht.1, by linarith [ht.2]⟩ (hz.trans (by
      have h2 : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
      linarith [mul_pos hη h2]))) ht.1⟩
  have h3 : f' =ᶠ[𝓝 (N.line j (z, t))] f := by
    filter_upwards [hW.mem_nhds h2] with y hy using (hWV y hy).2
  have h4 : G.gradient f' (N.line j (z, t)) = G.gradient f (N.line j (z, t)) :=
    funext fun k => congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (G.frame k (N.line j (z, t)))) h3.mfderiv_eq
  rw [h4]
  have h5 := hWb h2
  exact hneck j z t ht hz hξ ⟨h5.1, fun q hq h => h5.2 q hq ⟨by linarith [h.1], by linarith [h.2]⟩⟩

end

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {δ₀ : ℝ} {ε δ : ℕ → ℝ}

/-- **Static line forms exist** for the static fields of a generator. Their sets contain the points
behind the pages, those of the pages near the edges, and those over a neighbourhood of the points of
the generator. In the necks their functions fall at least like the square of the distance from the
lines, from the neck time `3 / 4` on. -/
theorem exists_isLineForm (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ O : Set S, IsOpen O ∧ (∀ p ∈ points x, p ∈ O) ∧
      HoldsInBalls F w A P ν ε δ r δ₁ fun {n _ H μ _} η N =>
        ∀ (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o), (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) →
        N.IsStill η x' G →
        let ξ j := (N.guide j fun _ => (x' j : ℂ)).curve
        ∃ (V : Set M) (K : ℝ) (f : M → ℝ) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
          0 < K ∧ IsLineForm G.frame V
            {y | (0, y) ∈ N.surface (fun _ => x) ξ ∪ N.planes (H.radius (3 / 4))} K f α ∧
          (∀ y ∈ V, extDeriv (𝓡 3) α y = extDeriv (𝓡 3) G.form y) ∧
          N.back (r / 2) 0 (Sum.elim (F 0).lower (F 0).upper) ⊆ V ∧
          (∀ p ∈ O, ∀ t ∈ Ioo (1 + ε n) (2 - ε n), (F n).page (p, t) ∈ V) ∧
          (∀ j z t, |z.im| < δ₁ → t ∈ Ioo (-1 / 3) 0 → N.pageLine j (z, t) ∈ V) ∧
          ∃ k > 0, ∀ j z t, t ∈ Ioo 0 (N.delay j - 3 / 4 * μ) → |z.im| ≤ η * N.height j t / 2 →
            |(z - ξ j (0, t)).re| ≤ w / 2 → N.line j (z, t) ∈ V → k * ‖z - ξ j (0, t)‖ ^ 2 ≤
              -(G.gradient f (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t))) := by
  have hδ₀ := hA.pos
  have hP (j : Fin g ⊕ Fin g) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧
      IsSqueeze w δ₀ (P j) (ν j) := ⟨hA.isCollar j, hA.isSqueeze j⟩
  obtain ⟨r₀, hr₀, hopen⟩ := (F 0).exists_isOpen_back hD
  obtain ⟨d₀, hform⟩ := exists_isPositiveAt_isJoinedForm (M := M) (o := o) (ι := ι) (c := c)
    (T := T) (L := L) hw hδ₀ hP (κ := 1) (ℓ := 1) one_pos one_pos fun _ => |C|
  obtain ⟨d₁, hguide⟩ := exists_forall_isGuided_const (M := M) (o := o) (ι := ι) (L := L) hD hw hδ₀
    hP (κ := 1) (ℓ := 1) one_pos one_pos (C := fun _ => |C|) fun _ => abs_nonneg C
  filter_upwards [Ioc_mem_nhdsGT hr₀, Ioo_mem_nhdsGT one_pos] with r hr hr1
  have hdis := eventually_pairwise_disjoint_collar (fun i => (hP (.inl i)).1) hw hδ₀
    (fun i => isCompact_range (hD.isCurveFamily_lower.continuous i)) hD.isCurveFamily_lower.disjoint
  filter_upwards [Ioo_mem_nhdsGT hδ₀, hdis] with δ₁ hδ₁ hdis
  obtain ⟨O, hO, hxO, C₀, hC₀, hcorner⟩ := hD.exists_generator_corner hw hδ₁.1
    (fun j => (hP j).1.mono hδ₁.2.le) hdis hx
  refine ⟨O, hO, hxO, 0, max (max d₀ d₁) 3, 1, one_pos, fun _ d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  rw [max_le_iff, max_le_iff] at hd
  obtain ⟨⟨hd0, hd1⟩, hd3⟩ := hd
  filter_upwards [hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 16 by norm_num),
    hA.tendsto_right.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4), hA.eventually_le,
    hA.eventually_isProductAt] with n hε hδ4 hδδ hprod
  refine .of_forall fun _ H' _ _ => ?_
  filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1)] with B hB ℓ₁ hℓ₁ κ₁ hκ₁ k₁ hk₁
  have hε0 := hA.pos_left n
  have hδ := hA.pos_right n
  have hB0 : H'.radius 0 < B := by
    linarith [H'.strictMono_radius (by linarith : (0 : ℝ) < d + 1)]
  have hprod' (q : S × ℝ) (hq : q ∈ (F n).page.source) (ht : q.2 ∈ Ioo (1 + ε n) (2 - ε n)) :
      (F n).page q ∉ A n ∧ (F n).IsProductAt (F n).height (F n).page q := by
    rw [hF.page_eq] at hq ⊢
    rw [hF.height_eq]
    exact hprod q hq ht
  have hh (j) (z : ℂ) (hz : |z.im| < δ₁) : (F n).height (P j z) = 0 :=
    (F n).height_eq_zero _ (hA.notMem j z (hz.trans hδ₁.2))
  have hν (j) : IsSqueeze w (δ n) (P j) (ν j) := (hP j).2.mono hδδ
  obtain ⟨B₁, hB₁, hform⟩ := hform d hd0 H' (thin n) (F n) (A n) (ε n) (δ n) B r δ₁ ℓ₁ κ₁ k₁
    (Sum.elim (F 0).lower (F 0).upper) ⟨hε0, by linarith⟩ ⟨hδ, hδ4⟩ hδδ hB
    (fun q hq ht => (hprod' q hq ht).1) hℓ₁ hk₁
  obtain ⟨K₀, hguide⟩ := hguide d hd1 H'
  obtain ⟨η₁, hη₁, hguide⟩ := hguide H' rfl rfl (thin n) (F n) (A n) (ε n) (δ n) B ⟨hδ, hδδ⟩ hB
  obtain ⟨k₀, hk₀, hcol⟩ := exists_collarHeight_mem hδ hν H'
  obtain ⟨M₁, hweight⟩ := AlignedField.exists_abs_collarWeight_le (F := F n) (A := A n) (ε := ε n)
    (B := B) (H := H') hδ hν B₁
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, (η * k₀ j) ^ 2 < κ₁ := by
    refine eventually_all.2 fun j => Tendsto.eventually_lt_const (v := (0 * k₀ j) ^ 2)
      (by simpa using hκ₁) (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact (tendsto_id.mul_const (k₀ j)).pow 2
  filter_upwards [hform, hsmall, Ioc_mem_nhdsGT hη₁] with η ⟨C₁, C₂, hC₂, k₂, hk₂, hform⟩ hηκ hη
  have hη0 := hη.1
  choose k₃ hk₃ _ hheight using fun j => (hν j).exists_neckHeight_eq hδ H'
  -- the depth of the layers
  obtain ⟨E, hE, hE1⟩ : ∃ E > 0, ∀ ℓ' ∈ Ioo 0 E, C₀ * (1 + 20 * |M₁| / w ^ 2) *
      ((1 + δ₁ ^ 2 / κ₁) * (k₂ * ℓ')) ≤ 1 := by
    have h1 : 0 < C₀ * (1 + 20 * |M₁| / w ^ 2) * ((1 + δ₁ ^ 2 / κ₁) * k₂) := by positivity
    refine ⟨_, inv_pos.2 h1, fun ℓ' hℓ' => ?_⟩
    have h2 := mul_lt_mul_of_pos_left hℓ'.2 h1
    rw [mul_inv_cancel₀ h1.ne'] at h2
    linarith
  have h1 : ∀ᶠ ℓ' in 𝓝[>] (0 : ℝ), ℓ' ∈ Ioo 0 (min E (min (1 / 16) ℓ₁)) :=
    Ioo_mem_nhdsGT (lt_min hE (lt_min (by norm_num) hℓ₁))
  obtain ⟨ℓ', hform, hℓ'1, hℓ'⟩ := (hform.and h1).exists
  rw [lt_min_iff, lt_min_iff] at hℓ'
  obtain ⟨hℓ'E, hℓ'16, hℓ'ℓ₁⟩ := hℓ'
  filter_upwards [eventually_ge_atTop C₁] with C₃ hC₃
  filter_upwards [hform, hguide η hη, hcol, hweight,
    eventually_all.2 fun j => hheight j 0 1 one_pos,
    Ioo_mem_nhdsGT (div_pos hℓ'1 (by norm_num : (0 : ℝ) < 4))]
    with μ hform hguide hcol hweight hheight hμ
  obtain ⟨hμ0, hμℓ⟩ := hμ
  intro N hN x' G hx' hG ξ
  obtain ⟨-, ⟨e, m, h, β, hNb⟩, -⟩ := hN
  obtain ⟨hedge, -, hGx⟩ := hguide N x x' G hx
    (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩) hG
  have hNb' : N.IsBarrier r δ₁ ℓ₁ (Sum.elim (F 0).lower (F 0).upper) κ₁ (k₁ * μ) C₁ e m h β :=
    { hNb with le_turn_mul := fun j p hp =>
        (mul_le_mul_of_nonneg_right hC₃ (by positivity)).trans (hNb.le_turn_mul j p hp) }
  obtain ⟨hb, hDl, -, -, φ', α, hJ, γ, hγ, hpos⟩ := hform N e m h β (fun j _ => x' j) K₀
    (fun _ => x) (fun _ => G) hNb' hedge hGx
  -- the points of the generator
  have hshift {j : Fin g ⊕ Fin g} {y : ℝ} (hy : P j y ∈ points x) :
      ∃ k : ℤ, (x' j : ℂ) = y + k * w := by
    have h2 (j) (y : ℝ) : P j y ∈ range (Sum.elim a b j) :=
      ((hP j).1.mem_iff _ (by simpa using hδ₀)).2 (by simp)
    obtain ⟨i, hij, h3⟩ :=
      (hD.mem_points_iff hx hδ₀ (fun j => (hP j).1) (fun j => (hx' j).1) j _).1 hy
    obtain rfl : i = j := by
      by_contra h
      have h4 : Disjoint (range (Sum.elim a b i)) (range (Sum.elim a b j)) := by
        rcases i with i | i <;> rcases j with j | j
        · exact hD.isCurveFamily_lower.disjoint fun h' => h (congrArg _ h')
        · simp [zeroSign] at hij
          norm_num at hij
        · simp [zeroSign] at hij
          norm_num at hij
        · exact hD.isCurveFamily_upper.disjoint fun h' => h (congrArg _ h')
      exact disjoint_left.1 h4 (h2 i _) (h3 ▸ h2 j y)
    exact ((hP i).1.eq_iff _ _ (by simpa using hδ₀) (by simpa using hδ₀)).1 h3
  have hfun {j : Fin g ⊕ Fin g} {z : ℂ} {y : ℝ} (hz : |z.im| < δ₁) (hy : P j y ∈ points x) {t : ℝ}
      (ht : t ∈ Ioo (-ℓ') 0) :=
    hJ.sub_le_mul_function hδ₁.2.le hP hb hκ₁ hμ0 (by linarith) hk₂ hη0 (by linarith) hDl
      (fun q hq ht => (hprod' q hq ht).1) (by linarith) (fun j => by
        have h3 : N.height j 0 = k₀ j := (hcol j _ (N.isNeck hδ j)).2.1
        exact h3 ▸ (hηκ j).le) (fun j t ht => (hweight N j t ⟨by linarith [ht.1], ht.2.le⟩).trans
          (le_abs_self M₁)) (j := j) hz (hshift hy) ht
  obtain ⟨k, hk, hkO⟩ := hcorner fun i j z z' hz hz' h u v u' v' hu hv =>
    hb.im_conj_mul_eq hδ₁.2.le hP hμ0 hε0 hℓ'1 (by linarith) hℓ'ℓ₁.le hprod' hh hB0 hz hz' h hu hv
  obtain ⟨W, hW, hbW, hWb⟩ := hopen r hr N (hF.winding_eq n) ⟨hε0, hε⟩ (ℓ' / 2)
    ⟨by linarith, by linarith⟩
  obtain ⟨V, K, f, α, hK, h1, h2, h3, h4⟩ := hJ.exists_isLineForm hb hδ₁.2.le hP hw (by linarith)
    hμ0 hδ (mul_pos hk₂ hμ0) hC₂ hB₁ hη0 ⟨hε0, hε⟩ ⟨hℓ'1, hℓ'16⟩ hℓ'ℓ₁.le (hA.isClosed n) hprod' hh
    (by linarith [H'.strictMono_radius (by linarith : (1 : ℝ) < d + 1)]) hDl
    (fun j t ht => N.height_le_collarHeight hμ0 j (hk₃ j).le (hheight j _ (N.isNeck hδ j)).2.1
      (by linarith) ht.1.le) hG hGx one_pos hγ (N.isClosed_back fun j q hq => by
        rw [((F 0).isFlatZero j).source_eq]
        exact hq.trans_lt (pow_lt_one₀ hr.1.le hr1.2 two_ne_zero)) (fun k hk => hpos k hk 0) hW hWb
    hO hk fun p hp => by
      obtain ⟨i, j, z, z', y, y', hz, hz', hzp, hzp', hy, hy', h2, h3, h4⟩ := hkO p hp
      refine ⟨i, j, z, z', hz, hz', hzp, hzp', fun t ht t' ht' => h3.trans ?_, h4⟩
      have h5 := hfun hz hy ht
      have h6 := hfun hz' hy' ht'
      have h7 := hE1 ℓ' ⟨hℓ'1, hℓ'E⟩
      have hD0 : 0 < (1 + δ₁ ^ 2 / κ₁) * (k₂ * ℓ') := by positivity
      have hQ : 0 ≤ 20 * |M₁| / w ^ 2 := by positivity
      simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] at h5 h6
      set D := (1 + δ₁ ^ 2 / κ₁) * (k₂ * ℓ')
      set R := 20 * |M₁| / w ^ 2
      have h8 : C₀ * (1 + R) * (z.im ^ 2 + z'.im ^ 2) ≤ (z.im ^ 2 + z'.im ^ 2) / D := by
        rw [le_div_iff₀ hD0]
        have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ z.im ^ 2 + z'.im ^ 2)
        linarith
      have h9 := mul_le_mul_of_nonneg_left h2 hQ
      rw [add_div] at h8
      linarith
  exact ⟨V, K, f, α, hK, h1, h2, hbW.trans h3, h4⟩

end SeibergWitten.HeegaardPlug
