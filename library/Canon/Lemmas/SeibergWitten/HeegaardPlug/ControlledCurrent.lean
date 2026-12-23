/-
Currents that lie on the surface of a disc behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentOnSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeControl
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeInequality
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsPageCutoff
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsSurfaceForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyField

/-!
# Currents behind the pages of a disc

A field follows a holomorphic disc, and the pages of a positive current are controlled at their
edges. Then a one-form relative to the surface of the disc, cut off behind the pages, shows that the
pages are those of the disc, and that behind them the current lies on its surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat.handle_mem_back`: small handles are behind the
  pages.
* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn`: **the current lies on the surface of the
  disc.**
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function that grows from zero to one. -/
private theorem exists_step {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ t, ψ t ∈ Icc 0 1) ∧ (∀ t ≤ -ℓ / 2, ψ t = 0) ∧ (∀ t ≥ -ℓ / 3, ψ t = 1) ∧
      (∀ t, |deriv ψ t| ≤ 12 / ℓ) ∧ ∀ t ∉ Icc (-ℓ / 2) (-ℓ / 3), deriv ψ t = 0 := by
  let s (t : ℝ) : ℝ := 6 / ℓ * t + 3
  have h0 (t : ℝ) (ht : t ≤ -ℓ / 2) : s t ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6 / ℓ)
    have h2 : 6 / ℓ * (-ℓ / 2) = -3 := by field_simp; norm_num
    simp only [s]
    linarith
  have h1 (t : ℝ) (ht : -ℓ / 3 ≤ t) : 1 ≤ s t := by
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6 / ℓ)
    have h2 : 6 / ℓ * (-ℓ / 3) = -2 := by field_simp; norm_num
    simp only [s]
    linarith
  have h2 (t : ℝ) : deriv (fun t => Real.smoothTransition (s t)) t =
      deriv Real.smoothTransition (s t) * (6 / ℓ) := by
    have h3 : HasDerivAt s (6 / ℓ) t :=
      (((hasDerivAt_id t).const_mul (6 / ℓ)).add_const 3).congr_deriv (mul_one _)
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by norm_num) (s t)).hasDerivAt.comp t h3).deriv
  refine ⟨fun t => Real.smoothTransition (s t), Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.zero_of_nonpos (h0 t ht),
    fun t ht => Real.smoothTransition.one_of_one_le (h1 t ht), fun t => ?_, fun t ht => ?_⟩
  · rw [h2, abs_mul, abs_of_nonneg (Real.deriv_smoothTransition_nonneg _),
      abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _)
      (by positivity)).trans_eq ?_
    ring
  · rw [h2]
    rcases le_or_gt t (-ℓ / 2) with h3 | h3
    · rw [Real.deriv_smoothTransition_of_nonpos (h0 t h3), zero_mul]
    · rw [Real.deriv_smoothTransition_of_one_le (h1 t (le_of_not_ge fun h4 => ht ⟨h3.le, h4⟩)),
        zero_mul]

/-- A function that is one in the middle of a short interval. -/
private theorem exists_bump {μ : ℝ} (hμ : 0 < μ) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ t, ρ t ∈ Icc 0 1) ∧ tsupport ρ ⊆ Icc (-7 / 8 * μ) (-μ / 8) ∧
      ∀ t ∈ Icc (-3 / 4 * μ) (-μ / 4), ρ t = 1 := by
  let χ : ContDiffBump (-μ / 2 : ℝ) := ⟨μ / 4, 3 / 8 * μ, by positivity, by linarith⟩
  refine ⟨χ, χ.contDiff, fun t => ⟨χ.nonneg, χ.le_one⟩, ?_, fun t ht =>
    χ.one_of_mem_closedBall ?_⟩
  · rw [χ.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by simp only [χ]; linarith) (by simp only [χ]; linarith)
  · rw [Real.closedBall_eq_Icc]
    exact ⟨by simp only [χ]; linarith [ht.1], by simp only [χ]; linarith [ht.2]⟩

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

omit [T2Space M] [CompactSpace M] in
/-- A function that vanishes off a closed set is constant near the points off this set. -/
private theorem AlignedField.IsPageCutoff.of_inter_subset {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B δ₀ ℓ : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {V O O' E : Set M} {ψ : ℝ → ℝ} {k : M → ℝ}
    (h : N.IsPageCutoff V O δ₀ ℓ ψ k) (hE : IsClosed E) (hV : V ⊆ E) (hO : O ∩ E ⊆ O') :
    N.IsPageCutoff V O' δ₀ ℓ ψ k :=
  { h with
    eventually_eq := fun x hx => by
      by_cases hxO : x ∈ O
      · have hxE : x ∉ E := fun hxE => hx (hO ⟨hxO, hxE⟩)
        filter_upwards [hE.isOpen_compl.mem_nhds hxE] with y hy
        rw [h.eq_zero y fun hy' => hy (hV hy'), h.eq_zero x fun hx' => hxE (hV hx')]
      · exact h.eventually_eq x hxO }

omit [T2Space M] in
/-- If its pages are controlled at their edges, then they are those of the disc. -/
private theorem AlignedField.eq_of_isEdgeControlled {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B δ₀ ℓ C γ K C' s : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {G : ℝ → ExactField o} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hΛ : IsPositiveCurrent N.frame (fun s => (G s).field) Λ) {V O : Set M} {X : Set (ℝ × M)}
    {ξ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {φ : ℝ → M → ℝ}
    {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : N.IsSurfaceForm G V X δ₀ ℓ C γ ξ φ α)
    (hG : ∃ D, ∀ s x, (G s).field x ⬝ᵥ (G s).field x ≤ D) (hY : N.IsPageCurrent δ₀ ℓ O Y Λ)
    {ψ ρ : ℝ → ℝ} {k k₁ : M → ℝ} (hk : N.IsPageCutoff V O δ₀ ℓ ψ k)
    (hk₁ : N.IsPageCutoff V O δ₀ ℓ ρ k₁) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hC : 0 ≤ C)
    (hψ : ContDiff ℝ ∞ ψ) (hψK : ∀ t, |deriv ψ t| ≤ K)
    (hψ0 : ∀ t ∉ Icc (-ℓ / 2) (-ℓ / 3), deriv ψ t = 0) (hk1 : ∀ x, k₁ x ≤ k x)
    (hkO : ∀ x ∉ O, k₁ x = 0) (hρ0 : tsupport ρ ⊆ Ioo (-μ) 0)
    (hρ1 : ∀ t ∈ Icc (-3 / 4 * μ) (-μ / 4), ρ t = 1) (hs : 0 < s) (hsγ : 4 * s ≤ γ)
    (hC' : 8 * C ^ 2 * K * μ * |C'| < 1) (hc : IsEdgeControlled μ ℓ C' s ξ Y)
    (j : Fin g ⊕ Fin g) (s' t : ℝ) (ht : t ∈ Ioo (-ℓ) 0) : Y j (s', t) = ξ j (s', t) := by
  obtain ⟨t₀, ht₀, hsum⟩ := exists_sum_integral_le hΛ h hG hY hk hμ hμℓ hC hψ hψK hψ0 hk₁ hk1 hkO
    hρ0 hρ1 hs hsγ hc.integrableOn
  refine hc.eq_of_sum_eq_zero t₀ ht₀ ?_ j s' t ht
  set E := ∑ j, ∫ s', ((Y j (s', t₀) - ξ j (s', t₀)).im / Real.cosh (s * s')) ^ 2
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψK 0)
  have h1 : 0 ≤ 8 * C ^ 2 * K * μ := by positivity
  have h2 := hsum.trans (mul_le_mul_of_nonneg_left (hc.sum_le t₀ ht₀) h1)
  have h3 : 8 * C ^ 2 * K * μ * (C' * E) ≤ 8 * C ^ 2 * K * μ * |C'| * E := by
    rw [mul_assoc _ |C'|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C') hE0) h1
  exact hE0.antisymm' (by nlinarith)

omit [T2Space M] [CompactSpace M] in
/-- Small handles are in the flat balls behind the pages. -/
theorem AlignedField.IsFlat.handle_mem_back {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {ε δ μ B ρ r : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (hN : N.IsFlat ρ φ) (hr : 0 ≤ r) (hμ : μ ^ 2 * B ^ 3 < ρ ^ 2 * (r / 2) ^ 3)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) (j : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ < B) : N.handle j p ∈ N.back r 0 φ := by
  have h1 : N.handle j p ∈ (N.handle j).target := (N.handle j).map_source <| by
    rwa [(N.isScaled j).source_eq, mem_ball_zero_iff]
  obtain ⟨q, hq, hx⟩ := hN.target_subset (by positivity) hμ j h1
  rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff] at hq
  refine ⟨⟨j, q, ?_, hx⟩, fun x hx hx2 h => ?_⟩
  · have h2 := abs_lt.1 hq.2
    nlinarith [norm_nonneg q.1]
  · exact hF x hx (by simpa using hx2) (h ▸ N.handle_subset j h1)

/-- **The current lies on the surface of the disc**: if its pages are controlled at their edges,
they are those of the disc, and in the flat balls behind them the current vanishes off its
surface. -/
theorem exists_forall_vanishesOn {thin₀ : Set (S × ℝ)} (F₀ : PlugField o ι a b c thin₀ T L)
    (hD : IsPlugDiagram a b c T) {δ₀ κ ℓ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∃ r₀ > 0, ∀ d ≥ d₀, ∀ (H : Handle w d) (thin : Set (S × ℝ))
      (F : PlugField o ι a b c thin T L) (A : Set M) (ε δ B r δ₁ ℓ₁ κ₁ k : ℝ),
      F.winding = F₀.winding → ε ∈ Ioo 0 (1 / 16) →
      δ ∈ Ioc 0 (1 / 4) → δ ≤ δ₀ → H.radius (d + 1) + 1 ≤ B →
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) →
      r ∈ Ioc 0 r₀ → δ₁ ∈ Ioc 0 δ₀ → (∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) →
      0 < ℓ₁ → 0 < κ₁ → 0 < k →
      ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₁, ∃ ℓ₂ > 0, ∀ ℓ' ∈ Ioc 0 ℓ₂, ∀ C', ∀ᶠ μ in 𝓝[>] 0,
        ∀ (N : AlignedField F A H P ν ε δ μ B) (e : ℝ → ℝ) (m : Fin g ⊕ Fin g → ℝ → ℝ) (h : M → ℝ)
          (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
          (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (K : ℝ) (q : ℂ → SymmetricProductSpace S g)
          (G : ℝ → ExactField o) (G₁ G₂ : ExactField o),
        let φ := Sum.elim F₀.lower F₀.upper
        N.IsFlat F₀.scale φ → N.IsBarrier r δ₁ ℓ₁ φ κ₁ (k * μ) C₁ e m h β →
        (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        let ξ j := (N.guide j (f j)).curve
        N.IsGuided K κ ℓ η q G ξ (fun j => curlField (N.edgeForm η j (f j))) →
        IsMovingField G A G₁ G₂ →
        ∀ (Λ : PathForm M →ₗ[ℝ] ℝ) (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (s₀ : ℝ), 0 < s₀ →
          IsPositiveCurrent N.frame (fun s => (G s).field) Λ → N.IsPageCurrent δ₁ ℓ' O Y Λ →
          (∀ j, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 →
            φ j p ∈ O ∪ N.back (r / 2) 0 φ ∪ F.slab (1 + ε + ℓ') (2 - ε - ℓ')) →
          (∀ s ∈ Ioc 0 s₀, IsEdgeControlled μ ℓ' C' s ξ Y) →
          (∀ j s, ∀ t ∈ Ioo (-ℓ') 0, Y j (s, t) = ξ j (s, t)) ∧ ∃ W, IsOpen W ∧
            N.back (r / 2) 0 φ ⊆ W ∧
              VanishesOn (fun s => (G s).field) Λ (univ ×ˢ W \ N.surface q ξ) := by
  obtain ⟨d₀, hform⟩ := exists_isSurfaceForm (M := M) (o := o) (ι := ι) (c := c) (T := T) (L := L)
    hw hδ₀ hP hκ hℓ C
  obtain ⟨r₀, hr₀, hcut⟩ := F₀.exists_isPageCutoff hD
  refine ⟨max d₀ 1, min r₀ (1 / 2), lt_min hr₀ (by norm_num), fun d hd H thin F A ε δ B r δ₁ ℓ₁ κ₁ k
    hwind hε hδ hδδ₀ hB hF hr hδ₁ hh hℓ₁ hκ₁ hk => ?_⟩
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  obtain ⟨hr0, hr1⟩ := hr
  rw [le_min_iff] at hr1
  obtain ⟨η₁, hη₁, hform⟩ := hform d ((le_max_left _ _).trans hd) H thin F A ε δ B r δ₁ ℓ₁ κ₁ k
    (Sum.elim F₀.lower F₀.upper) ⟨hε.1, by linarith [hε.2]⟩ hδ hδδ₀ hB hF hδ₁ hh hℓ₁ hκ₁ hk
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  obtain ⟨C₁, ℓ₂, hℓ₂, hform⟩ := hform η hη
  refine ⟨C₁, min ℓ₂ (min ℓ₁ (1 / 32)), lt_min hℓ₂ (lt_min hℓ₁ (by norm_num)), fun ℓ' hℓ' C' => ?_⟩
  obtain ⟨hℓ'0, hℓ'1⟩ := hℓ'
  rw [le_min_iff, le_min_iff] at hℓ'1
  obtain ⟨C₂, hC₂, hform⟩ := hform ℓ' ⟨hℓ'0, hℓ'1.1⟩
  obtain ⟨ψ, hψ, hψ1, hψ0, hψ2, hψK, hψ3⟩ := exists_step hℓ'0
  have small {x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < x :=
    nhdsWithin_le_nhds (Iio_mem_nhds hx)
  have hx : 0 < F₀.scale ^ 2 * (r / 2 / 2) ^ 3 := by
    have := F₀.scale_pos
    positivity
  have hM : 0 < 8 * C₂ ^ 2 * (12 / ℓ') * (|C'| + 1) := by positivity
  filter_upwards [hform, small (x := ℓ' / 3) (by positivity),
    AlignedField.eventually_sq_mul_lt B hx, small (inv_pos.2 hM), self_mem_nhdsWithin] with μ hform
      hμℓ hμx hμC hμ N e m h β f K q G G₁ G₂ φ hflat hbar hf ξ hG hmov Λ O Y s₀ hs₀ hΛ hY hO hctrl
  replace hμ : 0 < μ := hμ
  obtain ⟨γ, hγ, φ', α, hA⟩ := hform N e m h β f K q G hbar hf hG
  -- functions of the time
  obtain ⟨k', hk'⟩ := hcut r ⟨hr0, hr1.1⟩ N hwind hε ℓ'
    ⟨hℓ'0, by linarith [hℓ'1.2.2]⟩ δ₁ ℓ₁ fun j z hz t ht =>
      hbar.page_mem_back j z hz t ⟨by linarith [ht.1, hℓ'1.2.1], by linarith [ht.2]⟩
  let D : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2}
  have hE : IsClosed (⋃ j, φ j '' D) := by
    have hD0 : IsClosed D := isClosed_le (by fun_prop) continuous_const
    have hD1 : IsCompact D := (isCompact_closedBall (0 : ℂ × ℝ) r).of_isClosed_subset hD0
      fun p hp => by
        have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 := hp
        rw [mem_closedBall_zero_iff, norm_prod_le_iff]
        exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2]) hr0.le |>.2,
          abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.1‖]) hr0.le⟩
    refine isClosed_iUnion_of_finite fun j => (hD1.image_of_continuousOn
      ((φ j).continuousOn.mono fun p hp => ?_)).isClosed
    rw [(F₀.isFlatZero j).source_eq]
    have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 := hp
    exact hp.trans_lt (pow_lt_one₀ hr0.le (by linarith [hr1.2]) two_ne_zero)
  have hV : N.back r ℓ' φ ⊆ ⋃ j, φ j '' D := fun x hx =>
    let ⟨j, p, hp, hx⟩ := hx.1
    mem_iUnion.2 ⟨j, p, hp, hx⟩
  have hOE : (N.back (r / 2) 0 φ ∪ F.slab (1 + ε + ℓ') (2 - ε - ℓ'))ᶜ ∩ ⋃ j, φ j '' D ⊆ O := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hxE
    exact (or_assoc.1 (hO j p hp)).resolve_right hx
  obtain ⟨ρ, hρ, hρ1, hρ0, hρ2⟩ := exists_bump hμ
  have hρ3 (t : ℝ) (ht : t ∉ Icc (-7 / 8 * μ) (-μ / 8)) : ρ t = 0 :=
    Function.notMem_support.1 fun h => ht (hρ0 (subset_tsupport _ h))
  have hψ00 : ψ 0 = 1 := hψ2 0 (by linarith)
  obtain ⟨hk1, hk2, -, hk3⟩ := hk' ψ hψ hψ1 hψ0 ⟨-ℓ' / 3, by linarith, fun t ht => by
    rw [hψ2 t ht, hψ00]⟩
  have hρ00 : ρ 0 = 0 := hρ3 0 fun h => by linarith [h.2]
  obtain ⟨hk4, -, hk5, -⟩ := hk' ρ hρ hρ1 (fun t ht => hρ3 t fun h => by linarith [h.1])
    ⟨-μ / 16, by linarith, fun t ht => by rw [hρ3 t fun h => by linarith [h.2], hρ00]⟩
  have hk6 := hk1.of_inter_subset hE hV hOE
  have hk7 := hk4.of_inter_subset hE hV hOE
  have hρψ (t : ℝ) : ρ t ≤ ψ t := by
    rcases lt_or_ge t (-ℓ' / 3) with h | h
    · rw [hρ3 t fun h' => by linarith [h'.1]]
      exact (hψ1 t).1
    · exact (hρ1 t).2.trans_eq (hψ2 t h).symm
  have hρO (x : M) (hx : x ∉ O) : k' ρ x = 0 := by
    by_cases hxE : x ∈ ⋃ j, φ j '' D
    · exact hk5 hρ00 x fun hx' => hx (hOE ⟨hx', hxE⟩)
    · exact hk4.eq_zero x fun hx' => hxE (hV hx')
  -- the current is that of the disc in the pages
  have hsm : IsSmoothFunctionFamily fun s => (G s).field := hmov.isSteady.1.contMDiff
  have hbd : ∃ D, ∀ s x, (G s).field x ⬝ᵥ (G s).field x ≤ D := by
    obtain ⟨D, hD⟩ := hmov.isSteady.1.exists_norm_le []
    refine ⟨3 * D ^ 2, fun s x => ?_⟩
    have h1 : ‖(G s).field x‖ ≤ D := hD s x
    have h2 (i : Fin 3) : (G s).field x i * (G s).field x i ≤ D ^ 2 := by
      have h3 := (norm_le_pi_norm ((G s).field x) i).trans h1
      rw [← sq]
      exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
    rw [dotProduct, Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  have hs : 0 < min s₀ (γ / 4) := lt_min hs₀ (by positivity)
  have hC' : 8 * C₂ ^ 2 * (12 / ℓ') * μ * |C'| < 1 := by
    have h1 := (lt_inv_mul_iff₀ hM).1 (hμC.trans_eq (mul_one _).symm)
    have h2 : 0 ≤ 8 * C₂ ^ 2 * (12 / ℓ') * μ := by positivity
    linarith
  have hYξ := AlignedField.eq_of_isEdgeControlled hΛ hA hbd hY hk6 hk7 hμ (by linarith) hC₂.le hψ
    hψK hψ3 (hk3 ρ hρψ) hρO (hρ0.trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hρ2 hs
    (by linarith [min_le_right s₀ (γ / 4)]) hC' (hctrl _ ⟨hs, min_le_left _ _⟩)
  have hW (x : M) (hx : x ∈ N.back (r / 2) 0 φ) : k' ψ x ≠ 0 := by
    rw [hk2 x hx, hψ00]
    exact one_ne_zero
  have hB1 : H.radius 1 < B := by
    linarith [H.strictMono_radius.monotone (by linarith : 1 ≤ d + 1)]
  have hF' (x) (hx : x ∈ F.page.source) (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx2).1
  have hWo : IsOpen {x | k' ψ x ≠ 0} := isOpen_ne_fun hk6.contMDiff.continuous continuous_const
  exact ⟨hYξ, _, hWo, hW, hG.vanishesOn_of_planes hΛ hμ hℓ (by linarith) hB1 hε.1 hF' hsm hWo
    (fun j p _ hp => hW _ (hflat.handle_mem_back (by positivity) hμx hF' j (hp.trans_lt hB1)))
    (AlignedField.vanishesOn_of_eq hΛ hA hbd hY hk6 hsm hγ hψ hψ3 hYξ)⟩

end SeibergWitten.HeegaardPlug
