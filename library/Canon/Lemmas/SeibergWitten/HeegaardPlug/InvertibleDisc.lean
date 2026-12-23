/-
The linearised equation along the surface of a holomorphic disc is invertible.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FreeClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableSurface

/-!
# The surface of a disc is invertible

We apply the solution of the linearised equation along the surface of a holomorphic disc to all
normal sections of the surface. Regular discs have enough clocks for the adjoint equation, and the
products with them can be prescribed.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isInvertible`: the surface of a disc.
-/

open Complex HeegaardFloer Manifold MeasureTheory Metric Set SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A field that is dual to a clock is nearly dual to it. -/
private theorem DiscSetting.IsDualField.ofLE {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t t₀ t₁ : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {G : ℂ × ℂ → ℂ × S} {f : ℂ → ℂ}
    {s : ℝ → M → ℍ[ℝ]} {ht₀ : t ≤ t₀} (h : (D.ofLE ht₀).IsDualField G f 0 s) (ht₁ : t ≤ t₁)
    (ht : 0 ≤ t₁) : (D.ofLE ht₁).IsDualField G f t₁ s :=
  ⟨h.isTestField, h.isNormal, h.mem_region, fun η h' h1 h2 h3 => (h.abs_sub_le η h' h1 h2 h3).trans
    (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))⟩

/-- **The surface of a disc is invertible**: along it the linearised equation can be solved, and its
adjoint up to the clocks, if the handles are small and the barriers are high. The bound is the same
for all of them. -/
theorem exists_isInvertible (M S : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (g : ℕ) : ∃ l₀ : ℝ, ∀ {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {X : Fin g ⊕ Fin g → ℂ → ℂ}, IsPlugDiagram a b c T →
    (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) →
    IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X → HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X →
    l₀ ≤ l → ∀ {n : ℕ} (G₀ : Fin n → ℂ × ℂ → ℂ × S) (f₀ : Fin n → ℂ → ℂ)
      (b₀ : ℝ → Fin n → ℝ → ℝ) (θ : ℝ → Fin n → M → Fin 3 → ℝ) {t₀ : ℝ},
      HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G₀ f₀ →
      HasFreeClocks F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G₀ f₀ →
    (∀ i, ∃ N : ℝ, ∃ t > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
      (s : ℝ → M → ℍ[ℝ]), D.IsDualField (G₀ i) (f₀ i) t s →
        curveIntegral D.field.frame D.σ D.foot (fun t y => ‖s t y‖ ^ 2) ≤ N ^ 2) → 0 < t₀ →
    (∀ μ ∈ Ioc 0 t₀, ∀ i, HasCompactSupport (b₀ μ i) ∧
      tsupport (θ μ i) ⊆ F.page '' {x ∈ F.page.source | x.2 ∈ Ioo (1 + ε) (2 - ε)}) →
    (∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t₀, D.HasPages → ∀ i, D.IsDualField (G₀ i)
      (f₀ i) 0 (clockNormal D.field.isFrame D.u D.v D.σ (b₀ D.μ i) (θ D.μ i))) →
    ∃ C, ∃ t > 0, ∀ {A : Set M} {H' : Handle w d} {μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B},
      H.IsRaised H' a₁ b₁ → t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x → 0 < μ → μ ≤ t → μ ≤ ε → 0 < η →
      H.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
      ∀ (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
        {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}, N.IsGuided K κ ℓ η q G ξ Y →
      (∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) →
      ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet N.isFrame u (Fin g ⊕ Fin g)}
        {χ : Fin g ⊕ Fin g → M → ℝ} {V W : Set M} {v : ℝ → M → Fin 3 → ℝ} {h : ℝ → M → ℝ} {ρ : ℝ}
        {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k m : ℕ} {a' : Fin m → ℂ → ℂ} {σ₀ : ℝ → M → ℍ[ℝ]},
      (∀ s, (G s).IsFilled V (v s) (h s)) → IsOpen W → St.carrier ⊆ W →
      (∀ _ : Fin n, ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) →
      (∀ p ∈ N.surface q ξ, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) →
      (∀ j, (∀ y ∉ A, χ j y = 0) ∧
        ∀ r ∈ Icc 0 (a₀ + l), ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) →
      let T' (_ : Unit) : LinearTube N.frame := (F.short.congr hFN).shrink hρ hρF
      St.HasSurface v h T' (fun _ => k) (fun _ => k) (fun _ => m) (fun _ => F.short.rotation 0) V
        (N.surface q ξ) (fun _ _ _ => 0) (fun _ => a') σ₀ →
      St.IsInvertibleWith χ v T' (fun _ => k) (fun _ => k) (fun _ => m) σ₀ (b₀ μ) (θ μ) C := by
  obtain ⟨l₀, h1⟩ := exists_isSolvable_surface M S g (show (0 : ℝ) < 1 / 10 by norm_num)
  refine ⟨l₀, fun {o ι a b c thin T L w d F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X} hD hF h hden hl n G₀ f₀
    b₀ θ t₀ hdual hfree hbd ht₀ hθ hclock => ?_⟩
  obtain ⟨K', L', t₁, ht₁, h1⟩ := h1 hD h hden hl G₀ f₀
  choose N₀ t₂ ht₂ hN using hbd
  set N' := ∑ i, |N₀ i|
  have hN' : 0 ≤ N' := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hδ : 0 < 40 * ((n + 1) * n * (1 + N' * |K'|) + 1) := by positivity
  obtain ⟨K₁, t₃, ht₃, hfree⟩ := hfree _ (one_div_pos.2 hδ)
  set K₂ := |K'| + n * |K₁| * (1 + N' * |K'|) with hK₂
  have hK' : |K'| ≤ K₂ := le_add_of_nonneg_right (by positivity)
  obtain ⟨t, ht, htt₀, htt₁, htt₂, htt₃⟩ : ∃ t > 0, t ≤ t₀ ∧ t ≤ t₁ ∧ (∀ i, t ≤ t₂ i) ∧ t ≤ t₃ := by
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ t₀ ∧ t ≤ t₁ ∧ (∀ i, t ≤ t₂ i) ∧ t ≤ t₃ :=
      (eventually_le_nhds ht₀).and ((eventually_le_nhds ht₁).and
        ((Filter.eventually_all.2 fun i => eventually_le_nhds (ht₂ i)).and
          (eventually_le_nhds ht₃)))
    exact (eventually_mem_nhdsWithin.and (h2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  refine ⟨K₂, t, ht, fun {A H' μ B η N} hHH hHt hμ hμt hμε hη hB hA hH hFN G ξ Y hG
    hξ u St χ V W v m ρ hρ hρF k k' a' σ₀ hGV hW hStW hFW hξW hχ => ?_⟩
  intro T' hσ₀
  have hθ' (i : Fin n) : HasCompactSupport (b₀ μ i) ∧
      ∀ y ∈ tsupport (θ μ i), F.winding y ≠ 0 ∧ y ∉ W ∧ ∀ j, χ j y = 0 := by
    obtain ⟨h2, h3⟩ := hθ μ ⟨hμ, hμt.trans htt₀⟩ i
    refine ⟨h2, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := h3 hy
    exact ⟨F.winding_page x hx.1 ▸ exp_ne_zero _, hFW i x hx.1 hx.2,
      fun j => (hχ j).1 _ (hA x hx.1 hx.2)⟩
  obtain ⟨l₁, h2⟩ := hG.exists_isSetting hD hF h hHH hHt hμ hμt hμε hη hB hA hH hFN hξ hGV hW hStW
    hξW (fun j => (hχ j).2) (Q := ∅) (R₀ := 0) (fun _ => False.elim) isClosed_univ isOpen_univ
    Subset.rfl (disjoint_empty _) (fun _ _ => mem_univ _) (by rwa [union_empty]) hθ' (L₀ := L')
  refine ⟨l₁, fun l L hl hL => ?_⟩
  obtain ⟨S₀, h2⟩ := h2 l L hl hL
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨r₀, hr₀, h2⟩ := h2 S hS
  refine ⟨r₀, hr₀, fun r c d σ P B foot R hr hr' => ?_⟩
  intro Ω hσ hσσ₀
  obtain ⟨J, W', Z, Z', h2, hs, hJ, hJ', hDJ, hs', hZ, hZJ, -, -, hZt, -⟩ :=
    h2 r c d σ P B foot R hr hr' hσ hσσ₀
  simp only [inter_univ] at hs hDJ hs' hZJ
  set D := hs.setting
  have hDp (i : Fin n) : D.HasPages := fun s x hx hx2 hs htw => hZt _ (hFW i x hx hx2) hs htw
  obtain ⟨h3, h3'⟩ := h1 (D.ofLE htt₁) J Z hJ hJ' hDJ hs' hZ h2.subset hZJ
  have hS := D.isDiscSection.isCurveSetting
  have hr : IsClosed D.region ∧ D.region ⊆ interior D.domain := ⟨D.isClosed_region, D.region_subset⟩
  have h4 (i : Fin n) := hclock (D.ofLE htt₀) ((hDp i).ofLE _) i
  choose η' w hη hwδ hqη using hfree (D.ofLE htt₃) _ fun i => (h4 i).ofLE htt₃ ht₃.le
  have hδ' : |(1 / 10 : ℝ)| = 1 / 10 := abs_of_pos (by norm_num)
  refine ⟨W', Z, Z', h2, (abs_nonneg _).trans hK', IsSolvable.isSolvableWith (w := w) hS h2.subset
    hr (fun i => ⟨(h4 i).isTestField, (h4 i).mem_region⟩) (abs_nonneg K')
    (show (0 : ℝ) ≤ 1 / 10 by norm_num) (h3.of_le hS ⟨hZ, h2.subset.trans hr.2⟩ le_rfl hδ'.le)
    (fun i => ⟨(hη i).isTestField, (hη i).imQ_mul, fun t y =>
      mem_of_isTestField_spread hS.isRetraction (hη i).isTestField_spread⟩)
    (fun i => ⟨(hη i).isTestField_equation, (hη i).eq_curveOperator⟩) hN' (abs_nonneg K₁)
    (one_div_pos.2 hδ).le (fun i => ⟨?_, ?_, hwδ i⟩) (fun i j => hqη j i) hK₂.ge ?_,
    (h3' hdual _ fun i => (h4 i).ofLE htt₁ ht₁.le).mono hS ⟨hZ, h2.subset.trans hr.2⟩ hr hK'
      (hδ'.trans_le (by norm_num))⟩
  · refine (hN i (D.ofLE (htt₂ i)) _ ((h4 i).ofLE (htt₂ i) (ht₂ i).le)).trans (sq_le_sq.2 ?_)
    exact (Finset.single_le_sum (fun i _ => abs_nonneg (N₀ i)) (Finset.mem_univ i)).trans
      (le_abs_self _)
  · exact (hη i).curveIntegral_le.trans_eq (sq_abs _).symm
  · rw [mul_one_div, ← le_sub_iff_add_le', div_le_iff₀ hδ]
    linarith

end SeibergWitten.HeegaardPlug
