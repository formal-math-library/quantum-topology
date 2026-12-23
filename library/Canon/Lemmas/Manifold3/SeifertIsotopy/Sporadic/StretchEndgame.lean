/-
The endgame for stretches over embedded curves.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SteepBridge
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnWindows

/-!
# Stretches over embedded curves and a simple path

A knot has a segment below a slab and one above it which become stretches, as short as wanted,
over two embedded curves of a level. If the classes of these curves make a simple path between two
crossings the knot can be made thinner, whichever of the two segments comes first.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.exists_pairWidth_lt_of_stretches`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_pairWidth_lt_of_stretches_reversed`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace Thin

/-- A high stretch a number of periods later. -/
theorem IsHighStretch.translate {M : Type*} [TopologicalSpace M] {h : M → ℝ} {γ : ℝ → M}
    {Θ : ℝ → M → M} {f : M → M} {W : ℝ → M} {t₀ t₁ T A B ρ p q η m : ℝ} {y τ : ℝ → ℝ}
    (hl : IsHighStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m) (hper : Periodic γ 1) (j : ℤ) :
    IsHighStretch h γ Θ f t₀ t₁ T W (A + j) (B + j) ρ (fun u => y (u - j)) (fun u => τ (u - j))
      (p + j) (q + j) η (m + j) := by
  have hγj : ∀ u, γ (u - j) = γ u := fun u => by simpa using hper.sub_int_mul_eq j (x := u)
  refine ⟨hl.y_smooth.comp (contDiff_id.sub contDiff_const),
    hl.τ_smooth.comp (contDiff_id.sub contDiff_const),
    ⟨by linarith [hl.start_mem.1], by linarith [hl.start_mem.2]⟩,
    ⟨by linarith [hl.finish_mem.1], by linarith [hl.finish_mem.2]⟩, hl.pos, hl.η_le,
    ⟨by linarith [hl.min_mem.1], by linarith [hl.min_mem.2]⟩, fun u hu v hv huv => ?_,
    fun u hu => hl.y_left _ (by linarith), fun u hu => hl.y_right _ (by linarith),
    fun u hu => ?_, fun u hu => ?_, fun u hu => hl.bound _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun u hu => ?_, fun u hu => ?_⟩
  · exact hl.y_mono ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)
  · rw [deriv_comp_sub_const]
    exact hl.y_deriv _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · obtain ⟨h1, h2, h3⟩ := hl.layer (u - j) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hγj] at h2 h3
    exact ⟨h1, h2, h3⟩
  · rw [deriv_comp_sub_const]
    exact hl.falls _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [deriv_comp_sub_const]
    exact hl.rises _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

end Thin

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ γ₁ : ℝ → M} {Θ Θ₁ : ℝ → M → M} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {c c' d d' T t₀ t₁ : ℝ} {η : I}
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

namespace IsBandPushed

/-- **Stretches over two curves whose classes make a simple path cancel.** The knot `γ₁` has the
crossings of `γ` at the level, the segment `[A₁, B₁]` below the slab and `[A, B]` above it. -/
theorem exists_pairWidth_lt_of_stretches (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hT : 2 * T = t₀ + t₁) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁) (hper : Periodic γ₁ 1)
    (hγi : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ₁ s ≠ 0)
    (hΘ₁ : IsKnotFlow h γ₁ Θ₁ c d) (hK : ∀ y, h y = T → (y ∈ range γ₁ ↔ y ∈ range γ))
    (hfin : ∀ v ∈ Icc c d, (range γ₁ ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ γ₁)) (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ₁ s) ≠ 0)
    (hknot : ∀ s, h (γ₁ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ₁) s ≠ 0)
    {A₁ B₁ A B : ℝ} (hA₁B₁ : A₁ < B₁) (hfA₁ : h (γ₁ A₁) = t₀) (hfB₁ : h (γ₁ B₁) = t₀)
    (hbelow : ∀ u ∈ Ioo A₁ B₁, h (γ₁ u) < t₀) (hAB : A < B) (hfA : h (γ₁ A) = t₁)
    (hfB : h (γ₁ B) = t₁) (habove : ∀ u ∈ Ioo A B, t₁ < h (γ₁ u))
    {W W' : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W)
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWi : InjOn W (Icc (-1) 1))
    (hWv : ∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity W r ≠ 0)
    (hWoff : ∀ r ∈ Ioo (-1 : ℝ) 1, W r ∉ range γ₁) (hW' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W')
    (hW't : ∀ r ∈ Icc (-1 : ℝ) 1, h (W' r) = T) (hW'i : InjOn W' (Icc (-1) 1))
    (hW'v : ∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity W' r ≠ 0)
    (hW'off : ∀ r ∈ Ioo (-1 : ℝ) 1, W' r ∉ range γ₁)
    (hWA₁ : W (-1) = levelProj h Θ₁ T (γ₁ A₁)) (hWB₁ : W 1 = levelProj h Θ₁ T (γ₁ B₁))
    (hW'A : W' (-1) = levelProj h Θ₁ T (γ₁ A)) (hW'B : W' 1 = levelProj h Θ₁ T (γ₁ B))
    (hP : ∀ (k : ℤ) (ρ : ℝ), 0 < ρ → B₁ + 5 * ρ ≤ A + k → B + k + 5 * ρ ≤ A₁ + 1 →
      t₀ + 2 * ρ < t₁ →
      ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y τ y' τ' : ℝ → ℝ) (p q η m p' q' η' m' : ℝ),
        Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
        IsLowStretch h γ₁ Θ₁ f t₀ t₁ T W A₁ B₁ ρ y τ p q η m ∧
        IsHighStretch h γ₁ Θ₁ f t₀ t₁ T W' (A + k) (B + k) ρ y' τ' p' q' η' m' ∧
        ∀ u ∈ Ico (A₁ - 2 * ρ) (A₁ - 2 * ρ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ₁ u) = γ₁ u)
    {z₀ z₁ z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {X : Path (hp.foot z₀) (hp.foot z₁)} {X' : Path (hp.foot z₁) (hp.foot z₂)}
    (hX : ∀ u : I, (X u : M) = W (2 * u - 1)) (hX' : ∀ u : I, (X' u : M) = W' (2 * u - 1))
    {pL : Path (hp.push z₀) (hp.push z₁)} {pH : Path (hp.push z₁) (hp.push z₂)}
    {P : Path (hp.push z₀) (hp.push z₂)} (hLH : (pL.trans pH).Homotopic P)
    (hXoff : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
      (((hp.germ z₀).trans (pL.map continuous_subtype_val)).trans (hp.germ z₁).symm))
    (hXoff' : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X'
      (((hp.germ z₁).trans (pH.map continuous_subtype_val)).trans (hp.germ z₂).symm))
    (hne : hp.foot z₀ ≠ hp.foot z₂) (x : Path (hp.foot z₀) (hp.foot z₂)) (hx : IsSimplePath x)
    (hxoff : ∀ u : I, 0 < u → u < 1 → (x u : M) ∉ range γ)
    (hPx : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ}
      (((hp.germ z₀).trans (P.map continuous_subtype_val)).trans (hp.germ z₂).symm) x) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ₁) ∧ pairWidth (h ∘ f ∘ γ₁) < pairWidth (h ∘ γ₁) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ₁ s)) ≠ 0 := by
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  have e₁ : (hp.foot z₁ : M) = levelProj h Θ₁ T (γ₁ B₁) := by
    rw [← hWB₁, ← X.target, hX 1]
    norm_num
  have e₁' : (hp.foot z₁ : M) = levelProj h Θ₁ T (γ₁ A) := by
    rw [← hW'A, ← X'.source, hX' 0]
    norm_num
  have e₀ : (hp.foot z₀ : M) = levelProj h Θ₁ T (γ₁ A₁) := by
    rw [← hWA₁, ← X.source, hX 0]
    norm_num
  have e₂ : (hp.foot z₂ : M) = levelProj h Θ₁ T (γ₁ B) := by
    rw [← hW'B, ← X'.target, hX' 1]
    norm_num
  obtain ⟨k, A₀, B₃, hA₀, hB₁A₂, hB₃, hfall, hfA₀, hrise, hfall', hfB₃, hwin, -⟩ :=
    hΘ₁.exists_turn_windows hh hγ hper hγi hTI (hfin T hTI) ht hc hd hknot hA₁B₁ hfA₁ hfB₁ hbelow
      hAB hfA hfB habove (e₁.symm.trans e₁')
  have hshift : ∀ v : ℝ, γ₁ (v + k) = γ₁ v := fun v => by simpa using hper.int_mul k v
  have hbr := hasBridgePairs_of_stretches hγ hper hγi hγ' hh hΘ₁ (hfin T hTI) hc ht hd hT hW hWt hWi
    (fun r hr => hWv r (Ioo_subset_Icc_self hr)) hWoff hW' hW't hW'i
    (fun r hr => hW'v r (Ioo_subset_Icc_self hr)) hW'off hfB₁
    (hrise B₁ (left_mem_Icc.2 hB₁A₂.le)) hWB₁ (A₂ := A + k) (B₂ := B + k)
    (by rw [hshift, hfA]) (hrise _ (right_mem_Icc.2 hB₁A₂.le)) (by rw [hshift, hW'A]) (hP k)
  refine hp.exists_pairWidth_lt_of_turnPair hh ht hc hd hT hγ hper hγi hγ' hΘ₁ hK hfin hext hreg
    { bridges := hbr
      lt_low := hA₁B₁
      lt_high := by linarith
      ends_low := ⟨hfA₁, hfB₁⟩
      ends_high := ⟨by rw [hshift, hfA], by rw [hshift, hfB]⟩
      below := hbelow
      above := fun u hu => by
        have h1 := habove (u - k) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rwa [← hshift (u - k), sub_add_cancel] at h1
      smooth_low := hW
      smooth_high := hW'
      level_low := hWt
      level_high := hW't
      left_low := hWA₁
      right_low := hWB₁
      left_high := by rw [hshift, hW'A]
      right_high := by rw [hshift, hW'B]
      regular_low := hWv _ (left_mem_Icc.2 (by norm_num))
      regular_high := hW'v _ (right_mem_Icc.2 (by norm_num)) }
    hA₀ hB₁A₂ hB₃ (hwin fun he => hne (Subtype.ext (e₀.trans (he.trans e₂.symm)))) hfall hfA₀ hrise
    hfall' hfB₃ hX hX' hLH hXoff hXoff' hne x hx hxoff hPx

/-- **Stretches cancel also when the segment above comes first.** -/
theorem exists_pairWidth_lt_of_stretches_reversed (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hT : 2 * T = t₀ + t₁) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁) (hper : Periodic γ₁ 1)
    (hγi : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ₁ s ≠ 0)
    (hΘ₁ : IsKnotFlow h γ₁ Θ₁ c d) (hK : ∀ y, h y = T → (y ∈ range γ₁ ↔ y ∈ range γ))
    (hfin : ∀ v ∈ Icc c d, (range γ₁ ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ γ₁)) (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ₁ s) ≠ 0)
    (hknot : ∀ s, h (γ₁ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ₁) s ≠ 0)
    {A₁ B₁ A B : ℝ} (hA₁B₁ : A₁ < B₁) (hfA₁ : h (γ₁ A₁) = t₀) (hfB₁ : h (γ₁ B₁) = t₀)
    (hbelow : ∀ u ∈ Ioo A₁ B₁, h (γ₁ u) < t₀) (hAB : A < B) (hfA : h (γ₁ A) = t₁)
    (hfB : h (γ₁ B) = t₁) (habove : ∀ u ∈ Ioo A B, t₁ < h (γ₁ u))
    {W W' : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W)
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWi : InjOn W (Icc (-1) 1))
    (hWv : ∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity W r ≠ 0)
    (hWoff : ∀ r ∈ Ioo (-1 : ℝ) 1, W r ∉ range γ₁) (hW' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W')
    (hW't : ∀ r ∈ Icc (-1 : ℝ) 1, h (W' r) = T) (hW'i : InjOn W' (Icc (-1) 1))
    (hW'v : ∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity W' r ≠ 0)
    (hW'off : ∀ r ∈ Ioo (-1 : ℝ) 1, W' r ∉ range γ₁)
    (hWA₁ : W (-1) = levelProj h Θ₁ T (γ₁ A₁)) (hWB₁ : W 1 = levelProj h Θ₁ T (γ₁ B₁))
    (hW'A : W' (-1) = levelProj h Θ₁ T (γ₁ A)) (hW'B : W' 1 = levelProj h Θ₁ T (γ₁ B))
    (hP : ∀ (k : ℤ) (ρ : ℝ), 0 < ρ → B₁ + 5 * ρ ≤ A + k → B + k + 5 * ρ ≤ A₁ + 1 →
      t₀ + 2 * ρ < t₁ →
      ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y τ y' τ' : ℝ → ℝ) (p q η m p' q' η' m' : ℝ),
        Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
        IsLowStretch h γ₁ Θ₁ f t₀ t₁ T W A₁ B₁ ρ y τ p q η m ∧
        IsHighStretch h γ₁ Θ₁ f t₀ t₁ T W' (A + k) (B + k) ρ y' τ' p' q' η' m' ∧
        ∀ u ∈ Ico (A₁ - 2 * ρ) (A₁ - 2 * ρ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ₁ u) = γ₁ u)
    {z₀ z₁ z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {X' : Path (hp.foot z₀) (hp.foot z₁)} {X : Path (hp.foot z₁) (hp.foot z₂)}
    (hX' : ∀ u : I, (X' u : M) = W' (2 * u - 1)) (hX : ∀ u : I, (X u : M) = W (2 * u - 1))
    {pH : Path (hp.push z₀) (hp.push z₁)} {pL : Path (hp.push z₁) (hp.push z₂)}
    {P : Path (hp.push z₀) (hp.push z₂)} (hHL : (pH.trans pL).Homotopic P)
    (hXoff' : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X'
      (((hp.germ z₀).trans (pH.map continuous_subtype_val)).trans (hp.germ z₁).symm))
    (hXoff : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
      (((hp.germ z₁).trans (pL.map continuous_subtype_val)).trans (hp.germ z₂).symm))
    (hne : hp.foot z₀ ≠ hp.foot z₂) (x : Path (hp.foot z₀) (hp.foot z₂)) (hx : IsSimplePath x)
    (hxoff : ∀ u : I, 0 < u → u < 1 → (x u : M) ∉ range γ)
    (hPx : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ}
      (((hp.germ z₀).trans (P.map continuous_subtype_val)).trans (hp.germ z₂).symm) x) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ₁) ∧ pairWidth (h ∘ f ∘ γ₁) < pairWidth (h ∘ γ₁) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ₁ s)) ≠ 0 := by
  have hperf : Periodic (h ∘ γ₁) 1 := hper.comp h
  have hrange : range (fun u => γ₁ (-u)) = range γ₁ := neg_surjective.range_comp γ₁
  have hI : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 → -r ∈ Icc (-1 : ℝ) 1 := fun hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hIo : ∀ {r : ℝ}, r ∈ Ioo (-1 : ℝ) 1 → -r ∈ Ioo (-1 : ℝ) 1 := fun hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hσ : ∀ u : I, 2 * ((unitInterval.symm u : I) : ℝ) - 1 = -(2 * (u : ℝ) - 1) := fun u => by
    rw [unitInterval.coe_symm_eq]
    ring
  have hback : ∀ {z z' : ↥(bandDomain (h ∘ a) c' d')} {Y : Path (hp.foot z) (hp.foot z')}
      {C : Path (hp.push z) (hp.push z')},
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} Y
        (((hp.germ z).trans (C.map continuous_subtype_val)).trans (hp.germ z').symm) →
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} Y.symm
        (((hp.germ z').trans (C.symm.map continuous_subtype_val)).trans (hp.germ z).symm) := by
    intro z z' Y C hY
    have h1 := hY.symm₂
    simp only [Path.trans_symm, Path.symm_symm] at h1
    rw [Path.map_symm] at h1
    exact h1.trans (IsHomotopicOff.trans_assoc h1.right).symm
  have hPx' := hPx.symm₂
  simp only [Path.trans_symm, Path.symm_symm] at hPx'
  rw [Path.map_symm] at hPx'
  obtain ⟨f, hf, hext', hlt, hnc⟩ := hp.exists_pairWidth_lt_of_stretches hh ht hc hd hT
    (γ₁ := fun u => γ₁ (-u)) (hγ.comp contDiff_neg.contMDiff)
    (fun u => by
      show γ₁ (-(u + 1)) = γ₁ (-u)
      rw [show -(u + 1) = -u - 1 by ring, hper.sub_eq])
    (fun s r he => by
      obtain ⟨k, hk⟩ := hγi _ _ he
      exact ⟨-k, by push_cast; linarith⟩)
    (fun s => curveVelocity_comp_neg_ne_zero hγ (hγ' (-s))) hΘ₁.flip
    (fun y hy => hrange.symm ▸ hK y hy) (fun v hv => hrange.symm ▸ hfin v hv)
    (hext.comp_neg hperf) (fun s => hreg (-s))
    (fun s hs => by
      rw [show h ∘ (fun u => γ₁ (-u)) = fun u => (h ∘ γ₁) (-u) from rfl, deriv_comp_neg,
        neg_ne_zero]
      exact hknot (-s) hs)
    (A₁ := -B₁) (B₁ := -A₁) (A := -B) (B := -A) (neg_lt_neg hA₁B₁) (by rwa [neg_neg])
    (by rwa [neg_neg]) (fun u hu => hbelow (-u) ⟨lt_neg.1 hu.2, neg_lt.1 hu.1⟩) (neg_lt_neg hAB)
    (by rwa [neg_neg]) (by rwa [neg_neg])
    (fun u hu => habove (-u) ⟨lt_neg.1 hu.2, neg_lt.1 hu.1⟩)
    (W := fun r => W (-r)) (W' := fun r => W' (-r)) (hW.comp contDiff_neg.contMDiff)
    (fun r hr => hWt _ (hI hr)) (fun r hr s hs he => neg_injective (hWi (hI hr) (hI hs) he))
    (fun r hr => curveVelocity_comp_neg_ne_zero hW (hWv _ (hI hr)))
    (fun r hr => hrange.symm ▸ hWoff _ (hIo hr)) (hW'.comp contDiff_neg.contMDiff)
    (fun r hr => hW't _ (hI hr)) (fun r hr s hs he => neg_injective (hW'i (hI hr) (hI hs) he))
    (fun r hr => curveVelocity_comp_neg_ne_zero hW' (hW'v _ (hI hr)))
    (fun r hr => hrange.symm ▸ hW'off _ (hIo hr)) (by simp [hWB₁]) (by simp [hWA₁])
    (by simp [hW'B]) (by simp [hW'A])
    (fun k ρ hρ h₁ h₂ hmid => by
      obtain ⟨g, y, τ, y', τ', p, q, η', m, p', q', η'', m', hg, hlow, hhigh, hfix⟩ :=
        hP (1 - k) ρ hρ (by push_cast; linarith) (by push_cast; linarith) hmid
      have h3 := (hhigh.translate hper (-1)).flip
      rw [show -(B + ((1 - k : ℤ) : ℝ) + ((-1 : ℤ) : ℝ)) = -B + k by push_cast; ring,
        show -(A + ((1 - k : ℤ) : ℝ) + ((-1 : ℤ) : ℝ)) = -A + k by push_cast; ring] at h3
      refine ⟨g, _, _, _, _, _, _, _, _, _, _, _, _, hg, hlow.flip, h3, fun u hu hu₁ hu₂ => ?_⟩
      · show g (γ₁ (-u)) = γ₁ (-u)
        have hp₁ := hlow.start_mem
        have hq₁ := hlow.finish_mem
        have hp₂ := hhigh.start_mem
        have hq₂ := hhigh.finish_mem
        push_cast at hp₂ hq₂ hu₂
        rcases lt_or_ge (-u) (A₁ - 2 * ρ) with hu' | hu'
        · have h3 := hfix (-u + 1) ⟨by linarith [hu.2], by linarith⟩
            (fun h' => by linarith [h'.2, hu.2, hq₁.2])
            fun h' => hu₂ ⟨by linarith [h'.2], by linarith [h'.1]⟩
          rwa [hper] at h3
        · exact hfix (-u) ⟨hu', by linarith [hu.1, h₁, h₂]⟩
            (fun h' => hu₁ ⟨by linarith [h'.2], by linarith [h'.1]⟩)
            fun h' => by linarith [h'.1, hu.1, hp₂.1])
    (X := X.symm) (X' := X'.symm)
    (fun u => by rw [Path.symm_apply, comp_apply, hX, hσ])
    (fun u => by rw [Path.symm_apply, comp_apply, hX', hσ])
    (pL := pL.symm) (pH := pH.symm) (P := P.symm)
    (by rw [← Path.trans_symm]; exact hHL.symm₂)
    (hback hXoff) (hback hXoff') hne.symm x.symm
    (fun s s' he => by
      rcases hx _ _ he with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (unitInterval.symm_bijective.1 h1)
      · exact Or.inr (Or.inr ⟨unitInterval.symm_bijective.1 (h1.trans unitInterval.symm_one.symm),
          unitInterval.symm_bijective.1 (h2.trans unitInterval.symm_zero.symm)⟩)
      · exact Or.inr (Or.inl ⟨unitInterval.symm_bijective.1 (h1.trans unitInterval.symm_zero.symm),
          unitInterval.symm_bijective.1 (h2.trans unitInterval.symm_one.symm)⟩))
    (fun u h0 h1 => hxoff _
      (by rw [← unitInterval.symm_one]; exact unitInterval.strictAnti_symm h1)
      (by rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm h0))
    ((IsHomotopicOff.trans_assoc hPx'.left).trans hPx')
  have hperg : Periodic (h ∘ f ∘ γ₁) 1 := hper.comp (h ∘ f)
  refine ⟨f, hf, ?_, ?_, fun s => ?_⟩
  · have h1 := hext'.comp_neg (g := fun u => (h ∘ f ∘ γ₁) (-u)) fun u => by
      show (h ∘ f ∘ γ₁) (-(u + 1)) = (h ∘ f ∘ γ₁) (-u)
      rw [show -(u + 1) = -u - 1 by ring, hperg.sub_eq]
    simpa only [neg_neg] using h1
  · calc pairWidth (h ∘ f ∘ γ₁) = pairWidth fun u => (h ∘ f ∘ γ₁) (-u) :=
          (pairWidth_comp_neg hperg).symm
      _ < pairWidth fun u => (h ∘ γ₁) (-u) := hlt
      _ = pairWidth (h ∘ γ₁) := pairWidth_comp_neg hperf
  · have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ₁ (- -s))) ≠ 0 := hnc (-s)
    rwa [neg_neg] at h1

end IsBandPushed

end Manifold3.SeifertIsotopy

end
