/-
A slid corner of a low and a high cap improves the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandArcs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlidEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.Slide

/-!
# A slid corner

A low cap of the left edge and a high cap have no common corner, but two spanning arcs carry the
segment of the left edge beside the low cap across it. When the class of this chain and that of the
high cap make a run of different arcs between two crossings the knot gets thinner.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_slid_corner`
* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_slid_corner_reversed`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {α : ℕ} {a : ℝ × ℝ → M} {W W' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)}
  {δ δ' : ℝ} {q q' κ κ' : ℤ} {c c' d d' T ta t₀ t₁ : ℝ} {η : I} {n N : ℕ} [NeZero n] {τ : ℤ}
  {θ θ' : ℤ → ℝ} {u : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})} {K : Type*} [Group K]

/-- A function of classes which respects composition inverts inverse classes. -/
private theorem gauge_symm {X : Type*} [TopologicalSpace X]
    (V : ∀ {x y : X}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    {x y : X} (p : Path.Homotopic.Quotient x y) : V p.symm = (V p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h1 := hmul (Path.Homotopic.Quotient.refl y) (Path.Homotopic.Quotient.refl y)
  rw [Path.Homotopic.Quotient.refl_trans] at h1
  rw [← hmul, Path.Homotopic.Quotient.symm_trans]
  exact mul_eq_left.1 h1.symm

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [NeZero n] in
/-- The arcs at a slid corner are those of a slide. -/
theorem IsBandPushed.isSlideArcs (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)
    (hS : IsStripSide a W Φ ψ δ q κ) (B : IsBandMap γ α a)
    (G : IsBandGraph γ a h ta τ θ θ' u P cc) (hθ : StrictMono θ) (hN : n = α * N)
    (hta : ta ∈ Icc c' d') (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    {i k k₁ : ℤ} {p₀ q₀ pA pA' pB pB' : ℝ} {wl wA wB : ℝ → ℝ × ℝ}
    (hlow : IsSideArc (h ∘ a) t₀ (-1) p₀ q₀ wl) (hshort : q₀ < p₀ + (α : ℝ)⁻¹)
    (hA : IsBandArc (h ∘ a) t₀ wA) (hA0 : wA (-1) = (-1, pA)) (hA1 : wA 1 = (1, pA'))
    (hsA : pA' + δ = p₀) (hB : IsBandArc (h ∘ a) t₀ wB) (hB0 : wB (-1) = (-1, pB))
    (hB1 : wB 1 = (1, pB')) (hsB : pB' + δ = q₀)
    (hgap : pA < pB ∧ pB < pA + (α : ℝ)⁻¹ ∧ ∀ z ∈ Ioo pA pB, h (a (-1, z)) < t₀)
    {A : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta k))}
    {L : Path.Homotopic.Quotient (hp.push (G.bandCorner hta k)) (hp.push (G.bandCorner hta k₁))}
    (hcA : hp.IsArcClass wA (G.bandCorner hta i) (G.bandCorner hta k) A)
    (hL : hp.IsArcClass wl (G.bandCorner hta k) (G.bandCorner hta k₁) L)
    (hik : ¬(N : ℤ) ∣ k - i) : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB where
  cap := hlow
  cap_short := hshort
  first := hA
  first_left := hA0
  first_right := by rw [hA1, ← hsA, add_sub_cancel_right]
  second := hB
  second_left := hB0
  second_right := by rw [hB1, ← hsB, add_sub_cancel_right]
  seam := hS.band_seam
  gap_lt := hgap.1
  gap_short := hgap.2.1
  below := hgap.2.2
  apart j hj := by
    refine hik ((hp.foot_bandCorner_eq_iff G B hθ hta hN i k).1 (Subtype.ext ?_))
    have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
    have h1 : a (wA (-1)) = a (wl (-1)) := by
      rw [hA0, hlow.left, ← hj, B.left_edge, B.left_edge, mul_add, mul_inv_cancel_left₀ hα]
      exact (B.knot_period.int_mul j _).symm.trans (by ring_nf)
    have h2 := (hcA.levelProj_ends B hfin).1
    rw [h1, (hL.levelProj_ends B hfin).1] at h2
    exact h2.symm

/-- **A slid corner improves the knot.** -/
theorem IsBandPushed.isImprovable_of_slid_corner (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Gp : IsGeneralPosition h γ a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a W Φ ψ δ q κ)
    (hS' : IsStripSide a W' Φ' ψ' δ' q' κ') (hWW : Disjoint W W')
    (hcompl : W ∪ W' = (a '' strip)ᶜ) (G : IsBandGraph γ a h ta τ θ θ' u P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (hP : IsArcGraph P cc) (hθ : StrictMono θ)
    (hN : n = α * N) (hta : ta ∈ Icc c' d') (hta₀ : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x) (ht₀' : t₀ < d')
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc c d → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ}
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    {i i₁ k k₁ j' l D : ℤ} {p₀ q₀ pA pA' pB pB' e₁ p₁ q₁ : ℝ} {wl wh wA wB : ℝ → ℝ × ℝ}
    (hlow : IsSideArc (h ∘ a) t₀ (-1) p₀ q₀ wl) (hshort : q₀ < p₀ + (α : ℝ)⁻¹)
    (hA : IsBandArc (h ∘ a) t₀ wA) (hA0 : wA (-1) = (-1, pA)) (hA1 : wA 1 = (1, pA'))
    (hsA : pA' + δ = p₀) (hB : IsBandArc (h ∘ a) t₀ wB) (hB0 : wB (-1) = (-1, pB))
    (hB1 : wB 1 = (1, pB')) (hsB : pB' + δ = q₀)
    (hgap : pA < pB ∧ pB < pA + (α : ℝ)⁻¹ ∧ ∀ z ∈ Ioo pA pB, h (a (-1, z)) < t₀)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {A : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta k))}
    {L : Path.Homotopic.Quotient (hp.push (G.bandCorner hta k)) (hp.push (G.bandCorner hta k₁))}
    {Bc : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i₁)) (hp.push (G.bandCorner hta k₁))}
    {R : Path.Homotopic.Quotient (hp.push (G.bandCorner hta j')) (hp.push (G.bandCorner hta l))}
    (hcA : hp.IsArcClass wA (G.bandCorner hta i) (G.bandCorner hta k) A)
    (hL : hp.IsArcClass wl (G.bandCorner hta k) (G.bandCorner hta k₁) L)
    (hcB : hp.IsArcClass wB (G.bandCorner hta i₁) (G.bandCorner hta k₁) Bc)
    (hR : hp.IsArcClass wh (G.bandCorner hta j') (G.bandCorner hta l) R)
    (hik : ¬(N : ℤ) ∣ k - i) (hj : (n : ℤ) ∣ j' - i₁)
    (hl : (n : ℤ) ∣ l - (i + D * (τ + e))) (hD : D ≠ 0)
    (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (hND : ¬(N : ℤ) ∣ D * (τ + e))
    (hV : V A * V L * (V Bc)⁻¹ * V R = arcRun (fun m => V (Path.Homotopic.Quotient.mk
      ((hp.isPushed hS G he hta).arc m))) (τ + e) i D) :
    IsImprovable h γ U := by
  have hTI : T ∈ Icc c d := hp.level
  obtain ⟨f₀, Θ₁, Ws, pL, X, hf₀, hΘ₁, hK, hfin₁, hext, hnc, hknot₁, hwidth, hstay, hagree, hkeep,
    hWs, hWt, hWi, hWv, hWoff, hWA, hWB, hpL, hX, hXoff, hstr⟩ :=
    hp.exists_slide o B hh Gp hS ht hc hd hT ht₀' hreg₀ hreg₁ hfin hknot
      (hp.isSlideArcs hS B G hθ hN hta (hfin T hTI) hlow hshort hA hA0 hA1 hsA hB hB0 hB1 hsB hgap
        hcA hL hik) hhigh hcA hL hcB
  refine hp.isImprovable_of_slid_stretch B hh hS hS' hWW hcompl G he hP hθ hN hta hta₀ hdom ht hc hd
    hT (hfin T hTI) V hmul hinj hf₀ hΘ₁ hK hfin₁ hext hnc hknot₁ hwidth hstay hagree
    ⟨hgap.1, hgap.2.2⟩ (by rw [← hA0]; exact hA.level _ (left_mem_Icc.2 (by norm_num)))
    (by rw [← hB0]; exact hB.level _ (left_mem_Icc.2 (by norm_num))) hkeep hWs hWt hWi hWv hWoff
    hWA hWB hX hXoff hhigh hR hstr hD hdist hND (Or.inl ⟨hj, hl, ?_⟩)
  rw [hpL, hmul, hmul, gauge_symm V hmul, hV]

/-- **A slid corner with the high cap first improves the knot.** -/
theorem IsBandPushed.isImprovable_of_slid_corner_reversed (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Gp : IsGeneralPosition h γ a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a W Φ ψ δ q κ)
    (hS' : IsStripSide a W' Φ' ψ' δ' q' κ') (hWW : Disjoint W W')
    (hcompl : W ∪ W' = (a '' strip)ᶜ) (G : IsBandGraph γ a h ta τ θ θ' u P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (hP : IsArcGraph P cc) (hθ : StrictMono θ)
    (hN : n = α * N) (hta : ta ∈ Icc c' d') (hta₀ : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x) (ht₀' : t₀ < d')
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc c d → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ}
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    {i₀ i i₁ k k₁ j D : ℤ} {p₀ q₀ pA pA' pB pB' e₁ p₁ q₁ : ℝ} {wl wh wA wB : ℝ → ℝ × ℝ}
    (hlow : IsSideArc (h ∘ a) t₀ (-1) p₀ q₀ wl) (hshort : q₀ < p₀ + (α : ℝ)⁻¹)
    (hA : IsBandArc (h ∘ a) t₀ wA) (hA0 : wA (-1) = (-1, pA)) (hA1 : wA 1 = (1, pA'))
    (hsA : pA' + δ = p₀) (hB : IsBandArc (h ∘ a) t₀ wB) (hB0 : wB (-1) = (-1, pB))
    (hB1 : wB 1 = (1, pB')) (hsB : pB' + δ = q₀)
    (hgap : pA < pB ∧ pB < pA + (α : ℝ)⁻¹ ∧ ∀ z ∈ Ioo pA pB, h (a (-1, z)) < t₀)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {A : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i)) (hp.push (G.bandCorner hta k))}
    {L : Path.Homotopic.Quotient (hp.push (G.bandCorner hta k)) (hp.push (G.bandCorner hta k₁))}
    {Bc : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i₁)) (hp.push (G.bandCorner hta k₁))}
    {R : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i₀)) (hp.push (G.bandCorner hta j))}
    (hcA : hp.IsArcClass wA (G.bandCorner hta i) (G.bandCorner hta k) A)
    (hL : hp.IsArcClass wl (G.bandCorner hta k) (G.bandCorner hta k₁) L)
    (hcB : hp.IsArcClass wB (G.bandCorner hta i₁) (G.bandCorner hta k₁) Bc)
    (hR : hp.IsArcClass wh (G.bandCorner hta i₀) (G.bandCorner hta j) R)
    (hik : ¬(N : ℤ) ∣ k - i) (hj : (n : ℤ) ∣ i - j)
    (hl : (n : ℤ) ∣ i₁ - (i₀ + D * (τ + e))) (hD : D ≠ 0)
    (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (hND : ¬(N : ℤ) ∣ D * (τ + e))
    (hV : V R * (V A * V L * (V Bc)⁻¹) = arcRun (fun m => V (Path.Homotopic.Quotient.mk
      ((hp.isPushed hS G he hta).arc m))) (τ + e) i₀ D) :
    IsImprovable h γ U := by
  have hTI : T ∈ Icc c d := hp.level
  obtain ⟨f₀, Θ₁, Ws, pL, X, hf₀, hΘ₁, hK, hfin₁, hext, hnc, hknot₁, hwidth, hstay, hagree, hkeep,
    hWs, hWt, hWi, hWv, hWoff, hWA, hWB, hpL, hX, hXoff, hstr⟩ :=
    hp.exists_slide o B hh Gp hS ht hc hd hT ht₀' hreg₀ hreg₁ hfin hknot
      (hp.isSlideArcs hS B G hθ hN hta (hfin T hTI) hlow hshort hA hA0 hA1 hsA hB hB0 hB1 hsB hgap
        hcA hL hik) hhigh hcA hL hcB
  refine hp.isImprovable_of_slid_stretch B hh hS hS' hWW hcompl G he hP hθ hN hta hta₀ hdom ht hc hd
    hT (hfin T hTI) V hmul hinj hf₀ hΘ₁ hK hfin₁ hext hnc hknot₁ hwidth hstay hagree
    ⟨hgap.1, hgap.2.2⟩ (by rw [← hA0]; exact hA.level _ (left_mem_Icc.2 (by norm_num)))
    (by rw [← hB0]; exact hB.level _ (left_mem_Icc.2 (by norm_num))) hkeep hWs hWt hWi hWv hWoff
    hWA hWB hX hXoff hhigh hR hstr hD hdist hND (Or.inr ⟨hj, hl, ?_⟩)
  rw [hpL, hmul, hmul, gauge_symm V hmul, hV]

end Manifold3.SeifertIsotopy
