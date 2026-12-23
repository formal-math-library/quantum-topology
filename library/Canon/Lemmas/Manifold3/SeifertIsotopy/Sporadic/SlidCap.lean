/-
A cap slid along its column improves the knot at a corner.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EdgeSigns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LowerEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlidCorner

/-!
# A cap slid along its column

At the low end of a slab the arcs outside the column of the saddle persist. So the cap may be slid
one arc back: it is continued by the two persisting arcs that end at it on the seam. Where the
slid cap meets a high cap at a corner and their classes compose to a run of different arcs, the
knot improves. For a high cap take the opposite height.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_slid_cap`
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


/-- **A slid cap at a corner improves the knot.** The crossings `θ₁`, `θ₁'` of the two edges at the
level `t₀` carry a cap of class `L` at the column `k` and persisting arcs elsewhere. -/
theorem IsBandPushed.isImprovable_of_slid_cap (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Gp : IsGeneralPosition h γ a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a W Φ ψ δ q κ)
    (hS' : IsStripSide a W' Φ' ψ' δ' q' κ') (hWW : Disjoint W W')
    (hcompl : W ∪ W' = (a '' strip)ᶜ) (G : IsBandGraph γ a h ta τ θ θ' u P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (hP : IsArcGraph P cc) (hθ : StrictMono θ)
    (hN : n = α * N) (hta : ta ∈ Icc c' d') (hta₀ : ta ∈ Icc c d)
    (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
    (ht₀' : t₀ < d')
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc c d → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ}
    (V : ∀ {x y : LevelOff h γ T}, Path.Homotopic.Quotient x y → K)
    (hmul : ∀ {x y z : LevelOff h γ T} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p')
    (hinj : ∀ {x y : LevelOff h γ T} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p')
    (hαn : α < n) (hn : Even n) (hsh : Even (τ + e)) (hapart : ¬(N : ℤ) ∣ τ + e) {θ₁ θ₁' : ℤ → ℝ}
    (hθ₁ : IsCrossings (fun x => h (a (-1, x))) t₀ θ₁) (hper : ∀ i, θ₁ (i + n) = θ₁ i + 1)
    (hseam : ∀ i, θ₁' i + δ = θ₁ (i + e)) {k : ℤ}
    (hpers : ∀ i, ¬(n : ℤ) ∣ i - k → ¬(n : ℤ) ∣ i - (k + 1) →
      ∃ wA, IsBandArc (h ∘ a) t₀ wA ∧ wA (-1) = (-1, θ₁ i) ∧ wA 1 = (1, θ₁' (i + τ)) ∧
        hp.IsArcClass wA (G.bandCorner hta i) (G.bandCorner hta (i + (τ + e)))
          (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc i)))
    {i₀ j₀ D : ℤ} {e₁ p₁ q₁ : ℝ} {cap wh : ℝ → ℝ × ℝ}
    (hcap : IsSideArc (h ∘ a) t₀ (-1) (θ₁ k) (θ₁ (k + 1)) cap)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {L : Path.Homotopic.Quotient (hp.push (G.bandCorner hta k))
      (hp.push (G.bandCorner hta (k + 1)))}
    {R : Path.Homotopic.Quotient (hp.push (G.bandCorner hta i₀)) (hp.push (G.bandCorner hta j₀))}
    (hL : hp.IsArcClass cap (G.bandCorner hta k) (G.bandCorner hta (k + 1)) L)
    (hR : hp.IsArcClass wh (G.bandCorner hta i₀) (G.bandCorner hta j₀) R) (hD : D ≠ 0)
    (hdist : ∀ x : ℕ, 0 < x → x < D.natAbs → ¬(n : ℤ) ∣ x * (τ + e))
    (hND : ¬(N : ℤ) ∣ D * (τ + e))
    (hord : let A := fun m => V (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc m))
      let slid := A (k - (τ + e)) * V L * (A (k + 1 - (τ + e)))⁻¹
      ((n : ℤ) ∣ i₀ - (k + 1 - (τ + e)) ∧ (n : ℤ) ∣ j₀ - (k - (τ + e) + D * (τ + e)) ∧
          slid * V R = arcRun A (τ + e) (k - (τ + e)) D) ∨
        ((n : ℤ) ∣ k - (τ + e) - j₀ ∧ (n : ℤ) ∣ k + 1 - (τ + e) - (i₀ + D * (τ + e)) ∧
          V R * slid = arcRun A (τ + e) i₀ D)) :
    IsImprovable h γ U := by
  set sh := τ + e
  have hper' : ∀ x, h (a (-1, x + (α : ℝ)⁻¹)) = h (a (-1, x)) := fun x => by
    simpa using B.height_edge_add_period hh (-1) x (by simp)
  have hα : 0 < α := by have := B.two_le; omega
  have hnsh : ¬(n : ℤ) ∣ sh := fun h' => hapart ((by
    rw [hN]; push_cast; exact dvd_mul_left _ _ : (N : ℤ) ∣ (n : ℤ)).trans h')
  have hodd : ∀ z : ℤ, ¬Even z → ¬(n : ℤ) ∣ z := fun z hz hdvd =>
    hz (even_iff_two_dvd.2 ((even_iff_two_dvd.1 ((Int.even_coe_nat _).2 hn)).trans hdvd))
  have harc : ∀ i j, j = i + sh → (i = k - sh ∨ i = k + 1 - sh) →
      ∃ wA, IsBandArc (h ∘ a) t₀ wA ∧ wA (-1) = (-1, θ₁ i) ∧ wA 1 = (1, θ₁' (i + τ)) ∧
        θ₁' (i + τ) + δ = θ₁ j ∧
        ∃ C, hp.IsArcClass wA (G.bandCorner hta i) (G.bandCorner hta j) C ∧
          V C = V (Path.Homotopic.Quotient.mk ((hp.isPushed hS G he hta).arc i)) := by
    rintro i j rfl hi
    obtain ⟨b, hb⟩ := hsh
    obtain ⟨hne, hne'⟩ : ¬(n : ℤ) ∣ i - k ∧ ¬(n : ℤ) ∣ i - (k + 1) := by
      rcases hi with rfl | rfl
      · exact ⟨by rwa [sub_sub_cancel_left, dvd_neg],
          hodd _ fun ⟨c, hc⟩ => by omega⟩
      · exact ⟨hodd _ fun ⟨c, hc⟩ => by omega, by rwa [sub_sub_cancel_left, dvd_neg]⟩
    obtain ⟨wA, h1, h2, h3, h4⟩ := hpers i hne hne'
    exact ⟨wA, h1, h2, h3, (hseam _).trans (congrArg θ₁ (by simp only [sh]; ring)), _, h4, rfl⟩
  obtain ⟨wA, hA, hA0, hA1, hsA, CA, hCA, hVA⟩ := harc (k - sh) k (by ring) (Or.inl rfl)
  obtain ⟨wB, hB, hB0, hB1, hsB, CB, hCB, hVB⟩ := harc (k + 1 - sh) (k + 1) (by ring) (Or.inr rfl)
  have hgap : θ₁ (k - sh) < θ₁ (k + 1 - sh) ∧ θ₁ (k + 1 - sh) < θ₁ (k - sh) + (α : ℝ)⁻¹ ∧
      ∀ z ∈ Ioo (θ₁ (k - sh)) (θ₁ (k + 1 - sh)), h (a (-1, z)) < t₀ := by
    rw [show k + 1 - sh = k - sh + 1 by ring]
    refine ⟨hθ₁.mono (lt_add_one _), hθ₁.lt_add_of_period hper' hper hα hαn _, fun z hz => ?_⟩
    exact hθ₁.lt_of_even (hh.continuous.comp (B.smooth.continuous.comp (by fun_prop)))
      (hθ₁.deriv_ne_zero_of_isRegularLevel (g := h ∘ a) hreg₀) (k := k)
      (show Even (k - sh - k) by rw [sub_sub_cancel_left]; exact hsh.neg)
      (x := (θ₁ k + θ₁ (k + 1)) / 2) ⟨by linarith [hcap.lt], by linarith [hcap.lt]⟩
      (hcap.below _ ⟨by linarith [hcap.lt], by linarith [hcap.lt]⟩) hz
  have hshort := hθ₁.lt_add_of_period hper' hper hα hαn k
  have hkk : ¬(N : ℤ) ∣ k - (k - sh) := by rwa [show k - (k - sh) = sh by ring]
  rcases hord with ⟨hj, hl, hV⟩ | ⟨hj, hl, hV⟩
  · exact hp.isImprovable_of_slid_corner o B hh Gp hS hS' hWW hcompl G he hP hθ hN hta hta₀ hdom
      ht₀' ht hc hd hT hreg₀ hreg₁ hfin hknot V hmul hinj hcap hshort hA hA0 hA1 hsA hB hB0 hB1 hsB hgap
      hhigh hCA hL hCB hR hkk hj hl hD hdist hND (by rw [hVA, hVB]; exact hV)
  · exact hp.isImprovable_of_slid_corner_reversed o B hh Gp hS hS' hWW hcompl G he hP hθ hN hta hta₀
      hdom ht₀' ht hc hd hT hreg₀ hreg₁ hfin hknot V hmul hinj hcap hshort hA hA0 hA1 hsA hB hB0 hB1
      hsB hgap hhigh hCA hL hCB hR hkk hj hl hD hdist hND (by rw [hVA, hVB]; exact hV)

end Manifold3.SeifertIsotopy

end
