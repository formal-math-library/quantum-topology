/-
The pages of a limit as a holomorphic map to the symmetric product.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelPolynomials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# The tuple in each page

The zeros of solutions for one field of the plug tend to a holomorphic curve over the pages. If the
solutions are near a generator of the Floer complex of the Heegaard diagram at late times, and the
curve contains no whole pages, then it is the graph of a holomorphic map to the symmetric product.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.shift`: the limit of a moved sequence.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.exists_polynomials`: the polynomials and the pages.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.exists_contMDiffAt`: the holomorphic map.
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold Set SymmetricProductSpace
open Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}

/-- **The limit of a moved sequence** is moved. -/
theorem PathSequence.TendstoAt.shift {Φ : ℂ × S → ℝ × M} {r : ℝ} {q : ℂ × S}
    (h : P.TendstoAt Φ N (q.1 + r * I, q.2))
    (hΦ : ∀ ζ p, Φ (ζ + r * I, p) = raise r (Φ (ζ, p))) :
    (P.shift fun _ => r).TendstoAt Φ (fun ζ => N (ζ + r * I)) q := by
  obtain ⟨κ, hκ, hqκ, W, f, hW, hqW, hWκ, hf, hN⟩ := h
  let Θ (x : ℂ × ℂ) : ℂ × ℂ := (x.1 + r * I, x.2)
  have hd (x : ℂ × ℂ) : HasFDerivAt Θ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) x :=
    ((hasFDerivAt_fst.add_const (r * I)).prodMk hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.fst_prod_snd ..)
  have hV : IsOpen (Θ ⁻¹' W) := hW.preimage (by fun_prop)
  have hi (x : ℂ × ℂ) : Function.Injective (fderiv ℂ Θ x) := by
    rw [(hd x).fderiv]
    exact Function.injective_id
  have ha (x : ℂ × ℂ) : AnalyticAt ℂ Θ x :=
    (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  refine ⟨κ, hκ, hqκ, Θ ⁻¹' W, f ∘ Θ, hV, hqW, fun x hx => ⟨trivial, (hWκ hx).2⟩,
    hf.comp hV (fun x _ => ha x) (fun x hx => hx) (fun x _ => hi x) (fun n x _ hx => ?_)
      fun n x _ u v => ?_, fun x hx => hN _ hx⟩
  · rw [mem_preimage, hΦ]
    exact hx
  · have h1 : (fun x : ℂ × ℂ => raise r (Φ (x.1, κ.symm x.2))) =
        (fun x => Φ (x.1, κ.symm x.2)) ∘ Θ := funext fun x => (hΦ _ _).symm
    have h2 := boxForm_raise (P.form n) r fun x : ℂ × ℂ => Φ (x.1, κ.symm x.2)
    refine (congrArg (fun τ => τ x ![u, v]) h2.symm).trans ?_
    rw [h1, boxForm_apply, boxForm_apply, boxDeriv_comp_of_injective _ (ha x) (hi x)]
    rfl

variable [RiemannSurface S]

/-- The limits of a moved sequence for one field. -/
theorem HasFieldLimit.shift (h : HasFieldLimit P F ε N B E) (r : ℝ) :
    HasFieldLimit (P.shift fun _ => r) F ε (fun ζ => N (ζ + r * I)) (fun ζ => B (ζ + r * I))
      fun ζ => E (ζ + r * I) where
  page q hq hε := (h.page (q.1 + r * I, q.2) hq (by simpa using hε)).shift fun ζ p => by
    simp [PlugField.pageMap, discMap, raise, add_sub_right_comm]
  back q hq := (h.back (q.1 + r * I, q.2) (by simpa using hq)).shift fun ζ p => by
    simp [PlugField.backMap, discMap, raise, add_sub_right_comm]
  short q hq := (h.short (q.1 + r * I, q.2) hq).shift fun ζ p => by
    simp [PlugField.tubeMap, raise]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [ConnectedSpace S]

open Classical in
/-- **The polynomials of the limit**, if the solutions are near a generator at late times. Then the
pages are a curve in the product with the closed surface: the graph of a holomorphic map to the
symmetric product, and whole pages. -/
theorem HasFieldLimit.exists_polynomials (hD : IsPlugDiagram a b c T)
    (h : IsFieldSequence F A ε D P) (hL : HasFieldLimit P F ε N B E) (hε : ε ∈ Ioo 0 (1 / 8))
    {ε₁ : ℝ} (hF : F.IsFine ε₁) {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {l : ℕ} (hl : l < T)
    {R : ℝ} (hn : ∀ t, ∀ᶠ n in atTop, ∀ s ∈ Ioo R t, IsNearLabel P F ε₁ y l n s) :
    ∃ (δ : ℝ) (η : ℂ → ℂ) (k₀ : ℂ) (f : ℂ → Polynomial ℂ) (N' : ℂ → S → ℕ∞)
      (v : ℂ → SymmetricProductSpace S g),
      HasPolynomials F (fun ζ => B (ζ + R * I)) (fun ζ => E (ζ + R * I)) l δ η k₀ f ∧
      (∀ ζ, ∀ p ≠ c.symm 0, N' ζ p = N (ζ + R * I) p) ∧
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → MeetsPlaneAt N' (ζ, c.symm 0)
        ((f 0).rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T)))) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v {ζ | ζ.re ∈ Ioo ε (1 - ε)} ∧
      ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → (∃ p, N' ζ p ≠ ⊤) → ∀ p, (points (v ζ)).count p = N' ζ p := by
  have : Nonempty S := ⟨c.symm 0⟩
  -- the solutions are near the generator at all positive times if the times are moved
  have hR := hL.shift R
  have hnR (s₁ : ℝ) : ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁,
      IsNearLabel (P.shift fun _ => R) F ε₁ y l n s :=
    (hn (s₁ + R)).mono fun n hn s hs =>
      isNearLabel_shift_iff.2 (hn _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hBR (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ F.back.source) :=
    And.intro ((h.isSteadyAt (h.backMap_notMem hq)).shift R)
      (And.intro (h.isBoxAt_backMap hq) (hR.back q hq))
  have hER (q : ℂ × ℂ) (hq : ‖q.2‖ < F.short.radius) :=
    And.intro ((h.isSteadyAt (h.tubeMap_notMem hq)).shift R)
      (And.intro (h.isBoxAt_tubeMap hq) (hR.short q hq))
  obtain ⟨δ, η, k₀, f, hf⟩ := exists_hasPolynomials hD hF hy hl hBR hER hnR
  have hJ : Ioo ε (1 - ε) ⊆ Ioo (-1 / 4) (5 / 4) :=
    Ioo_subset_Ioo (by linarith [hε.1]) (by linarith [hε.1])
  obtain ⟨N', hN', hm⟩ := hf.exists_meetsPlaneAt hD isOpen_Ioo hJ
    (fun q hq hq' => hR.page q (F.mem_page_source.1 hq).1 hq') hR.back
  have hP (q : ℂ × S) (hq : q.2 ≠ c.symm 0) (hq' : q.1.re ∈ Ioo ε (1 - ε)) :
      (P.shift fun _ => R).TendstoAt F.pageMap N' q := by
    refine (hR.page q hq hq').congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually_ne hq] with x hx using (hN' _ _ hx).symm
  have h12 : (1 / 2 : ℝ) ∈ Ioo ε (1 - ε) := ⟨by linarith [hε.2], by linarith [hε.2]⟩
  obtain ⟨s, w, hw⟩ := (hf.eventually_exists_tuple hD hF hy (fun q hq hq' => by
    have h1 : 2 - q.1.re ∈ Ioo (1 + ε) (2 - ε) := by
      rw [hq']
      constructor <;> linarith [hε.2]
    exact ⟨(h.isSteadyAt (h.isProductAt _ hq h1).1).shift R, h.isBoxAt_pageMap hq h1,
      hP q (F.mem_page_source.1 hq).1 (hq' ▸ h12)⟩) hER hnR fun ζ hζ => hm ζ (hζ ▸ h12)).exists
  obtain ⟨v, hv, hvN⟩ := exists_mdifferentiableOn_of_eq_count (N := N')
    (isOpen_Ioo.preimage continuous_re) ((convex_Ioo ε (1 - ε)).linear_preimage reLm).isPreconnected
    (fun ζ hζ p => by
      by_cases hp : p = c.symm 0
      · exact hp ▸ (hm ζ hζ).isSheetCurveAt
      · exact (hP (ζ, p) hp hζ).isSheetCurveAt) (by simpa using h12) hw
  exact ⟨δ, η, k₀, f, N', v, hf, hN', hm, hv, hvN⟩

open Classical in
/-- **The pages of the limit** are the graph of a holomorphic map to the symmetric product, if the
solutions are near a generator at late times and there are no whole pages. -/
theorem HasFieldLimit.exists_contMDiffAt (hD : IsPlugDiagram a b c T)
    (h : IsFieldSequence F A ε D P) (hL : HasFieldLimit P F ε N B E) (hε : ε ∈ Ioo 0 (1 / 8))
    {ε₁ : ℝ} (hF : F.IsFine ε₁) {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {l : ℕ} (hl : l < T)
    {R : ℝ} (hn : ∀ t, ∀ᶠ n in atTop, ∀ s ∈ Ioo R t, IsNearLabel P F ε₁ y l n s)
    (h0 : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∃ p ≠ c.symm 0, N ζ p ≠ ⊤) :
    ∃ U : ℂ → SymmetricProductSpace S g, ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
        ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p := by
  obtain ⟨-, -, -, -, N', v, -, hN', -, hv, hvN⟩ := hL.exists_polynomials hD h hε hF hy hl hn
  have hΩ : IsOpen {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)} := isOpen_Ioo.preimage continuous_re
  have h1 {ζ : ℂ} (hζ : ζ.re ∈ Ioo ε (1 - ε)) : ζ - R * I ∈ {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)} := by
    simpa using hζ
  refine ⟨fun ζ => v (ζ - R * I), fun ζ hζ => ⟨?_, fun p hp => ?_⟩⟩
  · exact (((StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn hΩ hv).contMDiffAt
      (hΩ.mem_nhds (h1 hζ))).comp ζ (contDiffAt_id.sub contDiffAt_const).contMDiffAt)
  · obtain ⟨q, hq, hNq⟩ := h0 ζ hζ
    have h2 (p) (hp : p ≠ c.symm 0) : N' (ζ - R * I) p = N ζ p := by
      rw [hN' _ p hp, sub_add_cancel]
    rw [← h2 p hp, hvN _ (h1 hζ) ⟨q, (h2 q hq).trans_ne hNq⟩ p]

end SeibergWitten.HeegaardPlug
