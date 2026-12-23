/-
Monopoles near surfaces at rest in a plug, with explicit pairs that are fit for an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonPair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugRaySections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaySections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticPairs
import Canon.Lemmas.SeibergWitten.VortexEnd.FrozenSections
import Canon.Lemmas.SeibergWitten.VortexEnd.LargerStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticGivenSections

/-!
# Lines at rest in an exchange

Two copies of a manifold exchange the fields near the rays of the handles. Near each surface at rest
there are monopoles, with explicit pairs at rest that are fit for this.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_hasStaticPlugSections`:
  the normal sections.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_isStatic_isPlugStart`: the
  monopoles and the pairs.
-/

open Filter HeegaardFloer Manifold MonopoleFloer SeibergWitten.VortexLine Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **A surface at rest with room has normal sections at rest that are fit for an exchange**, with
thin tubes about the rays and with any narrow tube about its zeros. -/
theorem HasRoom.exists_hasStaticPlugSections
    {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k n : ℕ} {δ₁ η₁ : ℝ}
    {R : N.SolvableSurface he u G₁ G₂ k k n δ₁ η₁} (h : R.HasRoom s)
    (hst : ∀ t, R.unit t = R.unit 0 ∧ R.length t = R.length 0 ∧ R.σ t = R.σ 0)
    (hH : s.handle.IsRaised H s.left s.right)
    (hs : 156 ≤ s.room) (hμ : 0 < μ) (hB : H.radius 0 < B) (hn : N.IsFitting (direction he u))
    (hA : Disjoint A (F.short.image F.short.radius))
    (hfr : ∀ j, ∀ y ∈ (N.core (s.right + s.room) j).target, ∀ i, e i y = N.frame i y)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) (hδ₁ : δ₁ ≤ 1) :
    ∃ r₁ > 0, ∀ r ∈ Ioc 0 r₁,
      Disjoint (N.rayTube (s.strip - 4 - r) (s.right + 3 / 4 * s.room + r) r) R.still.carrier ∧
      ∀ d₀ > 0, ∀ {C O : Set M}, IsClosed C → IsOpen O → C ⊆ O →
        R.still.HasStaticSections (R.unit 0) (R.length 0) (fun _ : Unit => R.tube) (fun _ => k)
          R.ends (R.σ 0) (R.IsPlugSection s r d₀ C O) := by
  have hsurf := R.hasSurface
  obtain ⟨r₁, hr₁, H⟩ := h.exists_isGivenSection hH hs hμ hB hn hA hfr hu hu0
  refine ⟨r₁, hr₁, fun r hr => ?_⟩
  obtain ⟨hK', hS, hSK, K₀, σ₁, β, h3, hK₀⟩ := H r hr
  have hKK₀ := h3.subset_interior.trans interior_subset
  refine ⟨h3.disjoint_carrier.mono_left (hK'.trans hKK₀), fun d₀ hd₀ C O hC hO hCO => ?_⟩
  have hv : R.unit = fun _ => R.unit 0 := funext fun t => (hst t).1
  rw [hv, show R.length = fun _ => R.length 0 from funext fun t => (hst t).2.1,
    show R.σ = fun _ => R.σ 0 from funext fun t => (hst t).2.2] at hsurf
  rw [hv, show R.σ = fun _ => R.σ 0 from funext fun t => (hst t).2.2] at h3
  have h4 : ∀ᶠ y in 𝓝ˢ K₀, ∀ t, σ₁ 0 y =
      N.raySection (N.axisSpinor (direction he u)) (direction he u) R.unit t y ∧
        β 0 y = N.raySpinor (N.axisSpinor (direction he u)) (direction he u) R.unit t y := by
    rw [hv] at hK₀ ⊢
    exact hK₀.mono fun y hy t => hy 0
  have h5 := h3.freeze (hK₀.and h4 |>.mono fun y hy t =>
    ⟨(hy.1 t).1.trans (hy.2 t).1.symm, rfl, (hy.1 t).2.trans (hy.2 t).2.symm⟩)
  refine (hsurf.hasStaticSections_and hu hu0 (hsurf.hasStaticSections_and hu hu0
    (hsurf.hasStaticSections_of_isGivenSection hu hu0 (R.isSlow.mono hδ₁) h5 hS
      (hSK.trans (interior_mono hK')) hd₀) hS isOpen_interior hSK) hC hO hCO).mono
    fun σ P B d foot R' ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩ => ⟨h6, fun X hX =>
      h7.congr hK' (h4.filter_mono (nhdsSet_mono hKK₀)) h8 hX, h9 _ _⟩

/-- **Monopoles near a surface at rest in a plug** exist for all large multiples of the field, with
explicit pairs that do not move and are fit for an exchange. They have the label of the surface, and
the integrals of their curvature are bounded. -/
theorem exists_isStatic_isPlugStart [ConnectedSpace M]
    [RiemannSurface S] [CompactSpace S] (hD : IsPlugDiagram a b c T)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L}
      {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G G' : ExactField o} {x : SymmetricProductSpace S g}
      {k : ℕ} {δ₁ η₁ ε₀ : ℝ} (R : N.SolvableSurface he u G G k k 0 δ₁ η₁), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      (R.field = fun _ => G) →
      (∀ t, R.unit t = R.unit 0 ∧ R.length t = R.length 0 ∧ R.σ t = R.σ 0) → R.HasRoom s →
      s.handle.IsRaised H s.left s.right → 156 ≤ s.room → 1 / 4 < s.handle.tubeWidth →
      s.right + s.room ≤ B → H.radius 0 < B → 0 < w → 0 < μ → 0 < ε →
      Disjoint A (F.short.image F.short.radius) → N.IsFitting (direction he u) →
      (∀ j, ∀ y ∈ (N.core (s.right + s.room) j).target, ∀ i, e i y = N.frame i y) →
      (∀ y, u y ≠ 0) → ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G'.frame = e → G'.field = G.field → (∃ E μ', F.IsVariant A G' E μ') →
      x ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) →
      (∃ s, F.IsLabelSection G' (direction he u) x k s ∧
        R.still.IsEndSection R.unit R.length R.σ 1 G'.field s) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x₁ D, (∀ᶠ r in atTop,
          FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (r • G.field, 0)) (x₁ r) ∧
          F.HasLabel (direction he u) ε₀ x k ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ∧
          ∫ q, ‖starCurvature he u (x₁ r).1 q‖ ∂frameVolume e ≤ D) ∧
        ∃ Λ : R.LineStart f (pairBound M g f) x₁ x₁ fun r _ => x₁ r, Λ.IsStatic ∧
          (∃ r, R.IsPlugStart s r (Λ.mono (pairBound_le_lineBound M g f))) ∧
          p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ ∧ p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' := by
  obtain ⟨δ₀, hδ₀, η₀, hη₀, H⟩ :=
    exists_isStatic_of_changes (M := M) (o := o) (ι := ι) (L := L) hD hf
  refine ⟨min δ₀ 1, by positivity, η₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N s e he u G G' x k δ₁ η₁ ε₀ R hδ₁ hη₁ hRG hst hR hH hs hw' hB
    hB' hw hμ hε hA hn hfr hu0 hu hε₀ hGe hG hG' hx hs₁ p hp
  obtain ⟨r₁, hr₁, h1⟩ := hR.exists_hasStaticPlugSections hst hH hs hμ hB' hn hA hfr hu hu0
    (hδ₁.trans (min_le_right _ _))
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioc 0 r₁, r ∈ Ioc (0 : ℝ) (1 / 8) :=
    ⟨min r₁ (1 / 8), ⟨by positivity, min_le_left _ _⟩, by positivity, min_le_right _ _⟩
  obtain ⟨h1, h2⟩ := h1 r hr
  obtain ⟨d₀, hd₀, C, O, hC, hO, hCO, h3⟩ :=
    hR.exists_isPlugStart (f := f) hn hμ hε hB hH hw' hr' h1
  obtain ⟨c₀, hc₀, h4⟩ := hR.exists_isRaySection hn hμ hB hH hw' hr'
  obtain ⟨x₁, D, h5, Λ, hΛ, ⟨h6, h7⟩, ⟨h8, h9⟩, h10⟩ := H R (hδ₁.trans (min_le_left _ _)) hη₁ hRG
    hst hw hμ ((Hd.le_radius 0 le_rfl).trans_lt hB') hu0 hu hε₀ hGe hG hG' hx hs₁
    (h2 d₀ hd₀ hC hO hCO)
    (p := fun l ε' S r K τ => p l ε' S r K τ ∧ ε' < d₀ ∧ ε' < c₀ ∧ 0 < ε' ∧ 4 * r < R.radius)
    (by
      filter_upwards [hp] with l hp
      filter_upwards [hp, Ioo_mem_nhdsGT hd₀, Ioo_mem_nhdsGT hc₀] with ε' hp hε' hε''
      filter_upwards [hp] with S hp
      filter_upwards [hp, Ioo_mem_nhdsGT (div_pos R.radius_pos four_pos)] with r hp hr K
      exact (hp K).mono fun τ hp => ⟨hp, hε'.2, hε''.2, hε'.1, by linarith [hr.2]⟩)
    (W := N.AgreesInExchange s (N.exchangePair s f) (direction he u)) (by
      intro l ε' S r K K' τ C' d σ P B foot R' A' φ' ⟨h5, h6, h7, h8, h9⟩ hτ hσ hQ hAφ hrest
      obtain ⟨A'', φ'', C'', k1, k2, k3, k4⟩ := AlignedField.isExchangePair
        (N.exists_isExchangePair hμ hB hH hA hf) hR hfr hn h8 h9 hσ (h4 h7 hQ) hAφ
      exact ⟨C'', A'', φ'', k4, k1, fun ρ t => ⟨k2 ρ t 0 (hrest ρ t).1, k3 ρ t 0 (hrest ρ t).2⟩⟩)
  exact ⟨x₁, D, h5, Λ, hΛ, ⟨r, h3 _ h6 h9.1 h9.2.2.2 h7⟩, h8, h10.1⟩

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
