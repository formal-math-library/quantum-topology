/-
Monopoles near surfaces in a plug, with pairs that are fit for an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChangedPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonPair
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsPlugSections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugRaySections
import Canon.Lemmas.SeibergWitten.VortexEnd.LargerStarts

/-!
# Lines that are fit for an exchange

Near a moving surface in a plug there are monopoles for all large multiples of the field, with
explicit pairs near them. If the surface has room, then the pairs may be chosen so that the field
can be exchanged with that of another copy.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_isPlugStart`
-/

open Filter HeegaardFloer SeibergWitten.VortexLine Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Monopoles near a surface with room in a plug** exist for all large multiples of the field,
with explicit pairs that are fit for an exchange. -/
theorem AlignedField.SolvableSurface.exists_isPlugStart (hD : IsPlugDiagram a b c T) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L}
      {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G₁' G₂' : ExactField o}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ}
      (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁), δ₁ ≤ δ₀ → η₁ ≤ η₀ → R.HasRoom s →
      s.handle.IsRaised H s.left s.right → 156 ≤ s.room → 1 / 4 < s.handle.tubeWidth →
      s.right + s.room ≤ B → H.radius 0 < B → 0 < w → 0 < μ → 0 < ε →
      Disjoint A (F.short.image F.short.radius) → N.IsFitting (direction he u) →
      (∀ j, ∀ y ∈ (N.core (s.right + s.room) j).target, ∀ i, e i y = N.frame i y) →
      (R.still.surface R.ends R.surface).Nonempty → R.still.surface R.ends R.surface ⊆ R.surface →
      (∀ y, u y ≠ 0) → ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = e ∧ G₁'.field = G₁.field → G₂'.frame = e ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction he u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x₁ x₂ z, R.AreLines x y ε₀ x₁ x₂ z ∧
        ∃ Λ : R.LineStart f (pairBound M g f) x₁ x₂ z,
          (∃ r, R.IsPlugStart s r (Λ.mono (pairBound_le_lineBound M g f))) ∧
          p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ ∧ p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' := by
  obtain ⟨δ₀, hδ₀, η₀, hη₀, H⟩ := exists_lineStart_of_changes (M := M) (o := o) (ι := ι) (L := L)
    hD hf
  refine ⟨min δ₀ 1, by positivity, η₀, hη₀, ?_⟩
  intro thin w d F A Hd P ν ε δ μ B N s e he u G₁ G₂ G₁' G₂' x y k m n δ₁ η₁ ε₀ R hδ₁ hη₁ hR hH hs
    hw' hB hB' hw hμ hε hA hn hfr hne hsub hu0 hu hε₀ hG₁ hG₂ hend p hp
  obtain ⟨r₁, hr₁, h1⟩ := hR.exists_hasPlugSections hH hs hμ hB' hn hA hfr hu hu0
    (hδ₁.trans (min_le_right _ _))
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioc 0 r₁, r ∈ Ioc (0 : ℝ) (1 / 8) :=
    ⟨min r₁ (1 / 8), ⟨by positivity, min_le_left _ _⟩, by positivity, min_le_right _ _⟩
  obtain ⟨h1, h2⟩ := h1 r hr
  obtain ⟨d₀, hd₀, C, O, hC, hO, hCO, h3⟩ :=
    hR.exists_isPlugStart (f := f) hn hμ hε hB hH hw' hr' h1
  obtain ⟨c₀, hc₀, h4⟩ := hR.exists_isRaySection hn hμ hB hH hw' hr'
  have hE : N.IsExchangePair s f (N.exchangePair s f) :=
    N.isExchangePair (N.exists_isExchangePair hμ hB hH hA hf)
  obtain ⟨x₁, x₂, z, hz, Λ, ⟨h6, h7⟩, h8, h9⟩ := H R (hδ₁.trans (min_le_left _ _)) hη₁ hne hsub hw
    hμ ((Hd.le_radius 0 le_rfl).trans_lt hB') hu0 hu hε₀ hG₁ hG₂ hend (h2 d₀ hd₀ hC hO hCO)
    (p := fun l ε' S r K τ => p l ε' S r K τ ∧ ε' < d₀ ∧ ε' < c₀ ∧ 0 < ε' ∧ 4 * r < R.radius)
    (by
      filter_upwards [hp] with l hp
      filter_upwards [hp, Ioo_mem_nhdsGT hd₀, Ioo_mem_nhdsGT hc₀] with ε' hp hε' hε''
      filter_upwards [hp] with S hp
      filter_upwards [hp, Ioo_mem_nhdsGT (div_pos R.radius_pos four_pos)] with r hp hr K
      exact (hp K).mono fun τ hp => ⟨hp, hε'.2, hε''.2, hε'.1, by linarith [hr.2]⟩)
    (W := N.AgreesInExchange s (N.exchangePair s f) (direction he u)) (by
      intro l ε' S r K K' τ C' d σ P B foot R' A' φ' ⟨h5, h6, h7, h8, h9⟩ hτ hσ hQ hAφ
      obtain ⟨A'', φ'', C'', k1, -, -, k4⟩ := hE hR hfr hn h8 h9 hσ (h4 h7 hQ) hAφ
      exact ⟨C'', A'', φ'', k4, k1⟩)
  exact ⟨x₁, x₂, z, hz, Λ, ⟨r, h3 _ h6 h8.2.1 h8.2.2.2.2 h7⟩, h8.1, h9.1⟩

end SeibergWitten.HeegaardPlug
