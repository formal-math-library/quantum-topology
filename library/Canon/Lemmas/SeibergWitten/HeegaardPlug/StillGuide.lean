/-
Static fields are guided by constant edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField

/-!
# Constant edges

A static field leads the points of a generator to the zeros. So it is a moving field that follows
the constant disc of the generator, with constant edges.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_isGuided_const`
* `SeibergWitten.HeegaardPlug.IsAligning.holds_isGuided_const`: the same for all fine fields.
-/

open Filter HeegaardFloer Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- **Static fields** are guided by constant edges. -/
theorem exists_forall_isGuided_const (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ H' : Handle w d, H'.stretch = H.stretch →
      H'.radius = H.radius → ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M)
        (ε δ B : ℝ), δ ∈ Ioc 0 δ₀ → H.radius (d + 1) + 1 ≤ B →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ (N : AlignedField F A H' P ν ε δ μ B)
        (x : SymmetricProductSpace S g) (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o),
        x ∈ torus (range ∘ a) ∩ torus (range ∘ b) → (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C 0) →
        N.IsStill η x' G →
          let f j (_ : ℝ × ℝ) : ℂ := x' j
          (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) ∧
            IsMovingField (fun _ => G) A G G ∧
            N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) (fun j => (N.guide j (f j)).curve) fun j =>
              curlField (N.edgeForm η j (f j)) := by
  obtain ⟨d₀, hd₀⟩ := AlignedField.exists_isGuided_of_isEdge (o := o) (ι := ι) (c := c) (T := T)
    (L := L) hw hδ₀ hP hκ hℓ C
  refine ⟨d₀, fun d hd H => ?_⟩
  obtain ⟨K, hK⟩ := hd₀ d hd H
  refine ⟨K, fun H' hS hR thin F A ε δ B hδ hB => ?_⟩
  obtain ⟨η₁, hη₁, h1⟩ := hK H' hS hR thin F A ε δ B hδ hB
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  filter_upwards [h1 η hη] with μ h1 N x x' G hx hx' hG
  have hf (j) := isEdge_const (σ := zeroSign j) (κ := κ) (ℓ := 2 * ℓ) (ν := ν j) (hx' j).2 hC
  obtain ⟨h2, h3⟩ := (h1 N (fun j _ => x' j) hf).2 (fun _ => G) fun s => by
    have h4 : (fun j p => N.edgeForm η j (fun _ => x' j) (s, p)) =
        fun j p => N.edgeForm η j (fun _ => x' j) (0, p) :=
      funext₂ fun j p => cutForm_edgeGuide_const _ _ _ _ _ _ _ _ _ s p
    exact h4 ▸ hG
  exact ⟨hf, h3 x' x' G G (fun j => ⟨tendsto_const_nhds, tendsto_const_nhds⟩) hG hG,
    h2 _ fun j s t ht p => hD.mem_points_iff hx hδ₀ (fun j => (hP j).1) (fun j => (hx' j).1) j p⟩

/-- **Static fields** are guided by constant edges, for all fine fields. -/
theorem IsAligning.holds_isGuided_const {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {C : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ C k) : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∃ K : ℝ,
      ∀ (x : SymmetricProductSpace S g) (x' : Fin g ⊕ Fin g → ℝ) (G : ExactField o),
        x ∈ torus (range ∘ a) ∩ torus (range ∘ b) → (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C 0) →
        N.IsStill η x' G →
          let f j (_ : ℝ × ℝ) : ℂ := x' j
          (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) ∧
            IsMovingField (fun _ => G) (A n) G G ∧
            N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) (fun j => (N.guide j (f j)).curve) fun j =>
              curlField (N.edgeForm η j (f j)) := by
  obtain ⟨d₀, h⟩ := exists_forall_isGuided_const (o := o) (ι := ι) (L := L) hD hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hκ hℓ hC
  refine .of_isFlat ⟨0, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  obtain ⟨K, h⟩ := h d hd H
  filter_upwards [hA.eventually_le] with n hn
  refine .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
  obtain ⟨η₁, hη₁, h⟩ := h H' hH'.stretch_eq hH'.radius_eq (thin n) (F n) (A n) (ε n) (δ n) B
    ⟨hA.pos_right n, hn⟩ hB
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  filter_upwards [h η hη] with μ h N _ using ⟨K, h N⟩

end SeibergWitten.HeegaardPlug
