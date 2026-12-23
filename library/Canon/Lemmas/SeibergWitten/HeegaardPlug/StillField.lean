/-
Static fields whose lines lead the points of a generator to the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# Static fields

The points of a generator of a Heegaard diagram lie on the curves. The lines of an aligned field
through these points are turned behind the pages in such a way that they arrive on the axes of the
handles. The field does not move, and it follows the constant disc of the generator.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isStill`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A tuple in a torus has one point on each of the curves. -/
private theorem mem_points_iff_of_mem_torus {S : Type*} [TopologicalSpace S] {g : ℕ}
    {A : Fin g → Set S} (hA : Pairwise (Function.onFun Disjoint A)) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus A) {p : Fin g → S} (hp : ∀ i, p i ∈ points x ∧ p i ∈ A i) (q : S) :
    q ∈ points x ↔ ∃ i, q = p i := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 (i : Fin g) : p i = y i := by
    obtain ⟨k, hk⟩ := mem_points_mk.1 (hp i).1
    by_contra h
    have h2 : i ≠ k := by
      rintro rfl
      exact h hk.symm
    exact disjoint_left.1 (hA h2) (hp i).2 (hk ▸ hy k)
  rw [mem_points_mk]
  exact exists_congr fun i => by rw [h1, eq_comm]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The points of a generator in the coordinates of the collars. -/
theorem IsPlugDiagram.mem_points_iff (hD : IsPlugDiagram a b c T) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hδ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) (j : Fin g ⊕ Fin g) (p : S) :
    p ∈ points x ↔ ∃ i, (zeroSign i : ℝ) = zeroSign j ∧ p = P i (x' i) := by
  have h1 (j) : P j (x' j) ∈ range (Sum.elim a b j) :=
    ((hP j).mem_iff _ (by simpa using hδ)).2 (by simp)
  have h2 : ¬ (1 : ℝ) = -1 := by norm_num
  have h3 : ¬ (-1 : ℝ) = 1 := by norm_num
  cases j with
  | inl j =>
    rw [mem_points_iff_of_mem_torus hD.isCurveFamily_lower.disjoint hx.1
      fun i => ⟨hx' (.inl i), h1 (.inl i)⟩]
    simp [zeroSign, h3]
  | inr j =>
    rw [mem_points_iff_of_mem_torus hD.isCurveFamily_upper.disjoint hx.2
      fun i => ⟨hx' (.inr i), h1 (.inr i)⟩]
    simp [zeroSign, h2]

/-- **Static fields** exist for all generators, and they are guided by constant discs. -/
theorem exists_isStill [RiemannSurface S] [CompactSpace S] [Nonempty S] [T2Space M] [CompactSpace M]
    (hD : IsPlugDiagram a b c T) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {δ₀ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) {κ ℓ : ℝ} (hκ : 0 < κ)
    (hℓ : 0 < ℓ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ H' : Handle w d, H'.stretch = H.stretch →
      H'.radius = H.radius → ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M)
        (ε δ B : ℝ), δ ∈ Ioc 0 δ₀ → H.radius (d + 1) + 1 ≤ B →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ N : AlignedField F A H' P ν ε δ μ B,
        (∃ G, N.IsStill η x' G) ∧ ∀ G, N.IsStill η x' G →
          ∃ (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ),
            N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) ξ V ∧
              (∀ j s (r t : ℝ), t ∈ Ioo 0 (N.delay j) → (V j (s, r, t)).1.im = 0) ∧
                ∀ j s t, (ξ j (s, t)).im = 0 ∧
                  ξ j (s, t) = (N.guide j fun _ => x' j).curve (0, t) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |x' j|
  obtain ⟨d₀, hd₀⟩ := AlignedField.exists_isGuided_of_isEdge (o := o) (ι := ι) (c := c) (T := T)
    (L := L) hw hδ₀ hP hκ hℓ fun _ => |C|
  refine ⟨d₀, fun d hd H => ?_⟩
  obtain ⟨K, hK⟩ := hd₀ d hd H
  refine ⟨K, fun H' hS hR thin F A ε δ B hδ hB => ?_⟩
  obtain ⟨η₁, hη₁, h1⟩ := hK H' hS hR thin F A ε δ B hδ hB
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  filter_upwards [h1 η hη] with μ h1 N
  obtain ⟨h2, h3⟩ := h1 N (fun j _ => x' j) fun j =>
    isEdge_const ((hC j).trans (le_abs_self C)) fun _ => abs_nonneg C
  refine ⟨h2 0, fun G hG => ⟨_, _, (h3 (fun _ => G) fun s => ?_).1 _ fun j s t ht p =>
    hD.mem_points_iff hx hδ₀ (fun j => (hP j).1) hx' j p, fun j s r t ht =>
      im_curlField_edgeGuide _ _ _ _ _ _ _ _ _ _ _ _, fun j s t => by
        simp [AlignedField.guide, edgeGuide, edgeCurve]⟩⟩
  have h4 : (fun j p => N.edgeForm η j (fun _ => x' j) (s, p)) =
      fun j p => N.edgeForm η j (fun _ => x' j) (0, p) :=
    funext₂ fun j p => cutForm_edgeGuide_const _ _ _ _ _ _ _ _ _ s p
  exact h4 ▸ hG

end SeibergWitten.HeegaardPlug
