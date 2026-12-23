/-
Two triangle patterns of the plane pictures of two marked shadows are a signed third move.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Lemmas.Skein.MarkedReidemeister.EventChange

/-!
# Triangles of the pictures are a signed third move of the marked shadows

In the situation of `Skein.Fibred.IsEventChange` (two marked shadows which differ only over a
round disc of a chart, shown there by two systems of plane curves), suppose that the disc meets
both pictures in three arcs forming a triangle (`Diagram.IsTriangleArcs`), the first arc higher
than the second and the second higher than the third in the fibre chart, that along each arc the
two vertices come in opposite orders in the two pictures and that the three crossings have the
same senses in both.  Then the two marked diagrams differ by a third move which keeps the signs
of the three vertices.

* `Skein.Fibred.IsEventChange.isTriangle_left`: the disc of the chart meets the first marked
  diagram in three layered arcs forming a triangle.
* `Skein.Fibred.IsEventChange.isSignedMove3`: the signed third move.
-/

open scoped ContDiff Topology Manifold
open Set Filter

namespace Skein.Fibred

open Diagram PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F}
  {e e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ₁ : EuclideanSpace ℝ (Fin 3) → M} {γ₁ γ₂ : Fin n → ℝ → M}
  {D₁ D₂ : MarkedDiagram J F n} {P₁ P₂ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
  {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ}

/-- **A triangle pattern of the picture is a triangle of the marked shadow.**  If the round
disc meets the first picture in three arcs forming a triangle, the first arc higher than the
other two and the second higher than the third in the fibre chart, then the disc of the chart
`e₁` meets the first marked diagram in three layered arcs forming a triangle, with the same
pairs of parameters at the three vertices. -/
theorem IsEventChange.isTriangle_left {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u))
    (h₁ : IsTriangleArcs P₁ i j k a b a' b' a'' b'' x y z)
    (hh₁₂ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b',
      chartHeight ψ (γ₁ j v) < chartHeight ψ (γ₁ i u))
    (hh₁₃ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a'' b'',
      chartHeight ψ (γ₁ k v) < chartHeight ψ (γ₁ i u))
    (hh₂₃ : ∀ u ∈ Icc a' b', ∀ v ∈ Icc a'' b'',
      chartHeight ψ (γ₁ k v) < chartHeight ψ (γ₁ j u)) :
    D₁.IsTriangle e₁ i j k a b a' b' a'' b'' x y z := by
  have hC₁ : ∀ u ∈ Icc a b, OnArc i a b i u ∨ OnArc j a' b' i u ∨ OnArc k a'' b'' i u :=
    fun u hu => Or.inl (onArc_of_mem hu)
  have hC₂ : ∀ u ∈ Icc a' b', OnArc i a b j u ∨ OnArc j a' b' j u ∨ OnArc k a'' b'' j u :=
    fun u hu => Or.inr (Or.inl (onArc_of_mem hu))
  have hC₃ : ∀ u ∈ Icc a'' b'', OnArc i a b k u ∨ OnArc j a' b' k u ∨ OnArc k a'' b'' k u :=
    fun u hu => Or.inr (Or.inr (onArc_of_mem hu))
  -- the three vertices
  have hx : x.1 ∈ Icc a b ∧ x.2 ∈ Icc a' b' :=
    ⟨Ioo_subset_Icc_self h₁.mem₁₂.1, Ioo_subset_Icc_self h₁.mem₁₂.2⟩
  have hy : y.1 ∈ Icc a b ∧ y.2 ∈ Icc a'' b'' :=
    ⟨Ioo_subset_Icc_self h₁.mem₁₃.1, Ioo_subset_Icc_self h₁.mem₁₃.2⟩
  have hz : z.1 ∈ Icc a' b' ∧ z.2 ∈ Icc a'' b'' :=
    ⟨Ioo_subset_Icc_self h₁.mem₂₃.1, Ioo_subset_Icc_self h₁.mem₂₃.2⟩
  have ex : P₁ i x.1 = P₁ j x.2 := (h₁.eq_iff₁₂ x.1 hx.1 x.2 hx.2).2 rfl
  have ey : P₁ i y.1 = P₁ k y.2 := (h₁.eq_iff₁₃ y.1 hy.1 y.2 hy.2).2 rfl
  have ez : P₁ j z.1 = P₁ k z.2 := (h₁.eq_iff₂₃ z.1 hz.1 z.2 hz.2).2 rfl
  refine ⟨h.mem_disc_left, ?_, ?_, ?_, ?_, ?_, ?_,
    h.overIn_left (hC₁ _ hx.1) (hC₂ _ hx.2) ex (hh₁₂ _ hx.1 _ hx.2),
    h.overIn_left (hC₁ _ hy.1) (hC₃ _ hy.2) ey (hh₁₃ _ hy.1 _ hy.2),
    h.overIn_left (hC₂ _ hz.1) (hC₃ _ hz.2) ez (hh₂₃ _ hz.1 _ hz.2)⟩
  · rw [h.arcSelfMeet_left hC₁]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (h₁.injOn₁ h1 h2 h4)
  · rw [h.arcSelfMeet_left hC₂]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (h₁.injOn₂ h1 h2 h4)
  · rw [h.arcSelfMeet_left hC₃]
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hq
    exact h3 (h₁.injOn₃ h1 h2 h4)
  · rw [h.arcMeet_left hC₁ hC₂]
    ext q
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact (h₁.eq_iff₁₂ q.1 h1 q.2 h2).1 h4
    · rintro rfl
      exact ⟨hx.1, hx.2, ex⟩
  · rw [h.arcMeet_left hC₁ hC₃]
    ext q
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact (h₁.eq_iff₁₃ q.1 h1 q.2 h2).1 h4
    · rintro rfl
      exact ⟨hy.1, hy.2, ey⟩
  · rw [h.arcMeet_left hC₂ hC₃]
    ext q
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h4⟩
      exact (h₁.eq_iff₂₃ q.1 h1 q.2 h2).1 h4
    · rintro rfl
      exact ⟨hz.1, hz.2, ez⟩

/-- Two triangle patterns of the pictures with opposite orders of the vertices along the arcs
and the same senses of the crossings, the first arc higher than the second and the second
higher than the third in the fibre chart, are a third move of the marked shadows which keeps
the signs of the three vertices. -/
theorem IsEventChange.isSignedMove3 {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : IsEventChange o p e ψ e₁ ψ₁ γ₁ γ₂ D₁ D₂ P₁ P₂ x₀ R
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u))
    (h₁ : IsTriangleArcs P₁ i j k a b a' b' a'' b'' x y z)
    (h₂ : IsTriangleArcs P₂ i j k a b a' b' a'' b'' x' y' z')
    (o₁ : x.1 < y.1 ∧ y'.1 < x'.1 ∨ y.1 < x.1 ∧ x'.1 < y'.1)
    (o₂ : x.2 < z.1 ∧ z'.1 < x'.2 ∨ z.1 < x.2 ∧ x'.2 < z'.1)
    (o₃ : y.2 < z.2 ∧ z'.2 < y'.2 ∨ z.2 < y.2 ∧ y'.2 < z'.2)
    (d₁₂ : 0 < planeDet (deriv (P₁ i) x.1) (deriv (P₁ j) x.2) ↔
      0 < planeDet (deriv (P₂ i) x'.1) (deriv (P₂ j) x'.2))
    (d₁₃ : 0 < planeDet (deriv (P₁ i) y.1) (deriv (P₁ k) y.2) ↔
      0 < planeDet (deriv (P₂ i) y'.1) (deriv (P₂ k) y'.2))
    (d₂₃ : 0 < planeDet (deriv (P₁ j) z.1) (deriv (P₁ k) z.2) ↔
      0 < planeDet (deriv (P₂ j) z'.1) (deriv (P₂ k) z'.2))
    (hh₁₂ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b',
      chartHeight ψ (γ₁ j v) < chartHeight ψ (γ₁ i u) ∧
        chartHeight ψ (γ₂ j v) < chartHeight ψ (γ₂ i u))
    (hh₁₃ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a'' b'',
      chartHeight ψ (γ₁ k v) < chartHeight ψ (γ₁ i u) ∧
        chartHeight ψ (γ₂ k v) < chartHeight ψ (γ₂ i u))
    (hh₂₃ : ∀ u ∈ Icc a' b', ∀ v ∈ Icc a'' b'',
      chartHeight ψ (γ₁ k v) < chartHeight ψ (γ₁ j u) ∧
        chartHeight ψ (γ₂ k v) < chartHeight ψ (γ₂ j u)) :
    D₁.IsSignedMove3 D₂ := by
  have hO₁ : ∀ u ∈ Ioo a b, InArc i a b i u ∨ InArc j a' b' i u ∨ InArc k a'' b'' i u :=
    fun u hu => Or.inl (inArc_of_mem hu)
  have hO₂ : ∀ u ∈ Ioo a' b', InArc i a b j u ∨ InArc j a' b' j u ∨ InArc k a'' b'' j u :=
    fun u hu => Or.inr (Or.inl (inArc_of_mem hu))
  have hO₃ : ∀ u ∈ Ioo a'' b'', InArc i a b k u ∨ InArc j a' b' k u ∨ InArc k a'' b'' k u :=
    fun u hu => Or.inr (Or.inr (inArc_of_mem hu))
  -- the vertices of the two pictures
  have hx : x.1 ∈ Icc a b ∧ x.2 ∈ Icc a' b' :=
    ⟨Ioo_subset_Icc_self h₁.mem₁₂.1, Ioo_subset_Icc_self h₁.mem₁₂.2⟩
  have hy : y.1 ∈ Icc a b ∧ y.2 ∈ Icc a'' b'' :=
    ⟨Ioo_subset_Icc_self h₁.mem₁₃.1, Ioo_subset_Icc_self h₁.mem₁₃.2⟩
  have hz : z.1 ∈ Icc a' b' ∧ z.2 ∈ Icc a'' b'' :=
    ⟨Ioo_subset_Icc_self h₁.mem₂₃.1, Ioo_subset_Icc_self h₁.mem₂₃.2⟩
  have hx' : x'.1 ∈ Icc a b ∧ x'.2 ∈ Icc a' b' :=
    ⟨Ioo_subset_Icc_self h₂.mem₁₂.1, Ioo_subset_Icc_self h₂.mem₁₂.2⟩
  have hy' : y'.1 ∈ Icc a b ∧ y'.2 ∈ Icc a'' b'' :=
    ⟨Ioo_subset_Icc_self h₂.mem₁₃.1, Ioo_subset_Icc_self h₂.mem₁₃.2⟩
  have hz' : z'.1 ∈ Icc a' b' ∧ z'.2 ∈ Icc a'' b'' :=
    ⟨Ioo_subset_Icc_self h₂.mem₂₃.1, Ioo_subset_Icc_self h₂.mem₂₃.2⟩
  have ex : P₁ i x.1 = P₁ j x.2 := (h₁.eq_iff₁₂ x.1 hx.1 x.2 hx.2).2 rfl
  have ey : P₁ i y.1 = P₁ k y.2 := (h₁.eq_iff₁₃ y.1 hy.1 y.2 hy.2).2 rfl
  have ez : P₁ j z.1 = P₁ k z.2 := (h₁.eq_iff₂₃ z.1 hz.1 z.2 hz.2).2 rfl
  have ex' : P₂ i x'.1 = P₂ j x'.2 := (h₂.eq_iff₁₂ x'.1 hx'.1 x'.2 hx'.2).2 rfl
  have ey' : P₂ i y'.1 = P₂ k y'.2 := (h₂.eq_iff₁₃ y'.1 hy'.1 y'.2 hy'.2).2 rfl
  have ez' : P₂ j z'.1 = P₂ k z'.2 := (h₂.eq_iff₂₃ z'.1 hz'.1 z'.2 hz'.2).2 rfl
  refine ⟨e₁, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h.isDiscChart,
    fun l u h1 h2 h3 => h.off fun hO => hO.elim h1 fun hO => hO.elim h2 h3,
    h.isTriangle_left h₁ (fun u hu v hv => (hh₁₂ u hu v hv).1)
      (fun u hu v hv => (hh₁₃ u hu v hv).1) (fun u hu v hv => (hh₂₃ u hu v hv).1),
    h.symm.isTriangle_left h₂ (fun u hu v hv => (hh₁₂ u hu v hv).2)
      (fun u hu v hv => (hh₁₃ u hu v hv).2) (fun u hu v hv => (hh₂₃ u hu v hv).2),
    o₁, o₂, o₃, ?_, ?_, ?_⟩
  · unfold MarkedDiagram.SameSigns
    rw [h.isAhead_iff_left (hO₁ _ h₁.mem₁₂.1) (hO₂ _ h₁.mem₁₂.2) ex (hh₁₂ _ hx.1 _ hx.2).1,
      h.isAhead_iff_right (hO₁ _ h₂.mem₁₂.1) (hO₂ _ h₂.mem₁₂.2) ex' (hh₁₂ _ hx'.1 _ hx'.2).2]
    exact d₁₂
  · unfold MarkedDiagram.SameSigns
    rw [h.isAhead_iff_left (hO₁ _ h₁.mem₁₃.1) (hO₃ _ h₁.mem₁₃.2) ey (hh₁₃ _ hy.1 _ hy.2).1,
      h.isAhead_iff_right (hO₁ _ h₂.mem₁₃.1) (hO₃ _ h₂.mem₁₃.2) ey' (hh₁₃ _ hy'.1 _ hy'.2).2]
    exact d₁₃
  · unfold MarkedDiagram.SameSigns
    rw [h.isAhead_iff_left (hO₂ _ h₁.mem₂₃.1) (hO₃ _ h₁.mem₂₃.2) ez (hh₂₃ _ hz.1 _ hz.2).1,
      h.isAhead_iff_right (hO₂ _ h₂.mem₂₃.1) (hO₃ _ h₂.mem₂₃.2) ez' (hh₂₃ _ hz'.1 _ hz'.2).2]
    exact d₂₃

end Skein.Fibred
