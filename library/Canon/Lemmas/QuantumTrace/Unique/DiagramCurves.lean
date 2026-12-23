/-
The curves of a diagram under the cores of a tangle of a one-face surface: the cores of the
rectangles are extended beyond their ends by collar windows.
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.QuantumTrace.Unique.GluedChain
import Canon.Lemmas.QuantumTrace.Unique.VerticalReading
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Canon.Lemmas.Analysis.CurveExtend

/-!
# The curves of a diagram under the cores of a tangle

Let the cores of a parametrisation of a tangle of a triangulated surface lie over curves of
barycentric coordinates of one face: closed curves for the annuli, and for the rectangles
curves which are known on `[0, 1]` only.  If near each of its two ends the core of a rectangle
lies over a curve of the whole line which runs on a collar line, these curves extend to the
curves of a diagram: regular closed curves (`Skein.IsFaceLoop`) and regular strands
(`Skein.IsFaceStrand`), collared at their ends, with smooth heights.

## Main statements

* `Skein.exists_diagramCurves_of_baryCore`: the cores of a tangle which lie over regular curves
  of barycentric coordinates, with collar windows at the ends of the rectangles, lie over
  closed curves and collared strands of a diagram, with smooth heights.
* `Skein.exists_diagramCurves_of_vertical`: the cores of a tangle of vertical bands of a smooth
  surface with one face, with collar windows at the ends of the rectangles, lie over closed
  curves and collared strands of a diagram.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Skein

open KRel Surface CurveExtend

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E}

/-- **The curves under the cores of a tangle.**  Let the cores of the annuli `c' i` and of the
rectangles `a' j` of a tangle of a surface with one face lie over curves `P k` of barycentric
coordinates of the face `f₀`: those of the annuli smooth, regular and in the open triangle,
those of the rectangles smooth on `[0, 1]`, regular on `(0, 1)` and on a side of the triangle
exactly at the times `0` and `1`; let the heights of the cores be smooth; and let the core of
every rectangle, near each of its two ends, lie over a smooth curve `ξ` of barycentric
coordinates which runs on a collar line at constant speed, with a smooth height `ζ`.  Then the
cores of the annuli lie over regular closed curves of the open triangle and the cores of the
rectangles over regular strands of the face, collared at their ends, with smooth heights. -/
theorem exists_diagramCurves_of_baryCore [Subsingleton F]
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f₀ : F) {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a')
    {P : Fin n' ⊕ Fin m' → ℝ → Fin 3 → ℝ}
    (hcore : ∀ k, ∀ s ∈ coreDom (n := n') (m := m') k, P k s ∈ Surface.idealTriangle ∧
      (core c' a' k s).1 = lam.arcCurve f₀ (P k) s)
    (hloop : ∀ i l, ContDiff ℝ ∞ fun s => P (Sum.inl i) s l)
    (hpos : ∀ i s l, 0 < P (Sum.inl i) s l)
    (hloopd : ∀ i s, ∃ l, deriv (fun s => P (Sum.inl i) s l) s ≠ 0)
    (hloopη : ∀ i, ContDiff ℝ ∞ fun s => (c' i (s, 0)).2)
    (harc : ∀ j l, ContDiffOn ℝ ∞ (fun s => P (Sum.inr j) s l) (Icc 0 1))
    (harcd : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ l, deriv (fun s => P (Sum.inr j) s l) s ≠ 0)
    (hzero : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (∃ l, P (Sum.inr j) s l = 0) ↔ s = 0 ∨ s = 1)
    (harcη : ∀ j, ContDiffOn ℝ ∞ (fun s => (a' j (s, 0)).2) (Icc 0 1))
    (hend : ∀ (j : Fin m') (b : Bool), ∃ (ξ : ℝ → Fin 3 → ℝ) (ζ : ℝ → ℝ) (k : Fin 3)
      (t c δ : ℝ), (∀ l, ContDiff ℝ ∞ fun s => ξ s l) ∧ (∀ s, ξ s 0 + ξ s 1 + ξ s 2 = 1) ∧
        ContDiff ℝ ∞ ζ ∧ 0 < c ∧ 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
          ξ s = Surface.collarPoint k t (c * |s - endParam b|) ∧
          ξ s ∈ Surface.idealTriangle ∧ a' j (s, 0) = (lam.arcCurve f₀ ξ s, ζ s)) :
    ∃ (y₁ : Fin n' → ℝ → Fin 3 → ℝ) (x₁ : Fin m' → ℝ → Fin 3 → ℝ) (ηc₁ : Fin n' → ℝ → ℝ)
      (ηa₁ : Fin m' → ℝ → ℝ), (∀ i, IsFaceLoop (y₁ i)) ∧
      (∀ j, IsFaceStrand lam.side f₀ (x₁ j)) ∧
      (∀ (j : Fin m') (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
          x₁ j τ = Surface.collarPoint k t (c * |τ - endParam b|)) ∧
      (∀ i, ContDiff ℝ ∞ (ηc₁ i)) ∧ (∀ i τ, ηc₁ i (τ + 1) = ηc₁ i τ) ∧
      (∀ j, ContDiff ℝ ∞ (ηa₁ j)) ∧
      (∀ i s, c' i (s, 0) = (lam.arcCurve f₀ (y₁ i) s, ηc₁ i s)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a' j (s, 0) = (lam.arcCurve f₀ (x₁ j) s, ηa₁ j s) := by
  have hf₀ : ∀ f : F, Function.Injective (lam.side f) := fun f k k' hkk' =>
    (Prod.ext_iff.1 (hside (a₁ := (f, k)) (a₂ := (f, k')) hkk')).2
  have h0 : endParam false = 0 := rfl
  have h1 : endParam true = 1 := rfl
  -- the windows at the ends of the rectangles
  choose ξ ζ k t c δ hξ hξsum hζ hc hδ hwin using hend
  have hW : ∀ j b, ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ j b →
      P (Sum.inr j) s = ξ j b s ∧ (a' j (s, 0)).2 = ζ j b s := by
    intro j b s hs hle
    obtain ⟨-, hmem, heq⟩ := hwin j b s hs hle
    obtain ⟨hPmem, hPeq⟩ := hcore (Sum.inr j) s hs
    have h2 : lam.arcCurve f₀ (P (Sum.inr j)) s = lam.arcCurve f₀ (ξ j b) s := by
      rw [← hPeq]
      exact congrArg Prod.fst heq
    exact ⟨((lam.arcCurve_eq_arcCurve_iff_of_injective hside hPmem hmem).1 h2).2,
      congrArg Prod.snd heq⟩
  set δ' : Fin m' → ℝ := fun j => min (δ j false) (δ j true) with hδ'
  have hδ'pos : ∀ j, 0 < δ' j := fun j => lt_min (hδ j false) (hδ j true)
  have hW₀ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, s < 0 + δ' j →
      P (Sum.inr j) s = ξ j false s ∧ (a' j (s, 0)).2 = ζ j false s := by
    intro j s hs hlt
    refine hW j false s hs ?_
    rw [h0, sub_zero, abs_of_nonneg hs.1]
    linarith [min_le_left (δ j false) (δ j true)]
  have hW₁ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 1 - δ' j < s →
      P (Sum.inr j) s = ξ j true s ∧ (a' j (s, 0)).2 = ζ j true s := by
    intro j s hs hlt
    refine hW j true s hs ?_
    rw [h1, abs_of_nonpos (by linarith [hs.2])]
    linarith [min_le_right (δ j false) (δ j true)]
  -- the strands and their heights
  set x₁ : Fin m' → ℝ → Fin 3 → ℝ := fun j =>
    extend (P (Sum.inr j)) (ξ j false) (ξ j true) 0 1 with hx₁
  set ηa₁ : Fin m' → ℝ → ℝ := fun j =>
    extend (fun s => (a' j (s, 0)).2) (ζ j false) (ζ j true) 0 1 with hηa₁
  have hx₁mem : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, x₁ j s = P (Sum.inr j) s :=
    fun j s hs => extend_of_mem_Icc _ _ _ hs
  have hx₁l : ∀ j (l : Fin 3), (fun τ => x₁ j τ l) = extend (fun s => P (Sum.inr j) s l)
      (fun s => ξ j false s l) (fun s => ξ j true s l) 0 1 := by
    intro j l
    funext τ
    exact apply_extend (fun z : Fin 3 → ℝ => z l) _ _ _ 0 1 τ
  have hξd : ∀ j b (l : Fin 3) (s : ℝ), DifferentiableAt ℝ (fun s => ξ j b s l) s :=
    fun j b l s => ((hξ j b l).differentiable (by simp)).differentiableAt
  refine ⟨fun i => P (Sum.inl i), x₁, fun i s => (c' i (s, 0)).2, ηa₁,
    fun i => ⟨hloop i, ?_, hpos i, ?_, hloopd i⟩, fun j => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    hloopη, ?_, ?_, ?_, ?_⟩
  · exact fun τ => idealTriangle_sum_three (hcore (Sum.inl i) τ (mem_univ τ)).1
  · -- the period of a closed curve
    intro τ
    obtain ⟨hm₁, he₁⟩ := hcore (Sum.inl i) (τ + 1) (mem_univ _)
    obtain ⟨hm₀, he₀⟩ := hcore (Sum.inl i) τ (mem_univ _)
    have h2 : lam.arcCurve f₀ (P (Sum.inl i)) (τ + 1) = lam.arcCurve f₀ (P (Sum.inl i)) τ := by
      rw [← he₁, ← he₀]
      exact congrArg Prod.fst (hp'.1.1.2.1 i τ 0)
    exact ((lam.arcCurve_eq_arcCurve_iff_of_injective hside hm₁ hm₀).1 h2).2
  · -- the strands are smooth
    intro l
    rw [hx₁l j l]
    exact contDiff_extend (harc j l) (hξ j false l) (hξ j true l) zero_lt_one (hδ'pos j)
      (fun s hs hlt => congrFun (hW₀ j s hs hlt).1 l)
      (fun s hs hlt => congrFun (hW₁ j s hs hlt).1 l)
  · intro τ
    show extend (P (Sum.inr j)) (ξ j false) (ξ j true) 0 1 τ 0 +
      extend (P (Sum.inr j)) (ξ j false) (ξ j true) 0 1 τ 1 +
      extend (P (Sum.inr j)) (ξ j false) (ξ j true) 0 1 τ 2 = 1
    unfold extend
    split_ifs with hτ0 hτ1
    · exact hξsum j false τ
    · exact hξsum j true τ
    · exact idealTriangle_sum_three (hcore (Sum.inr j) τ ⟨not_lt.1 hτ0, not_lt.1 hτ1⟩).1
  · intro τ hτ
    rw [hx₁mem j τ hτ]
    exact (hcore (Sum.inr j) τ hτ).1
  · -- the velocity of a strand: at the ends it is that of the collar lines
    intro τ hτ
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · refine ⟨k j false + 2, ?_⟩
      have hlt : (0 : ℝ) < min (δ j false) 1 := lt_min (hδ j false) zero_lt_one
      have heq : EqOn (fun s => ξ j false s (k j false + 2)) (fun s => c j false * s)
          (Icc 0 (min (δ j false) 1)) := by
        intro s hs
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
        have hle : |s - endParam false| ≤ δ j false := by
          rw [h0, sub_zero, abs_of_nonneg hs.1]
          exact hs.2.trans (min_le_left _ _)
        show ξ j false s (k j false + 2) = c j false * s
        rw [(hwin j false s hs1 hle).1, collarPoint_add_two, h0, sub_zero, abs_of_nonneg hs.1]
      have hd : deriv (fun s : ℝ => c j false * s) 0 = c j false := by
        simp
      rw [hx₁l j, deriv_extend_left (fun s hs hlt => congrFun (hW₀ j s hs hlt).1 _)
        (by linarith [hδ'pos j]) zero_lt_one,
        deriv_eq_of_eqOn_Icc (hξd j false _ 0) (by fun_prop) hlt (left_mem_Icc.2 hlt.le) heq, hd]
      exact (hc j false).ne'
    rcases hτ.2.eq_or_lt with rfl | hτ1
    · refine ⟨k j true + 2, ?_⟩
      have hlt : max (1 - δ j true) 0 < (1 : ℝ) :=
        max_lt (by linarith [hδ j true]) zero_lt_one
      have heq : EqOn (fun s => ξ j true s (k j true + 2)) (fun s => c j true * (1 - s))
          (Icc (max (1 - δ j true) 0) 1) := by
        intro s hs
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hs.1, hs.2⟩
        have habs : |s - endParam true| = 1 - s := by
          rw [h1, abs_of_nonpos (by linarith [hs.2])]
          ring
        have hle : |s - endParam true| ≤ δ j true := by
          rw [habs]
          linarith [(le_max_left (1 - δ j true) 0).trans hs.1]
        show ξ j true s (k j true + 2) = c j true * (1 - s)
        rw [(hwin j true s hs1 hle).1, collarPoint_add_two, habs]
      have hd : deriv (fun s : ℝ => c j true * (1 - s)) 1 = -c j true := by
        simp
      rw [hx₁l j, deriv_extend_right (fun s hs hlt => congrFun (hW₁ j s hs hlt).1 _)
        (by linarith [hδ'pos j]) zero_lt_one,
        deriv_eq_of_eqOn_Icc (hξd j true _ 1) (by fun_prop) hlt (right_mem_Icc.2 hlt.le) heq, hd]
      exact neg_ne_zero.2 (hc j true).ne'
    · obtain ⟨l, hl⟩ := harcd j τ ⟨hτ0, hτ1⟩
      refine ⟨l, ?_⟩
      rw [hx₁l j l, deriv_extend_of_mem_Ioo _ _ _ ⟨hτ0, hτ1⟩]
      exact hl
  · intro τ hτ
    rw [hx₁mem j τ hτ]
    exact hzero j τ hτ
  · exact fun l _ => isBoundarySide_of_injective hf₀ f₀ l
  · exact fun l _ => isBoundarySide_of_injective hf₀ f₀ l
  · -- the collars
    intro j b
    refine ⟨k j b, t j b, c j b, δ j b, hc j b, hδ j b, fun τ hτ hle => ?_⟩
    rw [hx₁mem j τ hτ, (hW j b τ hτ hle).1]
    exact (hwin j b τ hτ hle).1
  · intro i τ
    show (c' i (τ + 1, 0)).2 = (c' i (τ, 0)).2
    rw [hp'.1.1.2.1 i τ 0]
  · intro j
    exact contDiff_extend (harcη j) (hζ j false) (hζ j true) zero_lt_one (hδ'pos j)
      (fun s hs hlt => (hW₀ j s hs hlt).2) (fun s hs hlt => (hW₁ j s hs hlt).2)
  · intro i s
    exact Prod.ext (hcore (Sum.inl i) s (mem_univ s)).2 rfl
  · intro j s hs
    obtain ⟨hPmem, hPeq⟩ := hcore (Sum.inr j) s hs
    have h2 : x₁ j s ∈ idealTriangle := by
      rw [hx₁mem j s hs]
      exact hPmem
    have h3 : ηa₁ j s = (a' j (s, 0)).2 := extend_of_mem_Icc _ _ _ hs
    refine Prod.ext ?_ h3.symm
    exact hPeq.trans ((lam.arcCurve_eq_arcCurve_iff_of_injective hside hPmem h2).2
      ⟨rfl, (hx₁mem j s hs).symm⟩)

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {r : ℝ}

/-- **The curves of vertical bands.**  Let the bands of a tangle of a smooth triangulated
surface with one face and three boundary sides be vertical of half-width `r ≠ 0`, and let the
core of every rectangle, near each of its two ends, lie over a smooth curve `ξ` of barycentric
coordinates which runs on a collar line at constant speed, with a smooth height `ζ`.  Then the
cores of the annuli lie over regular closed curves of the open triangle and the cores of the
rectangles over regular strands of the face, collared at their ends, with smooth heights. -/
theorem exists_diagramCurves_of_vertical [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f₀ : F) {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (hr : r ≠ 0)
    (hv : ∀ k, ∀ s ∈ coreDom (n := n') (m := m') k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' k (s, t) = ((core c' a' k s).1, (core c' a' k s).2 + r * t))
    (hend : ∀ (j : Fin m') (b : Bool), ∃ (ξ : ℝ → Fin 3 → ℝ) (ζ : ℝ → ℝ) (k : Fin 3)
      (t c δ : ℝ), (∀ l, ContDiff ℝ ∞ fun s => ξ s l) ∧ (∀ s, ξ s 0 + ξ s 1 + ξ s 2 = 1) ∧
        ContDiff ℝ ∞ ζ ∧ 0 < c ∧ 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - endParam b| ≤ δ →
          ξ s = Surface.collarPoint k t (c * |s - endParam b|) ∧
          ξ s ∈ Surface.idealTriangle ∧ a' j (s, 0) = (lam.arcCurve f₀ ξ s, ζ s)) :
    ∃ (y₁ : Fin n' → ℝ → Fin 3 → ℝ) (x₁ : Fin m' → ℝ → Fin 3 → ℝ) (ηc₁ : Fin n' → ℝ → ℝ)
      (ηa₁ : Fin m' → ℝ → ℝ), (∀ i, IsFaceLoop (y₁ i)) ∧
      (∀ j, IsFaceStrand lam.side f₀ (x₁ j)) ∧
      (∀ (j : Fin m') (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
          x₁ j τ = Surface.collarPoint k t (c * |τ - endParam b|)) ∧
      (∀ i, ContDiff ℝ ∞ (ηc₁ i)) ∧ (∀ i τ, ηc₁ i (τ + 1) = ηc₁ i τ) ∧
      (∀ j, ContDiff ℝ ∞ (ηa₁ j)) ∧
      (∀ i s, c' i (s, 0) = (lam.arcCurve f₀ (y₁ i) s, ηc₁ i s)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a' j (s, 0) = (lam.arcCurve f₀ (x₁ j) s, ηa₁ j s) := by
  obtain ⟨P, hcore, hloop, hpos, hloopd, hloopη, harc, harcd, hzero, harcη⟩ :=
    exists_baryCore_of_vertical h hside f₀ hp' hr hv
  exact exists_diagramCurves_of_baryCore hside f₀ hp' hcore hloop hpos hloopd hloopη harc harcd
    hzero harcη hend

end Skein
