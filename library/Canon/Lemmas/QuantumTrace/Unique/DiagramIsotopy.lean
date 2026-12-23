/-
The stated tangle over a diagram depends, up to isotopy, only on the orders of the heights at
the crossings of the diagram and at its ends on the edges.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcIsotopy
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam

/-!
# Heights over a diagram with the same orders give isotopic tangles

Let `lam` be a smooth ideal triangulation of a surface all of whose edges are boundary edges, and
let the closed curves `y i` of the faces `g i` and the arcs `x j` of the faces `f j` form a
diagram (`Skein.IsTangleDiagram`).  Admissible heights `ηc`, `ηa` and a half-width `r`
(`Skein.IsDiagramParam`) turn the diagram into a stated tangle `Skein.faceDiagramTangle`.  This file
shows that its isotopy class depends on the heights only through the order in which they put the
two branches at each crossing and the ends on each edge.

Admissible heights differ by more than `2 r` at the two times of a crossing and at two different
ends on one edge, and heights with these two properties are admissible
(`Skein.IsTangleDiagram.isDiagramParam` and its converses).  So on the straight path between two
admissible systems with the same orders, the heights stay separated by more than twice the
half-width of the path, every member of the path is admissible, and the path is an isotopy.
This generalises `Skein.IsQuantumTrace.isotopicB_arcSystemTangle` from arc systems to diagrams.

## Main statements

* `Skein.IsDiagramParam.arcHeightPath`: the straight path between two admissible systems with
  the same orders consists of admissible systems.
* `Skein.isotopicB_faceDiagramTangle`: two such systems give isotopic stated tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ} {g : Fin n → F}
  {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- The height of a curve of a diagram on the straight paths between two systems of heights of
the closed curves and of the arcs. -/
theorem diagramHeight_arcHeightPath (ηc ηc' : Fin n → ℝ → ℝ) (ηa ηa' : Fin m → ℝ → ℝ) (u : ℝ)
    (k : Fin n ⊕ Fin m) (τ : ℝ) :
    diagramHeight (arcHeightPath ηc ηc' u) (arcHeightPath ηa ηa' u) k τ =
      (1 - u) * diagramHeight ηc ηa k τ + u * diagramHeight ηc' ηa' k τ := by
  cases k <;> rfl

/-- The heights and the half-widths on the straight path between two admissible systems over
one diagram, which order the two branches at every crossing in the same way and the ends on
every edge in the same way, are admissible at every time of `[0, 1]`. -/
theorem IsDiagramParam.arcHeightPath (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {ηc ηc' : Fin n → ℝ → ℝ} {ηa ηa' : Fin m → ℝ → ℝ}
    {r r' : ℝ} (hp : IsDiagramParam lam g y f x ηc ηa r)
    (hp' : IsDiagramParam lam g y f x ηc' ηa' r')
    (hcross : ∀ (k k' : Fin n ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom n m k →
      τ' ∈ diagramDom n m k' → (k, τ) ≠ (k', τ') → diagramFace g f k = diagramFace g f k' →
      diagramCurve y x k τ = diagramCurve y x k' τ' →
      (diagramHeight ηc ηa k τ < diagramHeight ηc ηa k' τ' ↔
        diagramHeight ηc' ηa' k τ < diagramHeight ηc' ηa' k' τ'))
    (hord : ∀ (p q : Fin m × Bool) (e : E), EndOn lam f x p e → EndOn lam f x q e →
      (arcEndHeight ηa p < arcEndHeight ηa q ↔ arcEndHeight ηa' p < arcEndHeight ηa' q))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsDiagramParam lam g y f x (Skein.arcHeightPath ηc ηc' u) (Skein.arcHeightPath ηa ηa' u)
      ((1 - u) * r + u * r') := by
  have hr : 0 < (1 - u) * r + u * r' := by
    obtain ⟨hu0, hu1⟩ := hu
    rcases hu0.eq_or_lt with rfl | hu0'
    · simpa using hp.2.2.2.1
    · have := mul_nonneg (sub_nonneg.2 hu1) hp.2.2.2.1.le
      have := mul_pos hu0' hp'.2.2.2.1
      linarith
  refine hd.isDiagramParam h hside (fun i => ?_) (fun i τ => ?_) (fun j => ?_) hr
    (fun k k' τ τ' hτ hτ' hne hf hx => ?_) fun p q e hpq hpe hqe => ?_
  · exact (contDiff_const.mul (hp.1 i)).add (contDiff_const.mul (hp'.1 i))
  · simp only [Skein.arcHeightPath, hp.2.1 i τ, hp'.2.1 i τ]
  · exact (contDiff_const.mul (hp.2.2.1 j)).add (contDiff_const.mul (hp'.2.2.1 j))
  · have e1 : diagramHeight (Skein.arcHeightPath ηc ηc' u) (Skein.arcHeightPath ηa ηa' u) k τ -
        diagramHeight (Skein.arcHeightPath ηc ηc' u) (Skein.arcHeightPath ηa ηa' u) k' τ' =
        (1 - u) * (diagramHeight ηc ηa k τ - diagramHeight ηc ηa k' τ') +
          u * (diagramHeight ηc' ηa' k τ - diagramHeight ηc' ηa' k' τ') := by
      rw [diagramHeight_arcHeightPath, diagramHeight_arcHeightPath]
      ring
    rw [e1]
    refine two_mul_lt_abs_combo hu
      (hp.two_mul_lt_abs_diagramHeight_sub hτ hτ' hne hf hx)
      (hp'.two_mul_lt_abs_diagramHeight_sub hτ hτ' hne hf hx) ?_
    rw [sub_neg, sub_neg]
    exact hcross k k' τ τ' hτ hτ' hne hf hx
  · have e1 : arcEndHeight (Skein.arcHeightPath ηa ηa' u) p -
        arcEndHeight (Skein.arcHeightPath ηa ηa' u) q =
        (1 - u) * (arcEndHeight ηa p - arcEndHeight ηa q) +
          u * (arcEndHeight ηa' p - arcEndHeight ηa' q) := by
      rw [arcEndHeight_arcHeightPath, arcEndHeight_arcHeightPath]
      ring
    rw [e1]
    refine two_mul_lt_abs_combo hu (hp.two_mul_lt_abs_arcEndHeight_sub hside hd hpq hpe hqe)
      (hp'.two_mul_lt_abs_arcEndHeight_sub hside hd hpq hpe hqe) ?_
    rw [sub_neg, sub_neg]
    exact hord p q e hpe hqe

/-- **Diagram tangles with the same orders of heights are isotopic.**  Two admissible systems
of heights and half-widths over one diagram which order the two branches at every crossing in
the same way, and the ends on every edge in the same way, give isotopic stated tangles: the
straight path between them consists of admissible systems. -/
theorem isotopicB_faceDiagramTangle (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {ηc ηc' : Fin n → ℝ → ℝ} {ηa ηa' : Fin m → ℝ → ℝ}
    {r r' : ℝ} (hp : IsDiagramParam lam g y f x ηc ηa r)
    (hp' : IsDiagramParam lam g y f x ηc' ηa' r')
    (hcross : ∀ (k k' : Fin n ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom n m k →
      τ' ∈ diagramDom n m k' → (k, τ) ≠ (k', τ') → diagramFace g f k = diagramFace g f k' →
      diagramCurve y x k τ = diagramCurve y x k' τ' →
      (diagramHeight ηc ηa k τ < diagramHeight ηc ηa k' τ' ↔
        diagramHeight ηc' ηa' k τ < diagramHeight ηc' ηa' k' τ'))
    (hord : ∀ (p q : Fin m × Bool) (e : E), EndOn lam f x p e → EndOn lam f x q e →
      (arcEndHeight ηa p < arcEndHeight ηa q ↔ arcEndHeight ηa' p < arcEndHeight ηa' q))
    (σ : Fin m → Bool → ℤˣ) :
    (faceDiagramTangle hp σ).IsotopicB (faceDiagramTangle hp' σ) := by
  have hc0 : loopBands lam g y (arcHeightPath ηc ηc' 0) ((1 - 0) * r + 0 * r') =
      loopBands lam g y ηc r := by
    simp
  have hc1 : loopBands lam g y (arcHeightPath ηc ηc' 1) ((1 - 1) * r + 1 * r') =
      loopBands lam g y ηc' r' := by
    simp
  have ha0 : arcBands lam f x (arcHeightPath ηa ηa' 0) ((1 - 0) * r + 0 * r') =
      arcBands lam f x ηa r := by
    simp
  have ha1 : arcBands lam f x (arcHeightPath ηa ηa' 1) ((1 - 1) * r + 1 * r') =
      arcBands lam f x ηa' r' := by
    simp
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) := contDiff_fst.comp contDiff_snd
  have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) := contDiff_snd.comp contDiff_snd
  have hsnd : ∀ {η η' : ℝ → ℝ}, ContDiff ℝ ∞ η → ContDiff ℝ ∞ η' →
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (1 - q.1) * η q.2.1 + q.1 * η' q.2.1 + ((1 - q.1) * r + q.1 * r') * q.2.2) :=
    fun hη hη' => (((contDiff_const.sub contDiff_fst).mul (hη.comp c1)).add
      (contDiff_fst.mul (hη'.comp c1))).add
      ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).mul c2)
  refine ⟨n, m, fun u => loopBands lam g y (arcHeightPath ηc ηc' u) ((1 - u) * r + u * r'),
    fun u => arcBands lam f x (arcHeightPath ηa ηa' u) ((1 - u) * r + u * r'), σ,
    ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => (hp.arcHeightPath h hside hd hp' hcross hord hu).2.2.2.2, ?_, ?_⟩
  · have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => (loopBands lam g y ηc r i p).1) :=
      contMDiff_fst.comp (hp.2.2.2.2.1.1.1 i)
    exact (hfst.comp contDiff_snd.contMDiff).prodMk (hsnd (hp.1 i) (hp'.1 i)).contMDiff
  · have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => (arcBands lam f x ηa r j p).1)
        bandRect := contMDiff_fst.comp_contMDiffOn (hp.2.2.2.2.1.2.1 j)
    exact (hfst.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2).prodMk
      (hsnd (hp.2.2.1 j) (hp'.2.2.1 j)).contMDiff.contMDiffOn
  · change (faceDiagramTangle hp σ).1 =
      (bandSystemSet (loopBands lam g y (arcHeightPath ηc ηc' 0) ((1 - 0) * r + 0 * r'))
        (arcBands lam f x (arcHeightPath ηa ηa' 0) ((1 - 0) * r + 0 * r')),
      bandEnds (arcBands lam f x (arcHeightPath ηa ηa' 0) ((1 - 0) * r + 0 * r')) σ)
    rw [hc0, ha0]
    rfl
  · change (faceDiagramTangle hp' σ).1 =
      (bandSystemSet (loopBands lam g y (arcHeightPath ηc ηc' 1) ((1 - 1) * r + 1 * r'))
        (arcBands lam f x (arcHeightPath ηa ηa' 1) ((1 - 1) * r + 1 * r')),
      bandEnds (arcBands lam f x (arcHeightPath ηa ηa' 1) ((1 - 1) * r + 1 * r')) σ)
    rw [hc1, ha1]
    rfl

end Skein
