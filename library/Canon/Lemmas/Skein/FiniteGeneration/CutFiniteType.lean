/-
The skein algebra of a surface with a cut system is finitely generated.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapSetup
import Canon.Lemmas.Skein.FiniteGeneration.StripSwap
import Canon.Lemmas.Skein.FiniteGeneration.CrossingWord

/-!
# Finite generation of the skein algebra of a surface with a cut system

Let `cs` be a cut system of the oriented surface `F`: finitely many cells and edges, the images
of plane charts, which cover the interior of `F`.  The Kauffman bracket skein algebra of `F` is
spanned by the classes of the framed links whose cores are in general position with respect to
`cs`, and the number of points of the cores over the edges is the complexity of an induction
(`Skein.CutSystem.finiteType_of_forall`) with two geometric inputs:

* a closed curve which crosses some edge twice in the same direction is, by the strip swap
  (`Skein.StripSwap.Strip.exists_isSwapOf`), a product of two core systems plus a third, all
  with fewer points over the edges (`Skein.CutSystem.IsGood.exists_complexity_lt`);
* the closed curves without crossings which have at most `2 |Edge|` points over the edges are
  given by finitely many crossing words, hence span a finitely generated submodule
  (`Skein.CutSystem.exists_finite_forall_coreSpan_le`).

## Main results

* `Skein.CutSystem.IsGood.exists_complexity_lt`: the swap step of the induction.
* `Skein.SkeinAlgebra.finiteType_of_cutSystem`: the skein algebra of an oriented surface with a
  cut system is finitely generated.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

namespace CutSystem

variable {cs : CutSystem I F} {o : Manifold.Orientation I F}

/-- **The swap step of the induction.**  Let `K` be a closed core curve of the thickened surface
in general position with respect to a cut system, with shadow without crossings, which crosses
an edge at two different points in the same direction.  Then the span of the classes of the
framed links with the core `K` lies in the product of the spans of two core systems in general
position plus the span of a third, all three with fewer points over the edges than `K`. -/
theorem IsGood.exists_complexity_lt [T2Space F]
    (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R] (A : Rˣ) {K : Fin 1 → ℝ → F × ℝ}
    (hK : cs.IsGood o K) (hcr : crossingSet Prod.fst K = ∅) {a : cs.Edge} {s₁ s₂ : ℝ}
    (h12 : ¬ ∃ k : ℤ, s₂ = s₁ + k) (h₁ : (K 0 s₁).1 ∈ cs.edgeSet a)
    (h₂ : (K 0 s₂).1 ∈ cs.edgeSet a)
    (hdir : 0 < deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₁ *
      deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₂) :
    ∃ (n₁ : ℕ) (K₁ : Fin n₁ → ℝ → F × ℝ) (n₂ : ℕ) (K₂ : Fin n₂ → ℝ → F × ℝ) (n₃ : ℕ)
      (K₃ : Fin n₃ → ℝ → F × ℝ), cs.IsGood o K₁ ∧ cs.IsGood o K₂ ∧ cs.IsGood o K₃ ∧
      cs.complexity K₁ < cs.complexity K ∧ cs.complexity K₂ < cs.complexity K ∧
      cs.complexity K₃ < cs.complexity K ∧
      coreSpan (thickenedOrientation o) R A K ≤
        coreSpan (thickenedOrientation o) R A K₁ * coreSpan (thickenedOrientation o) R A K₂ ⊔
          coreSpan (thickenedOrientation o) R A K₃ := by
  obtain ⟨K', e, d, m, h, sa, sb, σ, hS, hrange, haxis, h0, h1, hother, hends, hσ, hcoord⟩ :=
    hK.exists_swapStrip hE hcr h12 h₁ h₂ hdir
  obtain ⟨hK', hhits, hspan⟩ := hK.of_range_eq hS.core hS.regular hS.simple hrange R A
  obtain ⟨K₁, K₂, n₃, K₃, hle, hs₁, hs₂, hs₃⟩ := hS.exists_isSwapOf hE R A
  have hrect : StripSwap.rect e d ⊆ e.source := by
    rintro _ ⟨v, -, rfl⟩
    exact e.map_target (by rw [hS.chart.target_eq]; exact mem_univ v)
  have hgood : ∀ {n : ℕ} {c : Fin n → ℝ → F × ℝ},
      StripSwap.IsSwapOf (thickenedOrientation o) K' e d c →
      cs.IsGood o c ∧ cs.complexity c < cs.complexity K := by
    intro n c hc
    refine ⟨hK'.of_isSwapOf hc hS.chart.target_eq haxis hother hends hσ e.open_source hrect
      hcoord, ?_⟩
    have h3 := complexity_lt_of_isSwapOf (hK'.finite_hits hE) hc haxis h0 h1
    have h4 : cs.complexity (fun _ : Fin 1 => K') = cs.complexity K := congrArg Set.ncard hhits
    rwa [h4] at h3
  exact ⟨1, K₁, 1, K₂, n₃, K₃, (hgood hs₁).1, (hgood hs₂).1, (hgood hs₃).1, (hgood hs₁).2,
    (hgood hs₂).2, (hgood hs₃).2, hspan ▸ hle⟩

end CutSystem

/-- **The skein algebra of a surface with a cut system is finitely generated.**  Let `F` be an
oriented surface which has a cut system: finitely many cells and edges, the images of plane
charts, covering its interior.  Then for every commutative ring `R` and every unit `A` of `R`
the Kauffman bracket skein algebra of `F` over `R` at `A` is finitely generated as an
`R`-algebra. -/
theorem SkeinAlgebra.finiteType_of_cutSystem [T2Space F] (hE : Module.finrank ℝ E = 2)
    (cs : CutSystem I F) (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Algebra.FiniteType R (SkeinAlgebra o R A) :=
  cs.finiteType_of_forall hE o R A
    (cs.exists_finite_forall_coreSpan_le hE o R A (2 * Nat.card cs.Edge))
    fun _ hK hcr _ _ _ h12 h₁ h₂ hdir =>
      hK.exists_complexity_lt hE R A hcr h12 h₁ h₂ hdir

end Skein
