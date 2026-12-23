/-
Bands, their cores and paths across them.
-/
import Canon.Lemmas.Surface.PlanarMatching.Punctures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.Ring.Periodic

/-!
# Bands, their cores and paths across them
-/

section
open Function
open scoped Manifold ContDiff

namespace PlanarMatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An annular band: an embedded annulus in a surface. The map of the plane is smooth, has period
one in the first variable, is injective modulo the period and has bijective differentials.

-/
structure IsAnnularBand (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (e : ℝ × ℝ → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e
  /-- The first variable has period one. -/
  periodic : ∀ x s, e (x + 1, s) = e (x, s)
  /-- The map is injective modulo the period. -/
  injective_mod : ∀ p q, e p = e q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m
  /-- The differentials are bijective. -/
  bijective_mfderiv : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e q)

end PlanarMatching

end

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace PlanarMatching

/-- The sign of a side of a band. -/
def coreSide (b : Bool) : ℝ := bif b then 1 else -1

/-- The sign of a side is not zero. -/
lemma coreSide_ne_zero (b : Bool) : coreSide b ≠ 0 := by cases b <;> simp [coreSide]

/-- The complement of the cores of the bands. -/
def coreCompl {ι X : Type*} (e : ι → ℝ × ℝ → X) : Set X :=
  {y | ∀ i t, e i (t, 0) ≠ y}

/-- A point of a band off its axis is off all cores. -/
lemma apply_mem_coreCompl {ι M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ι → ℝ × ℝ → M}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (i : ι) {q : ℝ × ℝ} (hq : q.2 ≠ 0) : e i q ∈ coreCompl e := fun j t h => by
  obtain rfl : j = i := by_contra fun hji => disjoint_left.1 (hd hji) ⟨_, h⟩ ⟨q, rfl⟩
  exact hq ((he j).injective_mod _ _ h).1.symm

/-- The complement of finitely many cores is open. -/
lemma isOpen_coreCompl {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {e : ι → ℝ × ℝ → M}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) : IsOpen (coreCompl e) := by
  have h : coreCompl e = (⋃ i, range fun t => e i (t, 0))ᶜ := by
    ext y
    simp only [coreCompl, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_range, not_exists]
  rw [h]
  refine (isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_).isOpen_compl
  have hp : Function.Periodic (fun t => e i (t, 0)) 1 := fun t => (he i).periodic t 0
  rw [← hp.image_Icc one_pos 0]
  exact isCompact_Icc.image ((he i).contMDiff.continuous.comp (Continuous.prodMk_left 0))

end PlanarMatching

end

noncomputable section

open Set
open scoped unitInterval Manifold
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)

/-- The loop once round a band at height `u`. -/
def bandEdge (u : ℝ) : Path (b (0, u)) (b (0, u)) where
  toFun t := b ((t : ℝ), u)
  continuous_toFun := hb.contMDiff.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  source' := by simp
  target' := by simpa using hb.periodic 0 u

/-- The straight path across a band at angle zero. -/
def bandSeg (u v : ℝ) : Path (b (0, u)) (b (0, v)) where
  toFun t := b (0, AffineMap.lineMap u v (t : ℝ))
  continuous_toFun := hb.contMDiff.continuous.comp
    (continuous_const.prodMk (AffineMap.lineMap_continuous.comp continuous_subtype_val))
  source' := by simp
  target' := by simp

/-- Edges are carried to each other along the straight paths across the band. -/
theorem bandEdge_trans_bandSeg (u v : ℝ) :
    (mk (bandEdge hb u)).trans (mk (bandSeg hb u v)) =
      (mk (bandSeg hb u v)).trans (mk (bandEdge hb v)) := by
  let F : C(ℝ × ℝ, M) := ⟨fun q => b (q.1, AffineMap.lineMap u v q.2),
    hb.contMDiff.continuous.comp
      (continuous_fst.prodMk (AffineMap.lineMap_continuous.comp continuous_snd))⟩
  refine AxisPunctures.square_trans F (by simp [F]) ?_ ?_ (by simp [F]) _ _ _ _
    (fun t => by simp [F, bandEdge]) (fun t => ?_) (fun t => rfl)
    (fun t => by simp [F, bandEdge])
  · simpa [F] using hb.periodic 0 u
  · simpa [F] using hb.periodic 0 v
  · simpa [F, bandSeg] using (hb.periodic 0 (AffineMap.lineMap u v (t : ℝ))).symm

end PlanarMatching

end
