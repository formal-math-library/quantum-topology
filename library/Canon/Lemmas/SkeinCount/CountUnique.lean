/-
The skein-valued count of an adequate scheme exists and is unique.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.SkeinCount.BoundaryLink
import Canon.Lemmas.SkeinCount.Path.Types

/-!
# The count of an adequate scheme

## Main results

* `SkeinsOnBranes.PerturbationScheme.IsSkeinCount.unique`: there is at most one count.
* `SkeinsOnBranes.PerturbationScheme.IsAdequate.existsUnique_isSkeinCount`: an adequate scheme has
  exactly one count at each regular parameter at which the numbers of components are bounded.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B.toBraneFamily A} {P : Set S.Param} {w : S.IntegralWeights} {l : S.Param}

/-- **The count is unique**: it does not depend on the bands that frame the boundaries. -/
theorem IsSkeinCount.unique [T2Space M] {x y : CompletedSkein B.orientation}
    (hx : S.IsSkeinCount P w l x) (hy : S.IsSkeinCount P w l y) : x = y := by
  obtain ⟨-, -, -, f, ⟨L, hL, hf⟩, rfl⟩ := hx
  obtain ⟨-, -, -, g, ⟨L', hL', hg⟩, rfl⟩ := hy
  refine congrArg _ (SeriesSpace.ext fun n => ?_)
  rw [hf, hg]
  refine finsum_mem_congr rfl fun c hc => ?_
  obtain ⟨k, b, hb, h, h'⟩ := hL c hc.1
  obtain ⟨k', b', hb', h1, h1'⟩ := hL' c hc.1
  rw [h', h1', h.linkClass_eq h1]

/-- **An adequate scheme has one count at each regular parameter** at which the numbers of
components of the maps are bounded. -/
theorem IsAdequate.existsUnique_isSkeinCount [T2Space X] [BoundarylessManifold IM M]
    (hS : S.IsAdequate P w) (hl : l ∈ P) {N : ℕ}
    (hN : ∀ c ∈ S.moduli l, Nat.card (ConnectedComponents (S.curve c).carrier) ≤ N) :
    ∃! x, S.IsSkeinCount P w l x := by
  have : T2Space M := (B.isLagrangian 0).1.isEmbedding.t2Space
  have hfin (n : ℤ) : {c ∈ S.moduli l | n ≤ (S.curve c).smoothedEuler}.Finite := by
    refine (((Set.finite_Icc n (2 * N)).prod (finite_Iic (3 * (2 * (N : ℤ) - n)).toNat)).biUnion
      fun p _ => (hS.isCompact l hl p).finite ((hS.isDiscrete l hl).mono fun c hc => hc.1)).subset
        fun c hc => ?_
    exact mem_biUnion ((S.curve c).topologicalType_mem hc.2 (hN c hc.1)) ⟨hc.1, rfl⟩
  have hreg : ∀ c ∈ S.moduli l, ∃ L, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : Skein.IsBandFamily IM b), (S.curve c).IsBoundaryBand B.toBraneFamily (S.time l) b ∧
        L = Skein.OrientedLinkClass.mk b hb := fun c hc => by
    obtain ⟨h1, h2⟩ := hS.isEmbedded l hl c hc
    obtain ⟨n, b, hb⟩ := h2.exists_isBoundaryBand h1
    exact ⟨_, n, b, hb.1, hb, rfl⟩
  have : Nonempty (Skein.OrientedLinkClass IM M) := ⟨.mk (fun i => i.elim0) (.of_fin_zero _)⟩
  choose! link hlink using hreg
  let f : ℤ → Skein.OrientedLinkClass IM M →₀ AddMonoidAlgebra ℤ (ConnectedComponents M →₀ ℤ) :=
    fun n => ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n}, Finsupp.single (link c)
      (AddMonoidAlgebra.single ((S.curve c).linkingNumber B (S.time l)) (w l c))
  have hf : f ∈ seriesSubgroup IM M :=
    ⟨-(2 * N), fun n hn => finsum_mem_eq_zero_of_forall_eq_zero fun c hc => by
      have h : (S.curve c).smoothedEuler ≤ 2 * N :=
        ((S.curve c).topologicalType_mem le_rfl (hN c hc.1)).1.2
      have := hc.2
      omega⟩
  have hx : S.IsSkeinCount P w l (CompletedSkein.mk _ (⟨f, hf⟩ : seriesSubgroup _ _)) :=
    ⟨hS, hl, fun n => (hfin n).subset fun c hc => ⟨hc.1, hc.2.ge⟩, _,
      ⟨link, hlink, fun n => rfl⟩, rfl⟩
  exact ⟨_, hx, fun y hy => IsSkeinCount.unique hy hx⟩

end SkeinsOnBranes.PerturbationScheme
