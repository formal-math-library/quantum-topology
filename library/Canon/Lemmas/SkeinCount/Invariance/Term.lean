/-
Lemmas only: the term of a curve in the count, and local terms along a path.
-/
import Canon.Lemmas.SkeinCount.ChainNumber
import Canon.Lemmas.SkeinCount.Scalars
import Canon.Lemmas.SkeinCount.WeightedScheme

/-!
# Local terms of the skein-valued count

A curve contributes its weight times `z^(-χ) a^(lk)` times the class of its framed boundary to the
count.  Along a path, a set of curves of one time has a local term when near it, at all nearby
times, these contributions sum to one element modulo the skein relations.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- Some bands framing the boundary of the curve by the vector field have the class `L`. -/
def NodalMap.HasLink (u : NodalMap E X) (B : BraneFamily σ IM M) (s : ℝ)
    (L : OrientedLinkClass IM M) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily IM b),
    u.IsBoundaryBand B s b ∧ L = OrientedLinkClass.mk b hb

namespace WeightedScheme

variable [ConnectedSpace M] (S : WeightedScheme B)

/-- The contribution of the curve `c` of the parameter `l` with boundary class `L`. -/
def term (l : S.Param) (c : S.Point) (L : OrientedLinkClass IM M) :
    OrientedLinkClass IM M →₀ Scalars M :=
  Finsupp.single L (HahnSeries.single (-(S.curve c).smoothedEuler)
    (S.weight l c • framing M ((S.curve c).chainNumber B (S.time l))))

/-- The series `f` is the count at the parameter `l`: its coefficient of `z^n` is the sum over the
curves `u` of Euler characteristic `-n` of the weight times `a^(u·C)` times the framed boundary. -/
def IsCount (l : S.Param) (f : SeriesSpace IM M) : Prop :=
  ∃ link : S.Point → OrientedLinkClass IM M,
    (∀ c ∈ S.moduli l, (S.curve c).HasLink B (S.time l) (link c)) ∧
    ∀ n : ℤ, f.coeff n = ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n},
      Finsupp.single (link c)
        (S.weight l c • framing M ((S.curve c).chainNumber B (S.time l)))

/-- The contribution of a curve in the degree `n` is that of the count when `-χ = n` and zero
otherwise. -/
theorem coeffAt_term (l : S.Param) (c : S.Point) (L : OrientedLinkClass IM M) (n : ℤ) :
    coeffAt n (S.term l c L) = if n = -(S.curve c).smoothedEuler then Finsupp.single L
      (S.weight l c • framing M ((S.curve c).chainNumber B (S.time l))) else 0 :=
  coeffAt_single _ _ _ _

/-- The contribution of the curve `c` of the parameter `l` with boundary class `L`, when the
exponents of the framing variable are `k`. -/
def termWith (k : S.Param → S.Point → ℤ) (l : S.Param) (c : S.Point) (L : OrientedLinkClass IM M) :
    OrientedLinkClass IM M →₀ Scalars M :=
  Finsupp.single L (HahnSeries.single (-(S.curve c).smoothedEuler)
    (S.weight l c • framing M (k l c)))

/-- The series `f` is the count at the parameter `l` with the exponents `k`. -/
def IsCountWith (k : S.Param → S.Point → ℤ) (l : S.Param) (f : SeriesSpace IM M) : Prop :=
  ∃ link : S.Point → OrientedLinkClass IM M,
    (∀ c ∈ S.moduli l, (S.curve c).HasLink B (S.time l) (link c)) ∧
    ∀ n : ℤ, f.coeff n = ∑ᶠ c ∈ {c ∈ S.moduli l | (S.curve c).smoothedEuler = -n},
      Finsupp.single (link c) (S.weight l c • framing M (k l c))

/-- The contribution of a curve in the degree `n` is that of the count when `-χ = n` and zero
otherwise. -/
theorem coeffAt_termWith (k : S.Param → S.Point → ℤ) (l : S.Param) (c : S.Point)
    (L : OrientedLinkClass IM M) (n : ℤ) :
    coeffAt n (S.termWith k l c L) = if n = -(S.curve c).smoothedEuler then Finsupp.single L
      (S.weight l c • framing M (k l c)) else 0 :=
  coeffAt_single _ _ _ _

/-- The nodal curves of the parameter `l` with normalisation the curve `c`. -/
def nodalOver (l : S.Param) (c : S.Point) : Set S.Point :=
  {c' ∈ S.moduli l | (S.curve c').nodes ≠ ∅ ∧ (S.curve c).Isomorphic (S.curve c').normalisation}

/-- The set `C` of curves at the time `t₀` **has the local term `P`** along the path at the times
in `T`: every open set around `C` contains one in which, at all nearby times in `T`, the
contributions of the curves, when these are transverse embeddings and their boundary classes are
`link`, are finite in number and sum to `P` modulo the relations. -/
def HasLocalTerm (γ : ℝ → S.Param) (T : Set ℝ) (t₀ : ℝ) (C : Set S.Point)
    (P : OrientedLinkClass IM M →₀ Scalars M) : Prop :=
  ∀ V, IsOpen V → C ⊆ V → ∃ Ω, IsOpen Ω ∧ C ⊆ Ω ∧ Ω ⊆ V ∧
    ∀ᶠ t in 𝓝[T] t₀, ∀ link : S.Point → OrientedLinkClass IM M,
      (∀ c ∈ Ω ∩ S.moduli (γ t), (S.curve c).IsEmbedded ∧
        (S.curve c).IsTransverse B (S.time (γ t)) ∧
        (S.curve c).HasLink B (S.time (γ t)) (link c)) →
      (Ω ∩ S.moduli (γ t)).Finite ∧
        (∑ᶠ c ∈ Ω ∩ S.moduli (γ t), S.term (γ t) c (link c)) - P ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M))

/-- The set `C` of curves at the time `t₀` **has the local term `P`** for the exponents `k`. -/
def HasLocalTermWith (k : S.Param → S.Point → ℤ) (γ : ℝ → S.Param) (T : Set ℝ) (t₀ : ℝ)
    (C : Set S.Point) (P : OrientedLinkClass IM M →₀ Scalars M) : Prop :=
  ∀ V, IsOpen V → C ⊆ V → ∃ Ω, IsOpen Ω ∧ C ⊆ Ω ∧ Ω ⊆ V ∧
    ∀ᶠ t in 𝓝[T] t₀, ∀ link : S.Point → OrientedLinkClass IM M,
      (∀ c ∈ Ω ∩ S.moduli (γ t), (S.curve c).IsEmbedded ∧
        (S.curve c).IsTransverse B (S.time (γ t)) ∧
        (S.curve c).HasLink B (S.time (γ t)) (link c)) →
      (Ω ∩ S.moduli (γ t)).Finite ∧
        (∑ᶠ c ∈ Ω ∩ S.moduli (γ t), S.termWith k (γ t) c (link c)) - P ∈
          Submodule.span (Scalars M)
            (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M))

/-- Curves with one Euler characteristic, exponent and boundary class contribute the sum of their
weights. -/
theorem finsum_termWith_eq_single {k : S.Param → S.Point → ℤ} {l : S.Param} {C : Set S.Point}
    (hC : C.Finite) {link : S.Point → OrientedLinkClass IM M} {L : OrientedLinkClass IM M}
    {χ K w : ℤ} (hχ : ∀ c ∈ C, (S.curve c).smoothedEuler = χ) (hk : ∀ c ∈ C, k l c = K)
    (hL : ∀ c ∈ C, link c = L) (hw : ∑ᶠ c ∈ C, S.weight l c = w) :
    ∑ᶠ c ∈ C, S.termWith k l c (link c) =
      Finsupp.single L (HahnSeries.single (-χ) (w • framing M K)) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hC,
    Finset.sum_congr rfl fun c hc => by
      rw [termWith, hL c (hC.mem_toFinset.1 hc), hχ c (hC.mem_toFinset.1 hc),
        hk c (hC.mem_toFinset.1 hc)],
    ← Finsupp.single_finsetSum, ← hw, finsum_mem_eq_finite_toFinset_sum _ hC, Finset.sum_smul]
  congr 1
  exact (map_sum (HahnSeries.single.addMonoidHom (-χ)) _ _).symm

/-- Curves with one Euler characteristic, linking number and boundary class contribute the sum of
their weights. -/
theorem finsum_term_eq_single {l : S.Param} {C : Set S.Point} (hC : C.Finite)
    {link : S.Point → OrientedLinkClass IM M} {L : OrientedLinkClass IM M} {χ k w : ℤ}
    (hχ : ∀ c ∈ C, (S.curve c).smoothedEuler = χ)
    (hk : ∀ c ∈ C, (S.curve c).chainNumber B (S.time l) = k)
    (hL : ∀ c ∈ C, link c = L) (hw : ∑ᶠ c ∈ C, S.weight l c = w) :
    ∑ᶠ c ∈ C, S.term l c (link c) =
      Finsupp.single L (HahnSeries.single (-χ) (w • framing M k)) :=
  S.finsum_termWith_eq_single (k := fun l c => (S.curve c).chainNumber B (S.time l)) hC hχ hk hL hw

end WeightedScheme

end SkeinsOnBranes

end
