/-
Tests of compatible collections and of their bangle and bracelet elements.
-/
import Canon.MarkedSurface.BandGraph.CurveElement
import Canon.MarkedSurface.BandGraph.Loop.Sanity
import Canon.MarkedSurface.BandGraph.LoopElement.Sanity
import Canon.MarkedSurface.SnakeGraph.ClusterArc.Sanity
import Canon.MarkedSurface.SnakeGraph.Crossing.Sanity
import Canon.MarkedSurface.BandGraph.Witnesses.ParallelLoops
import Canon.MarkedSurface.SnakeGraph.Witnesses.CutSquare
import Canon.MarkedSurface.SnakeGraph.Witnesses.PentagonArc
import Canon.MarkedSurface.SnakeGraph.Witnesses.WindingArc
import Canon.MarkedSurface.BandGraph.Witnesses.Bordered
import Canon.MarkedSurface.BandGraph.Witnesses.Loops
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneCoeff
import Canon.Lemmas.FurtherTheory.MarkedSurface.ArcVariable
import Canon.Lemmas.FurtherTheory.MarkedSurface.ClosedLoopElement
import Canon.Lemmas.FurtherTheory.MarkedSurface.CrossingLoops
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingQuotient
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingSums
import Canon.Lemmas.FurtherTheory.MarkedSurface.PathElement
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopElement
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcValueUnique
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence
import Canon.Topology.Surface.MarkedSurface.Bordered
import Canon.Lemmas.MarkedSurface.SnakeGraph.GoodMatchingsSum
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum
import Canon.Lemmas.MarkedSurface.SnakeGraph.OneTileSum
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Canon.Lemmas.MarkedSurface.TaggedArc.PlanarCrossing
import Canon.MarkedSurface.TaggedArc.Witnesses.Folded
import Canon.Models.FurtherTheory.TwiceRound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collections in the annulus

The two arcs of the annulus with one mark on each boundary circle do not cross each other, and its
core crosses both. So a collection has the core, with any multiplicity, or arcs, never both. Any
number of copies of the core can be drawn without common points. A loop of multiplicity `k` gives
the power `u ^ k` as bangle and `t ^ k + t ^ (-k)` as bracelet when `u = t + 1/t`. At the loop
element of the core, for coefficients one, the square is the bangle and the bracelet is its Laurent
polynomial with positive terms, the sum over the good matchings of the band of the loop twice round.
For principal coefficients the bracelet of two cores has `u ^ 2 - 2 y₀ y₁`, the sum over the good
matchings of that band, and not `u ^ 2 - 2`.

In the plane with four marks a loop and a segment through it cross, and so do two loops around two
of three punctures each, while segments with a common end and loops around different punctures do
not. In the square without coefficients the two diagonals have, by their snake graphs, the elements
`x` and `2 / x`, and a disc with a puncture has no elements.

On every bordered surface without punctures and for every seed each curve, which may cross itself,
has one element and no second, whatever crossing sequence, minimal matching and height sets are
used. In the annulus the arc that goes twice round and comes back to its mark has the element of the
core, as the resolution of its self-crossing says.

For a seed with the matrix of the triangulation the elements of the arcs are the cluster variables,
and the clusters are those of the ideal triangulations, so each cluster monomial is the product over
a collection of arcs. In the pentagon the diagonal that crosses both diagonals of the triangulation
has, over any semifield, the variable that two mutations give; for principal coefficients it is
`(x₁ + y₀ + y₀ y₁ x₀) / (x₀ x₁)`, and the core of the annulus has
`(x₀² + y₁ + y₀ y₁ x₁²) / (x₀ x₁)`.

For principal coefficients an element is `x(P₋) / cross` plus terms with a coefficient variable, and
all its coefficients are positive. The members of collections are neither contractible loops, whose
value is `-2`, nor kinked, which changes the sign, nor do they cut out a monogon, of value `0`:
their elements are neither `0` nor `-2`.
-/

noncomputable section

namespace MarkedSurface.CollectionTest

open scoped Manifold

open TestLoops Cluster.Snake Cluster.Farey

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}
  {R : Type*} [CommRing R] (a : Arc I M → R) (u Y : EssentialLoop I M → R)

/-- Between arcs, not crossing is compatibility. -/
theorem noncrossing_inl_iff (γ δ : Arc I M) :
    CurveClass.Noncrossing (Sum.inl γ : CurveClass I M) (Sum.inl δ) ↔ γ.Compatible δ :=
  or_congr Sum.inl_injective.eq_iff Iff.rfl

/-- Not crossing is symmetric. -/
theorem noncrossing_symm (c c' : CurveClass I M) (h : c.Noncrossing c') : c'.Noncrossing c := by
  rcases h with h | ⟨C, C', hC, hC', h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨C', C, hC', hC, Set.inter_comm C C' ▸ h⟩

/-- No arc and no essential loop cuts out a monogon or digon without a puncture: for an arc this is
part of the definition, and such a loop would bound a disc. -/
theorem not_cutsOut [T2Space S] {c : CurveClass I M} {C : Set S} (hC : c.IsRepresentative C) :
    ¬ CutsOutUnpuncturedPolygon I M C := by
  rcases c with γ | ℓ
  · obtain ⟨h, -⟩ := hC
    exact h.2
  · obtain ⟨⟨f, -, rfl, hf, hnull⟩, -⟩ := hC
    rintro ⟨e, he, hinj, hsub, -, hM⟩
    have hfM : ∀ z, e z ∉ M := fun z hz => by
      obtain ⟨t, ht⟩ := (hM z hz).2
      exact (hf t).1 (ht ▸ hz)
    have hemb := (he.isClosedEmbedding fun z w h =>
      (hinj z w h).resolve_right fun h' => hfM z h'.1).isEmbedding
    choose φ hφ using fun t : Circle => hsub ⟨t, rfl⟩
    have hφc : Continuous φ := hemb.continuous_iff.2 (by
      rw [show e ∘ φ = f from funext fun t => (hφ t).2]
      exact f.continuous)
    let e' : C(Metric.closedBall (0 : ℂ) 1, ↥((↑M : Set S)ᶜ)) :=
      ⟨fun z => ⟨e z, hfM z⟩, by fun_prop⟩
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    exact hnull (e'.comp ⟨φ, hφc⟩) (fun t => (hφ t).2)
      (((id_nullhomotopic _).comp_right e').comp_left ⟨φ, hφc⟩)

/-- The empty collection has both elements equal to one. -/
theorem elements_empty (h : ((0 : CurveClass I M →₀ ℕ).support : Set (CurveClass I M)).Pairwise
    CurveClass.Noncrossing) :
    CompatibleCollection.bangleProd a u ⟨0, h⟩ = 1 ∧
      CompatibleCollection.braceletProd a u Y ⟨0, h⟩ = 1 :=
  ⟨Finsupp.prod_zero_index, Finsupp.prod_zero_index⟩

/-- A collection of one class with a multiplicity. -/
theorem pairwise_single (c : CurveClass I M) (k : ℕ) :
    ((Finsupp.single c k).support : Set (CurveClass I M)).Pairwise CurveClass.Noncrossing := by
  intro x hx y hy h
  have hs := Finsupp.support_single_subset (a := c) (b := k)
  rw [Finset.mem_coe] at hx hy
  exact absurd ((Finset.mem_singleton.1 (hs hx)).trans (Finset.mem_singleton.1 (hs hy)).symm) h

/-- An arc of multiplicity `k` gives the `k`-th power in both readings. -/
theorem elements_arc (γ : Arc I M) (k : ℕ) :
    CompatibleCollection.bangleProd a u ⟨_, pairwise_single (Sum.inl γ) k⟩ = a γ ^ k ∧
      CompatibleCollection.braceletProd a u Y ⟨_, pairwise_single (Sum.inl γ) k⟩ = a γ ^ k := by
  constructor <;>
    · dsimp only [CompatibleCollection.bangleProd, CompatibleCollection.braceletProd]
      rw [Finsupp.prod_single_index] <;> simp

/-- The bangle of a loop of multiplicity `k` is the `k`-th power. -/
theorem bangle_loop (ℓ : EssentialLoop I M) (k : ℕ) :
    CompatibleCollection.bangleProd a u ⟨_, pairwise_single (Sum.inr ℓ) k⟩ = u ℓ ^ k := by
  dsimp only [CompatibleCollection.bangleProd]
  rw [Finsupp.prod_single_index] <;> simp

/-- Every arc and every essential loop may be taken any number of times: each power of its element
is the element of a collection. -/
theorem exists_bangleProd_eq_pow (c : CurveClass I M) (k : ℕ) :
    ∃ μ : CompatibleCollection I M, μ.bangleProd a u = Sum.elim a u c ^ k := by
  refine ⟨⟨_, pairwise_single c k⟩, ?_⟩
  rcases c with γ | ℓ
  exacts [(elements_arc a u u γ k).1, bangle_loop a u ℓ k]

/-- The first bracelets of a loop with coefficient `Y`: `u`, `u² - 2 Y` and `u³ - 3 Y u`. -/
theorem bracelet_loop (ℓ : EssentialLoop I M) :
    CompatibleCollection.braceletProd a u Y ⟨_, pairwise_single (Sum.inr ℓ) 1⟩ = u ℓ ∧
      CompatibleCollection.braceletProd a u Y ⟨_, pairwise_single (Sum.inr ℓ) 2⟩ =
        u ℓ ^ 2 - 2 * Y ℓ ∧
      CompatibleCollection.braceletProd a u Y ⟨_, pairwise_single (Sum.inr ℓ) 3⟩ =
        u ℓ ^ 3 - 3 * Y ℓ * u ℓ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [CompatibleCollection.braceletProd, Finsupp.prod, Finsupp.support_single] <;> ring

/-- At `Y = 1` the bracelets are the Chebyshev polynomials `Polynomial.Chebyshev.C` of Mathlib. -/
theorem bracelet_eq_chebyshev (ℓ : EssentialLoop I M) (k : ℕ) (hk : k ≠ 0) :
    CompatibleCollection.braceletProd a u (fun _ => 1) ⟨_, pairwise_single (Sum.inr ℓ) k⟩ =
      (Polynomial.Chebyshev.C R k).eval (u ℓ) := by
  simp [CompatibleCollection.braceletProd, Finsupp.prod, Finsupp.support_single, hk,
    Polynomial.dickson_one_one_eq_chebyshev_C]

end General

/-! ### The element of a curve in general -/

section Independence

open Cluster ClusterAlgebra
open scoped ContDiff Classical

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The condition on an element does not look at the exchange matrix. -/
theorem exists_seed_matrix (R : Realisation o T) (S₀ : SemifieldSeed P F (Fin n)) :
    ∃ S₁ : SemifieldSeed P F (Fin n), S₁.B = R.matrix ∧ ∀ c z,
      IsCurveElement R S₁ c z ↔ IsCurveElement R S₀ c z := by
  have hskew : R.matrix.IsSkewSymmetrizable := by
    have anti : ∀ e e', R.triangulation.skewAdjacency e' e = -R.triangulation.skewAdjacency e e' :=
      fun e e' => by
        simp only [Surface.IdealTriangulation.skewAdjacency, Surface.skewAdjacency,
          Matrix.of_apply, ← Finset.sum_neg_distrib, neg_sub]
    refine ⟨1, fun _ => one_pos, fun i j => ?_⟩
    simp only [Pi.one_apply, one_mul, Realisation.matrix, Matrix.submatrix_apply,
      Surface.IdealTriangulation.signedAdjacency, Matrix.of_apply, neg_neg]
    refine (Eq.trans ?_ Finset.sum_comm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e' _ => (anti e e').symm
  exact ⟨{ S₀ with B := R.matrix, skewSymmetrizable := hskew }, rfl, fun _ _ => Iff.rfl⟩

/-- **The element is independent of all choices.** On a bordered surface without punctures, for
every ideal triangulation and every seed, whatever its exchange matrix, each generalized arc and
each closed loop, contractible or not and with any number of kinks, has exactly one element: two
crossing sequences, in either direction, with any minimal matchings, height sets and auxiliary sums
give the same value. -/
theorem existsUnique_element [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (S₀ : SemifieldSeed P F (Fin n)) (c) : ∃! z, IsCurveElement R S₀ c z := by
  obtain ⟨S₁, hB, h⟩ := exists_seed_matrix R S₀
  exact (existsUnique_congr fun z => h c z).1 (existsUnique_isCurveElement hS hbd hT hTri R hB c)

/-- **The elements of the arcs are the cluster variables** of a seed with the signed adjacency
matrix of the triangulation, over any semifield: different arcs have different variables, all
variables occur, and each cluster belongs to an ideal triangulation. -/
theorem exists_clusterVariable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (S₀ : SemifieldSeed P F (Fin n)) (hB : S₀.B = R.matrix) :
    ∃ var : Arc (𝓡∂ 2) M → F,
      (∀ (γ : Arc (𝓡∂ 2) M) z, IsCurveElement R S₀ (Sum.inl γ) z ↔ z = var γ) ∧
      Function.Injective var ∧ S₀.clusterVariables = Set.range var ∧
      ∀ U, S₀.Reachable U → ∃ T' : Fin n → Arc (𝓡∂ 2) M,
        IsIdealTriangulation (Set.range T') ∧ U.x = var ∘ T' := by
  obtain ⟨var, hinj, hrange, hi, hU, hvar⟩ :=
    FurtherTheory.MarkedSurface.exists_arcVariable hS hbd R hB
  refine ⟨var, fun γ z => ?_, hinj, hrange, hU⟩
  have hv : IsCurveElement R S₀ (Sum.inl γ) (var γ) := by
    refine ⟨hbd, ?_⟩
    by_cases hγ : γ ∈ Set.range T
    · obtain ⟨i, rfl⟩ := hγ
      exact Or.inl ⟨i, rfl, hi i⟩
    · obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
      obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching (hq.one_le hγ)
      choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
        (q.existsUnique_isHeightSet hmin hQ).exists
      obtain ⟨s, hs, hsum⟩ := hvar γ hγ d q hq Pmin J hmin hJ
      exact Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hmin, hJ, hs, hsum⟩
  exact ⟨fun hz => (existsUnique_element hS hbd hT hTri R S₀ _).unique hz hv, fun e => e ▸ hv⟩

/-- **Cluster monomials.** A monomial in a cluster of the seed is the product of the elements of a
collection of arcs, as a collection of bangles and as one of bracelets. -/
theorem exists_collection_clusterMonomial [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (S₀ : SemifieldSeed P F (Fin n)) (hB : S₀.B = R.matrix) {U : SemifieldSeed P F (Fin n)}
    (hU : S₀.Reachable U) (m : Fin n → ℕ) :
    ∃ μ : CompatibleCollection (𝓡∂ 2) M, ∀ (a : Arc (𝓡∂ 2) M → F)
      (u Y : EssentialLoop (𝓡∂ 2) M → F),
      (∀ γ : Arc (𝓡∂ 2) M, IsCurveElement R S₀ (Sum.inl γ) (a γ)) →
        μ.bangleProd a u = ∏ i, U.x i ^ m i ∧ μ.braceletProd a u Y = ∏ i, U.x i ^ m i := by
  obtain ⟨var, hvar, -, -, hcl⟩ := exists_clusterVariable hS hbd hT hTri R S₀ hB
  obtain ⟨T', hT', hx⟩ := hcl U hU
  have hinj : Function.Injective T' := fun i j e =>
    U.algebraicIndependent.injective (by rw [hx]; exact congrArg var e)
  let f : Fin n ↪ CurveClass (𝓡∂ 2) M := ⟨fun i => Sum.inl (T' i), Sum.inl_injective.comp hinj⟩
  let v : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  refine ⟨⟨v.embDomain f, ?_⟩, fun a u Y ha => ?_⟩
  · rw [Finsupp.support_embDomain]
    intro c hc c' hc' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hc'
    exact (noncrossing_inl_iff _ _).2 (hT'.1 ⟨i, rfl⟩ ⟨j, rfl⟩ fun e => hne (congrArg Sum.inl e))
  obtain rfl : a = var := funext fun γ => (hvar γ _).1 (ha γ)
  have key : ∀ g : CurveClass (𝓡∂ 2) M → ℕ → F, (∀ γ k, g (Sum.inl γ) k = a γ ^ k) →
      (v.embDomain f).prod g = ∏ i, U.x i ^ m i := fun g hg => by
    rw [Finsupp.prod_embDomain, Finsupp.prod_fintype, hx]
    exacts [Finset.prod_congr rfl fun i _ => hg _ _, fun i => (hg _ _).trans (pow_zero _)]
  exact ⟨key _ fun _ _ => rfl, key _ fun _ _ => rfl⟩

variable {R : Realisation o T} {S₀ : SemifieldSeed P F (Fin n)}

/-- **Positivity.** Unless it is the `0` of a path that contracts or the `-2` of a contractible
loop, the element of a curve without kinks is, up to a factor from the semifield, which is one for
principal coefficients, a sum of products of the `y i`, the `x i` and the inverses of the `x i`: a
Laurent polynomial in the cluster whose coefficients are polynomials in the `y i` without minus
signs. -/
theorem exists_coeff_mul_mem_closure {c} {z : F} (h : IsCurveElement R S₀ c z)
    (hk : ∀ d k, c = .inl (.inr (d, k)) → k = 0) :
    z = 0 ∨ z = -2 ∨ ∃ s : P, (IsTropicalSemifield S₀.y → s = 1) ∧
      SemifieldSeed.coeff s * z ∈ Subsemiring.closure
        ((Set.range fun i => SemifieldSeed.coeff (S₀.y i)) ∪ Set.range S₀.x ∪
          Set.range fun i => (S₀.x i)⁻¹) := by
  set K := Subsemiring.closure ((Set.range fun i => (SemifieldSeed.coeff (S₀.y i) : F)) ∪
    Set.range S₀.x ∪ Set.range fun i => (S₀.x i)⁻¹)
  have hy : ∀ i, (SemifieldSeed.coeff (S₀.y i) : F) ∈ K := fun i =>
    Subsemiring.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
  have hx : ∀ i, S₀.x i ∈ K := fun i => Subsemiring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  have hx' : ∀ i, (S₀.x i)⁻¹ ∈ K := fun i => Subsemiring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hlab : ∀ {E : Type} (l : Fin n ⊕ E), Sum.elim S₀.x (fun _ => 1) l ∈ K := fun l => by
    cases l
    exacts [hx _, one_mem K]
  -- a sum over matchings, divided by the crossing monomial
  have key : ∀ {d : ℕ} (l : Fin d → Fin n) {κ : Type} (A : Finset κ) (J : κ → Finset (Fin d))
      (w : κ → F), (∀ Q, w Q ∈ K) → ∀ s : P, SemifieldSeed.coeff s * (∏ j, S₀.x (l j)) * z =
        ∑ Q ∈ A, SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (l j)) * w Q →
      SemifieldSeed.coeff s * z ∈ K := fun l κ A J w hw s he => by
    have hne : ∏ j, S₀.x (l j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _
    rw [show SemifieldSeed.coeff s * z = (∏ j, (S₀.x (l j))⁻¹) *
      ∑ Q ∈ A, SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (l j)) * w Q by
        rw [← he, Finset.prod_inv_distrib]; field_simp]
    exact mul_mem (prod_mem fun j _ => hx' _) (sum_mem fun Q _ =>
      mul_mem (by rw [map_prod]; exact prod_mem fun j _ => hy _) (hw Q))
  have one : z ∈ K → ∃ s : P, (IsTropicalSemifield S₀.y → s = 1) ∧ SemifieldSeed.coeff s * z ∈ K :=
    fun h => ⟨1, fun _ => rfl, by rwa [map_one, one_mul]⟩
  have arc : ∀ {d : ℕ} {q : CrossingPath R.triangulation.side d} {Pmin J s},
      IsMatchingQuotient S₀ q Pmin J s z →
      ∃ s : P, (IsTropicalSemifield S₀.y → s = 1) ∧ SemifieldSeed.coeff s * z ∈ K := by
    rintro d q Pmin J s ⟨hmin, hJ, hs, he⟩
    refine ⟨s, fun ht => WithZero.coe_inj.1 (hs.trans (FurtherTheory.sum_coe_eq_one ht q.label
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.1⟩)
      (FurtherTheory.heightSet_minimal q hmin (hJ _ hmin.1)))), ?_⟩
    exact key q.label _ J _ (fun Q => prod_mem fun e _ => hlab _) s he
  have loop : ∀ {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}, IsLoopElement R S₀ ζ 0 z → z = -2 ∨
      ∃ s : P, (IsTropicalSemifield S₀.y → s = 1) ∧ SemifieldSeed.coeff s * z ∈ K := by
    rintro ζ ⟨-, ⟨-, hz⟩ | ⟨d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩⟩
    · exact Or.inl (by rwa [pow_zero, one_mul] at hz)
    have hmem := FurtherTheory.minimal_mem_goodMatchings q hq.isClosed hmin
    refine Or.inr ⟨s, fun ht => WithZero.coe_inj.1 (hs.trans (FurtherTheory.sum_coe_eq_one ht
      q.label hmem (FurtherTheory.heightSet_minimal q hmin (hJ _ hmem)))), ?_⟩
    rw [pow_zero, one_mul] at he
    exact key q.label _ J _ (fun Q => prod_mem fun b _ => hlab _) s he
  obtain ⟨-, h⟩ := h
  rcases c with (γ | ⟨⟨a, b, γ⟩ | ζ, k⟩) | ℓ
  · rcases h with ⟨i, -, rfl⟩ | ⟨-, d, q, Pmin, J, s, -, h⟩
    exacts [Or.inr (Or.inr (one (hx i))), Or.inr (Or.inr (arc h))]
  · obtain ⟨x, hz, h⟩ := h
    obtain rfl : z = x := by rw [hz, hk _ _ rfl, pow_zero, one_mul]
    rcases h with ⟨-, -, -, h⟩ | ⟨-, e, -, -, rfl⟩ | ⟨d, q, Pmin, J, s, -, -, -, h⟩
    exacts [Or.inl h, Or.inr (Or.inr (one (hlab e))), Or.inr (Or.inr (arc h))]
  · obtain rfl := hk _ _ rfl
    exact Or.inr (loop h)
  · obtain ⟨ζ, -, hz⟩ := h
    exact Or.inr (loop hz)

/-- **The leading term of an arc.** For principal coefficients the element of an arc outside the
triangulation, times the crossing monomial, is the weight of the minimal matching plus terms
whose height monomial is no unit: `x(P₋) / cross` is the one term free of coefficient
variables. -/
theorem leadingTerm_arc (hy : IsTropicalSemifield S₀.y) {γ : Arc (𝓡∂ 2) M}
    (hγ : γ ∉ Set.range T) {z : F} (h : IsCurveElement R S₀ (Sum.inl γ) z) :
    ∃ (d : ℕ) (q : CrossingPath R.triangulation.side d) (Pmin : Finset q.SnakeEdge)
      (J : Finset q.SnakeEdge → Finset (Fin d)),
      q.IsCrossingSequence γ ∧ q.IsMinimalMatching Pmin ∧
      (∏ j, S₀.x (q.label j)) * z = q.matchingWeight S₀.x Pmin +
        ∑ Q ∈ q.perfectMatchings.erase Pmin,
          SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * q.matchingWeight S₀.x Q ∧
      ∀ Q ∈ q.perfectMatchings.erase Pmin, ∏ j ∈ J Q, S₀.y (q.label j) ≠ 1 := by
  rcases h with ⟨-, ⟨i, hi, -⟩ | ⟨-, d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩⟩
  · exact absurd ⟨i, hi⟩ hγ
  have hmem : Pmin ∈ q.perfectMatchings := Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.1⟩
  have h0 := FurtherTheory.heightSet_minimal q hmin (hJ _ hmin.1)
  obtain rfl : s = 1 :=
    WithZero.coe_inj.1 (hs.trans (FurtherTheory.sum_coe_eq_one hy q.label hmem h0))
  refine ⟨d, q, Pmin, J, hq, hmin, ?_, fun Q hQ => ?_⟩
  · rw [map_one, one_mul, ← Finset.add_sum_erase _ _ hmem, h0] at he
    simpa using he
  · obtain ⟨hne, hQ⟩ := Finset.mem_erase.1 hQ
    exact FurtherTheory.prod_ne_one hy q.label
      (FurtherTheory.heightSet_nonempty q (hJ Q (Finset.mem_filter.1 hQ).2) hne)

/-- **The leading term of a loop.** For principal coefficients the same holds of an essential loop
and the good matchings of its band graph. -/
theorem leadingTerm_loop (hy : IsTropicalSemifield S₀.y) {ℓ : EssentialLoop (𝓡∂ 2) M} {z : F}
    (h : IsCurveElement R S₀ (Sum.inr ℓ) z) :
    ∃ (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (d : ℕ)
      (q : CrossingPath R.triangulation.side d) (Pmin : Finset q.SnakeEdge)
      (J : Finset q.SnakeEdge → Finset (Fin d)) (hq : q.IsLoopCrossingSequence ζ),
      ℓ.IsParametrisation ζ ∧ q.IsMinimalMatching Pmin ∧
      (∏ j, S₀.x (q.label j)) * z = q.goodWeight hq.isClosed S₀.x Pmin +
        ∑ Q ∈ q.goodMatchings.erase Pmin,
          SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * q.goodWeight hq.isClosed S₀.x Q ∧
      ∀ Q ∈ q.goodMatchings.erase Pmin, ∏ j ∈ J Q, S₀.y (q.label j) ≠ 1 := by
  obtain ⟨hbd, ζ, hζ, hz⟩ := h
  obtain ⟨d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩ := (hζ.isLoopElement_iff hbd z).1 hz
  have hmem := FurtherTheory.minimal_mem_goodMatchings q hq.isClosed hmin
  have h0 := FurtherTheory.heightSet_minimal q hmin (hJ _ hmem)
  obtain rfl : s = 1 :=
    WithZero.coe_inj.1 (hs.trans (FurtherTheory.sum_coe_eq_one hy q.label hmem h0))
  refine ⟨ζ, d, q, Pmin, J, hq, hζ, hmin, ?_, fun Q hQ => ?_⟩
  · rw [map_one, one_mul, ← Finset.add_sum_erase _ _ hmem, h0] at he
    simpa using he
  · obtain ⟨hne, hQ⟩ := Finset.mem_erase.1 hQ
    exact FurtherTheory.prod_ne_one hy q.label
      (FurtherTheory.heightSet_nonempty q (hJ Q hQ) hne)

/-- An element of an arc or essential loop is never a non-positive integer: the sums over the
matchings are positive. So neither of the values `0`, of a curve cutting out a monogon, and `-2`,
of a contractible loop, is taken. -/
theorem element_add_natCast_ne_zero {c : CurveClass (𝓡∂ 2) M} {z : F}
    (h : IsCurveElement R S₀ (c.map Sum.inl id) z) (k : ℕ) : z + k ≠ 0 := by
  intro e
  obtain rfl : z = -(k : F) := eq_neg_of_add_eq_zero_left e
  rcases c with γ | ℓ
  · rcases h with ⟨-, ⟨i, -, he⟩ | ⟨-, d, q, Pmin, J, s, -, hmin, -, -, he⟩⟩
    · have hp : (MvPolynomial.X i : MvPolynomial (Fin n) (MonoidAlgebra ℤ P)) + k = 0 :=
        S₀.algebraicIndependent (by simp [← he])
      have := congrArg (MvPolynomial.eval₂Hom ((MonoidAlgebra.lift ℤ ℤ P 1).toRingHom)
        (fun _ => (1 : ℤ))) hp
      simp at this
      omega
    · refine FurtherTheory.sum_matchingWeight_add_ne_zero S₀ q
        (A := q.perfectMatchings) ⟨Pmin, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.1⟩⟩
        (fun Q => ∏ j ∈ J Q, S₀.y (q.label j)) k s ?_
      rw [← he]
      ring
  · obtain ⟨hbd, ζ, hζ, hz⟩ := h
    obtain ⟨d, q, Pmin, J, s, hq, hmin, -, -, he⟩ := (hζ.isLoopElement_iff hbd _).1 hz
    refine FurtherTheory.sum_goodWeight_add_ne_zero S₀ q hq.isClosed
      (A := q.goodMatchings) ⟨Pmin, FurtherTheory.minimal_mem_goodMatchings q hq.isClosed hmin⟩
      (fun Q => ∏ j ∈ J Q, S₀.y (q.label j)) k s ?_
    rw [← he]
    ring

/-- The value `0` is kept for the arcs that cut out a monogon: a curve that represents an arc or an
essential loop cuts none out, and its element is not `0`. -/
theorem ne_zero_and_not_cutsOut {c : CurveClass (𝓡∂ 2) M} {z : F}
    (h : IsCurveElement R S₀ (c.map Sum.inl id) z) :
    z ≠ 0 ∧ ∀ C, c.IsRepresentative C → ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) M C :=
  ⟨by simpa using element_add_natCast_ne_zero h 0, fun _ => not_cutsOut⟩

variable {k : ℕ} {z : F}

/-- **A kink changes the sign**: removing one of the kinks of a curve turns its element `z` into
`-z`. -/
theorem isCurveElement_succ_iff {c} : IsCurveElement R S₀ (.inl (.inr (c, k + 1))) z ↔
    IsCurveElement R S₀ (.inl (.inr (c, k))) (-z) := by
  rcases c with ⟨a, b, γ⟩ | ζ
  · refine and_congr_right fun _ => exists_congr fun x => and_congr_left' ?_
    rw [pow_succ, mul_neg_one, neg_mul, neg_eq_iff_eq_neg]
  · exact and_congr_right fun _ => isLoopElement_succ_iff k z

/-- **The contractible loops** have `-2`, which is `2` with one kink. -/
theorem isCurveElement_of_nullhomotopic (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ζ.Nullhomotopic) :
    IsCurveElement R S₀ (.inl (.inr (.inr ζ, k))) z ↔ z = (-1) ^ k * (-2) :=
  (and_iff_right hbd).trans (isLoopElement_iff_of_nullhomotopic hbd hζ k z)

/-- **Resolving a kink.** One smoothing of the crossing of a kink splits off a contractible loop
and the other straightens the curve; the element of the curve with the kink is the sum of those of
the two. -/
theorem isCurveElement_add_kink {c} {x u : F} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hζ : ζ.Nullhomotopic) (hx : IsCurveElement R S₀ (.inl (.inr (c, k))) x)
    (hu : IsCurveElement R S₀ (.inl (.inr (.inr ζ, 0))) u) :
    IsCurveElement R S₀ (.inl (.inr (c, k + 1))) (u * x + x) := by
  obtain rfl : u = -2 := by simpa using (isCurveElement_of_nullhomotopic hu.1 hζ).1 hu
  rwa [isCurveElement_succ_iff, show -(-2 * x + x) = x by ring]

/-- **Homotopic curves have the same elements.** -/
theorem isCurveElement_congr {a b : M} {γ η : Path (a : S) b} (h : γ.Homotopic η)
    {ζ ξ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (h' : ζ.Homotopic ξ) :
    (IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, γ⟩, k))) z ↔
        IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, η⟩, k))) z) ∧
      (IsCurveElement R S₀ (.inl (.inr (.inr ζ, k))) z ↔
        IsCurveElement R S₀ (.inl (.inr (.inr ξ, k))) z) := by
  have hiff : ∀ δ, γ.Homotopic δ ↔ η.Homotopic δ := fun δ => ⟨h.symm.trans, h.trans⟩
  refine ⟨?_, and_congr_right fun _ =>
    ⟨fun h => h.of_homotopic h', fun h => h.of_homotopic h'.symm⟩⟩
  simp only [IsCurveElement, CrossingPath.FollowsPath, hiff]

section Paths

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) {a b : M} {η : Path (a : S) b}

include hS hbd hT hTri

/-- **The direction of a path does not matter.** -/
theorem isCurveElement_symm_iff : IsCurveElement R S₀ (.inl (.inr (.inl ⟨b, a, η.symm⟩, k))) z ↔
    IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, η⟩, k))) z := by
  obtain ⟨S₁, hB, hS₁⟩ := exists_seed_matrix R S₀
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, V, -, hsymm, -, -, -, h⟩ :=
    FurtherTheory.exists_forall_isCurveElement_path_iff hS hbd hT hTri R hB
  obtain ⟨δ, u, v, w, hδ, hu⟩ := FurtherTheory.exists_homotopic_isLiftedArc hbd L a.2 b.2 η
  obtain ⟨u', hu'⟩ := FurtherTheory.exists_isLiftedArc_symm hu
  rw [← hS₁, ← hS₁, h _ _ _ v w ⟨δ, u, hδ, hu⟩, h _ _ _ w v ⟨δ.symm, u', hδ.symm₂, hu'⟩, hsymm]

/-- **An arc has the element of the paths that trace it**, whether it is in the triangulation or
not. -/
theorem isCurveElement_arc_iff {γ : Arc (𝓡∂ 2) M} (hγ : γ.IsRepresentative (Set.range η))
    (hinj : Set.InjOn η (Set.Ioo 0 1)) (hM : ∀ t ∈ Set.Ioo 0 1, η t ∉ M) :
    IsCurveElement R S₀ (.inl (.inl γ)) z ↔
      IsCurveElement R S₀ (.inl (.inr (.inl ⟨a, b, η⟩, 0))) z := by
  obtain ⟨S₁, hB, hS₁⟩ := exists_seed_matrix R S₀
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, V, -, -, -, -, harc, h⟩ :=
    FurtherTheory.exists_forall_isCurveElement_path_iff hS hbd hT hTri R hB
  obtain ⟨v, w, hvw⟩ := FurtherTheory.exists_forall_isLiftedArc L a.2 b.2
    ⟨fun q => η q.2, by fun_prop⟩ (fun _ => η.source) (fun _ => η.target) fun _ => hM
  obtain ⟨u, hu⟩ := hvw 0
  obtain ⟨s, hs⟩ := exists_hasCuspPair L hγ.1
  obtain ⟨_, _, horb⟩ := arcOrbit_eq_mk L hγ hs
  obtain ⟨δ, hδ, hr, h0, h1, hinj', -, u', v', w', hu', rfl⟩ := hs
  obtain ⟨g, hg⟩ := L.exists_smul_eq_of_range_eq M.finite_toSet hδ η.continuous h0 h1
    (by rw [η.source]; exact a.2) (by rw [η.target]; exact b.2)
    (eq_of_apply_toUnitInterval_eq hinj') (fun x y e => Subtype.ext (congrArg
      (Subtype.val : unitInterval → ℝ) (hinj ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩ e))) hr hu' hu
  rw [← hS₁, ← hS₁, h _ _ _ v w ⟨η, u, .refl _, hu⟩, pow_zero, one_mul, harc γ v w]
  rw [horb]
  exact Quotient.sound (s := FareySet.pairSetoid C G) ⟨g, hg⟩

end Paths

/-- **An essential loop has the loop element** of each of its parametrisations. -/
theorem isCurveElement_iff_isLoopElement [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    {ℓ : EssentialLoop (𝓡∂ 2) M} (hζ : ℓ.IsParametrisation ζ) :
    IsCurveElement R S₀ (.inr ℓ) z ↔ IsCurveElement R S₀ (.inl (.inr (.inr ζ, 0))) z := by
  have h : ∀ w, IsCurveElement R S₀ (.inl (.inr (.inr ζ, 0))) w → IsCurveElement R S₀ (.inr ℓ) w :=
    fun w hw => ⟨hbd, ζ, hζ, hw.2⟩
  obtain ⟨w, hw, -⟩ := existsUnique_element hS hbd hT hTri R S₀ (.inl (.inr (.inr ζ, 0)))
  exact ⟨fun hz => (existsUnique_element hS hbd hT hTri R S₀ _).unique (h w hw) hz ▸ hw, h z⟩

end Independence

/-- The circle is a loop that cannot be moved off itself; still it does not cross itself. -/
theorem noncrossing_self_circle :
    CurveClass.Noncrossing (Sum.inr circleLoop : CurveClass (𝓡 1) (∅ : Finset Circle))
      (Sum.inr circleLoop) :=
  Or.inl rfl

/-- The two arcs of the annulus do not cross. -/
theorem noncrossing_annulus_arcs :
    CurveClass.Noncrossing
      (Sum.inl (AnnulusModel.arcs 0) : CurveClass (𝓡∂ 2) AnnulusModel.marked)
      (Sum.inl (AnnulusModel.arcs 1)) :=
  Or.inr ⟨_, _, ⟨AnnulusModel.isSimpleArcCurve_chord 0, rfl⟩,
    ⟨AnnulusModel.isSimpleArcCurve_chord 1, rfl⟩, chord_inter_subset⟩

/-- Two different segments from one puncture of the half-plane do not cross: their common end is
no crossing. -/
theorem noncrossing_common_end :
    CurveClass.Noncrossing
      (Sum.inl HalfPlaneExample.pq : CurveClass (𝓡∂ 2) HalfPlaneExample.M)
      (Sum.inl HalfPlaneExample.pr) ∧
    HalfPlaneExample.pq.ends ∩ HalfPlaneExample.pr.ends ≠ ∅ ∧
      HalfPlaneExample.pq ≠ HalfPlaneExample.pr := by
  refine ⟨Or.inr ⟨_, _, ⟨HalfPlaneExample.isSimpleArcCurve_segPQ, rfl⟩,
    ⟨HalfPlaneExample.isSimpleArcCurve_segPR, rfl⟩, ?_⟩, ?_, fun e => ?_⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h := congrArg HalfPlaneExample.toC ht
    simp [HalfPlaneExample.toC_segPQ, HalfPlaneExample.toC_segPR, Complex.ext_iff] at h
    refine HalfPlaneExample.mem_M.2 (Or.inl (HalfPlaneExample.toC_injective ?_))
    simp [HalfPlaneExample.toC_segPQ, HalfPlaneExample.toC_p, Complex.ext_iff, h.1]
  · rw [HalfPlaneExample.ends_pq, HalfPlaneExample.ends_pr]
    exact Set.Nonempty.ne_empty ⟨HalfPlaneExample.p, Or.inl rfl, Or.inl rfl⟩
  · have h : HalfPlaneExample.q ∈ HalfPlaneExample.pr.ends := by
      rw [← e, HalfPlaneExample.ends_pq]; exact Or.inr rfl
    rw [HalfPlaneExample.ends_pr] at h
    rcases h with h | h <;>
      simpa [HalfPlaneExample.toC_p, HalfPlaneExample.toC_q, HalfPlaneExample.toC_r,
        Complex.ext_iff] using congrArg HalfPlaneExample.toC h

open Classical in
/-- Loops around different punctures of the plane do not cross. -/
theorem noncrossing_two_punctures (a b : EssentialLoop 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ))
    (ha : a.IsRepresentative (Metric.sphere 0 1)) (hb : b.IsRepresentative (Metric.sphere 3 1)) :
    CurveClass.Noncrossing (Sum.inr a : CurveClass 𝓘(ℝ, ℂ) ({0, 3} : Finset ℂ)) (Sum.inr b) ∧
      a ≠ b := by
  refine ⟨Or.inr ⟨_, _, ha, hb, ?_⟩, fun e => LoopTest.two_punctures_distinct.2.2 a ha (e ▸ hb)⟩
  rintro x ⟨h0, h3⟩
  simp only [mem_sphere_iff_norm, sub_zero] at h0 h3
  have h := norm_sub_norm_le (3 : ℂ) x
  rw [norm_sub_rev, h3, h0] at h
  norm_num at h

/-- The core crosses both arcs. -/
theorem not_noncrossing_core (i : Fin 2) :
    ¬ CurveClass.Noncrossing
      (Sum.inl (AnnulusModel.arcs i) : CurveClass (𝓡∂ 2) AnnulusModel.marked)
      (Sum.inr core) := by
  rintro (h | ⟨C, L, hC, hL, hsub⟩)
  · exact Sum.inl_ne_inr h
  · exact not_inter_subset_marked hC hL hsub

/-- So no compatible collection contains an arc and the core. -/
theorem not_both (μ : CompatibleCollection (𝓡∂ 2) AnnulusModel.marked) (i : Fin 2) :
    μ.1 (Sum.inl (AnnulusModel.arcs i)) = 0 ∨ μ.1 (Sum.inr core) = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  exact not_noncrossing_core i
    (μ.2 (Finsupp.mem_support_iff.2 h1) (Finsupp.mem_support_iff.2 h2) Sum.inl_ne_inr)

/-- The arcs of the annulus taken twice and once form a collection, with the product of their
elements, in both readings. -/
theorem exists_collection_two_arcs {R : Type*} [CommRing R]
    (a : Arc (𝓡∂ 2) AnnulusModel.marked → R)
    (u Y : EssentialLoop (𝓡∂ 2) AnnulusModel.marked → R) :
    ∃ μ : CompatibleCollection (𝓡∂ 2) AnnulusModel.marked,
      CompatibleCollection.bangleProd a u μ =
          a (AnnulusModel.arcs 0) ^ 2 * a (AnnulusModel.arcs 1) ∧
        CompatibleCollection.braceletProd a u Y μ =
          a (AnnulusModel.arcs 0) ^ 2 * a (AnnulusModel.arcs 1) := by
  classical
  refine ⟨⟨Finsupp.single (Sum.inl (AnnulusModel.arcs 0)) 2 +
    Finsupp.single (Sum.inl (AnnulusModel.arcs 1)) 1, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hne
    have h1 := Finsupp.support_add hx
    have h2 := Finsupp.support_add hy
    simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.single_apply_ne_zero] at h1 h2
    rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [absurd rfl hne, noncrossing_annulus_arcs,
      noncrossing_symm _ _ noncrossing_annulus_arcs, absurd rfl hne]
  · refine (Finsupp.prod_add_index' (fun c => pow_zero _) fun c k l => pow_add _ k l).trans ?_
    simp
  · refine (Finsupp.prod_congr fun c hc => ?_).trans
      ((Finsupp.prod_add_index' (h := fun c k => Sum.elim a u c ^ k) (fun c => pow_zero _)
        fun c k l => pow_add _ k l).trans ?_)
    · have h := Finsupp.support_add hc
      simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.single_apply_ne_zero] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    · simp

/-- The copies of the core in a collection can be drawn without common points, so a loop taken
several times does not cross itself. -/
theorem exists_disjoint_cores (μ : CompatibleCollection (𝓡∂ 2) AnnulusModel.marked) :
    ∃ C : Fin (μ.1 (Sum.inr core)) → Set Surface.CutExamples.Annulus,
      (∀ i, core.IsRepresentative (C i)) ∧ Pairwise fun i j => Disjoint (C i) (C j) := by
  have h : ∀ i : Fin (μ.1 (Sum.inr core)),
      0 < (1 : ℝ) / ((i : ℕ) + 2) ∧ (1 : ℝ) / ((i : ℕ) + 2) < 1 := fun i =>
    ⟨by positivity,
      (div_lt_one (by positivity)).2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])⟩
  refine ⟨fun i => FurtherTheory.ParallelLoops.circleAt ⟨_, (h i).1.le, (h i).2.le⟩,
    fun i => FurtherTheory.ParallelLoops.isRepresentative_circleAt
      (t := ⟨_, (h i).1.le, (h i).2.le⟩) (h i).1 (h i).2,
    fun i j hij => FurtherTheory.ParallelLoops.disjoint_circleAt fun e => hij (Fin.ext ?_)⟩
  simpa using congrArg Subtype.val e

/-- Three parallel cores at `u = 2 + 1/2`: the bangle is `125/8`, the bracelet `2³ + 2⁻³`. -/
theorem elements_three_cores (a : Arc (𝓡∂ 2) AnnulusModel.marked → ℚ) :
    CompatibleCollection.bangleProd a (fun _ => 5 / 2) ⟨_, pairwise_single (Sum.inr core) 3⟩ =
        125 / 8 ∧
      CompatibleCollection.braceletProd a (fun _ => 5 / 2) (fun _ => 1)
        ⟨_, pairwise_single (Sum.inr core) 3⟩ = 65 / 8 := by
  rw [bangle_loop, (bracelet_loop a _ _ core).2.2]
  norm_num

open Cluster AnnulusBand in
/-- At the loop element of the core with coefficients one, the bangle of two cores is the square
of `(x₀² + 1 + x₁²) / (x₀ x₁)` and the bracelet is
`(x₀⁴ + 2 x₀² + 1 + 2 x₁² + x₁⁴) / (x₀ x₁)²`, the square less two. -/
theorem elements_two_cores_loopElement (a : Arc (𝓡∂ 2) AnnulusModel.marked → AnnulusBand.F)
    (u : EssentialLoop (𝓡∂ 2) AnnulusModel.marked → AnnulusBand.F)
    (hu : ∃ ζ, TestLoops.core.IsParametrisation ζ ∧
      IsLoopElement AnnulusModel.realisation (seed 1) ζ 0 (u TestLoops.core)) :
    let x := (seed 1).x
    CompatibleCollection.bangleProd a u ⟨_, pairwise_single (Sum.inr TestLoops.core) 2⟩ =
        ((x 0 ^ 2 + 1 + x 1 ^ 2) / (x 0 * x 1)) ^ 2 ∧
      CompatibleCollection.braceletProd a u (fun _ => 1)
        ⟨_, pairwise_single (Sum.inr TestLoops.core) 2⟩ =
        (x 0 ^ 4 + 2 * x 0 ^ 2 + 1 + 2 * x 1 ^ 2 + x 1 ^ 4) / (x 0 * x 1) ^ 2 := by
  have e := (LoopElementTest.existsUnique_core 1).1.unique hu LoopElementTest.isLoopElement_core_one
  have h0 := x_ne_zero 1 0
  have h1 := x_ne_zero 1 1
  refine ⟨by rw [bangle_loop, e], ?_⟩
  rw [(bracelet_loop a u _ TestLoops.core).2.1, e, mul_one]
  field_simp
  ring

/-- The bracelet of two cores at coefficients one is the element of the loop twice round, given by
the good matchings of its band graph. -/
theorem bracelet_two_cores_band (a : Arc (𝓡∂ 2) AnnulusModel.marked → AnnulusBand.F)
    (u : EssentialLoop (𝓡∂ 2) AnnulusModel.marked → AnnulusBand.F)
    (hu : ∃ ζ, TestLoops.core.IsParametrisation ζ ∧
      IsLoopElement AnnulusModel.realisation (AnnulusBand.seed 1) ζ 0 (u TestLoops.core)) :
    IsLoopElement AnnulusModel.realisation (AnnulusBand.seed 1) (turned 2) 0
      (CompatibleCollection.braceletProd a u (fun _ => 1)
        ⟨_, pairwise_single (Sum.inr TestLoops.core) 2⟩) := by
  rw [(elements_two_cores_loopElement a u hu).2]
  exact LoopElementTest.isLoopElement_twice_one.1

open Cluster ClusterAlgebra AnnulusBand in
/-- For principal coefficients the bracelet of two cores with `Y = y₀ y₁`, the product over the
arcs crossed, is the element of the loop twice round given by the good matchings of its band. -/
theorem bracelet_two_cores_principal (a : Arc (𝓡∂ 2) AnnulusModel.marked → AnnulusBand.F)
    (u : EssentialLoop (𝓡∂ 2) AnnulusModel.marked → AnnulusBand.F)
    (hu : ∃ ζ, TestLoops.core.IsParametrisation ζ ∧
      IsLoopElement AnnulusModel.realisation (seed gens) ζ 0 (u TestLoops.core)) :
    IsLoopElement AnnulusModel.realisation (seed gens) (turned 2) 0
      (CompatibleCollection.braceletProd a u (fun _ => SemifieldSeed.coeff (gens 0 * gens 1))
        ⟨_, pairwise_single (Sum.inr TestLoops.core) 2⟩) := by
  classical
  have hcore := (LoopElementTest.isLoopElement_core_iff (seed gens) _).1 hu
  simp only [show (seed gens).y = gens from rfl, gens_add.1, map_one, one_mul] at hcore
  have h0 := x_ne_zero gens 0
  have h1 := x_ne_zero gens 1
  rw [(bracelet_loop a u _ TestLoops.core).2.1,
    eq_div_of_mul_eq (mul_ne_zero h0 h1) ((mul_comm _ _).trans hcore)]
  refine ⟨fun _ hp => AnnulusModel.marked_subset_boundary hp, Or.inr ?_⟩
  have hf := followsLoop_twicePath
  obtain ⟨Pmin, hP, -⟩ := twicePath.existsUnique_isMinimalMatching (by norm_num)
  choose! J hJ using fun Q (hQ : Q ∈ twicePath.goodMatchings) =>
    (twicePath.existsUnique_isHeightSet hP
      (Finset.mem_filter.1 (Finset.mem_filter.1 hQ).1).2).exists
  have hd : 0 < 4 := hf.1.1
  have hgood : Pmin ∈ twicePath.goodMatchings := by
    refine (CrossingPath.mem_goodMatchings _).2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1⟩, ?_⟩
    rw [hP.eq_zero]
    refine (twicePath.good_iff hf.1 hd _).2 ?_
    cases twicePath.closingTurn hd <;> simp
  have hmin : J Pmin = ∅ :=
    (twicePath.existsUnique_isHeightSet hP hP.1).unique (hJ _ hgood)
      ⟨hP, hP.1, fun e => by simp⟩
  -- the auxiliary sum is one: the monomials absorb in one
  have hgen : ∀ i, (1 : AnnulusBand.P) + gens i = 1 := fun i => by
    funext j
    fin_cases i <;> fin_cases j <;> apply Tropical.untrop_injective <;>
      simp [gens, TropicalSemifield.gen, Pi.mulSingle, Function.update]
  have hle : ∀ p q : AnnulusBand.P, 1 + p = 1 → 1 + q = 1 → 1 + p * q = 1 := fun p q hp hq => by
    rw [show (1 : AnnulusBand.P) + p * q = 1 + p + p * q by rw [hp], add_assoc]
    conv_lhs => arg 2; arg 1; rw [← mul_one p]
    rw [← mul_add, hq, mul_one, hp]
  have hprod : ∀ Q, (1 : AnnulusBand.P) + ∏ j ∈ J Q, gens (twicePath.label j) = 1 := fun Q =>
    Finset.prod_induction _ (fun p => (1 : AnnulusBand.P) + p = 1) hle
      (by funext j; simp) fun j _ => hgen _
  have hone : ∀ A : Finset (Finset twicePath.SnakeEdge),
      (1 : WithZero AnnulusBand.P) +
        ∑ Q ∈ A, ((∏ j ∈ J Q, gens (twicePath.label j) : AnnulusBand.P) : WithZero AnnulusBand.P)
          = 1 := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert Q A hQ ih =>
      rw [Finset.sum_insert hQ, ← add_assoc, ← WithZero.coe_one, ← WithZero.coe_add, hprod Q,
        WithZero.coe_one, ih]
  refine ⟨4, twicePath, Pmin, J, 1,
    ⟨⟨_, .refl _, hf⟩, fun _ _ ⟨_, hη, h⟩ => (hf.length_eq h hη).le⟩, hP, hJ, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hgood, hmin, Finset.prod_empty, WithZero.coe_one]
    exact (hone _).symm
  have key := twicePath.sum_goodMatchings_eq_bandSum (seed gens).x
    (fun i => (SemifieldSeed.coeff (gens i) : AnnulusBand.F)) hf.1 hd
    (glue := fun d : Fin 2 × Fin 3 => ((![1, 0] : Fin 2 → Fin 2) d.1, 2))
    (fun j => by fin_cases j <;> rfl) hP J hJ
  have hb : twicePath.turnBits ++ [twicePath.closingTurn (show 0 < 4 by norm_num)] =
      [false, true, false, true] := by decide
  simp only [hb] at key
  have hsum : ∑ Q ∈ twicePath.goodMatchings,
      SemifieldSeed.coeff (∏ j ∈ J Q, (seed gens).y (twicePath.label j)) *
        twicePath.goodWeight hf.1 (seed gens).x Q =
      (∑ Q ∈ twicePath.goodMatchings,
        (∏ j ∈ J Q, (SemifieldSeed.coeff (gens (twicePath.label j)) : AnnulusBand.F)) *
          twicePath.matchingWeight (seed gens).x Q) /
        Sum.elim (seed gens).x (fun _ => 1) (twicePath.cutLabel hf.1.1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [twicePath.goodWeight_eq_div hf.1 _ hQ (by
      cases twicePath.cutLabel hf.1.1 <;> simp [x_ne_zero]), map_prod, mul_div_assoc]
    rfl
  rw [hsum, key, pow_zero, one_mul, map_one, one_mul]
  simp only [bandSum, stripState, stripStep, stripNext, CrossingPath.exitDart, twicePath,
    CrossingPath.cutLabel, Fin.prod_univ_four, cond_true, cond_false]
  simp [show AnnulusModel.realisation.triangulation.side = AnnulusModel.side from rfl,
    AnnulusModel.side, Sum.elim]
  field_simp
  ring

section Elements

open Cluster ClusterAlgebra SemifieldSeed SquareExample SquareModel

/-- The element of the core of the annulus as a curve, for coefficients one, is that of its band
graph, and no other. -/
theorem isCurveElement_core (z : AnnulusBand.F) :
    IsCurveElement AnnulusModel.realisation (AnnulusBand.seed 1) (Sum.inr TestLoops.core) z ↔
      z = ((AnnulusBand.seed 1).x 0 ^ 2 + 1 + (AnnulusBand.seed 1).x 1 ^ 2) /
        ((AnnulusBand.seed 1).x 0 * (AnnulusBand.seed 1).x 1) :=
  ⟨fun hz => (LoopElementTest.existsUnique_core 1).1.unique hz.2
    LoopElementTest.isLoopElement_core_one,
    fun e => ⟨fun _ hp => AnnulusModel.marked_subset_boundary hp,
      e ▸ LoopElementTest.isLoopElement_core_one⟩⟩

/-- On such a surface there is a loop whose element as a curve is its loop element, not that with
a kink. -/
theorem exists_core_curveElement : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ℓ : EssentialLoop (𝓡∂ 2) M) (v : AnnulusBand.F), v ≠ -v ∧
    (∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R (AnnulusBand.seed 1) ζ 0 v) ∧
      ∀ w, IsCurveElement R (AnnulusBand.seed 1) (Sum.inr ℓ) w ↔ w = v := by
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _,
    AnnulusModel.realisation, TestLoops.core, _, fun e => ?_,
    LoopElementTest.isLoopElement_core_one, isCurveElement_core⟩
  have h2 := eq_neg_iff_add_eq_zero.1 e
  rw [← two_mul] at h2
  refine (mul_eq_zero.1 h2).elim (fun hz => LoopElementTest.two_ne_neg_two 1
    (by rw [hz, neg_zero])) fun hz => ?_
  obtain ⟨ζ, hζ, hv⟩ := LoopElementTest.isLoopElement_core_one
  exact (LoopElementTest.existsUnique_core 1).2 ζ hζ (hz ▸ hv)

/-- The square has no essential loop. -/
theorem square_no_loop : IsEmpty (EssentialLoop (𝓡∂ 2) SquareModel.marked) :=
  ⟨fun ℓ => by
    induction ℓ using Quot.ind with
    | _ L =>
      exact LoopTest.disc_no_loop _ (fun _ h => SquareModel.marked_subset_boundary h) L.1 L.2⟩

/-- A tile has two perfect matchings. -/
theorem card_perfectMatchings_one {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E}
    (c : CrossingPath side 1) : c.perfectMatchings.card = 2 := by
  rw [Finset.card_eq_sum_ones, c.sum_perfectMatchings one_pos]
  simp [CrossingPath.heightLists, CrossingPath.turnBits, stripPaths]

/-- All sides of a tile of the cut square are segments, of weight one. -/
theorem matchingWeight_square {A : Type*} [Field A]
    (c : CrossingPath CutSquare.realisation.triangulation.side 1) (w : Fin 1 → A)
    (Q : Finset c.SnakeEdge) : c.matchingWeight w Q = 1 := by
  have key : ∀ (f : Fin 2) (k : Fin 3), CutSquare.side f k = Sum.inl 0 →
      (CutSquare.side f (k + 1)).isRight = true ∧ (CutSquare.side f (k + 2)).isRight = true := by
    decide
  refine Finset.prod_eq_one fun e _ => ?_
  obtain ⟨⟨j, i⟩, _⟩ := e
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  have hl : c.label 0 = 0 := Fin.fin_one_eq_zero (c.label 0)
  obtain ⟨h1, h2⟩ := key _ _ ((c.side_exit 0).trans (congrArg Sum.inl hl))
  obtain ⟨h3, h4⟩ := key _ _ ((c.side_entry 0).trans (congrArg Sum.inl hl))
  have : ∀ l : Fin 1 ⊕ Fin 4, l.isRight = true → Sum.elim w (fun _ => 1) l = 1 := by
    rintro (l | l) hl
    exacts [absurd hl (by simp), rfl]
  fin_cases i <;> exact this _ (by first | exact h1 | exact h2 | exact h3 | exact h4)

/-- In the square the element of the cut diagonal is `x`, that of the other one, from the two
matchings of its tile, is `2 / x`, and no other number. -/
theorem isCurveElement_square (z : RankOneExample.F) :
    (IsCurveElement CutSquare.realisation RankOneExample.seed (Sum.inl (diameterArc 1)) z ↔
        z = RankOneExample.seed.x 0) ∧
      (IsCurveElement CutSquare.realisation RankOneExample.seed (Sum.inl (diameterArc 0)) z ↔
        z = 2 / RankOneExample.seed.x 0) := by
  have hnot : diameterArc 0 ∉ Set.range CutSquare.arcs := by
    rintro ⟨i, e⟩
    exact CrossingTest.not_follows_zero CutSquare.inside
      (e ▸ CrossingTest.isCrossingSequence_inside.1)
  have hone : ∀ p : RankOneExample.P, p = 1 := fun p => Subsingleton.elim _ _
  have hbd : ∀ p ∈ SquareModel.marked, p ∈ (𝓡∂ 2).boundary _ :=
    fun p hp => SquareModel.marked_subset_boundary hp
  refine ⟨⟨?_, fun e => ⟨hbd, Or.inl ⟨0, rfl, e⟩⟩⟩, ⟨?_, fun e => ⟨hbd, Or.inr ⟨hnot, ?_⟩⟩⟩⟩
  · rintro ⟨-, ⟨i, -, e⟩ | ⟨hne, -⟩⟩
    · exact Fin.fin_one_eq_zero i ▸ e
    · exact absurd ⟨0, rfl⟩ hne
  · rintro ⟨-, ⟨i, e, -⟩ | ⟨-, d, q, Pmin, J, s, hq, -, -, -, he⟩⟩
    · exact absurd ⟨i, e⟩ hnot
    obtain rfl := CrossingTest.length_eq_one d q hq
    simp only [RankOneExample.coeff_eq_one, matchingWeight_square, one_mul, Finset.sum_const,
      card_perfectMatchings_one, Fin.prod_univ_one, Fin.fin_one_eq_zero (q.label 0)] at he
    rw [eq_div_iff RankOneExample.x_ne_zero, mul_comm]
    simpa using he
  · have hd : 0 < 1 := one_pos
    obtain ⟨Pmin, hmin, -⟩ := CutSquare.across.existsUnique_isMinimalMatching hd
    choose! J hJ using fun Q hQ =>
      (CutSquare.across.existsUnique_isHeightSet (P := Q) hmin hQ).exists
    refine ⟨1, CutSquare.across, Pmin, J, 1, CrossingTest.isCrossingSequence_across, hmin, hJ,
      ?_, ?_⟩
    · have two : ((1 : RankOneExample.P) : WithZero RankOneExample.P) + 1 = 1 := by
        rw [← WithZero.coe_one, ← WithZero.coe_add]
        exact congrArg _ (hone _)
      simp only [hone (∏ j ∈ J _, RankOneExample.seed.y (CutSquare.across.label j)),
        Finset.sum_const, card_perfectMatchings_one, two_nsmul]
      exact two.symm
    · simp only [RankOneExample.coeff_eq_one, matchingWeight_square, one_mul, Finset.sum_const,
        card_perfectMatchings_one, Fin.prod_univ_one,
        Fin.fin_one_eq_zero (CutSquare.across.label 0)]
      rw [e, mul_div_cancel₀ _ RankOneExample.x_ne_zero]
      simp

/-- So in the square every curve has exactly one element, and there is no loop. The
diagonal crosses the other once, with all sides of its tile of weight one. -/
theorem exists_square : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (γ : Arc (𝓡∂ 2) M),
    IsEmpty (EssentialLoop (𝓡∂ 2) M) ∧ (∀ c, ∃! z, IsCurveElement R RankOneExample.seed c z) ∧
      IsCurveElement R RankOneExample.seed (Sum.inl (T 0)) (RankOneExample.seed.x 0) ∧
      γ ∉ Set.range T ∧
      (∀ (d : ℕ) (q : CrossingPath R.triangulation.side d), q.IsCrossingSequence γ →
        d = 1 ∧ ∀ Q, q.matchingWeight RankOneExample.seed.x Q = 1) ∧
      IsCurveElement R RankOneExample.seed (Sum.inl γ) (2 / RankOneExample.seed.x 0) := by
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, CutSquare.arcs,
    CutSquare.realisation, diameterArc 0, square_no_loop, ?_,
    (isCurveElement_square _).1.2 rfl, ?_, ?_, (isCurveElement_square _).2.2 rfl⟩
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := fact_finrank_plane
    exact fun c => existsUnique_element CutSquare.isBordered CutSquare.forall_mem_boundary
      CutSquare.isIdealTriangulation.1 CutSquare.isIdealTriangulation.2 CutSquare.realisation _ c
  · rintro ⟨i, e⟩
    exact CrossingTest.not_follows_zero CutSquare.inside
      (e ▸ CrossingTest.isCrossingSequence_inside.1)
  · intro d q hq
    obtain rfl := CrossingTest.length_eq_one d q hq
    exact ⟨rfl, fun Q => matchingWeight_square q _ Q⟩

/-- With a coefficient `y` the diagonal of the square that crosses the other has
`(1 + y) / ((1 ⊕ y) x)`: the two matchings give `1` and `y`, and the auxiliary sum is taken in the
semifield. The diagonal crosses once, with all sides of its tile of weight one. -/
theorem exists_square_separation : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (γ : Arc (𝓡∂ 2) M),
    γ ∉ Set.range T ∧
      (∀ (d : ℕ) (q : CrossingPath R.triangulation.side d), q.IsCrossingSequence γ →
        d = 1 ∧ ∀ (x : Fin 1 → RankOneCoeff.F) Q, q.matchingWeight x Q = 1) ∧
      ∀ (y : RankOneCoeff.P) (z : RankOneCoeff.F),
        IsCurveElement R (RankOneCoeff.seed y) (Sum.inl γ) z ↔
          SemifieldSeed.coeff (1 + y) * (RankOneCoeff.seed y).x 0 * z =
            1 + SemifieldSeed.coeff y := by
  have hnot : diameterArc 0 ∉ Set.range CutSquare.arcs := by
    rintro ⟨i, e⟩
    exact CrossingTest.not_follows_zero CutSquare.inside
      (e ▸ CrossingTest.isCrossingSequence_inside.1)
  have hw : ∀ (c : CrossingPath CutSquare.realisation.triangulation.side 1)
      (x : Fin 1 → RankOneCoeff.F) Q, c.matchingWeight x Q = 1 :=
    fun c x Q => matchingWeight_square c x Q
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, CutSquare.arcs,
    CutSquare.realisation, diameterArc 0, hnot, ?_, fun y z => ?_⟩
  · intro d q hq
    obtain rfl := CrossingTest.length_eq_one d q hq
    exact ⟨rfl, hw q⟩
  have sums : ∀ (c : CrossingPath CutSquare.realisation.triangulation.side 1)
      (Pmin : Finset c.SnakeEdge) (J : Finset c.SnakeEdge → Finset (Fin 1)),
      c.IsMinimalMatching Pmin →
      (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
      (∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, (RankOneCoeff.seed y).y (c.label j) :
          RankOneCoeff.P) : WithZero RankOneCoeff.P)) = ((1 + y : RankOneCoeff.P) : WithZero _) ∧
        ∑ Q ∈ c.perfectMatchings, SemifieldSeed.coeff (∏ j ∈ J Q,
            (RankOneCoeff.seed y).y (c.label j)) * c.matchingWeight (RankOneCoeff.seed y).x Q =
          1 + (SemifieldSeed.coeff y : RankOneCoeff.F) := by
    intro c Pmin J hmin hJ
    constructor
    · rw [c.sum_heightSets_one hmin J hJ fun A => ((∏ j ∈ A, (RankOneCoeff.seed y).y (c.label j) :
        RankOneCoeff.P) : WithZero RankOneCoeff.P), ← WithZero.coe_add]
      simp [RankOneCoeff.seed]
    · simp only [hw, mul_one]
      rw [c.sum_heightSets_one hmin J hJ fun A => (SemifieldSeed.coeff
        (∏ j ∈ A, (RankOneCoeff.seed y).y (c.label j)) : RankOneCoeff.F)]
      simp [RankOneCoeff.seed]
  constructor
  · rintro ⟨-, ⟨i, e, -⟩ | ⟨-, d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩⟩
    · exact absurd ⟨i, e⟩ hnot
    obtain rfl := CrossingTest.length_eq_one d q hq
    obtain ⟨h1, h2⟩ := sums q Pmin J hmin hJ
    obtain rfl : s = 1 + y := WithZero.coe_inj.1 (hs.trans h1)
    rw [h2, Fin.prod_univ_one, Fin.fin_one_eq_zero (q.label 0)] at he
    exact he
  · intro he
    obtain ⟨Pmin, hmin, -⟩ := CutSquare.across.existsUnique_isMinimalMatching one_pos
    choose! J hJ using fun Q hQ =>
      (CutSquare.across.existsUnique_isHeightSet (P := Q) hmin hQ).exists
    obtain ⟨h1, h2⟩ := sums CutSquare.across Pmin J hmin hJ
    exact ⟨fun p hp => SquareModel.marked_subset_boundary hp, Or.inr ⟨hnot, 1, CutSquare.across,
      Pmin, J, 1 + y, CrossingTest.isCrossingSequence_across, hmin, hJ, h1.symm,
      by rw [h2, Fin.prod_univ_one, Fin.fin_one_eq_zero (CutSquare.across.label 0)]; exact he⟩⟩

/-- In the disc with one puncture, whose triangle is self-folded, nothing is an element, not
even the variable of the one arc. -/
theorem exists_punctured : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (R : Realisation o T), (∃ p ∈ M, p ∉ (𝓡∂ 2).boundary S) ∧
      ∀ c (z : RankOneExample.F), ¬ IsCurveElement R RankOneExample.seed c z := by
  have hp : SquareModel.point 0 0 (by norm_num) ∉ (𝓡∂ 2).boundary SquareModel.Disc := fun h => by
    rw [SquareModel.mem_boundary_iff] at h
    simp [SquareModel.point] at h
  exact ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, FoldedModel.realisation,
    ⟨_, by simp [FoldedModel.marked], hp⟩, fun c z h => hp (h.1 _ (by simp [FoldedModel.marked]))⟩

end Elements

/-! ### An arc with five crossings -/

section Winding

open Cluster ClusterAlgebra Surface.CutExamples
open scoped Real unitInterval

/-- The arc winding three times round the annulus is none of the two arcs of the triangulation. -/
theorem winding_notMem : WindingArc.arc ∉ Set.range AnnulusModel.arcs := by
  rintro ⟨i, hi⟩
  obtain ⟨w, -, hr, w0, w1, θ, hθ, hd⟩ := WindingArc.turnsThrice (C := AnnulusModel.chord i)
    ⟨AnnulusModel.isSimpleArcCurve_chord i, hi⟩
  have hσ : Continuous fun s : I => annulusHeight (w s) := by
    have := continuous_annulusHeight
    fun_prop
  let θ' : C(I, ℝ) := ⟨fun s => 2 * π * (![1 - annulusHeight (w s), 0] i), by
    fin_cases i <;> simp <;> fun_prop⟩
  have hθ' : ∀ s, Circle.exp (θ' s) = WindingArc.angle (w s) := fun s => by
    obtain ⟨t, ht⟩ : w s ∈ AnnulusModel.chord i := hr ▸ (⟨s, rfl⟩ : w s ∈ Set.range w)
    simp only [θ', ContinuousMap.coe_mk, ← ht, AnnulusModel.annulusHeight_path]
    simp [AnnulusModel.path, AnnulusModel.armPoint, WindingArc.angle_point]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, θ 0 = θ' 0 + m * (2 * π) :=
    Circle.exp_eq_exp.1 ((hθ 0).trans (hθ' 0).symm)
  have e : θ = ⟨fun s => θ' s + m * (2 * π), by fun_prop⟩ := ContinuousMap.ext fun s => congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq θ.continuous (by fun_prop)
      (funext fun s => (hθ s).trans (by
        simp [Circle.exp_add, hθ'])) 0 hm) s
  rw [e] at hd
  simp [θ', w0, w1, AnnulusModel.annulusHeight_marks.1, AnnulusModel.annulusHeight_marks.2] at hd
  fin_cases i
  all_goals (simp at hd; try nlinarith [Real.pi_pos])

/-- With coefficients one the arc winding three times, whose snake graph has five tiles and which
crosses the arcs in turn, has the element `(x₁⁶ + 3 x₁⁴ + 2 x₀² x₁² + 3 x₁² + x₀⁴ + 2 x₀² + 1) /
(x₀³ x₁²)`, with thirteen matchings, and no other. -/
theorem isCurveElement_winding (z : AnnulusBand.F) :
    let x := (AnnulusBand.seed 1).x
    IsCurveElement AnnulusModel.realisation (AnnulusBand.seed 1) (Sum.inl WindingArc.arc) z ↔
      z = (x 1 ^ 6 + 3 * x 1 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + 3 * x 1 ^ 2 + x 0 ^ 4 + 2 * x 0 ^ 2 +
        1) / (x 0 ^ 3 * x 1 ^ 2) := by
  classical
  intro x
  obtain ⟨Pmin, hmin, -⟩ := WindingArc.path.existsUnique_isMinimalMatching (by norm_num)
  choose! J hJ using fun Q (hQ : WindingArc.path.IsPerfectMatching Q) =>
    (WindingArc.path.existsUnique_isHeightSet hmin hQ).exists
  have hone : ∀ A : Finset (Finset WindingArc.path.SnakeEdge), A.Nonempty →
      ∑ _Q ∈ A, ((1 : AnnulusBand.P) : WithZero AnnulusBand.P) = (1 : AnnulusBand.P) := by
    intro A hA
    induction hA using Finset.Nonempty.cons_induction with
    | singleton a => exact Finset.sum_singleton _ _
    | cons a A ha hA ih =>
      rw [Finset.sum_cons, ih, ← WithZero.coe_add]
      refine congrArg _ (funext fun i => ?_)
      simp
  have hz₀ : IsCurveElement AnnulusModel.realisation (AnnulusBand.seed 1) (Sum.inl WindingArc.arc)
      ((x 1 ^ 6 + 3 * x 1 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + 3 * x 1 ^ 2 + x 0 ^ 4 + 2 * x 0 ^ 2 + 1) /
        (x 0 ^ 3 * x 1 ^ 2)) := by
    refine ⟨AnnulusModel.forall_mem_boundary, Or.inr ⟨winding_notMem, 5, WindingArc.path, Pmin, J,
      1, WindingArc.isCrossingSequence, hmin, hJ, ?_, ?_⟩⟩
    · exact ((Finset.sum_congr rfl fun Q _ => by simp [AnnulusBand.seed]).trans
        (hone _ ⟨Pmin, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.1⟩⟩)).symm
    have key := WindingArc.path.sum_perfectMatchings_eq_stripSum (AnnulusBand.seed 1).x
      (fun _ => (1 : AnnulusBand.F)) (by norm_num)
      (glue := fun d : Fin 2 × Fin 3 => ((![1, 0] : Fin 2 → Fin 2) d.1, 2))
      (fun j => by fin_cases j <;> rfl) hmin J hJ
    have hb : WindingArc.path.turnBits = [false, true, false, true] := by decide
    simp only [Finset.prod_const_one, one_mul, hb] at key
    have h0 := AnnulusBand.x_ne_zero 1 0
    have h1 := AnnulusBand.x_ne_zero 1 1
    rw [map_one, one_mul, Finset.sum_congr rfl fun Q (_ : Q ∈ WindingArc.path.perfectMatchings) =>
      show SemifieldSeed.coeff (∏ j ∈ J Q, (AnnulusBand.seed 1).y (WindingArc.path.label j)) *
        WindingArc.path.matchingWeight (AnnulusBand.seed 1).x Q =
          WindingArc.path.matchingWeight (AnnulusBand.seed 1).x Q by simp [AnnulusBand.seed], key]
    simp only [stripSum, stripStart, stripNext, CrossingPath.exitDart, WindingArc.path,
      Fin.prod_univ_five, cond_true, cond_false]
    simp [show AnnulusModel.realisation.triangulation.side = AnnulusModel.side from rfl,
      AnnulusModel.side, Sum.elim, x]
    field_simp
    ring
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := fact_finrank_plane
  exact ⟨fun hz => (existsUnique_element AnnulusModel.isBordered AnnulusModel.forall_mem_boundary
    AnnulusModel.isIdealTriangulation.1 AnnulusModel.isIdealTriangulation.2
    AnnulusModel.realisation (AnnulusBand.seed 1) _).unique hz hz₀, fun e => e ▸ hz₀⟩

/-- So on some surface there is an arc of which every crossing sequence has five crossings, with
thirteen matchings of total weight `v` times the crossing monomial, each crossing counted, and
`v` is its one element. -/
theorem exists_winding : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (γ : Arc (𝓡∂ 2) M),
    let x := (AnnulusBand.seed 1).x
    let v := (x 1 ^ 6 + 3 * x 1 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 + 3 * x 1 ^ 2 + x 0 ^ 4 + 2 * x 0 ^ 2 +
      1) / (x 0 ^ 3 * x 1 ^ 2)
    γ ∉ Set.range T ∧
      (∀ (d : ℕ) (q : CrossingPath R.triangulation.side d), q.IsCrossingSequence γ →
        d = 5 ∧ ∑ Q ∈ q.perfectMatchings, q.matchingWeight x Q = v * ∏ j, x (q.label j)) ∧
      ∀ z, IsCurveElement R (AnnulusBand.seed 1) (Sum.inl γ) z ↔ z = v := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := fact_finrank_plane
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, AnnulusModel.arcs,
    AnnulusModel.realisation, WindingArc.arc, winding_notMem, fun d q hq => ?_,
    fun z => isCurveElement_winding z⟩
  obtain rfl : d = 5 :=
    le_antisymm (hq.2 5 _ WindingArc.follows) (WindingArc.five_le hq.1)
  obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching (by norm_num)
  choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
    (q.existsUnique_isHeightSet hmin hQ).exists
  obtain ⟨w, hw⟩ := exists_forall_sum_perfectMatchings_eq (S₀ := AnnulusBand.seed 1)
    AnnulusModel.isBordered AnnulusModel.forall_mem_boundary AnnulusModel.isIdealTriangulation.1
    AnnulusModel.isIdealTriangulation.2 AnnulusModel.realisation (AnnulusModel.seed_B 1)
    winding_notMem
  obtain ⟨s, hs, -, he⟩ := hw 5 q hq Pmin J hmin hJ
  have hv : w = _ := (isCurveElement_winding w).1 ⟨AnnulusModel.forall_mem_boundary,
    Or.inr ⟨winding_notMem, 5, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩⟩
  have hone : ∀ A : Finset (Finset q.SnakeEdge), A.Nonempty →
      ∑ _Q ∈ A, ((1 : AnnulusBand.P) : WithZero AnnulusBand.P) = (1 : AnnulusBand.P) := by
    intro A hA
    induction hA using Finset.Nonempty.cons_induction with
    | singleton a => exact Finset.sum_singleton _ _
    | cons a A ha hA ih =>
      rw [Finset.sum_cons, ih, ← WithZero.coe_add]
      refine congrArg _ (funext fun i => ?_)
      simp
  obtain rfl : s = 1 := WithZero.coe_inj.1 (hs.trans
    ((Finset.sum_congr rfl fun Q _ => by simp [AnnulusBand.seed]).trans
      (hone _ ⟨Pmin, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin.1⟩⟩)))
  refine ⟨rfl, ?_⟩
  rw [map_one, one_mul, hv] at he
  rw [mul_comm, he]
  exact Finset.sum_congr rfl fun Q _ => by simp [AnnulusBand.seed]

end Winding

/-! ### Two crossings for principal coefficients -/

section Principal

open Cluster ClusterAlgebra FurtherTheory
open scoped Classical

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F (Fin 2)} {z : F}

/-- The diagonal of the pentagon that crosses the diagonals `1` and `0` of the triangulation, in
this order, has for every seed this element and no other. The heights of its three matchings give
`1`, `y₀` and `y₀ y₁`, and not `1`, `y₁` and `y₀ y₁`. -/
theorem isCurveElement_pentagon :
    IsCurveElement PentagonModel.realisation S₀ (Sum.inl PentagonArc.arc) z ↔
      SemifieldSeed.coeff (1 + S₀.y 0 + S₀.y 0 * S₀.y 1) * (S₀.x 0 * S₀.x 1) * z =
        S₀.x 1 + SemifieldSeed.coeff (S₀.y 0) +
          SemifieldSeed.coeff (S₀.y 0) * SemifieldSeed.coeff (S₀.y 1) * S₀.x 0 := by
  have sums : ∀ {d : ℕ} {c : CrossingPath PentagonModel.realisation.triangulation.side d}
      (_ : c.IsCrossingSequence PentagonArc.arc) {Pmin : Finset c.SnakeEdge}
      {J : Finset c.SnakeEdge → Finset (Fin d)}, c.IsMinimalMatching Pmin →
      (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
      ((1 + S₀.y 0 + S₀.y 0 * S₀.y 1 : P) : WithZero P) =
          ∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
        ∑ Q ∈ c.perfectMatchings,
            SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.matchingWeight S₀.x Q =
          S₀.x 1 + SemifieldSeed.coeff (S₀.y 0) +
            SemifieldSeed.coeff (S₀.y 0) * SemifieldSeed.coeff (S₀.y 1) * S₀.x 0 := by
    intro d c hc Pmin J hmin hJ
    constructor
    · let _ := RankTwo.semiringWithZero P
      have key := (PentagonArc.sum_perfectMatchings hc (A := WithZero P) (fun _ => 1)
        (fun i => ((S₀.y i : P) : WithZero P)) hmin J hJ).2
      simp only [matchingWeight_one, mul_one] at key
      rw [show (∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P)) =
        ∑ Q ∈ c.perfectMatchings, ∏ j ∈ J Q, ((S₀.y (c.label j) : P) : WithZero P) from
        Finset.sum_congr rfl fun Q _ => map_prod WithZero.coeMonoidHom _ _]
      exact key.symm
    · simp only [map_prod]
      exact (PentagonArc.sum_perfectMatchings hc S₀.x
        (fun i => SemifieldSeed.coeff (S₀.y i)) hmin J hJ).2
  constructor
  · rintro ⟨-, ⟨i, e, -⟩ | ⟨-, d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩⟩
    · exact absurd ⟨i, e⟩ PentagonArc.notMem_range_arcs
    obtain ⟨h1, h2⟩ := sums hq hmin hJ
    obtain rfl : s = _ := WithZero.coe_inj.1 (hs.trans h1.symm)
    rw [h2, (PentagonArc.sum_perfectMatchings hq S₀.x S₀.x hmin J hJ).1] at he
    exact he
  · intro he
    have hq := PentagonArc.isCrossingSequence
    obtain ⟨Pmin, hmin, -⟩ := PentagonArc.path.existsUnique_isMinimalMatching two_pos
    choose! J hJ using fun Q hQ =>
      (PentagonArc.path.existsUnique_isHeightSet (P := Q) hmin hQ).exists
    obtain ⟨h1, h2⟩ := sums hq hmin hJ
    refine ⟨PentagonArc.mem_boundary, Or.inr ⟨PentagonArc.notMem_range_arcs, 2, PentagonArc.path,
      Pmin, J, _, hq, hmin, hJ, h1, ?_⟩⟩
    rw [h2, (PentagonArc.sum_perfectMatchings hq S₀.x S₀.x hmin J hJ).1]
    exact he

/-- For a seed with the matrix of the cut pentagon this is the variable that the mutations at `0`
and then at `1` give, so the heights go the way of the mutations. -/
theorem isCurveElement_pentagon_mutate (hB : S₀.B = PentagonModel.realisation.matrix) :
    IsCurveElement PentagonModel.realisation S₀ (Sum.inl PentagonArc.arc) z ↔
      z = ((S₀.mutate 0).mutate 1).x 1 := by
  replace hB := hB.trans PentagonTest.matrix_realisation
  have hM : matrixMutation id (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 = !![0, -1; 1, 0] := by
    decide
  have h0 := S₀.algebraicIndependent.ne_zero 0
  have h1 := S₀.algebraicIndependent.ne_zero 1
  have hc : ∀ p : P, (SemifieldSeed.coeff p : F) ≠ 0 := fun p => ((Group.isUnit p).map _).ne_zero
  have hs : S₀.y 1 * S₀.y 0 * (S₀.y 0 + 1)⁻¹ + 1 =
      (1 + S₀.y 0 + S₀.y 0 * S₀.y 1) * (S₀.y 0 + 1)⁻¹ := by
    rw [CoefficientSemifield.add_mul, add_comm 1 (S₀.y 0), mul_inv_cancel, add_comm,
      mul_comm (S₀.y 0)]
  have hx0 : (S₀.mutate 0).x 0 = (SemifieldSeed.coeff (S₀.y 0) + S₀.x 1) /
      (SemifieldSeed.coeff (S₀.y 0 + 1) * S₀.x 0) := by
    simp [SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, hB, Fin.prod_univ_two]
  have hx1 : (S₀.mutate 0).x 1 = S₀.x 1 := by simp [SemifieldSeed.mutate]
  have hy1 : (S₀.mutate 0).y 1 = S₀.y 1 * S₀.y 0 * (S₀.y 0 + 1)⁻¹ := by
    simp [SemifieldSeed.mutate, hB]
  have hB' : (S₀.mutate 0).B = !![0, -1; 1, 0] := by
    rw [← hM, ← hB]; rfl
  have hx : ((S₀.mutate 0).mutate 1).x 1 =
      (SemifieldSeed.coeff ((S₀.mutate 0).y 1) + (S₀.mutate 0).x 0) /
        (SemifieldSeed.coeff ((S₀.mutate 0).y 1 + 1) * (S₀.mutate 0).x 1) := by
    rw [SemifieldSeed.mutate]
    simp [SemifieldSeed.exchangeVariable, hB', Fin.prod_univ_two]
  rw [isCurveElement_pentagon, hx, hx0, hx1, hy1, hs]
  simp only [map_mul, map_inv]
  have ha := hc (1 + S₀.y 0 + S₀.y 0 * S₀.y 1)
  have hb := hc (S₀.y 0 + 1)
  constructor
  · intro h
    field_simp
    linear_combination h
  · rintro rfl
    field_simp
    ring

/-- Where the coefficients are principal, one absorbs their products. -/
theorem one_add_prod {y : Fin 2 → P} (hy : IsTropicalSemifield y) (J : Finset (Fin 2)) :
    1 + ∏ j ∈ J, y j = 1 := by
  have h := sum_coe_eq_one hy id (A := Finset.univ) (b := true)
    (J := fun b => cond b ∅ J) (Finset.mem_univ _) rfl
  rw [Fintype.sum_bool] at h
  exact WithZero.coe_inj.1 (by simpa using h)

/-- For principal coefficients the diagonal of the pentagon has the element
`(x₁ + y₀ + y₀ y₁ x₀) / (x₀ x₁)`. -/
theorem isCurveElement_pentagon_principal (hy : IsTropicalSemifield S₀.y) :
    IsCurveElement PentagonModel.realisation S₀ (Sum.inl PentagonArc.arc) z ↔
      z = (S₀.x 1 + SemifieldSeed.coeff (S₀.y 0) + SemifieldSeed.coeff (S₀.y 0) *
        SemifieldSeed.coeff (S₀.y 1) * S₀.x 0) / (S₀.x 0 * S₀.x 1) := by
  have h1 := one_add_prod hy {0}
  have h2 := one_add_prod hy Finset.univ
  rw [Finset.prod_singleton] at h1
  rw [Fin.prod_univ_two] at h2
  rw [isCurveElement_pentagon, h1, h2, map_one, one_mul, eq_div_iff (mul_ne_zero
    (S₀.algebraicIndependent.ne_zero 0) (S₀.algebraicIndependent.ne_zero 1)), mul_comm z]

/-- For principal coefficients the core of the annulus, which crosses both arcs, has the element
`(x₀² + y₁ + y₀ y₁ x₁²) / (x₀ x₁)`. -/
theorem isCurveElement_core_principal (hy : IsTropicalSemifield S₀.y) :
    IsCurveElement AnnulusModel.realisation S₀ (Sum.inr TestLoops.core) z ↔
      z = (S₀.x 0 ^ 2 + SemifieldSeed.coeff (S₀.y 1) +
        SemifieldSeed.coeff (S₀.y 0 * S₀.y 1) * S₀.x 1 ^ 2) / (S₀.x 0 * S₀.x 1) := by
  have h1 := one_add_prod hy {1}
  have h2 := one_add_prod hy Finset.univ
  rw [Finset.prod_singleton] at h1
  rw [Fin.prod_univ_two] at h2
  rw [IsCurveElement, and_iff_right fun _ hp => AnnulusModel.marked_subset_boundary hp,
    LoopElementTest.isLoopElement_core_iff, add_comm (S₀.y 1), h1, add_comm, h2, map_one, one_mul,
    eq_div_iff (mul_ne_zero (S₀.algebraicIndependent.ne_zero 0)
      (S₀.algebraicIndependent.ne_zero 1)), mul_comm z, add_assoc]

end Principal

/-! ### A curve that crosses itself -/

section SelfCrossing

open Cluster ClusterAlgebra
open scoped Classical

set_option synthInstance.maxSize 1000 in
/-- In the annulus a path with two crossings is closed. -/
theorem isClosed_annulus (q : CrossingPath AnnulusModel.realisation.triangulation.side 2) :
    q.IsClosed := by
  have key : ∀ (F : Fin 3 → Fin 2) (X N : Fin 2 → Fin 3),
      (∀ j : Fin 2, ∃ l, AnnulusBand.sides (F j.castSucc) (X j) = Sum.inl l ∧
        AnnulusBand.sides (F j.succ) (N j) = Sum.inl l ∧ (F j.castSucc, X j) ≠ (F j.succ, N j)) →
      N 0 ≠ X 1 → F 0 = F 2 ∧ N 1 ≠ X 0 := by
    unfold AnnulusBand.sides
    decide +kernel
  obtain ⟨h1, h2⟩ := key q.face q.exit q.entry
    (fun j => ⟨q.label j, q.side_exit j, q.side_entry j, q.exit_ne_entry j⟩)
    (q.entry_ne_exit 0 1 rfl)
  refine ⟨two_pos, h1, fun i j hi hj => ?_⟩
  obtain rfl : i = 1 := Fin.ext (by simpa using hi)
  obtain rfl : j = 0 := Fin.ext hj
  exact h2

open FurtherTheory.TwiceRound in
/-- The path that leaves a mark of the annulus, goes twice round and comes back crosses itself once
and each arc of the triangulation once. One smoothing of its self-crossing is the core beside a
boundary circle, the other cuts out a monogon, so for every seed it has the element of the core. -/
theorem isCurveElement_twiceRound {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F (Fin 2)} {z : F} :
    IsCurveElement AnnulusModel.realisation S₀ (.inl (.inr (.inl
        ⟨mark, mark, once.trans once⟩, 0))) z ↔
      IsCurveElement AnnulusModel.realisation S₀ (Sum.inr core) z := by
  let q := FurtherTheory.TwiceRound.path
  have hq := isClosed_annulus q
  have hside := sides_realisation
  -- the three matchings are all good
  have hgood : q.goodMatchings = q.perfectMatchings := by
    obtain ⟨-, G, hinj, hG, -⟩ := AnnulusBand.exists_data hside hq ℚ
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_trans ?_
      (Finset.card_le_card_of_injOn (s := Finset.univ) G (fun i _ => (hG _).2 ⟨i, rfl⟩) hinj.injOn))
    rw [Finset.card_eq_sum_ones, q.sum_perfectMatchings two_pos]
    obtain ⟨b, hb⟩ : ∃ b, q.turnBits = [b] := ⟨_, rfl⟩
    rw [CrossingPath.heightLists, hb]
    cases b <;> simp [stripPaths]
  -- the cut edge is a segment, of weight one
  have hcut : (q.cutLabel two_pos).isRight = true := by
    have key : ∀ k : Fin 4, ((AnnulusBand.band k).cutLabel two_pos).isRight = true := by
      unfold CrossingPath.cutLabel
      decide +kernel
    obtain ⟨k, hk⟩ := AnnulusBand.exists_eq_band hq
    exact hk ▸ key k
  obtain ⟨e, hcut⟩ := Sum.isRight_iff.1 hcut
  have hweight : ∀ Q ∈ q.perfectMatchings, q.matchingWeight S₀.x Q = q.goodWeight hq S₀.x Q := by
    intro Q hQ
    rw [← hgood] at hQ
    exact (q.goodWeight_mul_cut hq S₀.x (q.mem_goodMatchings.1 hQ).2).symm.trans (by
      rw [hcut, Sum.elim_inr, mul_one])
  obtain ⟨v, ⟨Pmin, J, s, hmin, hJ, hs, he⟩, -⟩ :=
    FurtherTheory.existsUnique_isMatchingQuotient S₀ two_pos q
  have hv : IsCurveElement AnnulusModel.realisation S₀ (.inl (.inr (.inl
      ⟨mark, mark, once.trans once⟩, 0))) v :=
    ⟨AnnulusModel.forall_mem_boundary, v, by rw [pow_zero, one_mul], Or.inr (Or.inr ⟨2, q, Pmin, J,
      s, two_pos, ⟨_, _, _, once_trans_once_homotopic, passesThrough⟩, fun _ _ ⟨_, _, _, hη, hP⟩ =>
        two_le (once_trans_once_homotopic.symm.trans hη) hP, hmin, hJ, hs, he⟩)⟩
  have hJ' : ∀ Q ∈ q.goodMatchings, q.IsHeightSet Pmin Q (J Q) := fun Q hQ =>
    hJ Q (Finset.mem_filter.1 (hgood ▸ hQ)).2
  have hv' : IsCurveElement AnnulusModel.realisation S₀ (Sum.inr core) v := by
    refine ⟨AnnulusModel.forall_mem_boundary, (LoopElementTest.isLoopElement_core_iff S₀ v).2 ?_⟩
    rw [Finset.sum_congr rfl fun Q hQ => by rw [hweight Q hQ],
      AnnulusBand.prod_label hside hq] at he
    rw [← hgood] at hs he
    simp only [AnnulusBand.prod_image_label hside hq] at hs he
    rw [AnnulusBand.sum_values hside hq hmin hJ' S₀.x
      fun K _ => ((∏ i ∈ K, S₀.y i : P) : WithZero P)] at hs
    rw [AnnulusBand.sum_values hside hq hmin hJ' S₀.x
      fun K v => SemifieldSeed.coeff (∏ i ∈ K, S₀.y i) * v] at he
    simp only [Finset.prod_empty, Finset.prod_singleton, Fin.prod_univ_two, ← WithZero.coe_add,
      WithZero.coe_inj] at hs
    rw [show S₀.y 0 * S₀.y 1 + (S₀.y 1 + 1) = s by
      rw [hs, add_comm 1, add_comm (S₀.y 1) (S₀.y 0 * S₀.y 1), add_assoc], he]
    simp [Fin.prod_univ_two]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := fact_finrank_plane
  have h := fun c => existsUnique_element AnnulusModel.isBordered AnnulusModel.forall_mem_boundary
    AnnulusModel.isIdealTriangulation.1 AnnulusModel.isIdealTriangulation.2
    AnnulusModel.realisation S₀ c
  exact ⟨fun hz => (h _).unique hz hv ▸ hv', fun hz => (h _).unique hz hv' ▸ hv⟩

open FurtherTheory.TwiceRound in
/-- A boundary circle has the element `1`. That it comes back to its mark does not make it `0`: only
a path that contracts, such as this circle followed by its inverse, has `0`. -/
theorem isCurveElement_boundaryCircle {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F (Fin 2)} {z : F} :
    (IsCurveElement AnnulusModel.realisation S₀ (.inl (.inr (.inl ⟨mark, mark, once⟩, 0))) z ↔
        z = 1) ∧
      (IsCurveElement AnnulusModel.realisation S₀ (.inl (.inr (.inl
        ⟨mark, mark, once.trans once.symm⟩, 0))) z ↔ z = 0) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := fact_finrank_plane
  have h := fun c => existsUnique_element AnnulusModel.isBordered AnnulusModel.forall_mem_boundary
    AnnulusModel.isIdealTriangulation.1 AnnulusModel.isIdealTriangulation.2
    AnnulusModel.realisation S₀ c
  have h1 : IsCurveElement AnnulusModel.realisation S₀
      (.inl (.inr (.inl ⟨mark, mark, once⟩, 0))) 1 :=
    ⟨AnnulusModel.forall_mem_boundary, 1, by rw [pow_zero, one_mul],
      Or.inr (Or.inl ⟨once, _, .refl _, bijOn_once, rfl⟩)⟩
  have h0 : IsCurveElement AnnulusModel.realisation S₀ (.inl (.inr (.inl
      ⟨mark, mark, once.trans once.symm⟩, 0))) 0 :=
    ⟨AnnulusModel.forall_mem_boundary, 0, (mul_zero _).symm, Or.inl ⟨.refl _,
      ⟨(Path.Homotopy.reflTransSymm _).symm⟩, fun _ => rfl, rfl⟩⟩
  exact ⟨⟨fun hz => (h _).unique hz h1, fun e => e ▸ h1⟩,
    ⟨fun hz => (h _).unique hz h0, fun e => e ▸ h0⟩⟩

open FurtherTheory.TwiceRound in
/-- So on some surface there is a path `β` along a boundary segment from a mark to itself such that
`β`, `β` with a kink, `β β⁻¹` and `β β` have the elements `1`, `-1`, `0` and that of a loop which
crosses both arcs. Up to homotopy `β β` also runs through four triangles, with three crossings;
these do not count. -/
theorem exists_twiceRound : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (a : M) (β η : Path (a : S) a) (e : _)
    (q : CrossingPath R.triangulation.side 3) (t : _) (h : _),
    let x := (AnnulusBand.seed 1).x
    let E := fun (γ : Path (a : S) a) k v => ∀ z,
      IsCurveElement R (AnnulusBand.seed 1) (.inl (.inr (.inl ⟨a, a, γ⟩, k))) z ↔ z = v
    Set.BijOn β (Set.Ioo 0 1) (Subtype.val '' R.triangulation.edgeSet (Sum.inr e)) ∧
      (β.trans β).Homotopic η ∧ q.PassesThrough η.extend t h ∧
      E β 0 1 ∧ E β 1 (-1) ∧ E (β.trans β.symm) 0 0 ∧
      E (β.trans β) 0 ((x 0 ^ 2 + 1 + x 1 ^ 2) / (x 0 * x 1)) :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, AnnulusModel.arcs,
    AnnulusModel.realisation, mark, once, detour, _, detourPath, _, _, bijOn_once,
    once_trans_once_homotopic.trans curve_homotopic_detour, detour_passesThrough,
    fun _ => isCurveElement_boundaryCircle.1, fun _ =>
      isCurveElement_succ_iff.trans (isCurveElement_boundaryCircle.1.trans neg_eq_iff_eq_neg),
    fun _ => isCurveElement_boundaryCircle.2,
    fun z => isCurveElement_twiceRound.trans (isCurveElement_core z)⟩

open FurtherTheory.TwiceRound in
/-- **Skein relations.** On the annulus every curve has one element, and with `u` that of a
contractible loop and `v`, `b` and `m` those of the core `ℓ`, of a boundary circle `β` and of a path
cutting out a monogon, the elements add up when a self-crossing is resolved.

* That of a kink gives the straightened curve with a contractible loop beside it, or without.
* That of the path twice round gives the core beside `β`, or a monogon. -/
theorem exists_resolutions : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ℓ : EssentialLoop (𝓡∂ 2) M) (a : M) (β : Path (a : S) a),
    let E := fun c z => IsCurveElement R (AnnulusBand.seed 1) c z
    let curve := fun c k => Sum.inl (Sum.inr (c, k))
    let path := fun γ : Path (a : S) a => curve (Sum.inl ⟨a, a, γ⟩) 0
    (∀ c, ∃! z, E c z) ∧ ∀ ζ₀ u v b m, ζ₀.Nullhomotopic → E (curve (Sum.inr ζ₀) 0) u →
      E (Sum.inr ℓ) v → E (path β) b → E (path (β.trans β.symm)) m →
      (∀ c k x y, E (curve c k) x → E (curve c (k + 1)) y → y = u * x + x) ∧
      ∀ w, E (path (β.trans β)) w → w = v * b + m := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := fact_finrank_plane
  have h := fun c => existsUnique_element AnnulusModel.isBordered
    AnnulusModel.forall_mem_boundary AnnulusModel.isIdealTriangulation.1
    AnnulusModel.isIdealTriangulation.2 AnnulusModel.realisation (AnnulusBand.seed 1) c
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, AnnulusModel.arcs,
    AnnulusModel.realisation, core, mark, once, h, fun ζ₀ u v b m hζ hu hv hb hm => ?_⟩
  obtain rfl := isCurveElement_boundaryCircle.1.1 hb
  obtain rfl := isCurveElement_boundaryCircle.2.1 hm
  refine ⟨fun c k x y hx hy => (h _).unique hy (isCurveElement_add_kink hζ hx hu), fun w hw => ?_⟩
  rw [add_zero, mul_one]
  exact (h _).unique (isCurveElement_twiceRound.1 hw) hv

end SelfCrossing

open Cluster ClusterAlgebra FurtherTheory in
/-- So on some surface there is an arc with this element, each of its crossing sequences meeting
both arcs of the triangulation and having a snake graph with matchings of these weights and
heights. -/
theorem exists_pentagon : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (γ : Arc (𝓡∂ 2) M),
    let S₀ := AnnulusBand.seed AnnulusBand.gens
    let x := S₀.x
    let f := fun v : Fin 2 → AnnulusBand.F => x 1 + v 0 + v 0 * v 1 * x 0
    γ ∉ Set.range T ∧
      (∀ (d : ℕ) (q : CrossingPath R.triangulation.side d), q.IsCrossingSequence γ →
        Function.Bijective q.label ∧ ∀ Pmin, ∀ J : Finset q.SnakeEdge → Finset (Fin d),
          (∀ Q ∈ q.perfectMatchings, q.IsHeightSet Pmin Q (J Q)) → ∀ v,
            ∑ Q ∈ q.perfectMatchings, (∏ j ∈ J Q, v (q.label j)) * q.matchingWeight x Q = f v) ∧
      ∀ z, IsCurveElement R S₀ (Sum.inl γ) z ↔ x 0 * x 1 * z = f (SemifieldSeed.coeff ∘ S₀.y) := by
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, PentagonModel.arcs,
    PentagonModel.realisation, PentagonArc.arc, PentagonArc.notMem_range_arcs,
    fun d q hq => ⟨?_, fun Pmin J hJ v => ?_⟩, fun z => ?_⟩
  · obtain rfl := PentagonArc.length_eq hq
    rcases PentagonArc.eq_or_eq q with rfl | rfl <;> decide
  · replace hJ : ∀ Q, q.IsPerfectMatching Q → q.IsHeightSet Pmin Q (J Q) := fun Q hQ =>
      hJ Q (by simpa [CrossingPath.perfectMatchings] using hQ)
    obtain ⟨P₀, hP, -⟩ := q.existsUnique_isMinimalMatching (hq.one_le PentagonArc.notMem_range_arcs)
    exact (PentagonArc.sum_perfectMatchings hq _ v (hJ P₀ hP.1).1 J hJ).2
  have h : 1 + AnnulusBand.gens 0 + AnnulusBand.gens 0 * AnnulusBand.gens 1 = 1 := by
    rw [add_comm, add_comm 1]
    exact AnnulusBand.gens_add.2.1
  rw [isCurveElement_pentagon, show (AnnulusBand.seed AnnulusBand.gens).y = AnnulusBand.gens from
    rfl, h, map_one, one_mul]
  rfl

/-- A loop and a segment through it cross in the plane. -/
theorem not_noncrossing_planar :
    ¬ CurveClass.Noncrossing
      (Sum.inl PlanarCrossing.loopArc : CurveClass 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks)
      (Sum.inl PlanarCrossing.segmentArc) :=
  fun h => PlanarCrossing.not_compatible ((noncrossing_inl_iff _ _).1 h)

/-- So no collection has both of them. -/
theorem not_both_planar (μ : CompatibleCollection 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks) :
    μ.1 (Sum.inl PlanarCrossing.loopArc) = 0 ∨ μ.1 (Sum.inl PlanarCrossing.segmentArc) = 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  refine not_noncrossing_planar
    (μ.2 (Finsupp.mem_support_iff.2 h1) (Finsupp.mem_support_iff.2 h2) fun e => ?_)
  exact PlanarCrossing.not_compatible (Or.inl (Sum.inl_injective e))

/-- An arc and a loop that do not cross: the segment between two punctures of the plane and the unit
circle about a third one, `-2`. A collection has both, each once. -/
theorem exists_collection_arc_loop :
    ∃ (γ : Arc 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks)
      (ℓ : EssentialLoop 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks)
      (μ : CompatibleCollection 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks),
      γ.IsRepresentative (PlanarCurves.realSegment (-1 / 2) 0) ∧
        ℓ.IsRepresentative (Metric.sphere (-2) 1) ∧
        CurveClass.Noncrossing (Sum.inl γ) (Sum.inr ℓ) ∧ μ.1 (Sum.inl γ) = 1 ∧
        μ.1 (Sum.inr ℓ) = 1 := by
  classical
  obtain ⟨γ, hγ⟩ : ∃ γ : Arc 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks,
      γ.IsRepresentative (PlanarCurves.realSegment (-1 / 2) 0) :=
    ⟨_, PlanarCrossing.isSimpleArcCurve_innerSegment, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : EssentialLoop 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks,
      ℓ.IsRepresentative (Metric.sphere (-2) 1) := by
    refine ⟨_, ⟨PlaneCircles.around (-2), PlaneCircles.around_injective _,
      PlaneCircles.range_around _,
      fun z => ⟨fun h => ?_, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]⟩,
      PlaneCircles.not_nullhomotopic_around (by simp [PlanarCrossing.crossMarks])⟩, rfl⟩
    have h1 := mem_sphere_iff_norm.1 (PlaneCircles.mem_sphere_around (-2) z)
    simp only [PlanarCrossing.crossMarks, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with e | e | e | e <;> rw [e] at h1 <;> norm_num at h1
  have hc : CurveClass.Noncrossing (Sum.inl γ) (Sum.inr ℓ) := by
    refine Or.inr ⟨_, _, hγ, hℓ, ?_⟩
    rintro z ⟨hz, hz'⟩
    obtain ⟨-, h1, -⟩ := (PlanarCurves.mem_realSegment_iff (by norm_num) z).1 hz
    have h2 := (Complex.re_le_norm (z - -2)).trans_eq (mem_sphere_iff_norm.1 hz')
    simp at h2
    linarith
  refine ⟨γ, ℓ, ⟨Finsupp.single (Sum.inl γ) 1 + Finsupp.single (Sum.inr ℓ) 1, ?_⟩, hγ, hℓ, hc,
    by simp, by simp⟩
  intro x hx y hy hxy
  have h1 := Finsupp.support_add hx
  have h2 := Finsupp.support_add hy
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.single_apply_ne_zero] at h1 h2
  rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [absurd rfl hxy, hc, noncrossing_symm _ _ hc, absurd rfl hxy]

/-- **Two loops that cross.** In the plane with three punctures two loops that surround two each
cross, and no collection has both. -/
theorem exists_crossing_loops : ∃ (M : Finset ℂ) (a b : EssentialLoop 𝓘(ℝ, ℂ) M),
    ¬ CurveClass.Noncrossing (Sum.inr a : CurveClass 𝓘(ℝ, ℂ) M) (Sum.inr b) ∧
      ∀ μ : CompatibleCollection 𝓘(ℝ, ℂ) M, μ.1 (Sum.inr a) = 0 ∨ μ.1 (Sum.inr b) = 0 := by
  obtain ⟨a, b, hne, h⟩ := FurtherTheory.CrossingLoops.exists_loops
  have hab : ¬ CurveClass.Noncrossing (Sum.inr a : CurveClass 𝓘(ℝ, ℂ) _) (Sum.inr b) := by
    rintro (e | ⟨L, L', hL, hL', hsub⟩)
    exacts [hne (Sum.inr_injective e), h L L' hL hL' hsub]
  refine ⟨_, a, b, hab, fun μ => ?_⟩
  by_contra hμ
  obtain ⟨h1, h2⟩ := not_or.1 hμ
  exact hab (μ.2 (Finsupp.mem_support_iff.2 h1) (Finsupp.mem_support_iff.2 h2)
    (Sum.inr_injective.ne hne))

/-- The circle three times: at `u = 5/2` and `Y = 1` the cube and `2³ + 2⁻³`; at `u = 5` and
`Y = 4` the bracelet is `4³ + 1`. -/
theorem elements_three_circles (μ : CompatibleCollection (𝓡 1) (∅ : Finset Circle))
    (hμ : μ.1 = Finsupp.single (Sum.inr circleLoop) 3)
    (a : Arc (𝓡 1) (∅ : Finset Circle) → ℚ) :
    CompatibleCollection.bangleProd a (fun _ => 5 / 2) μ = 125 / 8 ∧
      CompatibleCollection.braceletProd a (fun _ => 5 / 2) (fun _ => 1) μ = 65 / 8 ∧
      CompatibleCollection.braceletProd a (fun _ => 5) (fun _ => 4) μ = 65 := by
  obtain ⟨m, hm⟩ := μ
  subst hμ
  rw [bangle_loop, (bracelet_loop a _ _ circleLoop).2.2, (bracelet_loop a _ _ circleLoop).2.2]
  norm_num

open Classical in
/-- So, with the loop weighing two and the segment three, no bangle element is six. -/
theorem bangleElement_ne_six (μ : CompatibleCollection 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks)
    (u : EssentialLoop 𝓘(ℝ, ℂ) PlanarCrossing.crossMarks → ℤ) (hu : ∀ ℓ, u ℓ = 1) :
    CompatibleCollection.bangleProd (fun γ => if γ = PlanarCrossing.loopArc then 2
      else if γ = PlanarCrossing.segmentArc then 3 else 1) u μ ≠ 6 := by
  intro h
  have key : ∀ p : ℤ, Prime p → p ∣ 6 → ∃ c ∈ μ.1.support, p ∣ Sum.elim (fun γ =>
      if γ = PlanarCrossing.loopArc then 2
      else if γ = PlanarCrossing.segmentArc then 3 else 1) u c := by
    intro p hp hd
    rw [← h, CompatibleCollection.bangleProd, Finsupp.prod] at hd
    obtain ⟨c, hc, hd⟩ := hp.exists_mem_finset_dvd hd
    exact ⟨c, hc, hp.dvd_of_dvd_pow hd⟩
  obtain ⟨c, hc, hc2⟩ := key 2 Int.prime_two (by norm_num)
  obtain ⟨d, hd, hd3⟩ := key 3 Int.prime_three (by norm_num)
  rcases c with γ | ℓ <;> rcases d with δ | ℓ' <;>
    simp only [Sum.elim_inl, Sum.elim_inr, hu] at hc2 hd3
  · split_ifs at hc2 hd3 <;> (try norm_num at hc2) <;> (try norm_num at hd3)
    subst_vars
    rcases not_both_planar μ with e | e
    · exact Finsupp.mem_support_iff.1 hc e
    · exact Finsupp.mem_support_iff.1 hd e
  all_goals first | exact absurd hd3 (by decide) | exact absurd hc2 (by decide)

end MarkedSurface.CollectionTest

end
