/-
The local class of an orientation at a point of a manifold, on singular chains.
-/
import Canon.Lemmas.AlgebraicTopology.AffineSimplexOn
import Canon.Manifold.FundamentalCycle

/-!
# Chains which represent the orientation at a point

A singular chain `z` of an oriented manifold of dimension `n` represents the orientation at a
point `x` when it is homologous, relative to the complement of `x`, to a positively oriented
affine simplex around `x` in the preferred chart (or to minus a negatively oriented one): this
is the clause of `Manifold.IsFundamentalCycle` at `x`.  A fundamental cycle is a chain whose
boundary lies in the boundary of the manifold and which represents the orientation at every
interior point.  Two chains which represent the orientation at an interior point are homologous
relative to the complement of the point.

## Main definitions

* `Manifold.IsLocalCycleAt o z x`: the chain `z` represents the orientation `o` at `x`.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The chain `z` **represents the orientation `o` at the point `x`**: the clause of
`Manifold.IsFundamentalCycle` at `x`.  There are a sign `c` and an affine simplex `τ` around `x`
in the preferred chart at `x`, positively oriented for `c = 1` and negatively for `c = -1`, such
that `z` and `c τ` are homologous relative to the complement of `x`. -/
def IsLocalCycleAt (o : Orientation I M) {n : ℕ} (z : singularChain M n) (x : M) : Prop :=
  ∃ (a : Fin (n + 1) → E) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (τ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌)
    (w : singularChain M (n + 1)) (u : singularChain M n) (c : ℤ),
    (∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = a k - a 0) ∧
      (b.orientation = o.toFun x ∧ c = 1 ∨ b.orientation = -o.toFun x ∧ c = -1) ∧
      (∀ k, 0 < t₀.1 k) ∧ ∑ k, t₀.1 k • a k = extChartAt I x x ∧
      (∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt I x).target ∧
        TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌) τ t =
          (extChartAt I x).symm (∑ k, t.1 k • a k)) ∧
      u ∈ singularChainsIn M {x}ᶜ n ∧
      singularChainBoundary M (n + 1) w = z - Finsupp.single τ c - u

/-- A fundamental cycle is a chain of the dimension of the manifold whose boundary is carried by
the boundary and which represents the orientation at every interior point. -/
theorem isFundamentalCycle_iff {o : Orientation I M} {n : ℕ} {z : singularChain M n} :
    IsFundamentalCycle o z ↔ finrank ℝ E = n ∧
      singularChainBoundary M n z ∈ singularChainsIn M (I.boundary M) (n - 1) ∧
      ∀ x : M, I.IsInteriorPoint x → IsLocalCycleAt o z x :=
  Iff.rfl

/-- A chain which is homologous, relative to the complement of `x`, to a chain that represents
the orientation at `x` represents the orientation at `x`. -/
theorem IsLocalCycleAt.of_homologousRel {o : Orientation I M} {n : ℕ} {z z' : singularChain M n}
    {x : M} (hz : IsLocalCycleAt o z x) (h : HomologousRel {x}ᶜ z z') : IsLocalCycleAt o z' x := by
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ := hz
  obtain ⟨w', u', hu', hw'⟩ := h
  exact ⟨a, b, t₀, τ, w + w', u + u', c, hb, hor, ht₀, hp, hτ, Submodule.add_mem _ hu hu', by
    rw [map_add, hw, hw']; abel⟩

/-- **The local class is unique.**  Two chains which represent the orientation at an interior
point `x` are homologous relative to the complement of `x`. -/
theorem IsLocalCycleAt.homologousRel {o : Orientation I M} {n : ℕ} (hn : finrank ℝ E = n)
    {z z' : singularChain M n} {x : M} (hx : I.IsInteriorPoint x) (hz : IsLocalCycleAt o z x)
    (hz' : IsLocalCycleAt o z' x) : HomologousRel {x}ᶜ z z' := by
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ := hz
  obtain ⟨a', b', t₀', τ', w', u', c', hb', hor', ht₀', hp', hτ', hu', hw'⟩ := hz'
  have h1 : HomologousRel {x}ᶜ (Finsupp.single τ c) z := ⟨w, u, hu, hw⟩
  have h1' : HomologousRel {x}ᶜ (Finsupp.single τ' c') z' := ⟨w', u', hu', hw'⟩
  refine h1.symm.trans (HomologousRel.trans ?_ h1')
  -- both simplices are affine simplices read through the inverse of the chart
  have hfin : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hg := continuousOn_extChartAt_symm (I := I) x
  have hD : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hgp : ∀ q ∈ (extChartAt I x).target, (extChartAt I x).symm q = x →
      q = extChartAt I x x := by
    intro q hq hqx
    rw [← (extChartAt I x).right_inv hq, hqx]
  have ha : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine a t ∈ (extChartAt I x).target := fun t => (hτ t).1
  have ha' : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.affine a' t ∈ (extChartAt I x).target := fun t => (hτ' t).1
  have hτe : τ = affineSimplexOn hg a ha := by
    apply SingularSimplex.ext_toMap
    intro t
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap]
    exact (hτ t).2
  have hτe' : τ' = affineSimplexOn hg a' ha' := by
    apply SingularSimplex.ext_toMap
    intro t
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap]
    exact (hτ' t).2
  -- the two frames, indexed by `Fin n`
  have hB : ∀ i : Fin n, (b.reindex (finCongr hn)) i = a i.succ - a 0 := by
    intro i
    rw [Basis.reindex_apply]
    exact hb _ _ (by simp)
  have hB' : ∀ i : Fin n, (b'.reindex (finCongr hn)) i = a' i.succ - a' 0 := by
    intro i
    rw [Basis.reindex_apply]
    exact hb' _ _ (by simp)
  have key := homologousRel_affineSimplexOn hg hD hgp a a' ha ha' t₀ t₀' ht₀ ht₀' hp hp'
    (b.reindex (finCongr hn)) (b'.reindex (finCongr hn)) hB hB'
  have hiff : (b.reindex (finCongr hn)).orientation = (b'.reindex (finCongr hn)).orientation ↔
      b.orientation = b'.orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_reindex]
    exact (Orientation.reindex ℝ _ (finCongr hn)).injective.eq_iff
  rw [← hτe, ← hτe'] at key
  rcases hor with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ <;> rcases hor' with ⟨ho', rfl⟩ | ⟨ho', rfl⟩
  · exact key.1 (hiff.2 (ho.trans ho'.symm))
  · have hne : (b.reindex (finCongr hn)).orientation ≠ (b'.reindex (finCongr hn)).orientation :=
      fun h => Module.Ray.ne_neg_self (o.toFun x) (ho.symm.trans ((hiff.1 h).trans ho'))
    obtain ⟨W, U, hU, hW⟩ := key.2 hne
    refine ⟨W, U, hU, ?_⟩
    rw [hW, Finsupp.single_neg]
    abel
  · have hne : (b.reindex (finCongr hn)).orientation ≠ (b'.reindex (finCongr hn)).orientation :=
      fun h => Module.Ray.ne_neg_self (o.toFun x) (ho'.symm.trans ((hiff.1 h).symm.trans ho))
    obtain ⟨W, U, hU, hW⟩ := key.2 hne
    refine ⟨-W, -U, Submodule.neg_mem _ hU, ?_⟩
    rw [map_neg, hW, Finsupp.single_neg]
    abel
  · have h := (key.1 (hiff.2 (ho.trans ho'.symm))).neg
    rwa [← Finsupp.single_neg, ← Finsupp.single_neg] at h

end Manifold
