/-
Finitely many normal simple closed curves generate the edge numbers of all normal curve systems.
-/
import Canon.Lemmas.Skein.OrderlyGeneration.HilbertBasis
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Generators of the monoid of edge numbers of normal curve systems

A curve system in normal position with respect to an ideal triangulation meets every edge in
finitely many points; these numbers of points are its edge numbers.  In every face the curve
system consists of arcs which cut off the corners, and the edge number of a side is the sum of
the numbers of arcs at its two ends: the edge numbers come from *corner numbers*
`x : F → Fin 3 → ℕ` by `k (side f j) = x f j + x f (j + 1)`.

This file derives, from these two facts taken as hypotheses,

* every normal curve system has corner numbers, and
* every family of corner numbers which gives one number to every edge is realised by a normal
  curve system,

that finitely many normal simple closed curves exist whose vectors of edge numbers generate, as
a monoid, the vectors of edge numbers of all normal curve systems.  The families of corner
numbers which give one number to every edge are the natural solutions of a system of
homogeneous linear equations, hence a finitely generated monoid (`AddMonoidHom.fg_eqLocusM`);
each generator is realised by a normal curve system, and the curves of these systems are the
generators sought.

## Main results

* `Surface.IdealTriangulation.IsNormalSystem.single`: a curve of a normal curve system is a
  normal curve system.
* `Surface.IdealTriangulation.IsNormalSystem.ncard_iUnion_inter_edgeSet`: the edge numbers of
  a normal curve system are the sums of those of its curves.
* `Surface.IdealTriangulation.exists_isNormalSystem_closure_of_cornerNumbers`: the finitely many
  generators.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {lam : IdealTriangulation S F E}

/-- A curve of a normal curve system is, alone, a normal curve system. -/
theorem IsNormalSystem.single {n : ℕ} {γ : Fin n → ℝ → S} (hγ : lam.IsNormalSystem γ)
    (i : Fin n) : lam.IsNormalSystem fun _ : Fin 1 => γ i where
  contMDiff _ := hγ.contMDiff i
  periodic _ := hγ.periodic i
  mfderiv_ne_zero _ := hγ.mfderiv_ne_zero i
  eq_imp j k t t' h := ⟨Subsingleton.elim j k, (hγ.eq_imp i i t t' h).2⟩
  isInteriorPoint _ := hγ.isInteriorPoint i
  exists_mem_edgeSet _ := hγ.exists_mem_edgeSet i
  isEdgeTransverse _ := hγ.isEdgeTransverse i
  hasNoReturn _ := hγ.hasNoReturn i

/-- The number of points of a normal curve system on an edge is the sum of the numbers of
points of its curves on that edge. -/
theorem IsNormalSystem.ncard_iUnion_inter_edgeSet {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : lam.IsNormalSystem γ) (e : E) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard = ∑ i, (range (γ i) ∩ lam.edgeSet e).ncard := by
  have hfin : ∀ i, (range (γ i) ∩ lam.edgeSet e).Finite := fun i =>
    (finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem hγ.isEdgeTransverse).subset
      fun x hx => ⟨mem_iUnion.2 ⟨i, hx.1⟩, mem_iUnion.2 ⟨e, hx.2⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i) ∩ lam.edgeSet e) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨⟨t, rfl⟩, -⟩ ⟨⟨t', ht'⟩, -⟩
    exact hij (hγ.eq_imp i j t t' ht'.symm).1
  rw [iUnion_inter, ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]

/-- **Finitely many normal curves generate the edge numbers.**  Suppose that every curve system
in normal position has corner numbers `x`, with `k (side f j) = x f j + x f (j + 1)` for its
edge numbers `k`, and that every family of corner numbers with this property for some `k` is
realised by a curve system in normal position with the edge numbers `k`.  Then there are
finitely many simple closed curves in normal position whose vectors of edge numbers generate,
as a monoid, the vectors of edge numbers of all curve systems in normal position. -/
theorem exists_isNormalSystem_closure_of_cornerNumbers
    (hcorner : ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k →
      ∃ x : F → Fin 3 → ℕ, ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hreal : ∀ (k : E → ℤ) (x : F → Fin 3 → ℕ),
      (∀ f j, k (lam.side f j) = x f j + x f (j + 1)) → ∃ C, lam.IsNormalCurve C k) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → S), (∀ j, lam.IsNormalSystem fun _ : Fin 1 => γ j) ∧
      ∀ (C : Set S) (k : E → ℤ), lam.IsNormalCurve C k →
        k ∈ AddSubmonoid.closure
          (Set.range fun (j : Fin m) (e : E) => ((range (γ j) ∩ lam.edgeSet e).ncard : ℤ)) := by
  classical
  have := lam.finite_faces
  -- the number which corner numbers give to a side
  let s : (F × Fin 3 → ℕ) → F × Fin 3 → ℕ := fun x p => x p + x (p.1, p.2 + 1)
  have hs_add : ∀ x y p, s (x + y) p = s x p + s y p := fun x y p => by
    simp only [s, Pi.add_apply]
    ring
  -- the two sides of the equations
  let f₁ : (F × Fin 3 → ℕ) →+ ((F × Fin 3) × (F × Fin 3) → ℕ) :=
    { toFun := fun x p => if lam.side p.1.1 p.1.2 = lam.side p.2.1 p.2.2 then s x p.1 else 0
      map_zero' := by
        funext p
        simp [s]
      map_add' := fun x y => by
        funext p
        simp only [Pi.add_apply, hs_add]
        split_ifs <;> simp }
  let f₂ : (F × Fin 3 → ℕ) →+ ((F × Fin 3) × (F × Fin 3) → ℕ) :=
    { toFun := fun x p => if lam.side p.1.1 p.1.2 = lam.side p.2.1 p.2.2 then s x p.2 else 0
      map_zero' := by
        funext p
        simp [s]
      map_add' := fun x y => by
        funext p
        simp only [Pi.add_apply, hs_add]
        split_ifs <;> simp }
  have hmem : ∀ x : F × Fin 3 → ℕ, x ∈ f₁.eqLocusM f₂ ↔
      ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → s x p = s x q := by
    intro x
    constructor
    · intro hx p q hpq
      have h := congrFun (show f₁ x = f₂ x from hx) (p, q)
      simpa [f₁, f₂, hpq] using h
    · intro hx
      show f₁ x = f₂ x
      funext p
      by_cases hp : lam.side p.1.1 p.1.2 = lam.side p.2.1 p.2.2
      · simpa [f₁, f₂, hp] using hx p.1 p.2 hp
      · simp [f₁, f₂, hp]
  obtain ⟨G, hG⟩ := AddMonoidHom.fg_eqLocusM f₁ f₂
  -- the edge numbers of corner numbers, through a chosen side of every edge
  choose sf sj hside using lam.side_surjective
  let κ : (F × Fin 3 → ℕ) →+ (E → ℤ) :=
    { toFun := fun x e => (s x (sf e, sj e) : ℤ)
      map_zero' := by
        funext e
        simp [s]
      map_add' := fun x y => by
        funext e
        simp only [Pi.add_apply, hs_add]
        push_cast
        ring }
  have hκ : ∀ x ∈ f₁.eqLocusM f₂, ∀ f j, κ x (lam.side f j) = (x (f, j) : ℤ) + x (f, j + 1) := by
    intro x hx f j
    have h := (hmem x).1 hx (sf (lam.side f j), sj (lam.side f j)) (f, j) (hside _)
    show ((s x (sf (lam.side f j), sj (lam.side f j)) : ℕ) : ℤ) = _
    rw [h]
    simp [s]
  -- a normal curve system for every generator
  have hGmem : ∀ g : G, (g : F × Fin 3 → ℕ) ∈ f₁.eqLocusM f₂ := fun g =>
    hG ▸ AddSubmonoid.subset_closure g.2
  have hex : ∀ g : G, ∃ (n : ℕ) (γ : Fin n → ℝ → S), lam.IsNormalSystem γ ∧
      ∀ e, κ g e = (((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard : ℤ) := by
    intro g
    obtain ⟨C, n, γ, hγ, rfl, hk⟩ := hreal (κ g) (fun f j => (g : F × Fin 3 → ℕ) (f, j))
      (hκ g (hGmem g))
    exact ⟨n, γ, hγ, hk⟩
  choose n γ hγ hk using hex
  obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (Σ g : G, Fin (n g))
  refine ⟨m, fun j => γ (eqv.symm j).1 (eqv.symm j).2, fun j => (hγ _).single _, ?_⟩
  intro C k hC
  obtain ⟨x, hx⟩ := hcorner C k hC
  let x' : F × Fin 3 → ℕ := fun p => x p.1 p.2
  have hx' : x' ∈ f₁.eqLocusM f₂ := by
    rw [hmem]
    intro p q hpq
    have h1 := hx p.1 p.2
    have h2 := hx q.1 q.2
    rw [hpq, h2] at h1
    show x p.1 p.2 + x p.1 (p.2 + 1) = x q.1 q.2 + x q.1 (q.2 + 1)
    exact_mod_cast h1.symm
  have hkx : k = κ x' := by
    funext e
    rw [← hside e, hκ x' hx' (sf e) (sj e), hx]
  rw [hkx]
  have hx'cl : x' ∈ AddSubmonoid.closure (G : Set (F × Fin 3 → ℕ)) := hG ▸ hx'
  have hmap : κ x' ∈ AddSubmonoid.closure (κ '' (G : Set (F × Fin 3 → ℕ))) := by
    rw [← AddMonoidHom.map_mclosure]
    exact AddSubmonoid.mem_map_of_mem κ hx'cl
  refine (AddSubmonoid.closure_le.2 ?_) hmap
  rintro _ ⟨g, hg, rfl⟩
  have hsum : κ g = ∑ a : Fin (n ⟨g, hg⟩),
      fun e => ((range (γ ⟨g, hg⟩ a) ∩ lam.edgeSet e).ncard : ℤ) := by
    funext e
    rw [hk ⟨g, hg⟩ e, (hγ ⟨g, hg⟩).ncard_iUnion_inter_edgeSet e, Finset.sum_apply]
    push_cast
    rfl
  rw [SetLike.mem_coe, hsum]
  refine AddSubmonoid.sum_mem _ fun a _ => AddSubmonoid.subset_closure ⟨eqv ⟨⟨g, hg⟩, a⟩, ?_⟩
  have hcongr : ∀ p q : (Σ g : G, Fin (n g)), p = q →
      (fun e => ((range (γ p.1 p.2) ∩ lam.edgeSet e).ncard : ℤ)) =
        fun e => ((range (γ q.1 q.2) ∩ lam.edgeSet e).ncard : ℤ) := by
    rintro p q rfl
    rfl
  exact hcongr _ _ (eqv.symm_apply_apply _)

end IdealTriangulation

end Surface
