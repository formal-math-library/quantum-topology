/-
The presentation of the stated skein algebra of a triangle respects the state sums on the
three sides.
-/
import Canon.Lemmas.QuantumTrace.TriangleHomogeneous
import Canon.Lemmas.Skein.StateGrading
import Canon.Lemmas.Skein.StripGluing

/-!
# State sums on the sides of a triangle and the triangle trace

Let a surface carry an ideal triangulation and let `f` be one of its faces, with three
different sides.  The sums of the states of a stated tangle over the three sides of `f` form
its *degree*, a function `Fin 3 → ℤ`.  A vertical arc from the side `k + 1` to the side `k`
has the degree of the corner arc generator of Lê's presented algebra of the triangle, and the
degree is additive for stacking.  Hence a surjective algebra map from the presented algebra
that sends the generators to classes of stated tangles of their degrees is homogeneous: the
class of a stated tangle is the image of an element of its degree.  The triangle trace of such
an element is a scalar multiple of one Weyl ordered monomial (Bonahon–Wong, Lemma 25, for one
triangle; Lê, *Triangular decomposition of skein algebras*, Section 5.3).

## Main results

* `Surface.IdealTriangulation.connectedComponentIn_boundary_subset_edgeSet`: an edge contains
  the boundary component of each of its boundary points.
* `Skein.StatedTangle.IsVerticalArc.stateDegree_eq`: the degree of a corner arc.
* `Skein.StatedSkein.mk_mem_map_homogeneous`: the class of a stated tangle is the image of an
  element of its degree.
* `Skein.StatedSkein.exists_cornerHom_op_symm_mk`: the triangle trace of the class of a stated
  tangle is a scalar multiple of the Weyl ordered monomial of its degree.
-/

open scoped Manifold ContDiff
open MulOpposite Set

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}

/-- An edge of an ideal triangulation contains the boundary component of each of its points
that lies on the boundary of the surface. -/
theorem connectedComponentIn_boundary_subset_edgeSet (T : IdealTriangulation S F E) (e : E)
    {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) (hxe : x ∈ T.edgeSet e) :
    connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ T.edgeSet e := by
  obtain ⟨e', he', hs⟩ := mem_boundary_iff.1 hx
  obtain rfl : e' = e := by
    by_contra hne
    exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) hs hxe
  exact (connectedComponentIn_boundary_eq he' hs).subset

end Surface.IdealTriangulation

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) {F E : Type*}
  (lam : Surface.IdealTriangulation S F E) (f : F) {R : Type*} [CommRing R]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The degree of a corner arc.**  A vertical arc from a point of the side `k + 1` of a face
with three different sides, with the state `ε₁`, to a point of its side `k`, with the state
`ε₂`, has the state sum `ε₁` on the side `k + 1`, the state sum `ε₂` on the side `k` and the
state sum `0` on the third side. -/
theorem StatedTangle.IsVerticalArc.stateDegree_eq (hf : Function.Injective (lam.side f))
    {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) {k : Fin 3}
    (h₁ : p₁.1 ∈ lam.edgeSet (lam.side f (k + 1))) (h₂ : p₂.1 ∈ lam.edgeSet (lam.side f k)) :
    StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) K =
      Pi.single (k + 1) ((ε₁ : ℤˣ) : ℤ) + Pi.single k ((ε₂ : ℤˣ) : ℤ) := by
  classical
  have key : ∀ {p : S} {j : Fin 3}, p ∈ lam.edgeSet (lam.side f j) →
      ∀ i, p ∈ lam.edgeSet (lam.side f i) ↔ i = j := by
    intro p j hp i
    constructor
    · intro hi
      by_contra hne
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint fun h => hne (hf h)) hi hp
    · rintro rfl
      exact hp
  funext i
  change K.stateSum (lam.edgeSet (lam.side f i)) = _
  rw [hK.stateSum_eq, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  simp only [key h₁ i, key h₂ i]

variable {o lam f}

/-- For an algebra map from the presented algebra of the triangle to the stated skein algebra
that sends every generator to the class of a stated tangle of its degree, every monomial in the
generators goes to the class of a stated tangle whose state sums on the three sides are the
weight of the monomial. -/
theorem StatedSkein.exists_mk_eq_wordProd {r : Rˣ}
    (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein o R r)
    (hψ : ∀ g : TriangleGen, ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
      ψ (TriangleAlgebra.gen R r g) = StatedSkein.mk o R r K ∧
        StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) K =
          Pi.single (g.1 + 1) ((g.2.1 : ℤˣ) : ℤ) + Pi.single g.1 ((g.2.2 : ℤˣ) : ℤ))
    (u : List TriangleGen) :
    ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
      ψ (TriangleAlgebra.wordProd R r u) = StatedSkein.mk o R r K ∧
        StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) K =
          TriangleAlgebra.wordWeight u := by
  induction u with
  | nil =>
    refine ⟨StatedTangle.empty _ _ _, ?_, ?_⟩
    · rw [TriangleAlgebra.wordProd_nil, map_one, StatedSkein.one_def]
    · funext i
      exact StatedTangle.stateSum_empty _
  | cons g u ih =>
    obtain ⟨K, hK, hKd⟩ := ih
    obtain ⟨K₀, hK₀, hK₀d⟩ := hψ g
    refine ⟨K₀.stack K, ?_, ?_⟩
    · rw [TriangleAlgebra.wordProd_cons, map_mul, hK, hK₀, StatedSkein.mk_mul_mk]
    · rw [TriangleAlgebra.wordWeight_cons, ← hK₀d, ← hKd]
      funext i
      exact StatedTangle.stateSum_stack K₀ K _

/-- **The presentation of the stated skein algebra of a triangle is homogeneous.**  Let a
surjective algebra map from the presented algebra of the triangle to the stated skein algebra
send every generator to the class of a stated tangle of its degree.  Then the class of every
stated tangle is the image of an element of the presented algebra of the degree of the tangle:
a combination of monomials in the generators whose weight is given by the state sums of the
tangle on the three sides. -/
theorem StatedSkein.mk_mem_map_homogeneous {r : Rˣ}
    (ψ : TriangleAlgebra R r →ₐ[R] StatedSkein o R r) (hsurj : Function.Surjective ψ)
    (hψ : ∀ g : TriangleGen, ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
      ψ (TriangleAlgebra.gen R r g) = StatedSkein.mk o R r K ∧
        StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) K =
          Pi.single (g.1 + 1) ((g.2.1 : ℤˣ) : ℤ) + Pi.single g.1 ((g.2.2 : ℤˣ) : ℤ))
    (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) :
    StatedSkein.mk o R r T ∈ Submodule.map ψ.toLinearMap (TriangleAlgebra.homogeneous R r
      (StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) T)) := by
  classical
  have hC : ∀ i : Fin 3, ∀ x ∈ (𝓡∂ 2).boundary S, x ∈ lam.edgeSet (lam.side f i) →
      connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ lam.edgeSet (lam.side f i) := fun i x hx hxe =>
    lam.connectedComponentIn_boundary_subset_edgeSet _ hx hxe
  set d := StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) T with hd
  have key : ∀ x : TriangleAlgebra R r,
      StatedSkein.stateSumPart o R r (fun i => lam.edgeSet (lam.side f i)) hC d (ψ x) ∈
        Submodule.map ψ.toLinearMap (TriangleAlgebra.homogeneous R r d) := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range (TriangleAlgebra.wordProd R r)) := by
      rw [TriangleAlgebra.span_wordProd]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      obtain ⟨K, hK, hKd⟩ := StatedSkein.exists_mk_eq_wordProd ψ hψ u
      rw [hK, StatedSkein.stateSumPart_mk, hKd]
      split_ifs with h
      · rw [← hK]
        exact Submodule.mem_map_of_mem (h ▸ TriangleAlgebra.wordProd_mem_homogeneous r u)
      · exact Submodule.zero_mem _
    | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ c hy
  obtain ⟨x, hx⟩ := hsurj (StatedSkein.mk o R r T)
  have h := key x
  rwa [hx, hd, StatedSkein.stateSumPart_mk_self] at h

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- For a triangulation with one face, with three different sides, the weight on the edges
defined by the state sums of a stated tangle on the three sides of the face is the function of
its state sums over the edges. -/
theorem StatedTangle.faceWeight_stateDegree [Subsingleton F]
    (hf : Function.Injective (lam.side f)) (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) :
    IsQuantumTrace.faceWeight lam.side f
        (StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) T) =
      fun e => T.stateSum (lam.edgeSet e) := by
  funext e
  obtain ⟨f', k, rfl⟩ := lam.side_surjective e
  obtain rfl : f' = f := Subsingleton.elim _ _
  rw [IsQuantumTrace.faceWeight_apply_side lam.side f' hf]
  rfl

/-- **The triangle trace of the class of a stated tangle is a monomial** (Bonahon–Wong,
Lemma 25, for one triangle).  Let an isomorphism from the presented algebra of the triangle
onto the stated skein algebra of a surface triangulated by one face with three different sides
send every generator to the class of a stated tangle of its degree.  Then the triangle trace of
the class of a stated tangle is a scalar multiple of the Weyl ordered monomial whose exponent
on every edge is the sum of the states of the tangle on that edge. -/
theorem StatedSkein.exists_cornerHom_op_symm_mk [Fintype F] [Subsingleton F] (w : Rˣ)
    (hf : Function.Injective (lam.side f))
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o R w⁻¹)
    (hψ : ∀ g : TriangleGen, ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
      ψ (TriangleAlgebra.gen R w⁻¹ g) = StatedSkein.mk o R w⁻¹ K ∧
        StatedTangle.stateDegree (fun i => lam.edgeSet (lam.side f i)) K =
          Pi.single (g.1 + 1) ((g.2.1 : ℤˣ) : ℤ) + Pi.single g.1 ((g.2.2 : ℤˣ) : ℤ))
    (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) :
    ∃ c : R, (TriangleAlgebra.cornerHom w lam.side f hf
        (op (ψ.symm (StatedSkein.mk o R w⁻¹ T))) : ChekhovFock R w lam.side) =
      c • ChekhovFock.monomial w lam.side fun e => T.stateSum (lam.edgeSet e) := by
  obtain ⟨x, hx, hxT⟩ := StatedSkein.mk_mem_map_homogeneous (ψ : TriangleAlgebra R w⁻¹ →ₐ[R]
    StatedSkein o R w⁻¹) ψ.surjective hψ T
  have h : ψ.symm (StatedSkein.mk o R w⁻¹ T) = x := by
    rw [← hxT]
    exact ψ.symm_apply_apply x
  rw [h, ← StatedTangle.faceWeight_stateDegree hf T]
  exact TriangleAlgebra.exists_cornerHom_op_of_mem_homogeneous w lam.side f hf hx

/-- **The triangle trace of the class of a stated tangle is a monomial**, for the presentation
by the corner arcs (Bonahon–Wong, Lemma 25, for one triangle).  Let a surface be triangulated by
one face with three different sides, in which vertical arcs from every side `k + 1` to the side
`k` with any two states exist, and let an isomorphism from the presented algebra of the
triangle onto the stated skein algebra send the generator `(k, ε, ε')` to the class of every
such arc with the states `ε`, `ε'`.  Then the triangle trace of the class of a stated tangle is
a scalar multiple of the Weyl ordered monomial whose exponent on every edge is the sum of the
states of the tangle on that edge. -/
theorem StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc [Fintype F] [Subsingleton F]
    (w : Rˣ) (hf : Function.Injective (lam.side f))
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o R w⁻¹)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) →
      p₂.1 ∈ lam.edgeSet (lam.side f k) →
      ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o R w⁻¹ K)
    (hex : ∀ (k : Fin 3) (ε ε' : ℤˣ), ∃ (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' ∧ p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) ∧
        p₂.1 ∈ lam.edgeSet (lam.side f k))
    (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ c : R, (TriangleAlgebra.cornerHom w lam.side f hf
        (op (ψ.symm (StatedSkein.mk o R w⁻¹ T))) : ChekhovFock R w lam.side) =
      c • ChekhovFock.monomial w lam.side fun e => T.stateSum (lam.edgeSet e) := by
  refine StatedSkein.exists_cornerHom_op_symm_mk w hf ψ ?_ T
  rintro ⟨k, ε, ε'⟩
  obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := hex k ε ε'
  exact ⟨K, hψ k ε ε' K p₁ p₂ hK h₁ h₂,
    StatedTangle.IsVerticalArc.stateDegree_eq lam f hf hK h₁ h₂⟩

end Skein
