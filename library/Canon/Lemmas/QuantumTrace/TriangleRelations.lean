/-
The corner arcs of a smooth ideal triangle satisfy the relations of Lê's presentation.
-/
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.QuantumTrace.TriangleModelRelations
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.Skein.BigonTriangleArcs
import Canon.Lemmas.Surface.IdealRealization.RotatedSmooth

/-!
# The corner arcs of a smooth ideal triangle and Lê's presentation

Lê presents the stated skein algebra of the ideal triangle by the twelve corner arcs
`α_k(ε, ε')`, which go from the side `k + 1`, with state `ε`, to the side `k`, with state `ε'`,
and the relations (41)–(45) of Theorem 4.6 of *Triangular decomposition of skein algebras*
(`Skein.TriangleAlgebra.Rel`).  This file shows that the corner arcs of every smooth ideal
triangle satisfy these relations: there is an algebra map from the presented algebra to the
stated skein algebra of the triangle which sends every generator to the class of the vertical
arcs between the corresponding sides.

The relations hold in the strip without a point of its right edge
(`Skein.BigonTriangle.cornerArc_exchange`, `cornerArc_third`, `cornerArc_fourth`, and the
relations `Skein.Bigon.arcs_first`, `Skein.Bigon.arcs_second` of the bigon, which embeds in the
strip above the removed point).  A smooth ideal triangle is the image of this model under an
embedding of marked surfaces that matches the faces; composing with the rotations of the triangle
gives three such embeddings, which send the side `i` of the model to the side `i + c`.  The
images of the model arcs are vertical arcs between two sides, and all vertical arcs between two
given sides with given states have one class.

## Main statements

* `Skein.BigonTriangle.exists_isVerticalArc_cornerTangle`: the corner arcs of the model are
  vertical arcs from the side `k + 1` to the side `k`.
* `Skein.StatedSkein.exists_algHom_of_bigonTriangle`: the homomorphisms from the stated skein
  algebra of the model to that of a smooth ideal triangle.
* `Skein.StatedSkein.exists_algHom_triangleAlgebra`: the corner arcs of a smooth ideal triangle
  satisfy the relations of Lê's presentation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-- **The corner arcs of the model are vertical arcs**: the tangle of the corner arc
`α_k(ε, ε')` of the strip without a point is a vertical arc from the side `k + 1`, with the state
`ε`, to the side `k`, with the state `ε'`. -/
theorem exists_isVerticalArc_cornerTangle (g : TriangleGen) :
    ∃ p₁ p₂ : surface × ℝ, (cornerTangle g).IsVerticalArc p₁ p₂ g.2.1 g.2.2 ∧
      p₁.1 ∈ triangulation.edgeSet (g.1 + 1) ∧ p₂.1 ∈ triangulation.edgeSet g.1 := by
  obtain ⟨k, ε, ε'⟩ := g
  fin_cases k
  · obtain ⟨p₁, p₂, h, h1, h2⟩ :=
      exists_isVerticalArc_rightCapTangle fun b => bif b then ε else ε'
    exact ⟨p₂, p₁, h.symm, h2, h1⟩
  · exact exists_isVerticalArc_upperArc ε ε'
  · obtain ⟨p₁, p₂, h, h1, h2⟩ := exists_isVerticalArc_lowerArc ε' ε
    exact ⟨p₂, p₁, h.symm, h2, h1⟩

end BigonTriangle

open BigonTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Subsingleton F]

namespace StatedSkein

/-- The homomorphism from the model given by the face map: a smooth ideal triangle is the image
of the strip without a point under an embedding that matches the faces, so the vertical arcs of
the model between the sides `i` and `j` go to vertical arcs between the sides `i` and `j`. -/
theorem exists_algHom_of_bigonTriangle_zero {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) (R : Type*)
    [CommRing R] (r : Rˣ) :
    ∃ G : StatedSkein BigonTriangle.orientation R r →ₐ[R] StatedSkein o R r,
      ∀ (K : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ)
        (p₁ p₂ : surface × ℝ) (ε ε' : ℤˣ) (i j : Fin 3), K.IsVerticalArc p₁ p₂ ε ε' →
        p₁.1 ∈ triangulation.edgeSet i → p₂.1 ∈ triangulation.edgeSet j →
        ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) S) (q₁ q₂ : S × ℝ),
          G (mk BigonTriangle.orientation R r K) = mk o R r K' ∧
            K'.IsVerticalArc q₁ q₂ ε ε' ∧ q₁.1 ∈ lam.edgeSet (lam.side f i) ∧
            q₂.1 ∈ lam.edgeSet (lam.side f j) := by
  obtain ⟨χ, -, -, -, hχ, -, hχf, -⟩ := exists_markedEmbedding_pair isSmooth_triangulation h ()
    (fun _ _ e => e) f hf
  obtain ⟨G, hG⟩ := exists_algHom_mapEmbedding R r hχ
  have hedge : ∀ (i : Fin 3) (z : surface), z ∈ triangulation.edgeSet i →
      χ z ∈ lam.edgeSet (lam.side f i) := by
    rintro i z ⟨-, k, x, rfl, hx, rfl⟩
    exact ⟨f, k, x, rfl, hx, (hχf x).symm⟩
  exact ⟨G, fun K p₁ p₂ ε ε' i j hK h1 h2 =>
    ⟨K.mapEmbedding hχ, _, _, hG K, hK.mapEmbedding hχ, hedge i _ h1, hedge j _ h2⟩⟩

/-- **The homomorphisms from the model to a smooth ideal triangle.**  For every `c` there is a
homomorphism from the stated skein algebra of the strip without a point to the stated skein
algebra of a smooth ideal triangle which sends the class of a vertical arc from the side `i` to
the side `j` of the model to the class of a vertical arc from the side `i + c` to the side
`j + c`, with the same states. -/
theorem exists_algHom_of_bigonTriangle {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) (R : Type*)
    [CommRing R] (r : Rˣ) (c : Fin 3) :
    ∃ G : StatedSkein BigonTriangle.orientation R r →ₐ[R] StatedSkein o R r,
      ∀ (K : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ)
        (p₁ p₂ : surface × ℝ) (ε ε' : ℤˣ) (i j : Fin 3), K.IsVerticalArc p₁ p₂ ε ε' →
        p₁.1 ∈ triangulation.edgeSet i → p₂.1 ∈ triangulation.edgeSet j →
        ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) S) (q₁ q₂ : S × ℝ),
          G (mk BigonTriangle.orientation R r K) = mk o R r K' ∧
            K'.IsVerticalArc q₁ q₂ ε ε' ∧ q₁.1 ∈ lam.edgeSet (lam.side f (i + c)) ∧
            q₂.1 ∈ lam.edgeSet (lam.side f (j + c)) := by
  induction c using Fin.induction generalizing lam with
  | zero => simpa only [add_zero] using exists_algHom_of_bigonTriangle_zero h f hf R r
  | succ c ih =>
    obtain ⟨G, hG⟩ := ih (lam := lam.rotated) h.rotated fun a b e => add_left_injective 1 (hf e)
    refine ⟨G, fun K p₁ p₂ ε ε' i j hK h1 h2 => ?_⟩
    obtain ⟨K', q₁, q₂, e, hK', hq1, hq2⟩ := hG K p₁ p₂ ε ε' i j hK h1 h2
    rw [Surface.IdealTriangulation.rotated_edgeSet,
      Surface.IdealTriangulation.rotated_side] at hq1 hq2
    refine ⟨K', q₁, q₂, e, hK', ?_, ?_⟩
    · rwa [← Fin.coeSucc_eq_succ, ← add_assoc]
    · rwa [← Fin.coeSucc_eq_succ, ← add_assoc]

variable (o) in
/-- **The corner arcs of a smooth ideal triangle satisfy the relations of Lê's presentation**
(Lê, *Triangular decomposition of skein algebras*, Theorem 4.6, relations (41)–(45)).  For a
smooth ideal triangle with three different sides there is an algebra map from the algebra
presented by the twelve generators `α_k(ε, ε')` and Lê's relations to the stated skein algebra
which sends `α_k(ε, ε')` to the class of every vertical arc from the side `k + 1`, with state
`ε`, to the side `k`, with state `ε'`: all these arcs have one class, and the twelve classes
satisfy the relations. -/
theorem exists_algHom_triangleAlgebra (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) (R : Type*)
    [CommRing R] (r : Rˣ) :
    ∃ ψ : TriangleAlgebra R r →ₐ[R] StatedSkein o R r,
      ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ),
        K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) →
        p₂.1 ∈ lam.edgeSet (lam.side f k) →
        ψ (TriangleAlgebra.gen R r (k, ε, ε')) = mk o R r K := by
  choose G hG using fun c : Fin 3 => exists_algHom_of_bigonTriangle h f hf R r c
  obtain ⟨Gι, hGι⟩ := BigonTriangle.exists_algHom_ofBigon R r
  -- the classes of the corner arcs
  obtain ⟨a, hadef⟩ : ∃ a : TriangleGen → StatedSkein o R r,
      ∀ g, a g = G 0 (BigonTriangle.cornerArc R r g) := ⟨_, fun _ => rfl⟩
  have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
  -- every vertical arc from the side `k + 1` to the side `k` has the class `a (k, ε, ε')`
  have ha : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) →
      p₂.1 ∈ lam.edgeSet (lam.side f k) → a (k, ε, ε') = mk o R r K := by
    intro k ε ε' K p₁ p₂ hK h1 h2
    obtain ⟨q₁, q₂, hc, hq1, hq2⟩ := exists_isVerticalArc_cornerTangle (k, ε, ε')
    obtain ⟨K', q₁', q₂', e, hK', hq1', hq2'⟩ := hG 0 _ q₁ q₂ ε ε' _ _ hc hq1 hq2
    rw [add_zero] at hq1' hq2'
    rw [hadef, BigonTriangle.cornerArc, e]
    exact mk_eq_of_isVerticalArc o lam h f hf R r (hne k) hK' hK hq1' h1 hq2' h2
  -- the images of the corner arcs of the model
  have hGc : ∀ (c j : Fin 3) (ε ε' : ℤˣ),
      G c (BigonTriangle.cornerArc R r (j, ε, ε')) = a (j + c, ε, ε') := by
    intro c j ε ε'
    obtain ⟨q₁, q₂, hc, hq1, hq2⟩ := exists_isVerticalArc_cornerTangle (j, ε, ε')
    obtain ⟨K', q₁', q₂', e, hK', hq1', hq2'⟩ := hG c _ q₁ q₂ ε ε' _ _ hc hq1 hq2
    rw [BigonTriangle.cornerArc, e]
    refine (ha (j + c) ε ε' K' q₁' q₂' hK' ?_ hq2').symm
    rwa [add_right_comm] at hq1'
  -- the images of the arcs of the bigon
  have hGb : ∀ (c : Fin 3) (s t : ℤˣ),
      G c (Gι (Bigon.arcs R r ![s] ![t])) = a (1 + c, s, t) := by
    intro c s t
    obtain ⟨K, p₁, p₂, e, hK, h1, h2⟩ := hGι s t
    obtain ⟨K', q₁', q₂', e', hK', hq1', hq2'⟩ := hG c K p₁ p₂ s t 2 1 hK h1 h2
    rw [e, e']
    refine (ha (1 + c) s t K' q₁' q₂' hK' ?_ hq2').symm
    have e2 : ∀ c : Fin 3, 2 + c = 1 + c + 1 := by decide
    rwa [e2] at hq1'
  have e0 : ∀ k : Fin 3, 0 + (k + 2) = k + 2 := by decide
  have e1 : ∀ k : Fin 3, 1 + (k + 2) = k := by decide
  have e2 : ∀ k : Fin 3, 2 + (k + 2) = k + 1 := by decide
  have e0' : ∀ k : Fin 3, 0 + (k + 1) = k + 1 := by decide
  have e1' : ∀ k : Fin 3, 1 + (k + 1) = k + 2 := by decide
  have e2' : ∀ k : Fin 3, 2 + (k + 1) = k := by decide
  have hrel : ∀ ⦃x y : FreeAlgebra R TriangleGen⦄, TriangleAlgebra.Rel R r x y →
      FreeAlgebra.lift R a x = FreeAlgebra.lift R a y := by
    intro x y hxy
    induction hxy with
    | exchange k μ ε μ' ε' =>
      have key := congrArg (G (k + 2)) (BigonTriangle.cornerArc_exchange R r μ ε μ' ε')
      simp only [map_mul, map_sub, map_smul, hGc, e0, e1, e2] at key
      simpa only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply] using key
    | first k ε ε' =>
      have key := congrArg (fun x => G (k + 2) (Gι x)) (Bigon.arcs_first R r ε ε')
      simp only [map_mul, map_sub, map_smul, hGb, e1, AlgHom.commutes] at key
      simpa only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
        using key
    | second k ε ε' =>
      have key := congrArg (fun x => G (k + 2) (Gι x)) (Bigon.arcs_second R r ε ε')
      simp only [map_mul, map_sub, map_smul, hGb, e1, AlgHom.commutes] at key
      simpa only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
        using key
    | third k ε ε' =>
      have key := congrArg (G (k + 2)) (BigonTriangle.cornerArc_third R r ε ε')
      simp only [map_mul, map_sub, map_smul, hGc, e0, e1, e2] at key
      simpa only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply] using key
    | fourth k ε ε' =>
      have key := congrArg (G (k + 1)) (BigonTriangle.cornerArc_fourth R r ε ε')
      simp only [map_mul, map_add, map_smul, hGc, e0', e1', e2'] at key
      simpa only [map_mul, map_add, map_smul, FreeAlgebra.lift_ι_apply] using key
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R a, hrel⟩,
    fun k ε ε' K p₁ p₂ hK h1 h2 => ?_⟩
  rw [TriangleAlgebra.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  exact ha k ε ε' K p₁ p₂ hK h1 h2

end StatedSkein

end Skein
