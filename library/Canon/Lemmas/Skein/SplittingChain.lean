/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.IteratedSplitting
import Canon.Lemmas.Skein.SummandFamilyBijective
import Canon.Lemmas.Surface.Cut.EdgeGluing
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The chain of edge gluings behind the triangular decomposition

A smoothly triangulated oriented surface `S` is obtained from the disjoint union of its faces by
gluing pairs of boundary edges, one pair at a time.  This file records such a chain of surfaces
together with everything the triangular decomposition of the stated skein algebra needs from
it: every surface of the chain is a punctured bordered surface, every step is a gluing of two
boundary edges (`Surface.IsEdgeGluing`) with its splitting homomorphism
(`Skein.IsSplittingHom`), the first surface is a disjoint union of triangles, with the
isomorphism of its stated skein algebra onto the tensor power of the stated skein algebra of
the triangle, and the triangular decomposition of `S` is this isomorphism after the composite
of the splitting homomorphisms.

The chain is found by cutting `S` open along one glued edge after the other, which keeps the
faces.  The construction uses two facts about surfaces: smoothly triangulated surfaces are
punctured bordered surfaces (`Surface.IdealTriangulation.IsSmooth.isPuncturedBordered`), and the
triangular decomposition of a disjoint union of triangles is bijective
(`Skein.IsIteratedSplitting.bijective_of_injective`).

## Main definitions

* `Skein.ChainStage`: an oriented surface over the half-plane, bundled.
* `Skein.SplittingChain τ lam ρ χ`: a chain of edge gluings from a disjoint union of triangles
  up to the surface of `lam`, listed from the surface downwards, whose splitting homomorphisms
  compose to `ρ`.

## Main statements

* `Surface.IdealTriangulation.induction_selfGluing_faceMap_eq_id`: induction along the cuts of
  a smoothly triangulated surface, the set of faces being kept.
* `Skein.IsIteratedSplitting.bijective_of_injective`: the chain of splitting maps of a disjoint
  union of triangles is bijective.
* `Skein.nonempty_splittingChain`: every chain of splitting maps comes from a chain of edge
  gluings.
* `Skein.exists_chain_of_isIteratedSplitting`: the same chain, listed from the disjoint union
  of triangles upwards and indexed by `Fin (n + 1)`.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

universe u v t w

noncomputable section

namespace Surface

namespace IdealTriangulation

/-- **The chain of cuts, with the faces kept.**  A property of smooth triangulated oriented
surfaces with a given set of faces holds for all of them as soon as it holds for those in which
no two sides are glued and passes from `(S₁, lam₁)` to `(S, lam)` whenever `(S, lam)` is a
self-gluing of `(S₁, lam₁)` that does not move the faces, by a smooth map that preserves the
orientations. -/
theorem induction_selfGluing_faceMap_eq_id {F : Type v}
    {P : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w)
      (lam : IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o → Prop}
    (base : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w)
      (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
      Injective (fun p : F × Fin 3 => lam.side p.1 p.2) → P S o E lam h)
    (step : ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o : Manifold.Orientation (𝓡∂ 2) S) (E₁ E : Type w)
      (lam₁ : IdealTriangulation S₁ F E₁) (lam : IdealTriangulation S F E)
      (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o) (G : SelfGluing lam₁ lam),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map → G.faceMap = id →
      P S₁ o₁ E₁ lam₁ h₁ → P S o E lam h)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w)
    (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    P S o E lam h := by
  have := lam.finite_faces
  have key : ∀ (n : ℕ) (S : Type u) [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w) (lam : IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o),
      Set.ncard {q : (F × Fin 3) × (F × Fin 3) |
        q.1 ≠ q.2 ∧ lam.side q.1.1 q.1.2 = lam.side q.2.1 q.2.2} = n → P S o E lam h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S _ _ _ o E lam h hn
      by_cases hinj : Injective (fun p : F × Fin 3 => lam.side p.1 p.2)
      · exact base S o E lam h hinj
      · obtain ⟨p, p', hside, hne⟩ :
            ∃ p p' : F × Fin 3, lam.side p.1 p.2 = lam.side p'.1 p'.2 ∧ p ≠ p' := by
          simpa [Injective] using hinj
        obtain ⟨S₁, _, _, _, o₁, lam₁, G, h₁, hG, hG', hid, -, -, hp, hq⟩ :=
          h.exists_selfGluing hne hside
        refine step S₁ S o₁ o (Option E) E lam₁ lam h₁ h G hG hG' hid
          (ih _ ?_ S₁ o₁ (Option E) lam₁ h₁ rfl)
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun q hq' => ?_, fun hsub => ?_⟩
        · obtain ⟨hq1, hq2⟩ := hq'
          have h1 : q.1 ≠ p := by
            intro e
            rw [e, hp] at hq2
            by_cases h2 : q.2 = p
            · exact hq1 (e.trans h2.symm)
            · rw [hq q.2 h2] at hq2
              exact Option.some_ne_none _ hq2.symm
          have h2 : q.2 ≠ p := by
            intro e
            rw [e, hp, hq q.1 h1] at hq2
            exact Option.some_ne_none _ hq2
          rw [hq q.1 h1, hq q.2 h2] at hq2
          exact ⟨hq1, Option.some_injective _ hq2⟩
        · have hmem := hsub (show (p, p') ∈ _ from ⟨hne, hside⟩)
          have h3 := hmem.2
          rw [hp, hq p' (Ne.symm hne)] at h3
          exact Option.some_ne_none _ h3.symm
  exact key _ S o E lam h rfl

end IdealTriangulation

end Surface

namespace Skein

open Surface Surface.IdealTriangulation

/-- An oriented smooth surface over the half-plane with its structures bundled: a member of a
chain of surfaces obtained from one another by gluing two boundary edges. -/
structure ChainStage : Type (u + 1) where
  /-- The surface. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier

instance (X : ChainStage.{u}) : TopologicalSpace X.carrier := X.topologicalSpace

instance (X : ChainStage.{u}) : ChartedSpace (EuclideanHalfSpace 2) X.carrier := X.chartedSpace

instance (X : ChainStage.{u}) : IsManifold (𝓡∂ 2) ∞ X.carrier := X.isManifold

/-- A sequence of surfaces with one more surface put in front. -/
def ChainStage.cons (X : ChainStage.{u}) (W : ℕ → ChainStage.{u}) : ℕ → ChainStage.{u}
  | 0 => X
  | k + 1 => W k

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {R : Type w} [CommRing R] {r : Rˣ}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E}
  {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r} {χ : F → D → S}

/-- A *chain of edge gluings* for the homomorphism `ρ`, from the stated skein algebra of the
triangulated surface `(S, lam)` to the tensor power over the faces of the stated skein algebra
of the triangle `(D, τ)`, the faces being read on the triangle through the maps `χ f`.

The surfaces of the chain are listed from `S` downwards: the surface number `0` is `S`, and the
surface number `k + 1` is `below k`.  For `k < depth`, the surface number `k` is the surface
number `k + 1` with its boundary edges `a k` and `b k` glued to each other by `p k`, and `θ k`
is the splitting homomorphism of this gluing.  The last surface, number `depth`, is a disjoint
union of triangles, with its triangulation `bottom` in which no two sides are glued and the
isomorphism `e` of its stated skein algebra onto the tensor power, which is its triangular
decomposition.  The map `q k` is the composite of the gluings from the surface number `k` to
`S`, the homomorphism `σ k` the composite of the splitting homomorphisms from `S` to the
surface number `k`, and `ρ` is `e` after `σ depth`.  The entries of the sequences beyond
`depth` carry no information. -/
structure SplittingChain (τ : IdealTriangulation D Unit (Fin 3))
    (lam : IdealTriangulation S F E)
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r) (χ : F → D → S) where
  /-- The number of gluings. -/
  depth : ℕ
  /-- The surfaces below `S`: the surface number `k + 1` of the chain is `below k`. -/
  below : ℕ → ChainStage.{u}
  /-- The first of the two boundary edges of the surface number `k + 1` that are glued. -/
  a : ∀ k, Set (below k).carrier
  /-- The second of the two boundary edges of the surface number `k + 1` that are glued. -/
  b : ∀ k, Set (below k).carrier
  /-- The gluing map from the surface number `k + 1` to the surface number `k`. -/
  p : ∀ k, (below k).carrier → (ChainStage.cons ⟨S, o⟩ below k).carrier
  /-- The splitting homomorphism of the gluing number `k`. -/
  θ : ∀ k, StatedSkein (ChainStage.cons ⟨S, o⟩ below k).orientation R r →ₐ[R]
    StatedSkein (below k).orientation R r
  /-- The composite of the gluing maps from the surface number `k` to `S`. -/
  q : ∀ k, (ChainStage.cons ⟨S, o⟩ below k).carrier → S
  /-- The composite of the splitting homomorphisms from `S` to the surface number `k`. -/
  σ : ∀ k, StatedSkein o R r →ₐ[R]
    StatedSkein (ChainStage.cons ⟨S, o⟩ below k).orientation R r
  /-- The triangulation of the last surface, every side with its own label. -/
  bottom : IdealTriangulation (ChainStage.cons ⟨S, o⟩ below depth).carrier F (F × Fin 3)
  /-- The characteristic maps of the faces of the last surface, read on the triangle. -/
  ι : F → D → (ChainStage.cons ⟨S, o⟩ below depth).carrier
  /-- The triangular decomposition of the last surface, an isomorphism. -/
  e : StatedSkein (ChainStage.cons ⟨S, o⟩ below depth).orientation R r ≃ₐ[R]
    ⨂[R] _ : F, StatedSkein o' R r
  /-- A chain without gluings is for a surface in which no two sides are glued. -/
  injective_of_depth_eq_zero : depth = 0 → Injective fun p : F × Fin 3 => lam.side p.1 p.2
  /-- The surfaces below `S` are punctured bordered surfaces. -/
  isPuncturedBordered : ∀ k, k < depth → IsPuncturedBordered (below k).orientation
  /-- The triangulation of the last surface is smooth. -/
  isSmooth_bottom : bottom.IsSmooth (𝓡∂ 2) (ChainStage.cons ⟨S, o⟩ below depth).orientation
  /-- In the last surface every side has its own label. -/
  side_bottom : ∀ f k, bottom.side f k = (f, k)
  /-- The maps `ι f` are the characteristic maps of the faces of the last surface. -/
  isFaceMapFamily : bottom.IsFaceMapFamily τ ι
  /-- The isomorphism `e` is the triangular decomposition of the last surface. -/
  isTriangularDecomposition : IsTriangularDecomposition bottom τ e.toAlgHom
  /-- Every step of the chain is a gluing of two boundary edges. -/
  isEdgeGluing : ∀ k, k < depth →
    Surface.IsEdgeGluing (below k).orientation (ChainStage.cons ⟨S, o⟩ below k).orientation
      (a k) (b k) (p k)
  /-- The homomorphism `θ k` is the splitting homomorphism of the gluing number `k`. -/
  isSplittingHom : ∀ k, k < depth → IsSplittingHom (a k) (b k) (p k) (θ k)
  /-- The composite of no gluing map. -/
  q_zero : q 0 = id
  /-- The composite of the gluing maps, one more map. -/
  q_succ : ∀ k, k < depth → q (k + 1) = q k ∘ p k
  /-- The faces of the last surface go to the faces of `S`. -/
  q_comp_ι : ∀ f, q depth ∘ ι f = χ f
  /-- The composite of no splitting homomorphism. -/
  σ_zero : σ 0 = AlgHom.id R (StatedSkein o R r)
  /-- The composite of the splitting homomorphisms, one more homomorphism. -/
  σ_succ : ∀ k, k < depth → σ (k + 1) = (θ k).comp (σ k)
  /-- The homomorphism `ρ` is the isomorphism of the last surface after the splitting
  homomorphisms. -/
  eq_comp : ρ = e.toAlgHom.comp (σ depth)

namespace SplittingChain

/-- The chain without gluings of a surface in which no two sides are glued, whose triangular
decomposition is bijective: the surface itself, its sides relabelled by themselves. -/
def ofInjective (hρ : IsIteratedSplitting τ lam ρ) (hχ : lam.IsFaceMapFamily τ χ)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) (hbij : Bijective ρ) :
    SplittingChain τ lam ρ χ where
  depth := 0
  below := fun _ => ⟨S, o⟩
  a := fun _ => ∅
  b := fun _ => ∅
  p := fun k => match k with
    | 0 => id
    | _ + 1 => id
  θ := fun k => match k with
    | 0 => AlgHom.id R _
    | _ + 1 => AlgHom.id R _
  q := fun k => match k with
    | 0 => id
    | _ + 1 => id
  σ := fun k => match k with
    | 0 => AlgHom.id R _
    | _ + 1 => AlgHom.id R _
  bottom := lam.relabel (Equiv.ofBijective (fun p : F × Fin 3 => lam.side p.1 p.2)
    ⟨hinj, fun e => by
      obtain ⟨f, k, h⟩ := lam.side_surjective e
      exact ⟨(f, k), h⟩⟩).symm
  ι := χ
  e := AlgEquiv.ofBijective ρ hbij
  injective_of_depth_eq_zero := fun _ => hinj
  isPuncturedBordered := fun k hk => absurd hk (Nat.not_lt_zero k)
  isSmooth_bottom := hρ.isSmooth
  side_bottom := fun _ _ => (Equiv.symm_apply_eq _).2 rfl
  isFaceMapFamily := hχ
  isTriangularDecomposition := hρ.isTriangularDecomposition
  isEdgeGluing := fun k hk => absurd hk (Nat.not_lt_zero k)
  isSplittingHom := fun k hk => absurd hk (Nat.not_lt_zero k)
  q_zero := rfl
  q_succ := fun k hk => absurd hk (Nat.not_lt_zero k)
  q_comp_ι := fun _ => rfl
  σ_zero := rfl
  σ_succ := fun k hk => absurd hk (Nat.not_lt_zero k)
  eq_comp := rfl

/-- A chain for a surface `S₁`, followed by a gluing of two boundary edges of `S₁` onto `S`
with its splitting homomorphism `θ`, is a chain for `S`. -/
def glue {S₁ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {E₁ : Type t}
    {lam₁ : IdealTriangulation S₁ F E₁}
    {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r} {χ₁ : F → D → S₁}
    (c₁ : SplittingChain τ lam₁ ρ₁ χ₁) {a₁ b₁ : Set S₁} {pr : S₁ → S}
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₁ R r} (hθ : IsSplittingHom a₁ b₁ pr θ)
    (hPB : IsPuncturedBordered o₁) (hχ : ∀ f, pr ∘ χ₁ f = χ f) (hρ : ρ = ρ₁.comp θ) :
    SplittingChain τ lam ρ χ where
  depth := c₁.depth + 1
  below := ChainStage.cons ⟨S₁, o₁⟩ c₁.below
  a := fun k => match k with
    | 0 => a₁
    | k + 1 => c₁.a k
  b := fun k => match k with
    | 0 => b₁
    | k + 1 => c₁.b k
  p := fun k => match k with
    | 0 => pr
    | k + 1 => c₁.p k
  θ := fun k => match k with
    | 0 => θ
    | k + 1 => c₁.θ k
  q := fun k => match k with
    | 0 => id
    | k + 1 => pr ∘ c₁.q k
  σ := fun k => match k with
    | 0 => AlgHom.id R _
    | k + 1 => (c₁.σ k).comp θ
  bottom := c₁.bottom
  ι := c₁.ι
  e := c₁.e
  injective_of_depth_eq_zero := fun h => absurd h (Nat.succ_ne_zero _)
  isPuncturedBordered := fun k hk => match k, hk with
    | 0, _ => hPB
    | k + 1, hk => c₁.isPuncturedBordered k (Nat.lt_of_succ_lt_succ hk)
  isSmooth_bottom := c₁.isSmooth_bottom
  side_bottom := c₁.side_bottom
  isFaceMapFamily := c₁.isFaceMapFamily
  isTriangularDecomposition := c₁.isTriangularDecomposition
  isEdgeGluing := fun k hk => match k, hk with
    | 0, _ => hθ.1
    | k + 1, hk => c₁.isEdgeGluing k (Nat.lt_of_succ_lt_succ hk)
  isSplittingHom := fun k hk => match k, hk with
    | 0, _ => hθ
    | k + 1, hk => c₁.isSplittingHom k (Nat.lt_of_succ_lt_succ hk)
  q_zero := rfl
  q_succ := fun k hk => match k, hk with
    | 0, _ => congrArg (pr ∘ ·) c₁.q_zero
    | k + 1, hk => congrArg (pr ∘ ·) (c₁.q_succ k (Nat.lt_of_succ_lt_succ hk))
  q_comp_ι := fun f => (congrArg (pr ∘ ·) (c₁.q_comp_ι f)).trans (hχ f)
  σ_zero := rfl
  σ_succ := fun k hk => match k, hk with
    | 0, _ => congrArg (AlgHom.comp · θ) c₁.σ_zero
    | k + 1, hk => congrArg (AlgHom.comp · θ) (c₁.σ_succ k (Nat.lt_of_succ_lt_succ hk))
  eq_comp := hρ.trans (congrArg (AlgHom.comp · θ) c₁.eq_comp)

/-- The first step of a chain with at least one gluing: the gluing onto `S`, with its
splitting homomorphism.  The index `k` of the surface that is glued is `0`. -/
theorem exists_top (c : SplittingChain τ lam ρ χ) (hd : 0 < c.depth) (k : ℕ) (hk : k = 0) :
    ∃ (pS : (c.below k).carrier → S)
      (θS : StatedSkein o R r →ₐ[R] StatedSkein (c.below k).orientation R r),
      Surface.IsEdgeGluing (c.below k).orientation o (c.a k) (c.b k) pS ∧
      IsSplittingHom (c.a k) (c.b k) pS θS ∧ c.q (k + 1) = pS ∧ c.σ (k + 1) = θS := by
  subst hk
  exact ⟨c.p 0, c.θ 0, c.isEdgeGluing 0 hd, c.isSplittingHom 0 hd,
    (c.q_succ 0 hd).trans (by rw [c.q_zero]; rfl),
    (c.σ_succ 0 hd).trans (by rw [c.σ_zero]; rfl)⟩

/-- A further step of a chain: the gluing of the surface `below k'` onto the surface `below k`,
for `k' = k + 1`, with its splitting homomorphism. -/
theorem exists_step (c : SplittingChain τ lam ρ χ) (k' k : ℕ) (hk : k' = k + 1)
    (hd : k' < c.depth) :
    ∃ (p : (c.below k').carrier → (c.below k).carrier)
      (θ : StatedSkein (c.below k).orientation R r →ₐ[R]
        StatedSkein (c.below k').orientation R r),
      Surface.IsEdgeGluing (c.below k').orientation (c.below k).orientation (c.a k') (c.b k')
        p ∧
      IsSplittingHom (c.a k') (c.b k') p θ ∧ c.q (k' + 1) = c.q (k + 1) ∘ p ∧
      c.σ (k' + 1) = θ.comp (c.σ (k + 1)) := by
  subst hk
  exact ⟨c.p (k + 1), c.θ (k + 1), c.isEdgeGluing (k + 1) hd, c.isSplittingHom (k + 1) hd,
    c.q_succ (k + 1) hd, c.σ_succ (k + 1) hd⟩

/-- The last surface of a chain with at least one gluing, as the surface `below k` with
`k + 1 = depth`: its triangulation, the characteristic maps of its faces and the isomorphism
of its stated skein algebra onto the tensor power. -/
theorem exists_bottom (c : SplittingChain τ lam ρ χ) (k : ℕ) (hk : k + 1 = c.depth) :
    ∃ (Δ₀ : IdealTriangulation (c.below k).carrier F (F × Fin 3))
      (ι : F → D → (c.below k).carrier)
      (e : StatedSkein (c.below k).orientation R r ≃ₐ[R] ⨂[R] _ : F, StatedSkein o' R r),
      Δ₀.IsSmooth (𝓡∂ 2) (c.below k).orientation ∧ (∀ f j, Δ₀.side f j = (f, j)) ∧
      Δ₀.IsFaceMapFamily τ ι ∧ IsTriangularDecomposition Δ₀ τ e.toAlgHom ∧
      (∀ f, c.q (k + 1) ∘ ι f = χ f) ∧ ρ = e.toAlgHom.comp (c.σ (k + 1)) := by
  revert hk
  obtain ⟨depth, below, a, b, p, θ, q, σ, bottom, ι, e, -, -, h1, h2, h3, h4, -, -, -, -, h5, -,
    -, h6⟩ := c
  intro hk
  subst hk
  exact ⟨bottom, ι, e, h1, h2, h3, h4, h5, h6⟩

end SplittingChain

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Reindexing a tensor power along a bijection of the index set that is the identity map does
nothing. -/
theorem reindex_ofBijective_symm_of_eq_id {M : Type*} [AddCommMonoid M] [Module R M]
    (φ : F → F) (hφ : Bijective φ) (h : φ = id) (y : ⨂[R] _ : F, M) :
    PiTensorProduct.reindex R (fun _ : F => M) (Equiv.ofBijective φ hφ).symm y = y := by
  subst h
  have e : Equiv.ofBijective (id : F → F) hφ = Equiv.refl F := Equiv.ext fun _ => rfl
  rw [e, Equiv.refl_symm, PiTensorProduct.reindex_refl]
  rfl

/-- **The chain of splitting maps of a disjoint union of triangles is bijective.**  If no two
sides of the triangulation `lam` are glued, the surface is the disjoint union of its faces, and
the chain of splitting maps sends the class of a stated tangle to the tensor product of the
classes of its parts in the faces: it is an isomorphism from the stated skein algebra of the
surface onto the tensor power of the stated skein algebra of the triangle. -/
theorem IsIteratedSplitting.bijective_of_injective (hρ : IsIteratedSplitting τ lam ρ)
    (hinj : Injective fun p : F × Fin 3 => lam.side p.1 p.2) : Bijective ρ := by
  have := lam.finite_faces
  obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam τ
  obtain ⟨c, hc⟩ := exists_forall_faceMap_eq_of_injective lam τ hinj
  have h := fun f => hχ.isSummand_of_injective hρ.isSmooth hρ.isSmooth_triangle hinj hc f
  have hcover : ∀ x, ∃ f, x ∈ range (χ f) := fun x => by
    obtain ⟨f, y, rfl⟩ := lam.exists_faceMap_eq x
    exact ⟨f, τ.faceMap () y, hχ f y⟩
  have hdisj : ∀ f g, f ≠ g → Disjoint (range (χ f)) (range (χ g)) := fun f g hfg =>
    hχ.disjoint_range_of_injective hinj hfg
  refine StatedSkein.bijective_of_tprod_boundaryPart o o' R r h hcover hdisj ρ fun K => ?_
  refine hρ.apply_mk_of_injective hinj hχ ?_
  rw [IsTriangularDecomposition.lifts_eq_singleton_boundaryPart h hdisj K]
  exact mem_singleton _

/-- **Every chain of splitting maps comes from a chain of edge gluings.**  For every smooth
ideal triangulation `lam`, read on the triangle `τ` through the maps `χ f`, the chain of
splitting maps `ρ` of `lam` has a chain of edge gluings: the surface is cut open along one glued
edge after the other, down to a disjoint union of triangles, and `ρ` is the isomorphism of the
disjoint union after the splitting homomorphisms of the cuts. -/
theorem nonempty_splittingChain
    (hρ : IsIteratedSplitting τ lam ρ) (hχ : lam.IsFaceMapFamily τ χ) :
    Nonempty (SplittingChain τ lam ρ χ) := by
  have hτ := hρ.isSmooth_triangle
  refine induction_selfGluing_faceMap_eq_id (F := F)
    (P := fun S _ _ _ o E lam _ =>
      ∀ (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r) (χ : F → D → S),
        IsIteratedSplitting τ lam ρ → lam.IsFaceMapFamily τ χ →
        Nonempty (SplittingChain τ lam ρ χ)) ?_ ?_ S o E lam hρ.isSmooth ρ χ hρ hχ
  · intro S _ _ _ o E lam h hinj ρ χ hρ hχ
    exact ⟨.ofInjective hρ hχ hinj (hρ.bijective_of_injective hinj)⟩
  · intro S₁ S _ _ _ _ _ _ o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih ρ χ hρ hχ
    obtain ⟨θ, hθ⟩ := G.exists_algHom_finsum_lifts (R := R) (r := r) h hG hG'
    obtain ⟨ρ₁, hρ₁⟩ := exists_isIteratedSplitting R r hτ h₁
    obtain ⟨χ₁, hχ₁⟩ := exists_isFaceMapFamily lam₁ τ
    obtain ⟨c₁⟩ := ih ρ₁ χ₁ hρ₁ hχ₁
    obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
    have : Nonempty F := ⟨f⟩
    have h₁' := h₁.isPuncturedBordered
    have hSH : IsSplittingHom (lam₁.edgeSet G.edge₁) (lam₁.edgeSet G.edge₂) G.map θ :=
      ⟨G.isEdgeGluing hG hG' h₁', fun T hT => hθ T (by rwa [G.image_edgeSet] at hT)⟩
    refine ⟨c₁.glue hSH h₁' (fun f => ?_) (AlgHom.ext fun x => ?_)⟩
    · funext d
      have key := G.faceMapFamily_map hχ₁ hχ f d
      rw [hid] at key
      exact key.symm
    · have key := hρ.reindex_apply hρ₁ G hG hG' hθ x
      rwa [reindex_ofBijective_symm_of_eq_id _ _ hid] at key

/-- **The chain of edge gluings of a triangulated surface, from the triangles upwards.**  Let
`lam` be a smooth ideal triangulation in which two sides are glued, read on the triangle `τ`
through the maps `χ f`, and let `ρ` be its chain of splitting maps.  Then there are punctured
bordered surfaces `X 0, …, X n`, the first one a disjoint union of triangles `Δ₀` with the
isomorphism `e` of its stated skein algebra onto the tensor power, and gluings of two boundary
edges `p i : X i → X (i + 1)` and `pS : X n → S` with their splitting homomorphisms `θ i` and
`θS`, such that `ρ` is `e` after the composite of the splitting homomorphisms. -/
theorem exists_chain_of_isIteratedSplitting
    (hρ : IsIteratedSplitting τ lam ρ) (hχ : lam.IsFaceMapFamily τ χ)
    (hglued : ¬ Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    ∃ (n : ℕ) (X : Fin (n + 1) → Type u) (_ : ∀ i, TopologicalSpace (X i))
      (_ : ∀ i, ChartedSpace (EuclideanHalfSpace 2) (X i))
      (_ : ∀ i, IsManifold (𝓡∂ 2) ∞ (X i))
      (oX : ∀ i, Manifold.Orientation (𝓡∂ 2) (X i))
      (Δ₀ : IdealTriangulation (X 0) F (F × Fin 3)) (ι : F → D → X 0)
      (e : StatedSkein (oX 0) R r ≃ₐ[R] ⨂[R] _ : F, StatedSkein o' R r)
      (a b : ∀ i, Set (X i)) (p : ∀ i : Fin n, X i.castSucc → X i.succ)
      (pS : X (Fin.last n) → S)
      (θ : ∀ i : Fin n, StatedSkein (oX i.succ) R r →ₐ[R] StatedSkein (oX i.castSucc) R r)
      (θS : StatedSkein o R r →ₐ[R] StatedSkein (oX (Fin.last n)) R r)
      (q : ∀ i, X i → S) (σ : ∀ i, StatedSkein o R r →ₐ[R] StatedSkein (oX i) R r),
      (∀ i, IsPuncturedBordered (oX i)) ∧
      Δ₀.IsSmooth (𝓡∂ 2) (oX 0) ∧ (∀ f k, Δ₀.side f k = (f, k)) ∧
      Δ₀.IsFaceMapFamily τ ι ∧ IsTriangularDecomposition Δ₀ τ e.toAlgHom ∧
      (∀ i : Fin n, Surface.IsEdgeGluing (oX i.castSucc) (oX i.succ) (a i.castSucc)
        (b i.castSucc) (p i)) ∧
      (∀ i : Fin n, IsSplittingHom (a i.castSucc) (b i.castSucc) (p i) (θ i)) ∧
      Surface.IsEdgeGluing (oX (Fin.last n)) o (a (Fin.last n)) (b (Fin.last n)) pS ∧
      IsSplittingHom (a (Fin.last n)) (b (Fin.last n)) pS θS ∧
      q (Fin.last n) = pS ∧ (∀ i : Fin n, q i.castSucc = q i.succ ∘ p i) ∧
      (∀ f, q 0 ∘ ι f = χ f) ∧
      σ (Fin.last n) = θS ∧ (∀ i : Fin n, σ i.castSucc = (θ i).comp (σ i.succ)) ∧
      ρ = e.toAlgHom.comp (σ 0) := by
  obtain ⟨c⟩ := nonempty_splittingChain hρ hχ
  obtain ⟨n, hn⟩ : ∃ n, c.depth = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hglued (c.injective_of_depth_eq_zero h)
  choose p θ hp using fun i : Fin n =>
    c.exists_step (n - i.castSucc) (n - i.succ) (by simp; omega) (by simp; omega)
  obtain ⟨pS, θS, h1, h2, h3, h4⟩ :=
    c.exists_top (by omega) (n - (Fin.last n : ℕ)) (by simp)
  obtain ⟨Δ₀, ι, e, h5, h6, h7, h8, h9, h10⟩ :=
    c.exists_bottom (n - ((0 : Fin (n + 1)) : ℕ)) (by simp [hn])
  exact ⟨n, fun i => (c.below (n - i)).carrier, fun i => (c.below (n - i)).topologicalSpace,
    fun i => (c.below (n - i)).chartedSpace, fun i => (c.below (n - i)).isManifold,
    fun i => (c.below (n - i)).orientation, Δ₀, ι, e, fun i => c.a (n - i),
    fun i => c.b (n - i), p, pS, θ, θS, fun i => c.q (n - i + 1), fun i => c.σ (n - i + 1),
    fun i => c.isPuncturedBordered _ (by omega), h5, h6, h7, h8, fun i => (hp i).1,
    fun i => (hp i).2.1, h1, h2, h3, fun i => (hp i).2.2.1, h9, h4, fun i => (hp i).2.2.2, h10⟩

end Skein
