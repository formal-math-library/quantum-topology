/-
Graph manifolds as prime manifolds with compact Seifert fibred pieces.
-/
import Canon.Bridge.Proofs.KneserMilnor.SphereSum
import Canon.Lemmas.Manifold3.Proofs.JSJCompactPieces
import Canon.Lemmas.TopManifold.PrimeCircleSphere
import Canon.Manifold3.GraphManifold

/-!
# Graph manifolds, connected sums and compact pieces

In a compact oriented 3-manifold the spheres that separate it bound balls exactly when it is no
nontrivial connected sum, and a piece between the tori of its JSJ decomposition is Seifert fibred
exactly when the compact piece is.

## Main results

* `Manifold3.isGraphManifold_iff_isPrime`: a graph manifold is a prime manifold with a JSJ
  decomposition into Seifert fibred pieces.
* `Manifold3.isGraphManifold_iff_compactPieces`: the pieces may be taken compact.
-/

open Set Topology
open scoped Manifold

universe u

namespace Manifold3

/-- A compact oriented 3-manifold is a **graph manifold** if and only if it is prime, so connected
and no nontrivial connected sum, and has a JSJ decomposition into Seifert fibred pieces. -/
theorem isGraphManifold_iff_isPrime {P : TopManifold.OrientedManifold.{u} 3}
    [CompactSpace P.carrier] :
    IsGraphManifold P.carrier ↔ TopManifold.IsPrime P ∧ ∃ 𝒯 : Set (Set P.carrier),
      IsJSJDecomposition 𝒯 ∧
        ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) := by
  refine ⟨fun ⟨_, ⟨_, h⟩, h'⟩ => ⟨TopManifold.isPrime_of_forall_separating h, h'⟩,
    fun ⟨h, h'⟩ => ⟨P.isTopologicalManifold, ⟨h.1, fun c hc hsep => ?_⟩, h'⟩⟩
  have := h.1
  exact KneserMilnor.boundsBall_of_isPrime h hc hsep

/-- A compact, connected, orientable, irreducible 3-manifold is a **graph manifold** if and only if
the tori of a JSJ decomposition cut it into compact Seifert fibred pieces: these are the components
of the manifold `X` left by an open tubular neighbourhood of the tori. -/
theorem isGraphManifold_iff_compactPieces {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) :
    IsGraphManifold M ↔ ∃ 𝒯 : Set (Set M), IsJSJDecomposition 𝒯 ∧
      ∃ (c : ↥(⋃₀ 𝒯) × ℝ → M) (X : Set M), IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
        X = (c '' {p | |p.2| < 1})ᶜ ∧
          ∀ x ∈ X, Nonempty (SeifertFibration ↥(connectedComponentIn X x)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hirr' : Canon.IsIrreducible M := hirr.toOther .of_chartedSpace
  constructor
  · rintro ⟨-, -, 𝒯, h𝒯, h⟩
    obtain ⟨F, hF⟩ := JSJPieces.exists_bandFamily h𝒯.1.1 h𝒯.1.2.1 h𝒯.1.2.2.1
    have hp := (JSJPieces.forall_component_iff_forall_piece F hor hirr' fun _ => False).1
      fun x hx => .inl (by rw [hF] at hx ⊢; exact h x hx)
    refine ⟨𝒯, h𝒯, ?_⟩
    rw [← hF]
    obtain ⟨c, hc, h0, hcut, -, -⟩ := F.exists_collar
    have hset : {p : ↥F.middle × ℝ | |p.2| < 1} = {p | p.2 ∈ Ioo (-1 : ℝ) 1} :=
      Set.ext fun p => abs_lt (a := p.2)
    exact ⟨c, F.cut, hc, h0, hset ▸ hcut.symm, fun x hx => (hp x hx).resolve_right (by simp)⟩
  · rintro ⟨𝒯, h𝒯, c, X, hc, h0, hX, h⟩
    obtain ⟨-, F, hF, hcut⟩ := JSJPieces.exists_bandFamily_of_isOpenEmbedding h𝒯.1.1 h𝒯.1.2.1
      (fun T hT => ⟨(h𝒯.1.2.2.1 T hT).1, (h𝒯.1.2.2.1 T hT).2.2⟩) hc h0
    have hset : {p : ↥(⋃₀ 𝒯) × ℝ | |p.2| < 1} = {p | p.2 ∈ Ioo (-1 : ℝ) 1} :=
      Set.ext fun p => abs_lt (a := p.2)
    rw [hset] at hX
    obtain rfl := hX.trans hcut.symm
    have hp := (JSJPieces.forall_component_iff_forall_piece F hor hirr' fun _ => False).2
      fun x hx => .inl (h x hx)
    rw [hF] at hp
    exact ⟨.of_chartedSpace, ⟨‹_›, fun c hc _ => hirr c hc⟩, 𝒯, h𝒯,
      fun x hx => (hp x hx).resolve_right (by simp)⟩

end Manifold3
