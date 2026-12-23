/-
Cycles on infinite cyclic coverings of the trace off the sphere.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DiscCycles
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TraceInterior
import Canon.Lemmas.MixedLemmas.HalfSolvable.PartLagrangian

/-!
# Cycles on the coverings of the trace off the sphere

Let `P` be the trace of the zero-framed surgery along a knot on a filling of the 3-sphere in which
the knot bounds a flat disc, and let `S` be the sphere in `P`.  Let a solution of positive level lie
in the filling off the disc, openly on its interior and bijectively on second homology.  A map of
the interior of `P` without `S` to the circle gives an infinite cyclic covering.  If the lifts of
one turn round the core of the handle climb by one sheet, there are cycles with dual cocycles on it
as in `MixedLemmas.HalfSolvable.IsCoverLagrangian`.

## Main results

* `MixedLemmas.HalfSolvable.exists_isCoverLagrangian_traceInterior`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering FarTopology.CG Function Knot Set
  SingularHomology TopManifold TopManifold.SolidTorusGluing Topology
open Knot.CappedTube (Sphere₃)
open scoped Manifold unitInterval

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- **Cycles on the coverings of the trace off the sphere**, with dual cocycles, from a solution in
the filling off the disc. -/
theorem exists_isCoverLagrangian_traceInterior {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L}
    {Q M W : Type} [TopologicalSpace Q] [CompactSpace Q] [TopologicalSpace M] [ConnectedSpace M]
    [TopologicalSpace W] {e : C(Sphere₃, Q)} {D : Set Q} (hQ : IsTopologicalManifold 4 Q)
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    (h1 : Subsingleton (integralH1 Q)) {m : ℕ} (hm : 0 < m) {i : C(M, W)} (hsol : IsSolution m i)
    (a : integralH1 M ≃+ ℤ) (ι : C(W, Q)) (hι : IsOpenEmbedding fun x : ↥(boundary 4 W)ᶜ => ι x)
    (hdisj : Disjoint (range ι) D)
    (hH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {O : singularChain ↥(traceInterior T e D) 4 → ↥(traceInterior T e D) → Prop}
    (hO : IsOrientation O) {f : C(↥(traceInterior T e D), Circle)} {t₀ : ℤ} {p₀ : PuncturedHandle}
    (hturn : ∀ γ : C(I, LineCover f),
      (∀ s, ((γ s).1.1 : Glued (e ∘ T.circleTubeMap) handleTorus) =
        inrMap _ _ (handleTurn t₀ (s, p₀)).1) → γ 1 = (1 : ℤ) +ᵥ γ 0) :
    ∃ (k : ℕ) (α : Fin k → singularCochain (LineCover f) ℚ 2)
      (l : Fin k → singularChain (LineCover f) 2),
      IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O univ α l := by
  have := hQ.t2Space
  have := (isTopologicalManifold_glued hQ
    (he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding : IsEmbedding (e ∘ T.circleTubeMap))
    ((range_comp_subset_range _ _).trans heb.subset) isTopologicalManifold_handle
    isEmbedding_handleTorus range_handleTorus_subset).t2Space
  let k : Fin 1 × Circle → Sphere₃ := fun v => T.circleTubeMap (v.2, 0)
  have hk : ∀ i t, k (i, Circle.exp t) = L i t := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show T.circleTubeMap (Circle.exp t, 0) = L 0 t
    rw [T.circleTubeMap_exp, T.core]
  -- the part of the filling without the disc
  obtain ⟨φ, hφ, -, hφr⟩ := exists_isOpenEmbedding_traceDiscPart (T := T) hQ he heb
    hD.isProperSubmanifold.2.1 rfl
  obtain ⟨n, α₀, l₀, h₀⟩ := exists_isCoverLagrangian_discComplement hQ hD h1 hm hsol a ι hι hdisj
    hH (hO.pullback hφ.isLocalHomeomorph) (f.comp φ)
  obtain ⟨α, h⟩ := h₀.exists_of_isOpenEmbedding hφ hO hφr fun x =>
    exists_sub_one_sub_one_eq_trace hQ he heb (range_eq_carrier_of_exp hk ▸ hD) hk (T := T)
      (LineCover.isAddQuotientCoveringMap f).isCoveringMap
      (deck (LineCover.isAddQuotientCoveringMap f) 1)
      (fun u => (LineCover.isAddQuotientCoveringMap f).map_vadd 1) t₀ p₀ hturn 1 x
  exact ⟨n, α, _, h⟩

end MixedLemmas.HalfSolvable
