/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CharacterRing.SurfaceAssembly
import Canon.Lemmas.Skein.TraceMap
import Canon.Lemmas.Surface.FundamentalGroupReduced
import Canon.Skein.TraceMap

/-!
# The trace map of a thickened surface for `SL₂(ℂ)` is injective

Let `F` be a compact connected oriented surface.  The skein algebra of `F` over `ℂ` at `A = -1`
is isomorphic to the ring of conjugation-invariant regular functions on the representations of
`π₁(F, x)` in `SL₂(ℂ)`, by an isomorphism `ψ` which sends a framed link of `F × ℝ` to
`(-1) ^ k` times the product of the trace functions of the elements represented by the
projections of its core curves (`Skein.exists_algEquiv_invariantRing_of_isReduced`,
`Surface.isReduced_groupSkeinAlgebra_fundamentalGroup`).  The trace map of `F × ℝ` sends the
same link to the product of the functions `-tr_γ` of elements of `π₁(F × ℝ, (x, 0))`
represented by the core curves themselves.  The projection carries the second family of
elements to the first, so that for every skein `a` and every representation `r` of `π₁(F, x)`
the value of the trace map of `a` at `r ∘ π₁(pr₁)` is the value of `ψ a` at `r`.  A skein with
trace map zero is therefore sent to zero by `ψ`, and is zero.

## Main statements

* `Skein.traceMap_apply_comp_map_fst`: the value of the trace map at a representation which
  factors through the projection.
* `Skein.injective_traceMap_thickenedSurface`: the trace map of a thickened compact surface for
  `SL₂(ℂ)` is injective.
-/

open scoped Manifold ContDiff

namespace Skein

open CharacterVariety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  [T2Space S] [ConnectedSpace S]

/-- **The trace map through the projection.**  Let `ψ` be a linear map from the skein module
of a thickened surface `S × ℝ` at `A = -1` to functions on the representations of `π₁(S, x)` in
`SL₂(ℂ)` which sends every framed link with `k` components, whose core curves project to loops
of `S` representing `γ 0, …, γ (k-1)`, to `(-1) ^ k` times the product of the trace functions
of the `γ i`.  Then for every skein `a` and every representation `r` of `π₁(S, x)`, the image of
`a` under the trace map, at the representation `r ∘ π₁(pr₁)` of `π₁(S × ℝ, (x, 0))`, is the
value of `ψ a` at `r`. -/
theorem traceMap_apply_comp_map_fst (o : Manifold.Orientation J S) (x : S)
    (ψ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₗ[ℂ]
      (FundamentalGroup S x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ)
    (hψ : ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (c : Fin k → C(Circle, S × ℝ)),
      L.HasCores c → ∀ γ : Fin k → FundamentalGroup S x,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
        ψ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
          (-1) ^ k * ∏ i, traceFun Matrix.SpecialLinearGroup.coeMonoidHom (γ i))
    (r : FundamentalGroup S x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a : SkeinModule (thickenedOrientation o) ℂ (-1)) :
    (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a :
        (FundamentalGroup (S × ℝ) (x, 0) →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ)
      (r.comp (FundamentalGroup.map ContinuousMap.fst ((x, 0) : S × ℝ))) = ψ a r := by
  have : PathConnectedSpace (S × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)
  induction a using SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨k, c, hc⟩ := FramedLink.exists_hasCores L
    choose γ hγ using fun i => FundamentalGroup.exists_representsLoop ((x, 0) : S × ℝ) (c i)
    have hval : (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
          (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) :
        (FundamentalGroup (S × ℝ) (x, 0) →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
        ∏ i, -traceFun Matrix.SpecialLinearGroup.coeMonoidHom (γ i) :=
      SkeinModule.traceMap_mk_link _ _ _ (fun g => g.2) hc hγ
    rw [hval, hψ k L c hc (fun i => FundamentalGroup.map ContinuousMap.fst _ (γ i))
      fun i => (hγ i).map ContinuousMap.fst, Finset.prod_neg]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Finset.prod_apply,
      Finset.card_univ, Fintype.card_fin]
    rfl
  | hadd a b ha hb =>
    rw [map_add, map_add, Subalgebra.coe_add, Pi.add_apply, Pi.add_apply, ha, hb]
  | hsmul z a ha =>
    rw [map_smul, map_smul, Subalgebra.coe_smul, Pi.smul_apply, Pi.smul_apply, ha]

/-- **The trace map of a thickened compact surface for `SL₂(ℂ)` is injective.**  Let `S` be a
compact connected oriented surface.  The trace map from the Kauffman bracket skein module of
`S × ℝ` over `ℂ` at `A = -1` to the algebra of trace functions on the representations of
`π₁(S × ℝ, (x, 0))` in `SL₂(ℂ)` is injective. -/
theorem injective_traceMap_thickenedSurface [CompactSpace S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation J S) (x : S) :
    Function.Injective
      (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))) := by
  obtain ⟨-, ψ, hψ⟩ := exists_algEquiv_invariantRing_of_isReduced hE o x
    (Surface.isReduced_groupSkeinAlgebra_fundamentalGroup hE o x)
  intro a b hab
  refine ψ.injective (Subtype.ext (funext fun r => ?_))
  have key := traceMap_apply_comp_map_fst o x
    ((invariantRing (FundamentalGroup S x)).val.toLinearMap ∘ₗ ψ.toLinearMap) hψ r
  have ha := key a
  have hb := key b
  rw [hab] at ha
  exact ha.symm.trans hb

end Skein
