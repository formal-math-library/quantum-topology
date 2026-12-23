/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Boundaryless
import Canon.Lemmas.Skein.SplittingInjective
import Canon.Lemmas.Skein.SumOverStates
import Canon.Lemmas.Skein.TangleEdgeWord
import Canon.Lemmas.Skein.TangleSkeinCoeff

/-!
# The class of a glued tangle depends on the class of the tangle that is glued

Let `pr : S₀ → S` glue two boundary edges of the surface `S₀` to each other, and let the tangles
`K₁` and `K₁'` of `S₀`, without labels, be the preimages of the tangles `K` and `K'` of `S`.  If
`K₁` and `K₁'` have the same class in the skein module of `S₀`, then `K` and `K'` have the same
class as far as sums over states see it; if `S` has no boundary, they have the same class in the
skein module of `S`.

The splitting homomorphism sends the sum of the classes of the states of `K` with given words over
the boundary edges of `S` to the sum of the classes of the states of `K₁` with the same word over
the two glued edges and with the given words over the other edges.  The latter sum is a linear
function of the class of `K₁` (`Skein.TangleSkein.exists_linearMap_sum_states`), and the splitting
homomorphism is injective (`Skein.IsSplittingHom.injective`).

## Main statements

* `Surface.IsEdgeGluing.finsum_states_eq`: the sums over the states with given words agree.
* `Surface.IsEdgeGluing.mk_eq_of_boundary_eq_empty`: the classes agree if the glued surface has no
  boundary.
-/

open scoped Manifold ContDiff
open Set Skein

universe u v

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **Gluing and sums over states.**  Let the tangles `K₁` and `K₁'` of the cut surface, without
labels, be the preimages of the tangles `K` and `K'` of the glued surface, and let `K₁` and `K₁'`
have the same class.  For every choice of a word over each boundary component of the glued surface,
the sum of the classes of the states of `K` with these words and the sum of the classes of the
states of `K'` with these words are equal in the stated skein module. -/
theorem finsum_states_eq (h : IsEdgeGluing o₀ o a b pr) (hS₀ : IsPuncturedBordered o₀)
    {R : Type v} [CommRing R] {r : Rˣ}
    {K K' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit}
    {K₁ K₁' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) Unit}
    (hK : K₁.1.1 = Prod.map pr (id : ℝ → ℝ) ⁻¹' K.1.1)
    (hK' : K₁'.1.1 = Prod.map pr (id : ℝ → ℝ) ⁻¹' K'.1.1)
    (hx : TangleSkein.mk o₀ ((𝓡∂ 2).boundary S₀) Unit R (r ^ 2) K₁ =
      TangleSkein.mk o₀ ((𝓡∂ 2).boundary S₀) Unit R (r ^ 2) K₁') (w : Set S → List ℤˣ) :
    ∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
        StatedSkein.mk o R r T =
      ∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K'.1.1 ∧ T.HasWords w},
        StatedSkein.mk o R r T := by
  have hT₀ := h.t2Space_source
  have hT := h.t2Space
  obtain ⟨θ, hθ, -⟩ := h.existsUnique_isSplittingHom (R := R) (r := r)
  -- the sum over the states of the tangle of the cut surface
  have hC : ∀ x, ∀ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x, y ∈ (𝓡∂ 2).boundary S ∧
      connectedComponentIn ((𝓡∂ 2).boundary S) y = connectedComponentIn ((𝓡∂ 2).boundary S) x :=
    fun x y hy => ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm⟩
  have hwords : ∀ U U' : StatedSurfaceTangle (𝓡∂ 2) S₀,
      (∀ C : Set S₀, (∀ x ∈ C, x ∈ (𝓡∂ 2).boundary S₀ ∧
        connectedComponentIn ((𝓡∂ 2).boundary S₀) x = C) → U.edgeWord C = U'.edgeWord C) →
      (HasGluedWords a b pr w U ↔ HasGluedWords a b pr w U') := by
    intro U U' hUU
    unfold HasGluedWords
    rw [hUU a h.connectedComponentIn_left, hUU b h.symm.connectedComponentIn_left]
    exact and_congr Iff.rfl (forall₂_congr fun x _ => by
      rw [hUU _ (h.connectedComponentIn_preimage (hC x))])
  obtain ⟨F, hF⟩ := TangleSkein.exists_linearMap_sum_states (L' := Unit) (L := ℤˣ) o₀ R (r ^ 2)
    (P := HasGluedWords a b pr w) (fun U U' hU => hwords U U' fun C hC => hU.edgeWord_eq hC)
    (fun U U' hU => hwords U U' fun C hC => StatedTangle.edgeWord_congr hC hU)
  have key : ∀ {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit}
      {K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) Unit},
      K₁.1.1 = Prod.map pr (id : ℝ → ℝ) ⁻¹' K.1.1 →
      θ (∑ᶠ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
        StatedSkein.mk o R r T) = StatedSkein.ofTangleSkein o₀ R r
          (F (TangleSkein.mk o₀ ((𝓡∂ 2).boundary S₀) Unit R (r ^ 2) K₁)) := by
    intro K K₁ hK
    obtain ⟨h1, h2, h3⟩ := h.biUnion_lifts hK w
    have hfin : {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w}.Finite :=
      (StatedTangle.finite_setOf_fst_eq K.1.1).subset fun T hT => hT.1
    have hfin₁ : {U : StatedSurfaceTangle (𝓡∂ 2) S₀ |
        U.1.1 = K₁.1.1 ∧ HasGluedWords a b pr w U}.Finite :=
      (StatedTangle.finite_setOf_fst_eq K₁.1.1).subset fun T hT => hT.1
    rw [hF]
    have e1 := (θ : StatedSkein o R r →+ StatedSkein o₀ R r).map_finsum_mem
      (fun T => StatedSkein.mk o R r T) hfin
    have e2 := (StatedSkein.ofTangleSkein o₀ R r).toAddMonoidHom.map_finsum_mem
      (fun U => TangleSkein.mk o₀ ((𝓡∂ 2).boundary S₀) ℤˣ R (r ^ 2) U) hfin₁
    refine e1.trans (Eq.trans ?_ e2.symm)
    have hlifts : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, (IsSplittingHom.lifts pr T).Finite := fun T =>
      (StatedTangle.finite_setOf_fst_eq (Prod.map pr (id : ℝ → ℝ) ⁻¹' T.1.1)).subset
        fun U hU => hU.1 ()
    have hθ' : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse (pr '' a) →
        θ.toLinearMap (StatedSkein.mk o R r T) =
          ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T, StatedSkein.mk o₀ R r T₀ := fun T hT =>
      hθ.2 T ((StatedTangle.isWallTransverse_iff h.isPreconnected_image T).1 hT)
    rw [← h1, finsum_mem_biUnion h3 hfin fun T _ => hlifts T]
    exact finsum_mem_congr rfl fun T hT =>
      h.isWallCut.apply_mk_eq_finsum_lifts_of_nonempty θ.toLinearMap hθ' T (h2 T hT)
  exact hθ.injective hS₀ ((key hK).trans ((congrArg _ (congrArg F hx)).trans (key hK').symm))

/-- **The class of a glued tangle of a surface without boundary.**  Let the glued surface have no
boundary, and let the tangles `K₁` and `K₁'` of the cut surface be the preimages of the tangles `K`
and `K'` of the glued surface.  If `K₁` and `K₁'` have the same class in the skein module of the
cut surface, then `K` and `K'` have the same class in the skein module of the glued surface. -/
theorem mk_eq_of_boundary_eq_empty (h : IsEdgeGluing o₀ o a b pr) (hS₀ : IsPuncturedBordered o₀)
    (hS : (𝓡∂ 2).boundary S = ∅) {R : Type v} [CommRing R] {A : Rˣ}
    {K K' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit}
    {K₁ K₁' : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) Unit}
    (hK : K₁.1.1 = Prod.map pr (id : ℝ → ℝ) ⁻¹' K.1.1)
    (hK' : K₁'.1.1 = Prod.map pr (id : ℝ → ℝ) ⁻¹' K'.1.1)
    (hx : TangleSkein.mk o₀ ((𝓡∂ 2).boundary S₀) Unit R A K₁ =
      TangleSkein.mk o₀ ((𝓡∂ 2).boundary S₀) Unit R A K₁') :
    TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R A K =
      TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R A K' := by
  have hT := h.t2Space
  obtain ⟨R', _, _, ρ, r, hρ, hr⟩ := exists_sq_eq_algebraMap A
  rw [← TangleSkein.mk_eq_mk_algebraMap_iff _ _ _ ρ hρ hr] at hx ⊢
  -- the one state of a tangle without ends
  have hst : ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit,
      ∃ T : StatedSurfaceTangle (𝓡∂ 2) S, T.1.1 = K.1.1 ∧
        {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords fun _ => []} = {T} := by
    intro K
    obtain ⟨n, m, c, d, -, hp, hB, -⟩ := K.2
    refine ⟨StatedTangle.ofParam hp fun _ _ => 1, hB.symm, ?_⟩
    ext T
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨σ, hσ⟩ := T.exists_labels_of_bands_eq hp (h1.trans hB)
      have h2 : σ = fun _ _ => 1 := by
        funext k
        have h3 := hp.end_mem (k, false)
        rw [hS] at h3
        exact h3.elim
      exact Subtype.ext (Prod.ext (h1.trans hB) (hσ.trans (by rw [h2]; rfl)))
    · rintro rfl
      refine ⟨hB.symm, fun x hx => ?_⟩
      rw [hS] at hx
      exact hx.elim
  obtain ⟨T, hT1, hT2⟩ := hst K
  obtain ⟨T', hT1', hT2'⟩ := hst K'
  have key := h.finsum_states_eq hS₀ hK hK' hx fun _ => []
  rw [hT2, hT2', finsum_mem_singleton, finsum_mem_singleton] at key
  have key' := (StatedSkein.bijective_ofTangleSkein_of_boundary_eq_empty o hS R' r).1
    (a₁ := TangleSkein.mk o ((𝓡∂ 2).boundary S) ℤˣ R' (r ^ 2) T)
    (a₂ := TangleSkein.mk o ((𝓡∂ 2).boundary S) ℤˣ R' (r ^ 2) T') key
  obtain ⟨F, hF⟩ := TangleSkein.exists_linearMap_sum_states (L' := ℤˣ) (L := Unit)
    (X := (𝓡∂ 2).boundary S) o R' (r ^ 2) (P := fun _ => True) (fun _ _ _ => Iff.rfl)
    fun _ _ _ => Iff.rfl
  have hF' : ∀ (K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit)
      (T : StatedSurfaceTangle (𝓡∂ 2) S), T.1.1 = K.1.1 →
      F (TangleSkein.mk o ((𝓡∂ 2).boundary S) ℤˣ R' (r ^ 2) T) =
        TangleSkein.mk o ((𝓡∂ 2).boundary S) Unit R' (r ^ 2) K := by
    intro K T hTK
    have h1 : {U : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) Unit | U.1.1 = T.1.1 ∧ True} = {K} := by
      ext U
      simp only [and_true, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hU => StatedTangle.ext_of_fst_eq (hU.trans hTK), fun hU => hU ▸ hTK.symm⟩
    rw [hF, h1, finsum_mem_singleton]
  rw [← hF' K T hT1, ← hF' K' T' hT1', key']

end Surface.IsEdgeGluing
