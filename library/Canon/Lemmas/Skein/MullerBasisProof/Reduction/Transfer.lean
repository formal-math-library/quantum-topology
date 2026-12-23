/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.BadArcEmbedding
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.MullerDiagram
import Mathlib.RingTheory.Congruence.Hom

/-!
# Müller's basis and diffeomorphisms

An orientation preserving diffeomorphism, given by two inverse embeddings of marked surfaces for
the boundaries, induces an isomorphism of the reduced stated skein algebras which carries
Müller's basis onto Müller's basis.  So Müller's basis theorem passes from a surface to every
surface diffeomorphic to it.

## Main statements

* `Skein.ReducedStatedSkein.algHom_ext`: classes of stated tangles determine a homomorphism.
* `Skein.ReducedStatedSkein.exists_algEquiv_mapEmbedding`: the isomorphism.
* `Skein.ReducedStatedSkein.image_mullerBasis`: it carries Müller's basis onto Müller's basis.
* `Skein.ReducedStatedSkein.mullerBasis_basis_of_mapEmbedding`: transfer of the basis theorem.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

namespace ReducedStatedSkein

/-- The quotient map onto the reduced stated skein algebra is surjective. -/
theorem ofStatedSkein_surjective : Surjective (ofStatedSkein o R r) :=
  (TwoSidedIdeal.span (StatedSkein.badArcs o R r)).ringCon.mk'_surjective

/-- The quotient map vanishes exactly on the ideal of bad arcs. -/
theorem ofStatedSkein_eq_zero_iff (x : StatedSkein o R r) :
    ofStatedSkein o R r x = 0 ↔ x ∈ StatedSkein.badArcIdeal o R r := by
  rw [← map_zero (ofStatedSkein o R r)]
  exact (RingCon.eq _).trans (by rw [TwoSidedIdeal.rel_iff, sub_zero]; rfl)

/-- Homomorphisms out of the reduced stated skein algebra that agree on the classes of all the
stated tangles are equal. -/
theorem algHom_ext {B : Type*} [Ring B] [Algebra R B] {f g : ReducedStatedSkein o R r →ₐ[R] B}
    (h : ∀ T : StatedSurfaceTangle I S, f (ofStatedSkein o R r (StatedSkein.mk o R r T)) =
      g (ofStatedSkein o R r (StatedSkein.mk o R r T))) : f = g := by
  have hc : f.comp (ofStatedSkein o R r) = g.comp (ofStatedSkein o R r) :=
    StatedSkein.algHom_ext o R r h
  refine AlgHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := ofStatedSkein_surjective y
  exact DFunLike.congr_fun hc x

/-- A homomorphism on the stated skein algebra that kills the ideal of bad arcs factors through
the reduced stated skein algebra. -/
theorem exists_algHom_comp_eq {B : Type*} [Ring B] [Algebra R B]
    (f : StatedSkein o R r →ₐ[R] B)
    (hf : ∀ T : StatedSurfaceTangle I S, T.IsCornerArc o (-1) 1 →
      f (StatedSkein.mk o R r T) = 0) :
    ∃ g : ReducedStatedSkein o R r →ₐ[R] B, ∀ x, g (ofStatedSkein o R r x) = f x := by
  have hle : TwoSidedIdeal.span (StatedSkein.badArcs o R r) ≤ TwoSidedIdeal.ker f.toRingHom := by
    rw [TwoSidedIdeal.span_le]
    intro y hy
    obtain ⟨T, hT, rfl⟩ := StatedSkein.mem_badArcs_iff.1 hy
    exact (TwoSidedIdeal.mem_ker _).2 (hf T hT)
  have hcon : (TwoSidedIdeal.span (StatedSkein.badArcs o R r)).ringCon ≤
      RingCon.ker f.toRingHom := by
    intro x y hxy
    have h1 := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  exact ⟨RingCon.liftₐ _ f hcon, fun x => rfl⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' : Manifold.Orientation I' S'} {j : S → S'} {k : S' → S}

/-- **A diffeomorphism induces an isomorphism of reduced stated skein algebras**, which sends the
class of every stated tangle to the class of its image. -/
theorem exists_algEquiv_mapEmbedding
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
    (h' : IsMarkedEmbedding o' o (I'.boundary S') (I.boundary S) k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ e : ReducedStatedSkein o R r ≃ₐ[R] ReducedStatedSkein o' R r,
      ∀ T : StatedSurfaceTangle I S,
        e (ofStatedSkein o R r (StatedSkein.mk o R r T)) =
          ofStatedSkein o' R r (StatedSkein.mk o' R r (T.mapEmbedding h)) := by
  obtain ⟨J, hJ, hJ'⟩ := StatedSkein.exists_algEquiv_mapEmbedding h h' h1 h2 R r
  obtain ⟨F, hF⟩ := exists_algHom_comp_eq ((ofStatedSkein o' R r).comp J.toAlgHom)
    fun T hT => by
      have hmem : J (StatedSkein.mk o R r T) ∈ StatedSkein.badArcIdeal o' R r := by
        rw [hJ]
        exact TwoSidedIdeal.subset_span ⟨_, (hT.mapEmbedding h h' h1 h2).isBadArc, rfl⟩
      exact (ofStatedSkein_eq_zero_iff _).2 hmem
  obtain ⟨G, hG⟩ := exists_algHom_comp_eq ((ofStatedSkein o R r).comp J.symm.toAlgHom)
    fun T hT => by
      have hmem : J.symm (StatedSkein.mk o' R r T) ∈ StatedSkein.badArcIdeal o R r := by
        rw [hJ']
        exact TwoSidedIdeal.subset_span ⟨_, (hT.mapEmbedding h' h h2 h1).isBadArc, rfl⟩
      exact (ofStatedSkein_eq_zero_iff _).2 hmem
  have hGF : G.comp F = AlgHom.id R _ := algHom_ext fun T => by
    simp [hF, hG]
  have hFG : F.comp G = AlgHom.id R _ := algHom_ext fun T => by
    simp [hF, hG]
  refine ⟨AlgEquiv.ofAlgHom F G hFG hGF, fun T => ?_⟩
  change F _ = _
  rw [hF]
  exact congrArg (ofStatedSkein o' R r) (hJ T)

/-- **The isomorphism of a diffeomorphism carries Müller's basis onto Müller's basis.** -/
theorem image_mullerBasis (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
    (h' : IsMarkedEmbedding o' o (I'.boundary S') (I.boundary S) k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (e : ReducedStatedSkein o R r →ₐ[R] ReducedStatedSkein o' R r)
    (he : ∀ T : StatedSurfaceTangle I S, e (ofStatedSkein o R r (StatedSkein.mk o R r T)) =
      ofStatedSkein o' R r (StatedSkein.mk o' R r (T.mapEmbedding h))) :
    e '' mullerBasis o R r = mullerBasis o' R r := by
  have hj : Topology.IsEmbedding j :=
    LeftInverse.isEmbedding h1 h'.contMDiff.continuous h.contMDiff.continuous
  have hk : Topology.IsEmbedding k :=
    LeftInverse.isEmbedding h2 h.contMDiff.continuous h'.contMDiff.continuous
  have hrj : range j = univ := range_eq_univ.2 fun y => ⟨k y, h2 y⟩
  have hrk : range k = univ := range_eq_univ.2 fun x => ⟨j x, h1 x⟩
  ext y
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T.mapEmbedding h, hT.mapEmbedding h hj (hrj ▸ isClopen_univ)
      (fun ψ hψ _ => ⟨k ∘ ψ, hψ.mapEmbedding h', funext fun x => (h2 (ψ x)).symm⟩), he T⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨_, ⟨T.mapEmbedding h', hT.mapEmbedding h' hk (hrk ▸ isClopen_univ)
      (fun ψ hψ _ => ⟨j ∘ ψ, hψ.mapEmbedding h, funext fun x => (h1 (ψ x)).symm⟩), rfl⟩, ?_⟩
    rw [he, StatedTangle.mapEmbedding_mapEmbedding h' h h2]

/-- **Müller's basis theorem passes to diffeomorphic surfaces.** -/
theorem mullerBasis_basis_of_mapEmbedding
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
    (h' : IsMarkedEmbedding o' o (I'.boundary S') (I.boundary S) k)
    (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hb : LinearIndependent R
        (fun x : mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (mullerBasis o R r) = ⊤) :
    LinearIndependent R
        (fun x : mullerBasis o' R r => (x : ReducedStatedSkein o' R r)) ∧
      Submodule.span R (mullerBasis o' R r) = ⊤ := by
  obtain ⟨e, he⟩ := exists_algEquiv_mapEmbedding h h' h1 h2 R r
  have himg := image_mullerBasis h h' h1 h2 e.toAlgHom he
  rw [← himg]
  refine ⟨?_, ?_⟩
  · have h3 : LinearIndepOn R id (mullerBasis o R r) := hb.1
    exact (h3.image (f := e.toAlgHom.toLinearMap)
      (by rw [LinearMap.ker_eq_bot.2 (show Injective e.toAlgHom.toLinearMap from e.injective)]
          exact disjoint_bot_right))
  · change Submodule.span R (e.toAlgHom.toLinearMap '' mullerBasis o R r) = ⊤
    rw [Submodule.span_image, hb.2, Submodule.map_top]
    exact LinearMap.range_eq_top.2 e.surjective

end ReducedStatedSkein

end Skein
