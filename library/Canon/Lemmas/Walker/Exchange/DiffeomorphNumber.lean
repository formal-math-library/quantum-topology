/-
Intersection numbers of maps that are not transverse, read through diffeomorphisms.
-/
import Canon.Lemmas.Manifold.IntersectionIsotopy
import Canon.Lemmas.Manifold.IntersectionTransport
import Canon.Lemmas.Walker.Exchange.CompactNumber

/-!
# Intersection numbers and diffeomorphisms, without transversality

Two proper maps that meet in a compact set have the same intersection number as the maps that one
gets from them through diffeomorphisms of the three manifolds that preserve orientation.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_eq_of_diffeomorph`
-/

open Function Module
open scoped ContDiff Manifold

universe u

namespace ComparisonTheorems.Walker

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EN HN : Type u} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {f f' : A → N} {k k' : B → N} {hN : N ≃ₘ⟮IN, IN⟯ N} {hA : A ≃ₘ⟮IA, IA⟯ A}
  {hB : B ≃ₘ⟮IB, IB⟯ B}

/-- The pairs of points that two maps send to the same point form a compact set if those of the maps
read through diffeomorphisms do. -/
theorem isCompact_setOf_eq_of_diffeomorph (ef : hN ∘ f = f' ∘ hA) (ek : hN ∘ k = k' ∘ hB)
    (hc : IsCompact {p : A × B | f p.1 = k p.2}) : IsCompact {p : A × B | f' p.1 = k' p.2} := by
  have h := (hA.symm.toHomeomorph.prodCongr hB.symm.toHomeomorph).isCompact_preimage.2 hc
  convert h using 1
  ext p
  have h1 : hN (f (hA.symm p.1)) = f' p.1 :=
    (congrFun ef _).trans (congrArg f' (hA.apply_symm_apply p.1))
  have h2 : hN (k (hB.symm p.2)) = k' p.2 :=
    (congrFun ek _).trans (congrArg k' (hB.apply_symm_apply p.2))
  change f' p.1 = k' p.2 ↔ f (hA.symm p.1) = k (hB.symm p.2)
  rw [← h1, ← h2]
  exact hN.injective.eq_iff

variable [FiniteDimensional ℝ EA] [IA.Boundaryless] [IsManifold IA ∞ A] [T2Space A]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B] [T2Space B]
  [FiniteDimensional ℝ EN] [IN.Boundaryless] [IsManifold IN ∞ N] [T2Space N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N}

/-- **The intersection number is unchanged by diffeomorphisms** that preserve orientation, also for
maps that are not transverse. -/
theorem compactIntersectionNumber_eq_of_diffeomorph
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hf : ContMDiff IA IN ∞ f) (hk : ContMDiff IB IN ∞ k) (hfp : IsProperMap f)
    (hkp : IsProperMap k) (hc : IsCompact {p : A × B | f p.1 = k p.2})
    (ef : hN ∘ f = f' ∘ hA) (ek : hN ∘ k = k' ∘ hB) (pA : oA.Preserves oA hA)
    (pB : oB.Preserves oB hB) (pN : oN.Preserves oN hN) :
    compactIntersectionNumber oA oB oN f k = compactIntersectionNumber oA oB oN f' k' := by
  have ef' : f' = hN ∘ f ∘ hA.symm := by
    rw [← comp_assoc, ef, comp_assoc]
    exact funext fun a => congrArg f' (hA.apply_symm_apply a).symm
  have ek' : k' = hN ∘ k ∘ hB.symm := by
    rw [← comp_assoc, ek, comp_assoc]
    exact funext fun b => congrArg k' (hB.apply_symm_apply b).symm
  obtain ⟨ψ, hψ, ht, -⟩ := Published5.exists_isotopy_transverse oA oB oN hdim hf hk hfp hkp hc
  have e : hN ∘ (ψ 1 ∘ f) = ((hN.symm.trans (ψ 1)).trans hN.symm.symm ∘ f') ∘ hA := by
    funext a
    have h : hN (f a) = f' (hA a) := congrFun ef a
    change hN (ψ 1 (f a)) = hN (ψ 1 (hN.symm (f' (hA a))))
    rw [← h, hN.symm_apply_apply]
  rw [compactIntersectionNumber_eq_of_isotopy hdim hf hk hfp hkp hc hψ ht,
    compactIntersectionNumber_eq_of_isotopy (ψ := fun t => (hN.symm.trans (ψ t)).trans hN.symm.symm)
      hdim (ef' ▸ hN.contMDiff.comp (hf.comp hA.symm.contMDiff))
      (ek' ▸ hN.contMDiff.comp (hk.comp hB.symm.contMDiff))
      (ef' ▸ hN.toHomeomorph.isProperMap.comp (hfp.comp hA.symm.toHomeomorph.isProperMap))
      (ek' ▸ hN.toHomeomorph.isProperMap.comp (hkp.comp hB.symm.toHomeomorph.isProperMap))
      (isCompact_setOf_eq_of_diffeomorph ef ek hc) (hψ.conj hN.symm)
      ((Manifold.transverse_iff_of_diffeomorph e ek).1 ht)]
  exact Manifold.intersectionNumber_eq_of_diffeomorph e ek pA pB pN

end ComparisonTheorems.Walker
