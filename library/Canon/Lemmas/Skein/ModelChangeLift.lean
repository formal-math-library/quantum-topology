/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Skein.Splitting

/-!
# Lifts of stated tangles through bijections of the surfaces

A lift of a stated tangle along a family of maps `j f : S₁ → S`
(`Skein.StatedTangle.IsFaceLift`) is a condition on sets of points of the thickened surfaces.
So it passes through bijections `e` of `S` and `e₁` of `S₁`: the lifts of a tangle along `j f`
are the lifts of its image along `e ∘ j f ∘ e₁⁻¹`.  For bijections which are embeddings of
marked surfaces, such as the identity from a surface to the same surface charted over another
model (`Skein.isMarkedEmbedding_modelChange_equiv`), this gives a bijection between the two sets
of lifts along one map (`Skein.IsSplittingHom.lifts`).

## Main statements

* `Skein.StatedTangle.isFaceLift_equiv_iff`: lifts pass through bijections of the surfaces.
* `Skein.StatedTangle.mapEmbedding_mapEmbedding_symm`: the image of a stated tangle under a
  bijective embedding of marked surfaces and then under its inverse is the tangle.
* `Skein.IsSplittingHom.bijOn_mapEmbedding_lifts`: the image under the inverse bijection of the
  pieces is a bijection from the lifts of the image tangle onto the lifts of the tangle.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- A point lies in the image of a set of the thickened surface under the map `(x, t) ↦ (e x, t)`
of a bijection `e` exactly when its preimage lies in the set. -/
theorem mem_image_prodMap_equiv_iff {α β : Type*} (e : α ≃ β) {A : Set (α × ℝ)} {p : β × ℝ} :
    p ∈ Prod.map e (id : ℝ → ℝ) '' A ↔ (e.symm p.1, p.2) ∈ A := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    exact ⟨(e.symm p.1, p.2), hp, by simp⟩

/-- The image of a set of the thickened surface under the map `(x, t) ↦ (e x, t)` of a
bijection `e`, followed by the image under the map of the inverse bijection, is the set. -/
theorem image_prodMap_symm_image_prodMap {α β : Type*} (e : α ≃ β) (A : Set (α × ℝ)) :
    Prod.map e.symm (id : ℝ → ℝ) '' (Prod.map e (id : ℝ → ℝ) '' A) = A := by
  ext p
  rw [mem_image_prodMap_equiv_iff, mem_image_prodMap_equiv_iff]
  simp

section FaceLift

universe u u'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] {X : Set S} {X₁ : Set S₁}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' S₁' : Type u'} [TopologicalSpace S'] [ChartedSpace H' S']
  [TopologicalSpace S₁'] [ChartedSpace H' S₁'] {X' : Set S'} {X₁' : Set S₁'} {L : Type*}

/-- Lifts of stated tangles pass through bijections of the surfaces: if the tangle `T'` and the
family `T₁'` are the tangle `T` and the family `T₁` read through bijections `e` of the surface
and `e₁` of the pieces, and `e` matches the end loci, then a lift of `T` along the maps `j f` is
a lift of `T'` along the maps `e ∘ j f ∘ e₁⁻¹`. -/
theorem StatedTangle.IsFaceLift.of_equiv {F : Type*} (e : S ≃ S') (e₁ : S₁ ≃ S₁')
    {j : F → S₁ → S} {T : StatedTangle I X L} {T' : StatedTangle I' X' L}
    {T₁ : F → StatedTangle I X₁ L} {T₁' : F → StatedTangle I' X₁' L}
    (hX : ∀ x, e x ∈ X' ↔ x ∈ X)
    (hA : ∀ q : S × ℝ, (e q.1, q.2) ∈ T'.1.1 ↔ q ∈ T.1.1)
    (hE : ∀ l, ∀ q : S × ℝ, (e q.1, q.2) ∈ T'.1.2 l ↔ q ∈ T.1.2 l)
    (hA₁ : ∀ f, ∀ q : S₁ × ℝ, (e₁ q.1, q.2) ∈ (T₁' f).1.1 ↔ q ∈ (T₁ f).1.1)
    (hE₁ : ∀ f l, ∀ q : S₁ × ℝ, (e₁ q.1, q.2) ∈ (T₁' f).1.2 l ↔ q ∈ (T₁ f).1.2 l)
    (hT : StatedTangle.IsFaceLift j T T₁) :
    StatedTangle.IsFaceLift (fun f x => e (j f (e₁.symm x))) T' T₁' := by
  obtain ⟨h1, h2, h3⟩ := hT
  have hA₁' : ∀ f, ∀ p : S₁' × ℝ, p ∈ (T₁' f).1.1 ↔ (e₁.symm p.1, p.2) ∈ (T₁ f).1.1 := by
    intro f p
    rw [← hA₁ f (e₁.symm p.1, p.2), Equiv.apply_symm_apply]
  have hE₁' : ∀ f l, ∀ p : S₁' × ℝ, p ∈ (T₁' f).1.2 l ↔ (e₁.symm p.1, p.2) ∈ (T₁ f).1.2 l := by
    intro f l p
    rw [← hE₁ f l (e₁.symm p.1, p.2), Equiv.apply_symm_apply]
  refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
  · ext p
    rw [hA₁' f p, h1 f]
    exact (hA (j f (e₁.symm p.1), p.2)).symm
  · rw [hE₁' f l p, h2 f l (e₁.symm p.1, p.2) ((hX _).1 hp)]
    exact (hE l (j f (e₁.symm p.1), p.2)).symm
  · rw [hE₁' f l p, hE₁' g l q]
    exact h3 f g l (e₁.symm p.1, p.2) (e₁.symm q.1, q.2) (e.injective hpq) hh

/-- Lifts of stated tangles pass through bijections of the surfaces, in both directions. -/
theorem StatedTangle.isFaceLift_equiv_iff {F : Type*} (e : S ≃ S') (e₁ : S₁ ≃ S₁')
    {j : F → S₁ → S} {T : StatedTangle I X L} {T' : StatedTangle I' X' L}
    {T₁ : F → StatedTangle I X₁ L} {T₁' : F → StatedTangle I' X₁' L}
    (hX : ∀ x, e x ∈ X' ↔ x ∈ X)
    (hA : ∀ q : S × ℝ, (e q.1, q.2) ∈ T'.1.1 ↔ q ∈ T.1.1)
    (hE : ∀ l, ∀ q : S × ℝ, (e q.1, q.2) ∈ T'.1.2 l ↔ q ∈ T.1.2 l)
    (hA₁ : ∀ f, ∀ q : S₁ × ℝ, (e₁ q.1, q.2) ∈ (T₁' f).1.1 ↔ q ∈ (T₁ f).1.1)
    (hE₁ : ∀ f l, ∀ q : S₁ × ℝ, (e₁ q.1, q.2) ∈ (T₁' f).1.2 l ↔ q ∈ (T₁ f).1.2 l) :
    StatedTangle.IsFaceLift (fun f x => e (j f (e₁.symm x))) T' T₁' ↔
      StatedTangle.IsFaceLift j T T₁ := by
  refine ⟨fun hT => ?_, StatedTangle.IsFaceLift.of_equiv e e₁ hX hA hE hA₁ hE₁⟩
  have key := StatedTangle.IsFaceLift.of_equiv (T' := T) (T₁' := T₁) e.symm e₁.symm
    (fun x => by rw [← hX (e.symm x), Equiv.apply_symm_apply])
    (fun q => by rw [← hA (e.symm q.1, q.2), Equiv.apply_symm_apply])
    (fun l q => by rw [← hE l (e.symm q.1, q.2), Equiv.apply_symm_apply])
    (fun f q => by rw [← hA₁ f (e₁.symm q.1, q.2), Equiv.apply_symm_apply])
    (fun f l q => by rw [← hE₁ f l (e₁.symm q.1, q.2), Equiv.apply_symm_apply]) hT
  simpa using key

end FaceLift

section Lifts

universe u u'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' S₁' : Type u'} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  [TopologicalSpace S₁'] [ChartedSpace H' S₁'] [IsManifold I' ∞ S₁']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
  {o₁ : Manifold.Orientation I S₁} {o₁' : Manifold.Orientation I' S₁'}

/-- The image of a stated tangle under an embedding of marked surfaces which is a bijection,
followed by the image under the inverse bijection, is the tangle. -/
theorem StatedTangle.mapEmbedding_mapEmbedding_symm {P : Set S} {P' : Set S'} {L : Type*}
    {e : S ≃ S'} (he : IsMarkedEmbedding o o' P P' e)
    (he' : IsMarkedEmbedding o' o P' P e.symm) (T : StatedTangle I P L) :
    (T.mapEmbedding he).mapEmbedding he' = T :=
  Subtype.ext (Prod.ext (image_prodMap_symm_image_prodMap e _)
    (funext fun _ => image_prodMap_symm_image_prodMap e _))

/-- The lifts of a stated tangle along a map `j : S₁ → S` correspond to the lifts of its image
along the map `e ∘ j ∘ e₁⁻¹`, when `e` and `e₁` are bijections which are embeddings of marked
surfaces for the boundaries, `e₁` in both directions: the image under `e₁⁻¹` is a bijection
between the two sets of lifts. -/
theorem IsSplittingHom.bijOn_mapEmbedding_lifts {e : S ≃ S'} {e₁ : S₁ ≃ S₁'}
    (he : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') e)
    (he₁ : IsMarkedEmbedding o₁ o₁' (I.boundary S₁) (I'.boundary S₁') e₁)
    (he₁' : IsMarkedEmbedding o₁' o₁ (I'.boundary S₁') (I.boundary S₁) e₁.symm)
    (j : S₁ → S) (T : StatedSurfaceTangle I S) :
    BijOn (fun T₁' : StatedSurfaceTangle I' S₁' => T₁'.mapEmbedding he₁')
      (IsSplittingHom.lifts (fun x => e (j (e₁.symm x))) (T.mapEmbedding he))
      (IsSplittingHom.lifts j T) := by
  have hiff : ∀ T₁' : StatedSurfaceTangle I' S₁',
      T₁' ∈ IsSplittingHom.lifts (fun x => e (j (e₁.symm x))) (T.mapEmbedding he) ↔
        T₁'.mapEmbedding he₁' ∈ IsSplittingHom.lifts j T := by
    intro T₁'
    refine StatedTangle.isFaceLift_equiv_iff (F := Unit) e e₁ (j := fun _ => j)
      (fun x => he.mem_boundary_iff) (fun q => ?_) (fun l q => ?_) (fun _ q => ?_)
      (fun _ l q => ?_)
    · rw [StatedTangle.mapEmbedding_fst, mem_image_prodMap_equiv_iff, Equiv.symm_apply_apply]
    · rw [StatedTangle.mapEmbedding_snd, mem_image_prodMap_equiv_iff, Equiv.symm_apply_apply]
    · rw [StatedTangle.mapEmbedding_fst, mem_image_prodMap_equiv_iff, Equiv.symm_symm]
    · rw [StatedTangle.mapEmbedding_snd, mem_image_prodMap_equiv_iff, Equiv.symm_symm]
  refine ⟨fun T₁' hT₁' => (hiff T₁').1 hT₁', fun T₁' _ T₂' _ h12 => ?_, fun T₁ hT₁ => ?_⟩
  · have hinj : Function.Injective (Prod.map e₁.symm (id : ℝ → ℝ)) :=
      e₁.symm.injective.prodMap Function.injective_id
    have h1 : Prod.map e₁.symm (id : ℝ → ℝ) '' T₁'.1.1 =
        Prod.map e₁.symm (id : ℝ → ℝ) '' T₂'.1.1 :=
      congrArg (fun T : StatedSurfaceTangle I S₁ => T.1.1) h12
    have h2 : ∀ l, Prod.map e₁.symm (id : ℝ → ℝ) '' T₁'.1.2 l =
        Prod.map e₁.symm (id : ℝ → ℝ) '' T₂'.1.2 l := fun l =>
      congrArg (fun T : StatedSurfaceTangle I S₁ => T.1.2 l) h12
    exact Subtype.ext (Prod.ext (hinj.image_injective h1)
      (funext fun l => hinj.image_injective (h2 l)))
  · have hback : (T₁.mapEmbedding he₁).mapEmbedding he₁' = T₁ :=
      StatedTangle.mapEmbedding_mapEmbedding_symm he₁ he₁' T₁
    refine ⟨T₁.mapEmbedding he₁, (hiff _).2 ?_, hback⟩
    rw [hback]
    exact hT₁

end Lifts

end Skein
