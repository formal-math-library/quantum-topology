/-
Infinite cyclic coverings over open pieces of their base.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PowerSpan

/-!
# Coverings over pieces

An infinite cyclic cover of a cocycle restricts over an open piece of the base to the cover of the
restricted cocycle, equivariantly, when the degrees agree up to the increase of a function.  Over
any subset it restricts to an infinite cyclic covering.  Bounds by translates over a subset hold
over a set pushed within itself into it.

## Main definitions

* `FarTopology.CG.preimageAction`: the action on the preimage of a subset.

## Main results

* `FarTopology.CG.exists_homeomorph_preimage_range`: the cover over an open piece.
* `FarTopology.CG.isAddQuotientCoveringMap_restrictPreimage`: the covering over a subset.
* `FarTopology.CG.overHom_aeval_mem_of_push`, `FarTopology.CG.aeval_shiftOver_eq_zero_of_push`.
-/

open CategoryTheory AlgebraicTopology SingularSimplex CyclicCovering CassonGordon Set Topology
open Knot.CassonGordon (IsCocycleCover)
open scoped Polynomial unitInterval

noncomputable section

namespace FarTopology.CG

/-- The deck action on the preimage of a subset of the base. -/
abbrev preimageAction {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E]
    {p : E → Y} (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) : AddAction ℤ ↥(p ⁻¹' U) where
  vadd j e := ⟨j +ᵥ (e : E), vadd_mem_preimage hp U j e.2⟩
  zero_vadd e := Subtype.ext (zero_vadd ℤ (e : E))
  add_vadd i j e := Subtype.ext (add_vadd i j (e : E))

section Restrict

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- **The covering over a subset.** -/
theorem isAddQuotientCoveringMap_restrictPreimage (U : Set Y) :
    letI := preimageAction hp U
    IsAddQuotientCoveringMap (U.restrictPreimage p) ℤ := by
  let _ := preimageAction hp U
  have hcov : IsCoveringMap (U.restrictPreimage p) := hp.isCoveringMap.restrictPreimage U
  refine
    { toIsQuotientMap := hcov.isOpenMap.isQuotientMap hcov.continuous fun u => ?_
      continuous_const_vadd := fun j =>
        ((hp.continuous_const_vadd j).comp continuous_subtype_val).subtype_mk _
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => ?_
      disjoint := fun e => ?_ }
  · obtain ⟨e, he⟩ := hp.surjective u.1
    exact ⟨⟨e, (congrArg (· ∈ U) he).mpr u.2⟩, Subtype.ext he⟩
  · constructor
    · intro h
      obtain ⟨j, hj⟩ := hp.apply_eq_iff_mem_orbit.1 (congrArg Subtype.val h)
      exact ⟨j, Subtype.ext hj⟩
    · rintro ⟨j, rfl⟩
      exact Subtype.ext (hp.map_vadd j)
  · obtain ⟨V, hV, hV'⟩ := hp.disjoint e.1
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, fun j hj => hV' j ?_⟩
    obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hj
    exact ⟨j +ᵥ (y : E), ⟨y, hy, rfl⟩, hx⟩

variable {U V : Set Y} (hUV : U ⊆ V) (R : C(I × V, V)) (h₀ : ∀ v, R (0, v) = v)
  (h₁ : ∀ v, (R (1, v) : Y) ∈ U) {k : ℕ} {F : ℤ[X]}

include hUV h₀ h₁

/-- Pushing a set within itself into a subset carries bounds in the covering space. -/
theorem overHom_aeval_mem_of_push
    {S : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))}
    (h : ∀ x, overHom p U k (Polynomial.aeval (shiftOver hp U k) F x) ∈ S)
    (x : preimageHomology p V k) :
    overHom p V k (Polynomial.aeval (shiftOver hp V k) F x) ∈ S := by
  obtain ⟨y, rfl⟩ :=
    surjective_preimageHomologyMap_of_push hp.isCoveringMap hUV R h₀ h₁ k x
  rw [← map_aeval_apply (s := shiftOver hp U k) (t := shiftOver hp V k) _
    (preimageHomologyMap_homologyShift hp hUV k) F y, overHom_preimageHomologyMap]
  exact h y

/-- Pushing a set within itself into a subset carries polynomials that kill the homology. -/
theorem aeval_shiftOver_eq_zero_of_push
    (h : ∀ x, Polynomial.aeval (shiftOver hp U k) F x = 0) (x : preimageHomology p V k) :
    Polynomial.aeval (shiftOver hp V k) F x = 0 := by
  obtain ⟨y, rfl⟩ :=
    surjective_preimageHomologyMap_of_push hp.isCoveringMap hUV R h₀ h₁ k x
  rw [← map_aeval_apply (s := shiftOver hp U k) (t := shiftOver hp V k) _
    (preimageHomologyMap_homologyShift hp hUV k) F y, h]
  exact map_zero _

end Restrict

variable {E E₁ P X : Type} [TopologicalSpace E] [TopologicalSpace E₁] [TopologicalSpace P]
  [TopologicalSpace X] [AddAction ℤ E] [AddAction ℤ E₁] [LocallyPathConnectedSpace P]

/-- **The cover over an open piece** is the cover of the restricted cocycle. -/
theorem exists_homeomorph_preimage_range {p₁ : E₁ → ↥(univ : Set X)}
    (hp₁ : IsAddQuotientCoveringMap p₁ ℤ) {a : singularCochain X (ZMod 1 × ℤ) 1}
    {f : E₁ → ZMod 1 × ℤ} (hf : IsCocycleCover a (coverProj hp₁) f)
    (hft : ∀ (j : ℤ) (e : E₁), f (j +ᵥ e) = (0, j) + f e) {p : C(E, P)}
    (hp : IsAddQuotientCoveringMap p ℤ) {aP : singularCochain P ℤ 1} {b : E → ℤ}
    (hb : IsCocycleCover aP p b) (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = j + b e) {e₀ : C(P, X)}
    (he₀ : IsOpenEmbedding e₀) (k : P → ℤ)
    (ha : ∀ e, (a (singularSimplexMap 1 e₀ e)).2 =
      aP e + (k (toMap e (stdSimplex.vertex 1)) - k (toMap e (stdSimplex.vertex 0)))) :
    ∃ κ : E ≃ₜ ↥(p₁ ⁻¹' (Subtype.val ⁻¹' range e₀)),
      ∀ x, (κ ((1 : ℤ) +ᵥ x) : E₁) = (1 : ℤ) +ᵥ (κ x : E₁) := by
  have : LocallyPathConnectedSpace E := hp.isCoveringMap.locallyPathConnectedSpace
  have hloc : IsLocalHomeomorph (coverProj hp₁) := isLocalHomeomorph_coverProj hp₁ isOpen_univ
  obtain ⟨ψ, hψp, hψf⟩ := hf.exists_lift hloc (e₀.comp p)
    (fun x => ((0 : ZMod 1), b x + k (p x))) fun e => by
      refine Prod.ext (Subsingleton.elim _ _) ?_
      rw [Prod.snd_add, Knot.CassonGordon.singularSimplexMap_comp, ha, ← hb.edge e]
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      ring
  have hshift : ∀ (j : ℤ) x, ψ (j +ᵥ x) = j +ᵥ ψ x := fun j x => by
    refine hf.eq_of_eq ?_ ?_
    · rw [hψp, show coverProj hp₁ (j +ᵥ ψ x) = coverProj hp₁ (ψ x) from
        congrArg Subtype.val (hp₁.map_vadd j), hψp, ContinuousMap.comp_apply,
        ContinuousMap.comp_apply, hp.map_vadd]
    · rw [hft, hψf, hψf, hbt, hp.map_vadd]
      exact Prod.ext (Subsingleton.elim _ _) (add_assoc _ _ _)
  have hinj : Function.Injective ψ := fun x x' h => by
    have h1 : p x = p x' := he₀.injective (by
      rw [← ContinuousMap.comp_apply, ← hψp, h, hψp, ContinuousMap.comp_apply])
    obtain ⟨j, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h1.symm
    have h2 := congrArg (fun z => (f z).2) h
    simp only [hψf, hbt, hp.map_vadd] at h2
    rw [show j = 0 by omega]
    exact (zero_vadd ℤ x).symm
  have hopen : IsOpenMap ψ := by
    refine (IsLocalHomeomorph.of_comp ?_ hloc ψ.continuous).isOpenMap
    rw [show ⇑(coverProj hp₁) ∘ ⇑ψ = ⇑e₀ ∘ ⇑p from funext hψp]
    exact he₀.isLocalHomeomorph.comp hp.isCoveringMap.isLocalHomeomorph
  have hrange : range ψ = p₁ ⁻¹' (Subtype.val ⁻¹' range e₀) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨p x, (hψp x).symm⟩
    · rintro y ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := hp.surjective w
      refine ⟨((f y).2 - (b x + k (p x))) +ᵥ x, hf.eq_of_eq ?_ ?_⟩
      · rw [hψp, ContinuousMap.comp_apply, hp.map_vadd]
        exact hw
      · rw [hψf, hbt, hp.map_vadd]
        exact Prod.ext (Subsingleton.elim _ _) (by ring)
  refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap ψ.continuous hinj
    hopen).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange), fun x => ?_⟩
  exact hshift 1 x

end FarTopology.CG

end
