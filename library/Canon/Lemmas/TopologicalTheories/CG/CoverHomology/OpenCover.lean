/-
Polynomials in the shift on the homology of an infinite cyclic covering over two open sets.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CyclicBound
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris

/-!
# Infinite cyclic coverings over two open sets

A polynomial in the shift that kills the homology over the intersection of two open sets, times
polynomials that move the homology over each set into a stable subgroup of the next degree, moves
the homology over the union into that subgroup.

## Main results

* `FarTopology.CG.aeval_mem_of_openCover`: the Mayer–Vietoris step.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering Polynomial Set
open scoped Polynomial unitInterval

noncomputable section

namespace FarTopology.CG

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- The deck transformation on the homology over a set, as an endomorphism. -/
abbrev shiftOver (U : Set Y) (k : ℕ) : AddMonoid.End (preimageHomology p U k) :=
  homologyShift hp U k

/-- The map into the homology of the covering space. -/
abbrev overHom (p : E → Y) (U : Set Y) (k : ℕ) : preimageHomology p U k →+
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
    (subspaceι (p ⁻¹' U))).hom.toAddMonoidHom

/-- The map into the covering space commutes with the shift. -/
theorem overHom_shiftOver (U : Set Y) (k : ℕ) (x : preimageHomology p U k) :
    overHom p U k (shiftOver hp U k x) = shiftHom (deck hp 1) k (overHom p U k x) := by
  have e : TopCat.ofHom (preimageShift hp U) ≫ subspaceι (p ⁻¹' U) =
      subspaceι (p ⁻¹' U) ≫ TopCat.ofHom (deck hp 1) := rfl
  have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).map f).hom x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

omit [AddAction ℤ E] [TopologicalSpace Y] in
/-- The map into the covering space is compatible with inclusions. -/
theorem overHom_preimageHomologyMap {U V : Set Y} (h : U ⊆ V) (k : ℕ)
    (x : preimageHomology p U k) : overHom p V k
        (preimageHomologyMap p h k x) = overHom p U k x := by
  have e : subspaceInclusion (preimage_mono (f := p) h) ≫ subspaceι (p ⁻¹' V) =
      subspaceι (p ⁻¹' U) := rfl
  have h' := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).map f).hom x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  exact h'

/-- A subgroup closed under an endomorphism is closed under its polynomials. -/
theorem aeval_apply_mem {H : Type*} [AddCommGroup H] {t : AddMonoid.End H} {S : AddSubgroup H}
    (hS : ∀ s ∈ S, t s ∈ S) (P : ℤ[X]) {s : H} (hs : s ∈ S) : aeval t P s ∈ S := by
  induction P using Polynomial.induction_on' generalizing s with
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem (hP hs) (hQ hs)
  | monomial n c =>
    rw [aeval_monomial, eq_intCast, ← zsmul_eq_mul]
    refine zsmul_mem ?_ c
    induction n generalizing s with
    | zero => exact hs
    | succ n ih =>
      rw [pow_succ]
      exact ih (hS s hs)

/-- **The Mayer–Vietoris step.** -/
theorem aeval_mem_of_openCover {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) {k : ℕ} {FN FA FB : ℤ[X]}
    {S : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))}
    (hS : ∀ s ∈ S, shiftHom (deck hp 1) (k + 1) s ∈ S)
    (hN : ∀ x, aeval (shiftOver hp (A ∩ B) k) FN x = 0)
    (hSA : ∀ a, overHom p A (k + 1) (aeval (shiftOver hp A (k + 1)) FA a) ∈ S)
    (hSB : ∀ b, overHom p B (k + 1) (aeval (shiftOver hp B (k + 1)) FB b) ∈ S)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)) : aeval (shiftHom (deck hp 1) (k + 1)) (FA * FB * FN) x ∈ S := by
  let t := shiftHom (deck hp 1) (k + 1)
  have hmem : ∀ y : E, y ∈ p ⁻¹' (A ∪ B) := fun y => hAB ▸ mem_univ (p y)
  let j : TopCat.of E ⟶ TopCat.of ↥(p ⁻¹' (A ∪ B)) :=
    TopCat.ofHom ⟨fun y => ⟨y, hmem y⟩, continuous_id.subtype_mk _⟩
  have e : j ≫ subspaceι (p ⁻¹' (A ∪ B)) = 𝟙 _ := rfl
  obtain ⟨z, rfl⟩ : ∃ z, overHom p (A ∪ B) (k + 1) z = x := by
    have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).map f).hom x) e
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact ⟨_, h⟩
  have hz : mayerVietorisBoundary hp.continuous hA hB k
      (aeval (shiftOver hp (A ∪ B) (k + 1)) FN z) = 0 :=
    (map_aeval_apply (s := shiftOver hp (A ∪ B) (k + 1)) (t := shiftOver hp (A ∩ B) k) _
      (mayerVietorisBoundary_homologyShift hp hA hB k) FN z).trans (hN _)
  obtain ⟨a, b, hab⟩ := (mayerVietorisBoundary_eq_zero_iff hp.continuous hA hB k _).1 hz
  have hA' : ∀ a, aeval t FA (overHom p A (k + 1) a) ∈ S := fun a =>
    map_aeval_apply (overHom p A (k + 1)) (overHom_shiftOver hp A (k + 1)) FA a ▸ hSA a
  have hB' : ∀ b, aeval t FB (overHom p B (k + 1) b) ∈ S := fun b =>
    map_aeval_apply (overHom p B (k + 1)) (overHom_shiftOver hp B (k + 1)) FB b ▸ hSB b
  have hy : aeval t FN (overHom p (A ∪ B) (k + 1) z) =
      overHom p A (k + 1) a - overHom p B (k + 1) b := by
    rw [← map_aeval_apply (overHom p (A ∪ B) (k + 1)) (overHom_shiftOver hp (A ∪ B) (k + 1)) FN z,
      ← hab, map_sub, overHom_preimageHomologyMap, overHom_preimageHomologyMap]
  rw [map_mul]
  show aeval t (FA * FB) (aeval t FN _) ∈ S
  rw [hy, map_sub]
  refine sub_mem ?_ ?_
  · rw [mul_comm, map_mul]
    exact aeval_apply_mem hS FB (hA' a)
  · rw [map_mul]
    exact aeval_apply_mem hS FA (hB' b)

end FarTopology.CG

end
