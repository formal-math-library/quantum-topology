/-
Values of a linear functor at an object, from dinatural pairings on a generating family.
-/
import Canon.Lemmas.LinearGenerators.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Descent to the values of a composite of surfaces

For a linear functor `F`, a generating family `G` and an object `a`, the maps `h ≫ F x` with
`h : W ⟶ F (G i)` and `x : G i ⟶ a` span `W ⟶ F a`, and their linear relations are those of
dinaturality in `i`.  When `F` is the value of a surface and `a` that of a surface glued to its
incoming circles, a rule that gives a state of the glued surface to states of the two pieces,
dinatural in the colours of the circles, thus defines the values of the composite.

## Main results

* `ShortProofs.TuraevViroExtended.existsUnique_map_comp_eq`: the descent.
* `ShortProofs.TuraevViroExtended.bijective_of_map_comp_eq`: it is bijective when the pairings
  identify the sum over a generating subfamily, such as the simple objects, with the target.
* `ShortProofs.TuraevViroExtended.exists_linearEquiv_map_comp`: the same for pairings with
  spaces identified with the morphisms into `a`, read through an isomorphism `X ≅ F a`.
* `ShortProofs.TuraevViroExtended.map_comp_hom_ext`: linear maps on the morphisms into `X` agree
  when they do on the composites through the family.
* `ShortProofs.TuraevViroExtended.dinatural_of_span`: dinaturality need only be known on a
  spanning set of the morphisms of the family.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

universe w v v' u u' t t'

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [CommRing k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {E' : Type u'} [Category.{v'} E'] [Preadditive E'] [Linear k E']
  {F : E ⥤ E'} [F.Additive] [F.Linear k] {J : Type t} {G : J → E} {W : E'} {a : E}
  {P : Type*} [AddCommGroup P] [Module k P]

/-- The composites through the members of a generating family add up to a morphism into the
value at `a`. -/
theorem exists_sum_map_comp (hG : GeneratesSummands G) (y : W ⟶ F.obj a) :
    ∃ (n : ℕ) (j : Fin n → J) (h : ∀ l, W ⟶ F.obj (G (j l))) (x : ∀ l, G (j l) ⟶ a),
      ∑ l, h l ≫ F.map (x l) = y := by
  obtain ⟨n, j, p, s, hps⟩ := hG a
  refine ⟨n, j, fun l => y ≫ F.map (p l), s, ?_⟩
  simp only [Category.assoc, ← F.map_comp, ← Preadditive.comp_sum, ← F.map_sum, hps, F.map_id,
    Category.comp_id]

omit [F.Linear k] in
/-- **The descent.**  Pairings on a generating family which are dinatural for its morphisms come
from exactly one linear map on the morphisms into the value at `a`. -/
theorem existsUnique_map_comp_eq (hG : GeneratesSummands G)
    (B : ∀ i, (W ⟶ F.obj (G i)) →ₗ[k] (G i ⟶ a) →ₗ[k] P)
    (hB : ∀ (i j : J) (φ : G i ⟶ G j) (h : W ⟶ F.obj (G i)) (x : G j ⟶ a),
      B i h (φ ≫ x) = B j (h ≫ F.map φ) x) :
    ∃! L : (W ⟶ F.obj a) →ₗ[k] P, ∀ i h x, L (h ≫ F.map x) = B i h x := by
  obtain ⟨n, j, p, s, hps⟩ := hG a
  refine ⟨∑ l, (B (j l)).flip (s l) ∘ₗ Linear.rightComp k W (F.map (p l)), fun i h x => ?_,
    fun L hL => LinearMap.ext fun y => ?_⟩
  · calc (∑ l, (B (j l)).flip (s l) ∘ₗ Linear.rightComp k W (F.map (p l))) (h ≫ F.map x)
        = ∑ l, B (j l) ((h ≫ F.map x) ≫ F.map (p l)) (s l) := by simp
      _ = ∑ l, B i h ((x ≫ p l) ≫ s l) := Finset.sum_congr rfl fun l _ => by
          rw [Category.assoc, ← F.map_comp, hB]
      _ = B i h x := by
          rw [← map_sum]
          simp only [Category.assoc, ← Preadditive.comp_sum, hps, Category.comp_id]
  · calc L y = L (∑ l, (y ≫ F.map (p l)) ≫ F.map (s l)) := by
          simp only [Category.assoc, ← F.map_comp, ← Preadditive.comp_sum, ← F.map_sum, hps,
            F.map_id, Category.comp_id]
      _ = _ := by
          rw [map_sum]
          refine (Finset.sum_congr rfl fun l _ => ?_).trans (LinearMap.sum_apply _ _ _).symm
          exact hL (j l) (y ≫ F.map (p l)) (s l)

/-- **Bijectivity.**  The descended map is bijective when the pairings of a generating subfamily
identify the sum of the tensor products of their two sides with the target. -/
theorem bijective_of_map_comp_eq {I : Type t'} [DecidableEq I] {ι : I → J}
    (hι : GeneratesSummands fun l => G (ι l))
    {B : ∀ i, (W ⟶ F.obj (G i)) →ₗ[k] (G i ⟶ a) →ₗ[k] P} {L : (W ⟶ F.obj a) →ₗ[k] P}
    (hL : ∀ i h x, L (h ≫ F.map x) = B i h x)
    (R : (⨁ l : I, (W ⟶ F.obj (G (ι l))) ⊗[k] (G (ι l) ⟶ a)) →ₗ[k] P)
    (hR : ∀ l h x, R (DirectSum.lof k I
      (fun l => (W ⟶ F.obj (G (ι l))) ⊗[k] (G (ι l) ⟶ a)) l (h ⊗ₜ[k] x)) = B (ι l) h x)
    (hbij : Function.Bijective R) : Function.Bijective L := by
  let R₀ : (⨁ l : I, (W ⟶ F.obj (G (ι l))) ⊗[k] (G (ι l) ⟶ a)) →ₗ[k] (W ⟶ F.obj a) :=
    DirectSum.toModule k I _ fun l =>
      TensorProduct.lift ((Linear.comp W (F.obj (G (ι l))) (F.obj a)).compl₂ (F.mapLinearMap k))
  have hR₀ : ∀ l h x, R₀ (DirectSum.lof k I
      (fun l => (W ⟶ F.obj (G (ι l))) ⊗[k] (G (ι l) ⟶ a)) l (h ⊗ₜ[k] x)) = h ≫ F.map x := by
    intro l h x
    simp only [R₀, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.compl₂_apply]
    rfl
  have hcomp : L ∘ₗ R₀ = R := by
    refine DirectSum.linearMap_ext k fun l => TensorProduct.ext' fun h x => ?_
    simp only [LinearMap.comp_apply, hR₀, hR, hL]
  have hsurj : Function.Surjective R₀ := fun y => by
    obtain ⟨n, j, h, x, hy⟩ := exists_sum_map_comp hι y
    exact ⟨∑ l, DirectSum.lof k I (fun l => (W ⟶ F.obj (G (ι l))) ⊗[k] (G (ι l) ⟶ a)) (j l)
      (h l ⊗ₜ[k] x l), by simp only [map_sum, hR₀]; exact hy⟩
  have hLR : Function.Bijective (L ∘ R₀) := by rwa [← LinearMap.coe_comp, hcomp]
  exact ⟨hLR.1.of_comp_right hsurj, hLR.2.of_comp⟩

/-- Pairings dinatural for a set of morphisms are so for the morphisms which it spans. -/
theorem dinatural_of_span {i j : J} {S : Set (G i ⟶ G j)}
    {B : (W ⟶ F.obj (G i)) →ₗ[k] (G i ⟶ a) →ₗ[k] P}
    {B' : (W ⟶ F.obj (G j)) →ₗ[k] (G j ⟶ a) →ₗ[k] P}
    (h : ∀ φ ∈ S, ∀ y x, B y (φ ≫ x) = B' (y ≫ F.map φ) x)
    {φ : G i ⟶ G j} (hφ : φ ∈ Submodule.span k S) (y : W ⟶ F.obj (G i)) (x : G j ⟶ a) :
    B y (φ ≫ x) = B' (y ≫ F.map φ) x := by
  induction hφ using Submodule.span_induction with
  | mem ψ hψ => exact h ψ hψ y x
  | zero => simp
  | add φ ψ _ _ hφ hψ => simp [hφ, hψ]
  | smul r φ _ hφ => simp [hφ]

omit [Linear k E] [F.Linear k] in
/-- Linear maps on the morphisms into an object isomorphic to `F a` agree when they do on the
composites through a generating family. -/
theorem map_comp_hom_ext (hG : GeneratesSummands G) {X : E'} (iX : X ≅ F.obj a)
    {L L' : (W ⟶ X) →ₗ[k] P}
    (h : ∀ i (H : W ⟶ F.obj (G i)) (x : G i ⟶ a),
      L (H ≫ F.map x ≫ iX.inv) = L' (H ≫ F.map x ≫ iX.inv)) : L = L' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨n, j, H, x, hy⟩ := exists_sum_map_comp hG (y ≫ iX.hom)
  have hy' : y = ∑ l, H l ≫ F.map (x l) ≫ iX.inv := by
    rw [← Category.comp_id y, ← iX.hom_inv_id, ← Category.assoc, ← hy]
    simp only [Preadditive.sum_comp, Category.assoc]
  simp only [hy', map_sum, h]

/-- **The values at a composite.**  Pairings `J` of spaces `Φ` identifies with the morphisms into
`a`, dinatural on a spanning set and bijective on the sum over a generating subfamily, give one
linear isomorphism on the morphisms into an object isomorphic to `F a`. -/
theorem exists_linearEquiv_map_comp (hG : GeneratesSummands G) {I : Type t'} [DecidableEq I]
    {ι : I → J} (hι : GeneratesSummands fun l => G (ι l)) {X : E'} (iX : X ≅ F.obj a)
    {T : J → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]
    (Φ : ∀ i, (G i ⟶ a) ≃ₗ[k] T i) (B : ∀ i, (W ⟶ F.obj (G i)) →ₗ[k] T i →ₗ[k] P)
    (S : ∀ i i', Set (G i ⟶ G i')) (hS : ∀ i i' φ, φ ∈ Submodule.span k (S i i'))
    (hB : ∀ i i', ∀ φ ∈ S i i', ∀ (H : W ⟶ F.obj (G i)) (x : G i' ⟶ a),
      B i H (Φ i (φ ≫ x)) = B i' (H ≫ F.map φ) (Φ i' x))
    (hbij : Function.Bijective (DirectSum.toModule k I P fun l => TensorProduct.lift (B (ι l)))) :
    ∃ Ψ : (W ⟶ X) ≃ₗ[k] P, ∀ i H x, Ψ (H ≫ F.map x ≫ iX.inv) = B i H (Φ i x) := by
  obtain ⟨L, hL, -⟩ := existsUnique_map_comp_eq hG (fun i => (B i).compl₂ (Φ i).toLinearMap)
    fun i i' φ H x => dinatural_of_span (fun ψ hψ H x => hB i i' ψ hψ H x) (hS i i' φ) H x
  have hLbij : Function.Bijective L := by
    let E₀ := DFinsupp.mapRange.linearEquiv fun l : I =>
      TensorProduct.congr (LinearEquiv.refl k (W ⟶ F.obj (G (ι l)))) (Φ (ι l))
    refine bijective_of_map_comp_eq hι hL
      ((DirectSum.toModule k I P fun l => TensorProduct.lift (B (ι l))) ∘ₗ E₀.toLinearMap)
      (fun l H x => ?_) (hbij.comp E₀.bijective)
    refine (congrArg (DirectSum.toModule k I P fun l => TensorProduct.lift (B (ι l)))
      ((DFinsupp.mapRange.linearEquiv_apply _ _).trans
        (DFinsupp.mapRange_single (hf := fun l => map_zero _)))).trans ?_
    exact DirectSum.toModule_lof k l _
  have hiso : Function.Bijective (Linear.rightComp k W iX.hom) :=
    ⟨fun x y hxy => (cancel_mono iX.hom).1 hxy,
      fun y => ⟨y ≫ iX.inv, by simp⟩⟩
  refine ⟨(LinearEquiv.ofBijective _ hiso).trans (LinearEquiv.ofBijective _ hLbij),
    fun i H x => ?_⟩
  simp [hL]

end ShortProofs.TuraevViroExtended

end
