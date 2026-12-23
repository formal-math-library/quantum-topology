import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Maps from the image of a functor on a semisimple category

Let `W` be an additive functor from a semisimple category `A` with finite-dimensional spaces of maps
over an algebraically closed field.  The maps from the objects `W Y` to a fixed object `L`, for
varying `Y`, are detected by natural maps to the spaces `Y ⟶ S`, where `S` is simple.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_comp_eq_smul`: the maps to and from a simple object are
  dual to each other.
* `SatakeTheory.MainEquivalence.exists_natural_hom_ne_zero`: the detection of maps.
-/

noncomputable section

open CategoryTheory Category Limits

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Category* A] [Abelian A] [Linear k A]
  [TensorCat.IsSemisimple A] [∀ X Y : A, Module.Finite k (X ⟶ Y)]

variable (k) in
/-- The maps from a simple object and those to it pair perfectly. -/
theorem exists_hom_comp_eq_smul (S X : A) [Simple S] (a : (S ⟶ X) →ₗ[k] k) :
    ∃! g : X ⟶ S, ∀ f : S ⟶ X, f ≫ g = a f • 𝟙 S := by
  let e : k ≃ₗ[k] (S ⟶ S) := .ofBijective (LinearMap.toSpanSingleton k (S ⟶ S) (𝟙 S))
    ⟨smul_left_injective k (id_nonzero S), endomorphism_simple_eq_smul_id k⟩
  let B : (S ⟶ X) →ₗ[k] (X ⟶ S) →ₗ[k] k := (Linear.comp S X S).compr₂ e.symm.toLinearMap
  have hB (f : S ⟶ X) (g : X ⟶ S) : f ≫ g = B f g • 𝟙 S := (e.apply_symm_apply (f ≫ g)).symm
  have : B.IsPerfPair := .of_injective ((injective_iff_map_eq_zero _).2 fun f hf => by
    by_contra h
    have := mono_of_nonzero_from_simple h
    obtain ⟨r⟩ := Semisimple.nonempty_splitting_of_shortExact
      (fun X : A => TensorCat.IsSemisimple.isSemisimpleObject X)
      (.mk f (cokernel.π f) (cokernel.condition f)) { exact := ShortComplex.exact_cokernel f }
    refine id_nonzero S (r.f_r.symm.trans ?_)
    change f ≫ r.r = 0
    rw [hB, hf, LinearMap.zero_apply, zero_smul]) ((injective_iff_map_eq_zero _).2 fun g hg => by
    by_contra h
    have := epi_of_nonzero_to_simple h
    have := TensorCat.IsSemisimple.isSplitEpi_of_epi g
    refine id_nonzero S ((IsSplitEpi.id g).symm.trans ?_)
    rw [hB, show B (section_ g) g = 0 from LinearMap.congr_fun hg _, zero_smul])
  obtain ⟨g, hg⟩ := (LinearMap.IsPerfPair.bijective_right B).2 a
  refine ⟨g, fun f => (hB f g).trans (by rw [← hg]; rfl), fun g' hg' => ?_⟩
  refine (LinearMap.IsPerfPair.bijective_right B).1 (LinearMap.ext fun f => ?_)
  refine e.injective ?_
  exact (hB f g').symm.trans ((hg' f).trans (by rw [← hg]; rfl))

variable (k) {C : Type*} [Category* C] [Preadditive C] (W : A ⥤ C) [W.Additive] {L : C}

/-- The maps from the image of an object form a vector space. -/
@[reducible] def imageHomModule (S : A) (L : C) : Module k (W.obj S ⟶ L) where
  smul c ψ := W.map (c • 𝟙 S) ≫ ψ
  one_smul ψ := by
    change W.map ((1 : k) • 𝟙 S) ≫ ψ = ψ
    rw [one_smul, W.map_id, id_comp]
  mul_smul c d ψ := by
    change W.map ((c * d) • 𝟙 S) ≫ ψ = W.map (c • 𝟙 S) ≫ W.map (d • 𝟙 S) ≫ ψ
    rw [← W.map_comp_assoc, Linear.smul_comp, id_comp, mul_smul]
  smul_zero c := comp_zero
  smul_add c ψ ψ' := Preadditive.comp_add _ _ _ _ _ _
  add_smul c d ψ := by
    change W.map ((c + d) • 𝟙 S) ≫ ψ = W.map (c • 𝟙 S) ≫ ψ + W.map (d • 𝟙 S) ≫ ψ
    rw [add_smul, W.map_add, Preadditive.add_comp]
  zero_smul ψ := by
    change W.map ((0 : k) • 𝟙 S) ≫ ψ = 0
    rw [zero_smul, W.map_zero, zero_comp]

include k in
/-- **Maps from a functor to one object are seen by maps to simple objects.** -/
theorem exists_natural_hom_ne_zero {X : A} {φ : W.obj X ⟶ L} (hφ : φ ≠ 0) :
    ∃ (S : A) (Λ : ∀ Y : A, (W.obj Y ⟶ L) →+ (Y ⟶ S)),
      (∀ {Y Z : A} (f : Y ⟶ Z) (ψ : W.obj Z ⟶ L), Λ Y (W.map f ≫ ψ) = f ≫ Λ Z ψ) ∧
        Λ X φ ≠ 0 := by
  obtain ⟨S, f₀, hS, hf₀⟩ : ∃ (S : A) (f : S ⟶ X), Simple S ∧ W.map f ≫ φ ≠ 0 := by
    by_contra! h
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
    refine hφ ?_
    have h₁ : 𝟙 X = ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv := by
      have h := congr(e.hom ≫ $(IsBilimit.total hb) ≫ e.inv)
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, assoc] at h
      simp [h]
    rw [← id_comp φ, ← W.map_id, h₁, W.map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [W.map_comp, assoc, h _ _ (hS j), comp_zero]
  let _ := imageHomModule k W S L
  obtain ⟨a, ha⟩ : ∃ a : Module.Dual k (W.obj S ⟶ L), a (W.map f₀ ≫ φ) ≠ 0 := by
    by_contra! h
    exact hf₀ ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  let b (Y : A) (ψ : W.obj Y ⟶ L) : (S ⟶ Y) →ₗ[k] k :=
    { toFun f := a (W.map f ≫ ψ)
      map_add' f f' := by rw [W.map_add, Preadditive.add_comp, map_add]
      map_smul' c f := by
        have h : W.map (c • f) ≫ ψ = c • (W.map f ≫ ψ) := by
          change _ = W.map (c • 𝟙 S) ≫ _
          rw [← W.map_comp_assoc, Linear.smul_comp, id_comp]
        rw [h, map_smul]
        rfl }
  choose Λ hΛ hΛ' using fun (Y : A) (ψ : W.obj Y ⟶ L) => exists_hom_comp_eq_smul k S Y (b Y ψ)
  refine ⟨S, fun Y => ⟨⟨Λ Y, ?_⟩, fun ψ ψ' => ?_⟩, fun {Y Z} f ψ => ?_, fun h => ?_⟩
  · refine (hΛ' Y 0 0 fun f => ?_).symm
    change f ≫ 0 = a (W.map f ≫ 0) • 𝟙 S
    rw [comp_zero, comp_zero, map_zero, zero_smul]
  · refine (hΛ' Y (ψ + ψ') _ fun f => ?_).symm
    change f ≫ (Λ Y ψ + Λ Y ψ') = a (W.map f ≫ (ψ + ψ')) • 𝟙 S
    rw [Preadditive.comp_add, Preadditive.comp_add, map_add, add_smul, hΛ, hΛ]
    rfl
  · refine (hΛ' Y (W.map f ≫ ψ) _ fun g => ?_).symm
    change g ≫ f ≫ Λ Z ψ = a (W.map g ≫ W.map f ≫ ψ) • 𝟙 S
    rw [← assoc, hΛ, ← assoc, ← W.map_comp]
    rfl
  · have h' : f₀ ≫ Λ X φ = a (W.map f₀ ≫ φ) • 𝟙 S := hΛ X φ f₀
    change Λ X φ = 0 at h
    rw [h, comp_zero] at h'
    exact (smul_ne_zero ha (id_nonzero S)) h'.symm

end SatakeTheory.MainEquivalence
