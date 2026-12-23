/-
The socle of the projective cover of the unit is the inverse of the value at the unit of the
Serre functor.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.RadfordFourth.Invertible
import Canon.Lemmas.TensorCat.RadfordFourth.SerreExistence

/-!
# The socle of the projective cover of the unit

For a presentation of the unit whose augmentation `p : P ⟶ 𝟙` is a projective cover and whose
Serre object `Z₀` has the unit as an essential subobject, the comparison `D ⊗ Pᘁᘁ ≅ Z₀` makes the
inverse `ᘁD` the socle of `Pᘁᘁ ≅ P`.

* `TensorCat.nonempty_doubleDual_iso_cover`: the cover of the unit is its own double dual.
* `TensorCat.exists_socle_of_invertible`: tensoring an essential subobject `𝟙 ⟶ I` with an
  invertible object gives a simple socle.
* `TensorCat.Presentation.exists_socle`: `ᘁD` is the socle of the cover.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

include k in
/-- In a finite tensor category with simple unit, the double dual of the projective cover of the
unit is isomorphic to it. -/
theorem nonempty_doubleDual_iso_cover [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] {P : C}
    {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p) :
    Nonempty (((Pᘁ : C)ᘁ : C) ≅ P) := by
  have := doubleDualFunctor_isEquivalence (C := C) fun X => ⟨inferInstance⟩
  let T := (doubleDualFunctor C).asEquivalence
  have hPP : Projective ((doubleDualFunctor C).obj P) :=
    (T.map_projective_iff P).2 hp.projective
  let R := (RightRigidCategory.rightDual (𝟙_ C))
  let u₁ : R.rightDual ≅ 𝟙_ C := rightDualIso R.exact exactPairingUnit
  let u₂ : (doubleDualFunctor C).obj (𝟙_ C) ≅ 𝟙_ C :=
    rightDualIso (RightRigidCategory.rightDual R.rightDual).exact
      (exactPairingCongrLeft (X' := 𝟙_ C) (Y := 𝟙_ C) u₁)
  let q : (doubleDualFunctor C).obj P ⟶ 𝟙_ C := (doubleDualFunctor C).map p ≫ u₂.hom
  have hq : Epi q := by
    have := hp.epi
    have : Epi ((doubleDualFunctor C).map p) := (doubleDualFunctor C).map_epi p
    exact epi_comp _ _
  obtain ⟨h, hh, hhp⟩ := hp.exists_epi_fac q hPP hq
  have := hp.projective
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) h
  obtain ⟨b, hb⟩ := (doubleDualFunctor C).map_surjective (h ≫ s)
  have hidem : b ≫ b = b := (doubleDualFunctor C).map_injective (by
    rw [Functor.map_comp, hb]
    simp only [Category.assoc, reassoc_of% hs])
  rcases hp.isUnit_or_isNilpotent k (b : End P) with hu | ⟨n, hn⟩
  · have : IsIso b := (isUnit_iff_isIso _).1 hu
    have : IsSplitMono h := by
      have : IsIso (h ≫ s) := by rw [← hb]; infer_instance
      exact IsSplitMono.mk' ⟨s ≫ inv (h ≫ s), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
    have : IsIso h := isIso_of_epi_of_isSplitMono h
    exact ⟨@asIso _ _ _ _ h this⟩
  · exfalso
    let b' : End P := b
    have hpow : ∀ j : ℕ, b' ^ (j + 1) = b' := by
      intro j
      induction j with
      | zero => exact pow_one _
      | succ j ih => rw [pow_succ, ih, End.mul_def]; exact hidem
    have hb0 : b = 0 := by
      have h' : b' ^ (n + 1) = 0 := by rw [pow_succ, show b' ^ n = 0 from hn, zero_mul]
      exact (hpow n).symm.trans h'
    rw [hb0, Functor.map_zero] at hb
    have hp0 : p = 0 := by
      rw [← Category.id_comp p, ← hs]
      have hs0 : s = 0 := by rw [← cancel_epi h, ← hb, comp_zero]
      rw [hs0, zero_comp, zero_comp]
    have hpe := hp.epi
    rw [hp0] at hpe
    exact Simple.not_isZero (𝟙_ C) (IsZero.of_epi_zero P _)

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- Tensoring an essential subobject `ι : 𝟙 ⟶ I` with an invertible object `D` gives a simple
subobject `D` of `D ⊗ I` through which every simple subobject factors. -/
theorem exists_socle_of_invertible [Simple (𝟙_ C)] {D E I P : C} (e₁ : D ⊗ E ≅ 𝟙_ C)
    (e₂ : E ⊗ D ≅ 𝟙_ C) (e : D ⊗ I ≅ P) {ι : 𝟙_ C ⟶ I} [Mono ι]
    (hι : ∀ {M : C} (g : I ⟶ M), ι ≫ g ≠ 0 → Mono g) :
    ∃ i : D ⟶ P, Simple D ∧ Mono i ∧
      ∀ (S : C) (j : S ⟶ P), Simple S → Mono j → ∃ f : S ⟶ D, f ≫ i = j := by
  have : (tensorLeft D).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  let F := tensorLeft D
  let i : D ⟶ P := (ρ_ D).inv ≫ D ◁ ι ≫ e.hom
  have : Mono (D ◁ ι) := F.map_mono ι
  have hi : Mono i := by
    have : Mono (D ◁ ι ≫ e.hom) := mono_comp _ _
    exact mono_comp _ _
  have hD : Simple D := simple_of_tensorIso_unit e₁ e₂
  have hess : ∀ {M : C} (g : P ⟶ M), i ≫ g ≠ 0 → Mono g := by
    intro M g hg
    let M' := F.inv.obj M
    let a : D ⊗ M' ≅ M := F.asEquivalence.counitIso.app M
    obtain ⟨g', hg'⟩ := F.map_surjective (e.hom ≫ g ≫ a.inv)
    have hgg : g = e.inv ≫ D ◁ g' ≫ a.hom := by
      change D ◁ g' = _ at hg'
      simp [hg']
    have : ι ≫ g' ≠ 0 := fun h => hg (by
      rw [hgg]
      simp only [i, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, h]
      simp)
    have := hι g' this
    have : Mono (D ◁ g') := F.map_mono g'
    rw [hgg]
    infer_instance
  refine ⟨i, hD, hi, fun S j hS hj => ?_⟩
  have hj0 : j ≠ 0 := fun h => by
    rw [h] at hj
    exact Simple.not_isZero S (IsZero.of_mono_zero S P)
  have hc : i ≫ cokernel.π j = 0 := by
    by_contra h
    have := hess _ h
    exact hj0 (by rw [← cancel_mono (cokernel.π j), cokernel.condition, zero_comp])
  let w : D ⟶ S := Abelian.monoLift j i hc
  have hw : w ≫ j = i := Abelian.monoLift_comp j i hc
  have : Mono (w ≫ j) := by rw [hw]; exact hi
  have : Mono w := mono_of_mono w j
  have hw0 : w ≠ 0 := fun h => by
    have hm : Mono w := inferInstance
    rw [h] at hm
    exact Simple.not_isZero D (IsZero.of_mono_zero D S)
  have : IsIso w := isIso_of_mono_of_nonzero hw0
  exact ⟨inv w, by rw [← hw, IsIso.inv_hom_id_assoc]⟩

variable {k}

/-- The inverse `ᘁD` of the value at the unit `D` is the socle of the cover, when the Serre
object of the cover has the unit as an essential subobject. -/
theorem Presentation.exists_socle [IsFiniteTensorCategory k C] [Simple (𝟙_ C)]
    (A : Presentation k C) (hp : IsUniversalProjectiveCover A.p) {ι : 𝟙_ C ⟶ A.Z₀} [Mono ι]
    (hι : ∀ {M : C} (g : A.Z₀ ⟶ M), ι ≫ g ≠ 0 → Mono g)
    [IsIso (η_ (ᘁA.obj : C) A.obj)] [IsIso (ε_ (ᘁA.obj : C) A.obj)] :
    ∃ i : (ᘁA.obj : C) ⟶ A.P₀, Simple (ᘁA.obj : C) ∧ Mono i ∧
      ∀ (S : C) (j : S ⟶ A.P₀), Simple S → Mono j → ∃ f : S ⟶ (ᘁA.obj : C), f ≫ i = j := by
  have := hp.projective
  have := A.isIso_right A.P₀ A.P₀ᘁ ((A.P₀ᘁ : C)ᘁ : C) A.ht₀
  obtain ⟨d⟩ := nonempty_doubleDual_iso_cover k hp
  exact exists_socle_of_invertible (asIso (η_ (ᘁA.obj : C) A.obj)).symm
    (asIso (ε_ (ᘁA.obj : C) A.obj))
    (whiskerLeftIso _ (asIso (A.right A.P₀ A.P₀ᘁ ((A.P₀ᘁ : C)ᘁ : C) A.ht₀)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (asIso (η_ (ᘁA.obj : C) A.obj)).symm _ ≪≫
      λ_ _ ≪≫ d) hι

end TensorCat
