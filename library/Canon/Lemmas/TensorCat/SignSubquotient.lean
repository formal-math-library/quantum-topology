import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.FunctorExamples
import Mathlib.RepresentationTheory.Coinduced

/-!
# The sign representation is not a subquotient of a trivial representation

Let `k` be a field with `2 ≠ 0`. An additive functor from vector spaces to the
representations of `ℤˣ = {1, -1}` that sends the ground field to the trivial representation
sends every vector space to a representation on which `-1` acts by the identity, because a
vector space is a direct sum of copies of the ground field. The sign character is a simple
representation on which `-1` acts by `-1`, so it is not a subquotient of such a value. The
same holds for functors from the representations of the trivial group.

In the other direction, every finite dimensional representation of a subgroup `H` of a finite
group `G` is a quotient of the restriction of a representation of `G`
(`TensorCat.RestrictionSubquotient.exists_epi_res`).
-/

namespace TensorCat.SignSubquotient

open CategoryTheory CategoryTheory.Limits MonoidalCategory FunctorExamples

variable (k : Type) [Field k]

/-- The sign character of `ℤˣ` is a simple representation. -/
theorem simple_sign : Simple (charRep k (signChar k)) :=
  fdRep_simple_of_simple_forget _ fgModuleCat_simple_field

variable {k}

/-- An additive functor from vector spaces to representations of `ℤˣ` that sends the ground
field to a representation on which `-1` acts by the identity does so for every vector
space. -/
theorem ρ_neg_one_eq_id (F : FGModuleCat.{0} k ⥤ FDRep k ℤˣ) [F.Additive]
    (h : Action.ρ (F.obj (FGModuleCat.of k k)) (-1) = 𝟙 _) (X : FGModuleCat.{0} k) :
    Action.ρ (F.obj X) (-1) = 𝟙 (F.obj X).V := by
  let π : Fin (Module.finrank k X) → (X ⟶ FGModuleCat.of k k) :=
    fun j => (fgModuleCatBasisBicone X).π j
  let ι : Fin (Module.finrank k X) → (FGModuleCat.of k k ⟶ X) :=
    fun j => (fgModuleCatBasisBicone X).ι j
  have h₀ : ∑ j, π j ≫ ι j = 𝟙 X := fgModuleCatBasisBicone_total X
  have htot : ∑ j, (F.map (π j)).hom ≫ (F.map (ι j)).hom = 𝟙 (F.obj X).V := by
    rw [← Action.id_hom, ← F.map_id, ← h₀, F.map_sum, Action.sum_hom]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.map_comp, Action.comp_hom]
  calc Action.ρ (F.obj X) (-1)
      = Action.ρ (F.obj X) (-1) ≫ ∑ j, (F.map (π j)).hom ≫ (F.map (ι j)).hom := by
        rw [htot, Category.comp_id]
    _ = ∑ j, (F.map (π j)).hom ≫ (F.map (ι j)).hom := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Category.assoc, (F.map (π j)).comm (-1), h, Category.comp_id]
    _ = 𝟙 (F.obj X).V := htot

/-- If `-1` acts by the identity on `Y`, the sign character is not a subquotient of `Y`, when
`2 ≠ 0`: there are no `B` with a monomorphism to `Y` and an epimorphism to the sign
character. -/
theorem not_subquotient_of_ρ_neg_one (h2 : (2 : k) ≠ 0) {Y B : FDRep k ℤˣ}
    (hY : Action.ρ Y (-1) = 𝟙 Y.V) (i : B ⟶ Y) (q : B ⟶ charRep k (signChar k))
    [Mono i] [Epi q] : False := by
  have hi : Mono i.hom := (Action.forget (FGModuleCat.{0} k) ℤˣ).map_mono i
  have hq : Epi q.hom := (Action.forget (FGModuleCat.{0} k) ℤˣ).map_epi q
  have hB : Action.ρ B (-1) = 𝟙 B.V := by
    rw [← cancel_mono i.hom, i.comm (-1), hY, Category.comp_id, Category.id_comp]
  have hS : Action.ρ (charRep k (signChar k)) (-1) = 𝟙 _ := by
    rw [← cancel_epi q.hom, ← q.comm (-1), hB, Category.comp_id, Category.id_comp]
  have h₁ := congrArg (fun m => m.hom.hom (1 : k)) hS
  have h₂ : (charRep k (signChar k)).ρ (-1) (1 : k) = (1 : k) := h₁
  rw [charRep_ρ, signChar_neg_one] at h₂
  have h₃ : (-1 : k) = 1 := by
    have h₄ : ((-1 : k) • (LinearMap.id : k →ₗ[k] k)) (1 : k) = (1 : k) := h₂
    simpa using h₄
  apply h2
  calc (2 : k) = 1 + 1 := by norm_num
    _ = 1 + (-1) := by rw [h₃]
    _ = 0 := by ring

/-- The sign character is not a subquotient of a value of an additive functor from vector
spaces that preserves the unit object. -/
theorem not_subquotient_vec (h2 : (2 : k) ≠ 0) (F : FGModuleCat.{0} k ⥤ FDRep k ℤˣ)
    [F.Additive] (e : F.obj (𝟙_ (FGModuleCat.{0} k)) ≅ 𝟙_ (FDRep k ℤˣ))
    {X : FGModuleCat.{0} k} {B : FDRep k ℤˣ} (i : B ⟶ F.obj X)
    (q : B ⟶ charRep k (signChar k)) [Mono i] [Epi q] : False :=
  not_subquotient_of_ρ_neg_one h2
    (ρ_neg_one_eq_id F (fdRep_ρ_eq_id_of_iso e (-1) rfl) X) i q

/-- The sign character is not a subquotient of a value of an additive functor from the
representations of the trivial group that preserves the unit object. -/
theorem not_subquotient_rep_punit (h2 : (2 : k) ≠ 0) (F : FDRep k PUnit.{1} ⥤ FDRep k ℤˣ)
    [F.Additive] (e : F.obj (𝟙_ (FDRep k PUnit.{1})) ≅ 𝟙_ (FDRep k ℤˣ))
    {X : FDRep k PUnit.{1}} {B : FDRep k ℤˣ} (i : B ⟶ F.obj X)
    (q : B ⟶ charRep k (signChar k)) [Mono i] [Epi q] : False := by
  let E := Action.actionPUnitEquivalence (V := FGModuleCat.{0} k)
  have hE : E.functor.Additive := Action.forget_additive (V := FGModuleCat.{0} k) (G := PUnit.{1})
  have hE' : E.inverse.Additive := Equivalence.inverse_additive E
  have e' : (E.inverse ⋙ F).obj (𝟙_ (FGModuleCat.{0} k)) ≅ 𝟙_ (FDRep k ℤˣ) :=
    F.mapIso (E.unitIso.app (𝟙_ (FDRep k PUnit.{1}))).symm ≪≫ e
  have j : F.obj X ≅ (E.inverse ⋙ F).obj X.V := F.mapIso (E.unitIso.app X)
  exact not_subquotient_vec h2 (E.inverse ⋙ F) e' (i ≫ j.hom) q

end TensorCat.SignSubquotient

namespace TensorCat.RestrictionSubquotient

open CategoryTheory

variable (k : Type) [Field k] {G : Type} [Group G] [Finite G] (H : Subgroup G)

/-- Every finite dimensional representation `S` of a subgroup `H` of a finite group `G` is a
quotient of the restriction to `H` of a representation of `G`, namely of the representation
coinduced from `S`, by evaluation at `1`. -/
theorem exists_epi_res (S : FDRep k H) :
    ∃ (X : FDRep k G) (q : (Action.res (FGModuleCat k) H.subtype).obj X ⟶ S), Epi q := by
  classical
  let V := Representation.coindV H.subtype S.ρ
  let X : FDRep k G := FDRep.of (Representation.coind H.subtype S.ρ)
  let ev : V →ₗ[k] S := (LinearMap.proj (1 : G)).comp V.subtype
  have hev : ∀ (h : H) (f : V), ev (Representation.coind H.subtype S.ρ h f) = S.ρ h (ev f) := by
    intro h f
    have := f.2 h 1
    rw [mul_one] at this
    change (f : G → S) (1 * (h : G)) = S.ρ h ((f : G → S) 1)
    rw [one_mul]
    exact this
  let q : (Action.res (FGModuleCat k) H.subtype).obj X ⟶ S :=
    { hom := FGModuleCat.ofHom ev
      comm := fun h => by
        ext f
        exact hev h f }
  refine ⟨X, q, ?_⟩
  apply ConcreteCategory.epi_of_surjective
  intro s
  refine ⟨⟨fun g => if hg : g ∈ H then S.ρ ⟨g, hg⟩ s else 0, ?_⟩, ?_⟩
  · intro h g
    by_cases hg : g ∈ H
    · have hhg : (H.subtype h) * g ∈ H := H.mul_mem h.2 hg
      simp only [dif_pos hg, dif_pos hhg]
      rw [← Module.End.mul_apply, ← map_mul]
      rfl
    · have hhg : ¬ (H.subtype h) * g ∈ H := fun hh => hg (by
        have := H.mul_mem (H.inv_mem h.2) hh
        simpa using this)
      simp only [dif_neg hg, dif_neg hhg, map_zero]
  · change (if hg : (1 : G) ∈ H then S.ρ ⟨1, hg⟩ s else 0) = s
    rw [dif_pos H.one_mem]
    have : (⟨1, H.one_mem⟩ : H) = 1 := rfl
    rw [this, map_one]
    rfl

end TensorCat.RestrictionSubquotient
