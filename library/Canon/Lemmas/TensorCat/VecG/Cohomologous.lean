/-
Graded vector spaces in the matrix model: cohomologous cocycles give tensor equivalent
categories.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Cohomologous cocycles give tensor equivalent categories `Vec_G^ω`

Let `ω` and `ω'` be 3-cocycles on a group `G` that differ by the coboundary of a 2-cochain
`ψ`, in the form `ω' a b c * ψ b c * ψ a (b * c) = ω a b c * ψ a b * ψ (a * b) c`. Reading
every graded basis and every matrix in the category of the other cocycle is a functor
`TensorCat.VecG.relabel` from `Vec_G^ω` to `Vec_G^ω'`; with the scalars `ψ g h` on
`δ_g ⊗ δ_h` as tensorator it is monoidal, and it is an equivalence.

* `TensorCat.VecG.relabel`: the functor.
* `TensorCat.VecG.relabelMonoidal`: its monoidal structure.
* `TensorCat.VecG.isTensorEquivalent_of_cohomologous`: over a field, the two categories are
  tensor equivalent.
-/

namespace TensorCat

namespace VecG

universe u v

open CategoryTheory MonoidalCategory

section Cohomologous

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} (ω' : groupCohomology.mulCocycles₃ G kˣ)

/-- The same basis, read as an object of the category of another cocycle. -/
abbrev relabelObj (X : VecG k ω) : VecG k ω' := Obj.of k ω' X.ι X.deg

/-- The same matrix, read as a morphism of the category of another cocycle. -/
def relabelMap {X Y : VecG k ω} (f : X ⟶ Y) : relabelObj ω' X ⟶ relabelObj ω' Y :=
  ofMat (X := relabelObj ω' X) (Y := relabelObj ω' Y) (mat f) (preservesDeg_mat f)

/-- Relabelling a morphism does not change its matrix. -/
theorem mat_relabelMap {X Y : VecG k ω} (f : X ⟶ Y) : mat (relabelMap ω' f) = mat f := rfl

/-- A degree-preserving bijection of bases stays degree-preserving after relabelling. -/
theorem degPreserving_relabel {X Y : VecG k ω} {e : X.ι ≃ Y.ι}
    (he : Obj.DegPreserving X Y e) :
    Obj.DegPreserving (relabelObj ω' X) (relabelObj ω' Y) e := he

/-- Relabelling a monomial morphism gives the monomial morphism with the same bijection and
the same scalars. -/
theorem relabelMap_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    relabelMap ω' (mono e he s) =
      mono (X := relabelObj ω' X) (Y := relabelObj ω' Y) e (degPreserving_relabel ω' he) s :=
  rfl

/-- Reading every basis and every matrix in the category of another cocycle, as a functor. -/
def relabel : VecG k ω ⥤ VecG k ω' where
  obj := relabelObj ω'
  map f := relabelMap ω' f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {ω'} (ψ : G → G → kˣ)

/-- The identity of pairs of basis vectors preserves degrees between the tensor product of
the relabelled objects and the relabelled tensor product. -/
theorem degPreserving_tensorator (X Y : VecG k ω) :
    Obj.DegPreserving (relabelObj ω' X ⊗ relabelObj ω' Y) (relabelObj ω' (X ⊗ Y))
      (Equiv.refl (X.ι × Y.ι)) :=
  fun _ => rfl

/-- The identity of the one-point basis preserves degrees between the unit object and the
relabelled unit object. -/
theorem degPreserving_unitComparison :
    Obj.DegPreserving (𝟙_ (VecG k ω')) (relabelObj ω' (𝟙_ (VecG k ω))) (Equiv.refl PUnit) :=
  fun _ => rfl

/-- The tensorator of the relabelling: the scalar `ψ g h` on `δ_g ⊗ δ_h`. -/
def tensorator (X Y : VecG k ω) :
    relabelObj ω' X ⊗ relabelObj ω' Y ≅ relabelObj ω' (X ⊗ Y) :=
  monoIso (Equiv.refl (X.ι × Y.ι)) (degPreserving_tensorator X Y)
    (fun p => ψ (X.deg p.1) (Y.deg p.2))

/-- The unit comparison of the relabelling: the scalar `(ψ 1 1)⁻¹`. -/
def unitComparison : 𝟙_ (VecG k ω') ≅ relabelObj ω' (𝟙_ (VecG k ω)) :=
  monoIso (Equiv.refl PUnit) degPreserving_unitComparison (fun _ => (ψ 1 1)⁻¹)

/-- The tensorator is the monomial morphism of the identity bijection with scalars
`ψ g h`. -/
theorem tensorator_hom (X Y : VecG k ω) :
    (tensorator (ω' := ω') ψ X Y).hom =
      mono (X := relabelObj ω' X ⊗ relabelObj ω' Y) (Y := relabelObj ω' (X ⊗ Y))
        (Equiv.refl (X.ι × Y.ι)) (degPreserving_tensorator X Y)
        (fun p => (ψ (X.deg p.1) (Y.deg p.2) : k)) := rfl

/-- The unit comparison is the monomial morphism of the identity bijection with scalar
`(ψ 1 1)⁻¹`. -/
theorem unitComparison_hom :
    (unitComparison (ω := ω) (ω' := ω') ψ).hom =
      mono (X := 𝟙_ (VecG k ω')) (Y := relabelObj ω' (𝟙_ (VecG k ω)))
        (Equiv.refl PUnit) degPreserving_unitComparison
        (fun _ => (((ψ 1 1)⁻¹ : kˣ) : k)) := rfl

/-- The tensorator is natural in its first argument. -/
theorem tensorator_natural_left {X Y : VecG k ω} (f : X ⟶ Y) (Z : VecG k ω) :
    relabelMap ω' f ▷ relabelObj ω' Z ≫ (tensorator ψ Y Z).hom =
      (tensorator ψ X Z).hom ≫ relabelMap ω' (f ▷ Z) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [tensorator_hom, tensorator_hom, mat_comp_mono, mat_mono_comp, mat_whiskerRight,
    mat_relabelMap, mat_relabelMap, mat_whiskerRight]
  change (if j = j' then mat f i i' else 0) * (ψ (Y.deg i') (Z.deg j') : k) =
    (ψ (X.deg i) (Z.deg j) : k) * (if j = j' then mat f i i' else 0)
  by_cases hj : j = j'
  · by_cases hi : X.deg i = Y.deg i'
    · rw [if_pos hj, hi, hj, mul_comm]
    · rw [if_pos hj, mat_eq_zero f hi, zero_mul, mul_zero]
  · rw [if_neg hj, zero_mul, mul_zero]

/-- The tensorator is natural in its second argument. -/
theorem tensorator_natural_right (Z : VecG k ω) {X Y : VecG k ω} (f : X ⟶ Y) :
    relabelObj ω' Z ◁ relabelMap ω' f ≫ (tensorator ψ Z Y).hom =
      (tensorator ψ Z X).hom ≫ relabelMap ω' (Z ◁ f) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [tensorator_hom, tensorator_hom, mat_comp_mono, mat_mono_comp, mat_whiskerLeft,
    mat_relabelMap, mat_relabelMap, mat_whiskerLeft]
  change (if i = i' then mat f j j' else 0) * (ψ (Z.deg i') (Y.deg j') : k) =
    (ψ (Z.deg i) (X.deg j) : k) * (if i = i' then mat f j j' else 0)
  by_cases hi : i = i'
  · by_cases hj : X.deg j = Y.deg j'
    · rw [if_pos hi, hj, hi, mul_comm]
    · rw [if_pos hi, mat_eq_zero f hj, zero_mul, mul_zero]
  · rw [if_neg hi, zero_mul, mul_zero]

variable (h : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c)

include h

/-- The tensorator carries the associator of `ω` to the associator of `ω'` when the two
cocycles differ by the coboundary of `ψ`. -/
theorem tensorator_associativity (X Y Z : VecG k ω) :
    (tensorator (ω' := ω') ψ X Y).hom ▷ relabelObj ω' Z ≫ (tensorator ψ (X ⊗ Y) Z).hom ≫
        relabelMap ω' (α_ X Y Z).hom =
      (α_ (relabelObj ω' X) (relabelObj ω' Y) (relabelObj ω' Z)).hom ≫
        relabelObj ω' X ◁ (tensorator ψ Y Z).hom ≫ (tensorator ψ X (Y ⊗ Z)).hom := by
  rw [tensorator_hom, tensorator_hom, tensorator_hom, tensorator_hom, associator_hom_eq,
    associator_hom_eq, relabelMap_mono, mono_whiskerRight, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨i, j⟩, l⟩
  have h' := congrArg (fun x : kˣ => (x : k)) (h (X.deg i) (Y.deg j) (Z.deg l))
  simp only [Units.val_mul] at h'
  change (ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
      (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k)) =
    (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
      (ψ (X.deg i) (Y.deg j * Z.deg l) : k))
  rw [← mul_assoc, ← mul_assoc, h']
  ring

/-- The tensorator and the unit comparison carry the left unitor of `ω` to the left unitor of
`ω'`. -/
theorem tensorator_left_unitality (X : VecG k ω) :
    (λ_ (relabelObj ω' X)).hom =
      (unitComparison (ω := ω) ψ).hom ▷ relabelObj ω' X ≫
        (tensorator ψ (𝟙_ (VecG k ω)) X).hom ≫ relabelMap ω' (λ_ X).hom := by
  rw [tensorator_hom, unitComparison_hom, leftUnitor_hom_eq, leftUnitor_hom_eq,
    relabelMap_mono, mono_whiskerRight, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨u, i⟩
  have h1 : ω'.1 1 1 (X.deg i) * ψ 1 (X.deg i) = ω.1 1 1 (X.deg i) * ψ 1 1 := by
    have h0 := h 1 1 (X.deg i)
    rw [one_mul, one_mul] at h0
    exact mul_right_cancel h0
  have h2 : (ω'.1 1 1 (X.deg i))⁻¹ = (ψ 1 1)⁻¹ * (ψ 1 (X.deg i) * (ω.1 1 1 (X.deg i))⁻¹) := by
    rw [eq_mul_inv_of_mul_eq h1]
    simp only [mul_inv_rev, inv_inv]
    exact mul_left_comm _ _ _
  have h3 := congrArg (fun x : kˣ => (x : k)) h2
  simp only [Units.val_mul] at h3
  exact h3

/-- The tensorator and the unit comparison carry the right unitor of `ω` to the right unitor
of `ω'`. -/
theorem tensorator_right_unitality (X : VecG k ω) :
    (ρ_ (relabelObj ω' X)).hom =
      relabelObj ω' X ◁ (unitComparison (ω := ω) ψ).hom ≫
        (tensorator ψ X (𝟙_ (VecG k ω))).hom ≫ relabelMap ω' (ρ_ X).hom := by
  rw [tensorator_hom, unitComparison_hom, rightUnitor_hom_eq, rightUnitor_hom_eq,
    relabelMap_mono, whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨i, u⟩
  have h1 : ω'.1 (X.deg i) 1 1 * ψ 1 1 = ω.1 (X.deg i) 1 1 * ψ (X.deg i) 1 := by
    have h0 := h (X.deg i) 1 1
    rw [mul_one, mul_one] at h0
    exact mul_right_cancel h0
  have h2 : ω'.1 (X.deg i) 1 1 = (ψ 1 1)⁻¹ * (ψ (X.deg i) 1 * ω.1 (X.deg i) 1 1) := by
    rw [eq_inv_mul_iff_mul_eq, mul_comm (ψ 1 1), h1, mul_comm]
  have h3 := congrArg (fun x : kˣ => (x : k)) h2
  simp only [Units.val_mul] at h3
  exact h3

/-- The monoidal structure of the relabelling functor for cocycles that differ by the
coboundary of `ψ`: the tensorator is the scalar `ψ g h` on `δ_g ⊗ δ_h` and the unit
comparison is the scalar `(ψ 1 1)⁻¹`. -/
@[instance_reducible]
def relabelMonoidal : (relabel (ω := ω) ω').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitComparison ψ
      μIso := tensorator ψ
      μIso_hom_natural_left := fun f Z => tensorator_natural_left ψ f Z
      μIso_hom_natural_right := fun Z f => tensorator_natural_right ψ Z f
      associativity := tensorator_associativity ψ h
      left_unitality := tensorator_left_unitality ψ h
      right_unitality := tensorator_right_unitality ψ h }

omit h

/-- The relabelling functor is an equivalence of categories. -/
instance relabel_isEquivalence : (relabel (ω := ω) ω').IsEquivalence where
  faithful := ⟨fun {_ _} _ _ hfg => hom_ext fun i j =>
    congrFun (congrFun (congrArg mat hfg) i) j⟩
  full := ⟨fun {X Y} g => ⟨ofMat (X := X) (Y := Y) (mat g) (preservesDeg_mat g), rfl⟩⟩
  essSurj := ⟨fun Y => ⟨relabelObj ω Y, ⟨Iso.refl Y⟩⟩⟩

/-- The relabelling functor is additive. -/
instance relabel_additive : (relabel (ω := ω) ω').Additive where
  map_add := rfl

/-- The relabelling functor is linear. -/
instance relabel_linear : (relabel (ω := ω) ω').Linear k where
  map_smul _ _ := rfl

end Cohomologous

/-- Cohomologous cocycles give tensor equivalent categories: over a field `k`, if the
3-cocycles `ω` and `ω'` differ by the coboundary of a 2-cochain `ψ`, then `Vec_G^ω` and
`Vec_G^ω'` are tensor equivalent. -/
theorem isTensorEquivalent_of_cohomologous {k : Type u} [Field k] {G : Type v} [Group G]
    {ω ω' : groupCohomology.mulCocycles₃ G kˣ} (ψ : G → G → kˣ)
    (h : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c) :
    IsTensorEquivalent k (VecG k ω) (VecG k ω') :=
  letI := relabelMonoidal ψ h
  ⟨relabel ω', relabelMonoidal ψ h, IsTensorFunctor.of_isEquivalence _, inferInstance⟩


end VecG

end TensorCat
