/-
The Tambara-Yamagami categories `TY(A, χ, τ)` are graded by the group with two elements: the
objects `a` have degree `1` and the object `m` has the other degree.  The part of degree `1`
is pointed, and `m` is the only simple object of the other degree.  The simple objects, the
fusion rules and the duals of `TY(A, χ, τ)`.
-/
import Canon.Lemmas.TambaraYamagami.Model
import Canon.Lemmas.FusionMat.Grading
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.TensorCat.Invertible
import Mathlib.Data.ZMod.Basic

universe u v

namespace TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

omit [CommGroup A] [Fintype A] [DecidableEq A] in
/-- The degree of a label of `TY(A, χ, τ)` in the group with two elements: the labels `a` have
degree `1`, and the label of `m` has the other degree. -/
def degree : Option A → Multiplicative (ZMod 2)
  | some _ => 1
  | none => Multiplicative.ofAdd 1

omit [Fintype A] [DecidableEq A] in
/-- The degree is multiplicative for the Tambara-Yamagami fusion rules. -/
theorem degree_of_fusion (s t u : Option A) (h : fusion s t u) :
    degree u = degree s * degree t := by
  rcases s with _ | a <;> rcases t with _ | b <;> simp only [fusion] at h
  · obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp h
    change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
    decide
  · rw [h]
    rfl
  · rw [h]
    rfl
  · rw [h]
    rfl

/-- The grading of `TY(A, χ, τ)` by the group with two elements: an object is homogeneous of
degree `1` when it is a direct sum of objects `a`, and homogeneous of the other degree when it
is a direct sum of copies of `m`. -/
noncomputable def grading (d : Datum k A) : Grading (Multiplicative (ZMod 2)) (TY d).1 :=
  FusionMat.grading fusion _ _ (some 1) d.coherent degree degree_of_fusion

/-- The simple object of a label is homogeneous of the degree of the label, and of no other
degree. -/
theorem grading_component_X_iff (d : Datum k A) (s : Option A) (g : Multiplicative (ZMod 2)) :
    (grading d).component g ((realization d).X s) ↔ degree s = g :=
  FusionMat.homogeneous_unitObj_iff (k := k) degree s g

/-- The objects `a` of `TY(A, χ, τ)` have degree `1`. -/
theorem grading_component_one_X (d : Datum k A) (a : A) :
    (grading d).component 1 ((realization d).X (some a)) :=
  (grading_component_X_iff d (some a) 1).2 rfl

/-- The object `m` of `TY(A, χ, τ)` has the degree that is not `1`. -/
theorem grading_component_X_none (d : Datum k A) :
    (grading d).component (Multiplicative.ofAdd 1) ((realization d).X none) :=
  (grading_component_X_iff d none _).2 rfl

/-- The two degrees of the grading of `TY(A, χ, τ)` are different. -/
theorem ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by
  decide

/-- A homogeneous simple object of `TY(A, χ, τ)` is isomorphic to the object of a label of the
same degree. -/
theorem exists_iso_X_of_simple_of_component (d : Datum k A) {g : Multiplicative (ZMod 2)}
    (Y : (TY d).1) [Simple Y] (hY : (grading d).component g Y) :
    ∃ s, degree s = g ∧ Nonempty ((realization d).X s ≅ Y) := by
  obtain ⟨s, ⟨φ⟩⟩ := exists_iso_X_of_simple d Y
  refine ⟨s, ?_, ⟨φ⟩⟩
  by_contra hne
  have h0 : φ.hom = 0 :=
    (grading d).eq_zero_of_ne hne ((grading_component_X_iff d s _).2 rfl) hY φ.hom
  have := simple_X d s
  refine id_nonzero ((realization d).X s) ?_
  rw [← φ.hom_inv_id, h0, Limits.zero_comp]

/-- The homogeneous objects of a given degree of `TY(A, χ, τ)` are stable under retracts. -/
instance grading_isStableUnderRetracts (d : Datum k A) (g : Multiplicative (ZMod 2)) :
    ((grading d).component g).IsStableUnderRetracts where
  of_retract r hY := FusionMat.homogeneous_of_retract r.i r.r r.retract hY

/-- The part of degree `1` of `TY(A, χ, τ)` is pointed: each of its simple objects is
invertible. -/
theorem isPointed_grading_one (d : Datum k A) :
    IsPointed ((grading d).component 1).FullSubcategory := by
  intro X hX
  have hF := isFusion d
  have := IsLocallyFinite.hasKernels k (TY d).1
  have : IsSemisimple (TY d).1 := IsMultifusion.toIsSemisimple (k := k)
  have hs : Simple X.obj :=
    (SemisimpleAbelian.simple_fullSubcategory_iff k ((grading d).component 1) X).1 hX
  obtain ⟨s, hdeg, ⟨φ⟩⟩ := exists_iso_X_of_simple_of_component d X.obj X.property
  rcases s with _ | a
  · exact absurd hdeg ofAdd_one_ne_one
  obtain ⟨m₁⟩ := (isTYFamily d).mul a a⁻¹
  obtain ⟨m₂⟩ := (isTYFamily d).mul a⁻¹ a
  obtain ⟨η⟩ := (isTYFamily d).unit
  let Y : ((grading d).component 1).FullSubcategory :=
    ⟨(realization d).X (some a⁻¹), grading_component_one_X d a⁻¹⟩
  have e₁ : X.obj ⊗ Y.obj ≅ 𝟙_ (TY d).1 :=
    tensorIso φ.symm (Iso.refl _) ≪≫ m₁ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ η
  have e₂ : Y.obj ⊗ X.obj ≅ 𝟙_ (TY d).1 :=
    tensorIso (Iso.refl _) φ.symm ≪≫ m₂ ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ η
  exact (exists_exactPairing_isIso_iff X).2
    ⟨Y, ⟨ObjectProperty.isoMk _ e₁⟩, ⟨ObjectProperty.isoMk _ e₂⟩⟩

/-- In `TY(A, χ, τ)` the object `a⁻¹` is dual to the object `a`. -/
theorem nonempty_exactPairing_X_some (d : Datum k A) (a : A) :
    Nonempty (ExactPairing ((realization d).X (some a)) ((realization d).X (some a⁻¹))) := by
  have hinv : FSymbol.IsInverse fusion (realization d).fSymbol
      (fSymbolInv (fun a b => d.χ a b) d.τ) :=
    realization_fSymbol d ▸ fSymbol_isInverse d.χ d.τ d.symm d.injective d.card_mul_tau_sq
  have hG : (realization d).fSymbolInv (some a⁻¹) (some a) (some a⁻¹) (some a⁻¹) (some 1)
      (some 1) = fSymbolInv (fun a b => d.χ a b) d.τ (some a⁻¹) (some a) (some a⁻¹) (some a⁻¹)
        (some 1) (some 1) := by
    apply (realization d).fSymbol_isInverse.eq_of_isInverse hinv <;> simp [fusion]
  exact ⟨(realization d).exactPairing (realization_isUnital d) (some a) (some a⁻¹) 1
    (by rw [realization_fSymbol]; simp [fSymbol]) (by rw [hG]; simp [fSymbolInv])⟩

/-- In `TY(A, χ, τ)` the object `m` is dual to itself. -/
theorem nonempty_exactPairing_X_none (d : Datum k A) :
    Nonempty (ExactPairing ((realization d).X none) ((realization d).X none)) := by
  have hinv : FSymbol.IsInverse fusion (realization d).fSymbol
      (fSymbolInv (fun a b => d.χ a b) d.τ) :=
    realization_fSymbol d ▸ fSymbol_isInverse d.χ d.τ d.symm d.injective d.card_mul_tau_sq
  have hG : (realization d).fSymbolInv none none none none (some 1) (some 1) =
      fSymbolInv (fun a b => d.χ a b) d.τ none none none none (some 1) (some 1) := by
    apply (realization d).fSymbol_isInverse.eq_of_isInverse hinv <;> simp [fusion]
  have hτ : d.τ ≠ 0 := by
    intro h
    have h1 := d.card_mul_tau_sq
    simp [h] at h1
  exact ⟨(realization d).exactPairing (realization_isUnital d) none none d.τ⁻¹
    (by rw [realization_fSymbol]; simp [fSymbol, hτ]) (by rw [hG]; simp [fSymbolInv, hτ])⟩

/-- The simple objects of `TY(A, χ, τ)` are the objects `a`, of degree `1`, and the object `m`,
of the other degree; they are pairwise non-isomorphic, the object `1` is the unit object,
`ab ≅ a ⊗ b`, `a ⊗ m ≅ m ≅ m ⊗ a`, the object `m ⊗ m` is the direct sum of the objects `a`, and
`a⁻¹` is dual to `a` and `m` to itself. -/
theorem exists_simples_grading (d : Datum k A) :
    ∃ (S : A → (TY d).1) (M : (TY d).1),
      (∀ a, (grading d).component 1 (S a) ∧ Simple (S a)) ∧
      (∀ X : (TY d).1, (grading d).component 1 X → Simple X → ∃! a, Nonempty (X ≅ S a)) ∧
      ((grading d).component (Multiplicative.ofAdd 1) M ∧ Simple M ∧
        ∀ N : (TY d).1, (grading d).component (Multiplicative.ofAdd 1) N → Simple N →
          Nonempty (N ≅ M)) ∧
      (∀ X : (TY d).1, Simple X → (∃ a, Nonempty (X ≅ S a)) ∨ Nonempty (X ≅ M)) ∧
      Nonempty (S 1 ≅ 𝟙_ (TY d).1) ∧
      (∀ a b, Nonempty (S (a * b) ≅ S a ⊗ S b)) ∧
      (∀ a, Nonempty (S a ⊗ M ≅ M) ∧ Nonempty (M ⊗ S a ≅ M)) ∧
      (∃ b : Limits.Bicone S, b.pt = M ⊗ M ∧ Nonempty b.IsBilimit) ∧
      (∀ a, Nonempty (ExactPairing (S a) (S a⁻¹))) ∧ Nonempty (ExactPairing M M) ∧
      ∀ δ : k, δ ^ 2 = (Fintype.card A : k) →
        ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1),
          IsSpherical (TY d).1 ∧ (∀ a, PivotalCategoryB.dim (S a) = 𝟙 (𝟙_ (TY d).1)) ∧
            PivotalCategoryB.dim M = δ • 𝟙 (𝟙_ (TY d).1) := by
  refine ⟨fun a => (realization d).X (some a), (realization d).X none,
    fun a => ⟨grading_component_one_X d a, simple_X d (some a)⟩, fun X hX hs => ?_,
    ⟨grading_component_X_none d, simple_X d none, fun N hN hs => ?_⟩, fun X hs => ?_,
    ⟨Iso.refl _⟩,
    fun a b => ⟨((realization d).isoOfUnique (s := some a) (t := some b) (u := some (a * b)) rfl
      (fun _ h => h)).symm⟩,
    fun a => ⟨⟨(realization d).isoOfUnique (s := some a) (t := none) (u := none) rfl
      (fun _ h => h)⟩, ⟨(realization d).isoOfUnique (s := none) (t := some a) (u := none) rfl
      (fun _ h => h)⟩⟩, ?_, nonempty_exactPairing_X_some d, nonempty_exactPairing_X_none d,
    fun δ hδ => exists_isSpherical_dim_TY d δ hδ⟩
  · obtain ⟨s, hdeg, ⟨φ⟩⟩ := exists_iso_X_of_simple_of_component d X hX
    rcases s with _ | a
    · exact absurd hdeg ofAdd_one_ne_one
    · refine ⟨a, ⟨φ.symm⟩, fun b ⟨ψ⟩ => ?_⟩
      exact Option.some.inj ((realization d).eq_of_iso (some b) (some a) ⟨ψ.symm ≪≫ φ.symm⟩)
  · obtain ⟨s, hdeg, ⟨φ⟩⟩ := exists_iso_X_of_simple_of_component d N hN
    rcases s with _ | a
    · exact ⟨φ.symm⟩
    · exact absurd hdeg.symm ofAdd_one_ne_one
  · obtain ⟨s, ⟨φ⟩⟩ := exists_iso_X_of_simple d X
    rcases s with _ | a
    · exact Or.inr ⟨φ.symm⟩
    · exact Or.inl ⟨a, ⟨φ.symm⟩⟩
  · have h3 := (realization d).sum_w_v none none
    rw [Fintype.sum_option, (realization d).v_eq_zero none none none (fun h => h rfl),
      Limits.comp_zero, zero_add] at h3
    let b : Limits.Bicone fun a : A => (realization d).X (some a) :=
      { pt := (realization d).X none ⊗ (realization d).X none
        π := fun a => (realization d).w none none (some a)
        ι := fun a => (realization d).v none none (some a)
        ι_π := fun a a' => by
          by_cases h : a = a'
          · subst h
            rw [dif_pos rfl, eqToHom_refl]
            exact (realization d).v_w none none (some a) (Option.some_ne_none a)
          · rw [dif_neg h]
            exact (realization d).v_w_of_ne (fun h' => h (Option.some_injective _ h')) }
    exact ⟨b, rfl, ⟨Limits.isBilimitOfTotal b h3⟩⟩

end TambaraYamagami
