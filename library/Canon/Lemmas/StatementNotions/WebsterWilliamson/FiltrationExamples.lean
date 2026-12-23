import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationTower
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedTriangle
import Mathlib.Algebra.Homology.Double

/-!
# Examples of filtrations

Every object of a triangulated category has a finite filtration with only one graded piece, in a
given position. The zero object has finite filtrations with graded pieces that are not zero.

## Main results

* `WebsterWilliamson.SpectralObject.exists_single`,
  `WebsterWilliamson.SpectralObject.exists_spectralObject_isZero`
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated ZeroObject

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {C : Type*} [Category* C] [HasZeroObject C]

open Classical in
/-- A functor that is `K` on the objects with the property `p`, and zero on the others. -/
private theorem exists_extendByZero [HasZeroMorphisms C] {J : Type*} [Category* J] (K : C)
    (p : J → Prop) (hp : ∀ {x y z : J}, (x ⟶ y) → (y ⟶ z) → p x → p z → p y) :
    ∃ G : J ⥤ C, (∀ x, ¬ p x → IsZero (G.obj x)) ∧ (∀ x, p x → Nonempty (G.obj x ≅ K)) ∧
      ∀ {x y : J} (f : x ⟶ y), (p x ↔ p y) → IsIso (G.map f) := by
  have h₀ {x : J} (h : ¬ p x) : IsZero (if p x then K else 0) := (isZero_zero C).of_iso
    (eqToIso (if_neg h))
  refine ⟨{ obj x := if p x then K else 0
            map {x y} _ := if h : p x ∧ p y then
              eqToHom ((if_pos h.1).trans (if_pos h.2).symm) else 0
            map_id x := ?_
            map_comp {x y z} f g := ?_ }, fun x h ↦ h₀ h, fun x h ↦ ⟨eqToIso (if_pos h)⟩,
    fun {x y} f h ↦ ?_⟩
  · by_cases h : p x
    · simp [h]
    · exact (h₀ h).eq_of_src _ _
  · by_cases h : p x
    · by_cases h' : p z
      · simp [h, h', hp f g h h']
      · exact (h₀ h').eq_of_tgt _ _
    · exact (h₀ h).eq_of_src _ _
  · by_cases h' : p x
    · simp only [h', h.1 h', and_self, dite_true]
      infer_instance
    · exact (h₀ h').isIso (h₀ fun hy ↦ h' (h.2 hy)) _

variable [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} [Preorder ι] (W : SpectralObject C ι)

theorem isZero_quotient_self (i : ι) : IsZero (W.quotient (le_refl i)) :=
  Triangle.isZero₃_of_isIso₁ _ (W.triangle_distinguished (𝟙 i) (𝟙 i))
    (inferInstanceAs (IsIso (W.ω₁.map (twoδ₂Toδ₁ (𝟙 i) (𝟙 i) _ rfl))))

/-- The quotients of a filtration with a new numbering of the steps. -/
theorem nonempty_precomp_quotient_iso {ι' : Type*} [Preorder ι'] {f : ι' → ι} (hf : Monotone f)
    {i j : ι'} (h : i ≤ j) :
    Nonempty ((W.precomp hf.functor).quotient h ≅ W.quotient (hf h)) :=
  ⟨W.ω₁.mapIso (hf.functor.mapComposableArrowsObjMk₁Iso _)⟩

include W in
theorem exists_isZero_quotient [OrderBot ι] :
    ∃ W' : SpectralObject C ι, ∀ {i j : ι} (h : i ≤ j), IsZero (W'.quotient h) :=
  ⟨W.precomp (monotone_const (c := (⊥ : ι))).functor, fun h ↦
    (isZero_quotient_self W ⊥).of_iso (nonempty_precomp_quotient_iso W monotone_const h).some⟩

/-- Without finiteness, all graded pieces of a filtration can be zero. -/
theorem exists_isZero_graded (W : SpectralObject C EInt) :
    ∃ W' : SpectralObject C EInt, Nonempty (W'.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅
      W.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) ∧ ∀ i : ℤ, IsZero (W'.graded i) := by
  classical
  have hf : Monotone fun i : EInt ↦ if i = ⊥ then (⊥ : EInt) else ⊤ := fun i j hij ↦ by
    by_cases hi : i = ⊥
    · simp [hi]
    · simp [hi, ne_bot_of_le_ne_bot hi hij]
  have key {i j i' j' : EInt} (h : i ≤ j) (h' : i' ≤ j') (hi : i = i') (hj : j = j') :
      W.quotient h ≅ W.quotient h' := by
    subst hi hj
    exact Iso.refl _
  have e {i j : EInt} (h : i ≤ j) := (nonempty_precomp_quotient_iso W hf h).some
  exact ⟨W.precomp hf.functor, ⟨e _ ≪≫ key _ _ (if_pos rfl) (if_neg (by decide))⟩, fun i ↦
    (isZero_quotient_self W ⊤).of_iso (e _ ≪≫ key _ _ (if_neg (by simp)) (if_neg (by simp)))⟩

/-- Every object has a finite filtration with only one graded piece, in the position `v`. -/
theorem exists_single (K : C) (v : ℤ) : ∃ W : SpectralObject C EInt,
    Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ K) ∧
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
          Nonempty (W.graded v ≅ K) ∧ ∀ i ≠ v, IsZero (W.graded i) := by
  obtain ⟨G, h₀, h₁, h⟩ := exists_extendByZero K
    (fun D : ComposableArrows EInt 1 ↦ D.obj 0 < (v : EInt) ∧ (v : EInt) ≤ D.obj 1)
    fun {x y z} (f : x ⟶ y) (g : y ⟶ z) hx hz ↦
      ⟨(leOfHom (g.app 0)).trans_lt hz.1, hx.2.trans (leOfHom (f.app 1))⟩
  refine ⟨⟨G, 0, fun D ↦ ?_⟩, h₁ _ ⟨bot_lt_iff_ne_bot.2 (WithBotTop.coe_ne_bot v), le_top⟩,
    ⟨v - 1, v, fun i hi ↦ h₀ _ fun h ↦ (sub_one_lt v).not_ge
      ((WithBotTop.coe_le_coe.1 h.2).trans hi),
        fun i hi ↦ h₀ _ fun h ↦ (WithBotTop.coe_lt_coe.1 h.1).not_ge hi⟩,
    h₁ _ ⟨WithBotTop.coe_lt_coe.2 (sub_one_lt v), le_rfl⟩, fun i hi ↦ h₀ _ fun h ↦
      hi ((Int.sub_one_lt_iff.1 (WithBotTop.coe_lt_coe.1 h.1)).antisymm
        (WithBotTop.coe_le_coe.1 h.2))⟩
  by_cases hv : (v : EInt) ≤ D.obj 1
  · exact (Triangle.distinguished_iff_of_isZero₃ _ (h₀ _ fun h' ↦ h'.1.not_ge hv)).2
      (h _ ⟨fun h' ↦ ⟨h'.1, hv.trans (leOfHom (D.map' 1 2))⟩, fun h' ↦ ⟨h'.1, hv⟩⟩)
  · exact (Triangle.distinguished_iff_of_isZero₁ _ (h₀ _ fun h' ↦ hv h'.2)).2
      (h _ ⟨fun h' ↦ ⟨not_le.1 hv, h'.2⟩, fun h' ↦ ⟨(leOfHom (D.map' 0 1)).trans_lt h'.1, h'.2⟩⟩)

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {P : ObjectProperty (DerivedCategory.Plus A)} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (Q : P.FullSubcategory ⥤ C) [Q.CommShift ℤ] [Q.IsTriangulated]

/-- The zero object has a finite filtration with two graded pieces, `K` and a shift of it. -/
theorem exists_spectralObject_isZero {X : P.FullSubcategory} {K : C} (e : Q.obj X ≅ K) :
    ∃ W : SpectralObject C EInt, IsZero (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) ∧
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
          Nonempty (W.graded 0 ≅ K⟦(0 : ℤ)⟧) ∧
            ∀ i, IsZero (W.graded i) ∨ Nonempty (W.graded i ≅ K⟦i⟧) := by
  have h₀₁ : (ComplexShape.up ℤ).Rel 0 1 := zero_add 1
  let M := HomologicalComplex.double (𝟙 X) h₀₁
  have hM₀ (p : ℤ) (h₀ : p ≠ 0) (h₁ : p ≠ 1) : IsZero (M.X p) :=
    HomologicalComplex.isZero_double_X _ h₀₁ p h₀ h₁
  have e₀ : M.X 0 ≅ X := HomologicalComplex.doubleXIso₀ _ h₀₁
  have hM (p : ℤ) : IsZero (M.X p) ∨ Nonempty (M.X p ≅ X) := by
    obtain rfl | h₀ := eq_or_ne p 0
    · exact .inr ⟨e₀⟩
    obtain rfl | h₁ := eq_or_ne p 1
    · exact .inr ⟨HomologicalComplex.doubleXIso₁ _ h₀₁ zero_ne_one⟩
    exact .inl (hM₀ p h₀ h₁)
  have hd : IsIso (M.d 0 1) := by
    rw [HomologicalComplex.double_d _ h₀₁ zero_ne_one]
    infer_instance
  obtain ⟨W, ⟨eW⟩, hW, ⟨i⟩⟩ :=
    ((hasFiltrations_plus A).fullSubcategory P).exists_spectralObject_map
      (isGradedComplex_of_distTriang (F := 0) (f := 0) (h := 0) hM₀
        ((Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero _)).2 hd)) Q
  have h (j : ℤ) : Nonempty (W.graded j ≅ (Q.obj (M.X (-j)))⟦j⟧) := nonempty_graded_iso_shift i j
  exact ⟨W, (Q.map_isZero (isZero_zero _)).of_iso eW, hW,
    ⟨(h 0).some ≪≫ (shiftFunctor C (0 : ℤ)).mapIso (Q.mapIso e₀ ≪≫ e)⟩, fun j ↦ (hM (-j)).imp
      (fun h' ↦ ((shiftFunctor C j).map_isZero (Q.map_isZero h')).of_iso (h j).some)
        fun ⟨e'⟩ ↦ ⟨(h j).some ≪≫ (shiftFunctor C j).mapIso (Q.mapIso e' ≪≫ e)⟩⟩

end WebsterWilliamson.SpectralObject
