import Canon.Lemmas.MainEquivalence.LinearFunctions.Coordinates
import Canon.Lemmas.MainEquivalence.LinearFunctions.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.Sections

/-!
# Polynomials

Let functions `x j`, finitely many, be coordinates for a braided functor `F : C ⥤ D`.  All functions
are polynomials in them, so they are the symmetric algebra of the free object with one generator for
each coordinate: the tensor powers of this object have the words in the coordinates as a basis, and
invariant maps do not see the order of the letters.

See more: Lurie, *Spectral algebraic geometry*, Section 19.2.

## Main definitions

* `MainEquivalence.unitWord`: words in maps from the unit to an object.

## Main results

* `MainEquivalence.HasCoordinates.exists_isColimit`: the monomials are a basis.
* `MainEquivalence.exists_lift_functionPower`: products of linear functions as maps.
* `MainEquivalence.HasCoordinates.isSymmetricAlgebra`: polynomials are a symmetric algebra.
-/

open CategoryTheory MonoidalCategory Limits BraidRep SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

universe w v v' u u'

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {J : Type w} {x : J → End (𝟙_ D)}

/-- **The monomials** in coordinates are a basis of the functions, for each object with a
couniversal arrow to the unit. -/
theorem HasCoordinates.exists_isColimit (h : HasCoordinates F x) {b : C} {β : F.obj b ⟶ 𝟙_ D}
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ b => F.map φ ≫ β) :
    ∃ t : Multiset J → (𝟙_ C ⟶ b), Nonempty (IsColimit (Cofan.mk b t)) ∧
      ∀ l : List J, F.map (t l) ≫ β = (Functor.Monoidal.εIso F).inv ≫ (l.map x).prod := by
  obtain ⟨b', β', t, hβ', ⟨ht⟩, hx⟩ := h
  obtain ⟨θ, hθ⟩ := (hβ b').2 β'
  obtain ⟨θ', hθ'⟩ := (hβ' b).2 β
  simp only at hθ hθ'
  refine ⟨fun M => t M ≫ θ, ⟨ht.ofIsoColimit (Cofan.ext
    { hom := θ
      inv := θ'
      hom_inv_id := (hβ' b').1 (by simp [hθ, hθ'])
      inv_hom_id := (hβ b).1 (by simp [hθ, hθ']) } fun _ => rfl)⟩, fun l => ?_⟩
  rw [← hx, Functor.map_comp, Category.assoc, hθ]

/-- Two letters can be exchanged before maps that do not depend on their order. -/
theorem insertFirst_comp_insertFirst [SymmetricCategory C] {N Z X : C} (φ ψ : 𝟙_ C ⟶ N)
    {f : N ⊗ N ⊗ Z ⟶ X} (hf : (braidFirst N Z).hom ≫ f = f) :
    insertFirst φ Z ≫ insertFirst ψ (N ⊗ Z) ≫ f = insertFirst ψ Z ≫ insertFirst φ (N ⊗ Z) ≫ f := by
  conv_rhs => rw [← hf]
  have h := whiskerLeft_insertFirst_eq φ Z
  rw [← insertFirst_naturality_assoc, h, Category.assoc]

variable {N : C}

/-- **Words** in maps from the unit to an object. -/
def unitWord (e : J → (𝟙_ C ⟶ N)) : (l : List J) → (𝟙_ C ⟶ tensorPow N l.length)
  | [] => 𝟙 _
  | j :: l => unitWord e l ≫ insertPow (e j) l.length

variable {e : J → (𝟙_ C ⟶ N)}

/-- Invariant maps do not depend on the order of the letters. -/
theorem unitWord_comp_eq_of_perm [SymmetricCategory C] {X : C} {l l' : List J} (h : l.Perm l')
    {f : ∀ m, tensorPow N m ⟶ X} (hf : ∀ m σ, (permPow N m σ).hom ≫ f m = f m) :
    unitWord e l ≫ f l.length = unitWord e l' ≫ f l'.length := by
  induction h generalizing f with
  | nil => rfl
  | cons j _ ih =>
    rw [unitWord, unitWord, Category.assoc, Category.assoc]
    refine ih (f := fun m => insertPow (e j) m ≫ f (m + 1)) fun m σ => ?_
    have h := hf (m + 1) (Equiv.Perm.decomposeFin.symm (0, σ))
    rw [permPow_decomposeFin] at h
    exact (insertFirst_naturality_assoc (e j) (permPow N m σ).hom (f (m + 1))).symm.trans
      (congrArg (insertPow (e j) m ≫ ·) h)
  | swap i j l =>
    have h := hf (l.length + 2) (Equiv.swap 0 1)
    rw [permPow_swap] at h
    rw [unitWord, unitWord, unitWord, unitWord]
    simp only [Category.assoc]
    exact congrArg (unitWord e l ≫ ·) (insertFirst_comp_insertFirst (e i) (e j) h)
  | trans _ _ h₁ h₂ => exact (h₁ hf).trans (h₂ hf)

/-- Maps from a tensor power of a finite free object are determined by their values on words. -/
theorem hom_ext_unitWord [Preadditive C] [MonoidalPreadditive C] [Finite J]
    (he : Nonempty (IsColimit (Cofan.mk N e))) {X : C} {f f' : ∀ m, tensorPow N m ⟶ X}
    (h : ∀ l : List J, unitWord e l ≫ f l.length = unitWord e l ≫ f' l.length) (m : ℕ) :
    f m = f' m := by
  obtain ⟨he⟩ := he
  have := Fintype.ofFinite J
  classical
  let π (j : J) : N ⟶ 𝟙_ C := Cofan.IsColimit.desc he fun i => if i = j then 𝟙 _ else 0
  have hπ : ∑ j, π j ≫ e j = 𝟙 N := by
    refine Cofan.IsColimit.hom_ext he _ _ fun i => ?_
    have h₁ (j : J) : (Cofan.mk N e).inj i ≫ π j ≫ e j = if i = j then e j else 0 := by
      have h₂ : (Cofan.mk N e).inj i ≫ π j = if i = j then 𝟙 _ else 0 :=
        Cofan.IsColimit.fac he _ i
      rw [← Category.assoc, h₂]
      split_ifs <;> simp
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun j _ => h₁ j]
    simp
  induction m generalizing f f' with
  | zero => exact (Category.id_comp _).symm.trans ((h []).trans (Category.id_comp _))
  | succ m ih =>
    have h₁ (j : J) := ih (f := fun m => insertPow (e j) m ≫ f (m + 1))
      (f' := fun m => insertPow (e j) m ≫ f' (m + 1)) fun l =>
        (Category.assoc _ _ _).symm.trans ((h (j :: l)).trans (Category.assoc _ _ _))
    have h₂ (j : J) : e j ▷ tensorPow N m ≫ f (m + 1) = e j ▷ tensorPow N m ≫ f' (m + 1) :=
      (cancel_epi (λ_ (tensorPow N m)).inv).1 ((Category.assoc _ _ _).symm.trans
        ((h₁ j).trans (Category.assoc _ _ _)))
    have h₃ {g : N ⊗ tensorPow N m ⟶ X} :
        g = ∑ j, π j ▷ tensorPow N m ≫ e j ▷ tensorPow N m ≫ g := by
      simp only [← comp_whiskerRight_assoc, ← Preadditive.sum_comp]
      rw [← sum_whiskerRight, hπ, id_whiskerRight, Category.id_comp]
    rw [h₃ (g := f (m + 1)), h₃ (g := f' (m + 1))]
    exact Finset.sum_congr rfl fun j _ => congrArg (π j ▷ tensorPow N m ≫ ·) (h₂ j)

/-- Products with one more factor. -/
theorem functionPower_succ (α : F.obj N ⟶ 𝟙_ D) (m : ℕ) :
    functionPower F α (m + 1) = (Functor.Monoidal.μIso F N (tensorPow N m)).inv ≫
      (α ⊗ₘ functionPower F α m) ≫ (λ_ _).hom := by
  change ((Functor.Monoidal.μIso F N (tensorPow N m)).inv ≫ F.obj N ◁ (tensorPowIso F N m).inv) ≫
    (α ⊗ₘ tensorPowMap α m) ≫ (λ_ _).hom ≫ (tensorPowUnitIso m).hom = _
  have h : α ⊗ₘ functionPower F α m = F.obj N ◁ (tensorPowIso F N m).inv ≫
      (α ⊗ₘ tensorPowMap α m) ≫ 𝟙_ D ◁ (tensorPowUnitIso m).hom := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rfl
  rw [h]
  simp

/-- The product with a linear function, on the values of that function at a letter. -/
theorem map_insertFirst_comp (φ : 𝟙_ C ⟶ N) {α : F.obj N ⟶ 𝟙_ D} {a : End (𝟙_ D)}
    (h : F.map φ ≫ α = (Functor.Monoidal.εIso F).inv ≫ a) {Z : C} (f : F.obj Z ⟶ 𝟙_ D) :
    F.map (insertFirst φ Z) ≫ (Functor.Monoidal.μIso F N Z).inv ≫ (α ⊗ₘ f) ≫ (λ_ _).hom =
      f ≫ a := by
  have h₁ : F.map (φ ▷ Z) ≫ (Functor.Monoidal.μIso F N Z).inv ≫ (α ⊗ₘ f) =
      (Functor.Monoidal.μIso F _ _).inv ≫ (((Functor.Monoidal.εIso F).inv ≫ a) ⊗ₘ f) := by
    rw [← h]
    simp [tensorHom_def]
  have h₂ : ((Functor.Monoidal.εIso F).inv ≫ a) ⊗ₘ f =
      (Functor.Monoidal.εIso F).inv ▷ F.obj Z ≫ 𝟙_ D ◁ f ≫ a ▷ 𝟙_ D := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  have h₃ : F.map (λ_ Z).inv ≫ (Functor.Monoidal.μIso F (𝟙_ C) Z).inv ≫
      (Functor.Monoidal.εIso F).inv ▷ F.obj Z = (λ_ (F.obj Z)).inv :=
    (Functor.OplaxMonoidal.left_unitality F Z).symm
  rw [insertFirst, F.map_comp, Category.assoc, reassoc_of% h₁, h₂]
  simp only [Category.assoc]
  rw [reassoc_of% h₃, ← leftUnitor_inv_naturality_assoc, unitors_equal, unitors_inv_equal]
  simp

/-- **Products of linear functions on words** are the products of their values on the letters. -/
theorem map_unitWord_comp_functionPower {α : F.obj N ⟶ 𝟙_ D}
    (hα : ∀ j, F.map (e j) ≫ α = (Functor.Monoidal.εIso F).inv ≫ x j) (l : List J) :
    F.map (unitWord e l) ≫ functionPower F α l.length =
      (Functor.Monoidal.εIso F).inv ≫ (l.map x).prod := by
  induction l with
  | nil =>
    simp [unitWord, functionPower, tensorPowIso, tensorPowMap, tensorPowUnitIso, End.one_def]
  | cons j l ih =>
    have h : F.map (insertPow (e j) l.length) ≫ functionPower F α (l.length + 1) =
        functionPower F α l.length ≫ x j := by
      rw [functionPower_succ]
      exact map_insertFirst_comp _ (hα j) _
    rw [List.map_cons, List.prod_cons, End.mul_def, ← Category.assoc, ← ih, Category.assoc, ← h,
      unitWord, F.map_comp, Category.assoc]
    rfl

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {D : Type u'}
  [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] {F : C ⥤ D} [F.Braided] {N b : C}
  {α : F.obj N ⟶ 𝟙_ D} {β : F.obj b ⟶ 𝟙_ D}

variable (α) in
/-- Products of linear functions as invariant maps to the functions. -/
theorem exists_lift_functionPower (hβ : ∀ N, Function.Bijective fun φ : N ⟶ b => F.map φ ≫ β) :
    ∃ w : ∀ m, tensorPow N m ⟶ b, (∀ m, F.map (w m) ≫ β = functionPower F α m) ∧
      ∀ m σ, (permPow N m σ).hom ≫ w m = w m := by
  choose w hw using fun m => (hβ _).2 (functionPower F α m)
  simp only at hw
  refine ⟨w, hw, fun m σ => (hβ _).1 ?_⟩
  simp only
  rw [F.map_comp, Category.assoc, hw, map_permPow_comp_functionPower]

/-- **Polynomials are the symmetric algebra** of a free object. -/
theorem HasCoordinates.isSymmetricAlgebra [Preadditive C] [MonoidalPreadditive C] {J : Type w}
    [Finite J] {x : J → End (𝟙_ D)} (h : HasCoordinates F x) {e : J → (𝟙_ C ⟶ N)}
    (he : Nonempty (IsColimit (Cofan.mk N e)))
    (hα : ∀ j, F.map (e j) ≫ α = (Functor.Monoidal.εIso F).inv ≫ x j)
    (hβ : ∀ N, Function.Bijective fun φ : N ⟶ b => F.map φ ≫ β) : IsSymmetricAlgebra F α β := by
  obtain ⟨t, ⟨ht⟩, hx⟩ := h.exists_isColimit hβ
  obtain ⟨w, hw, hinv⟩ := exists_lift_functionPower α hβ
  have hwt (l : List J) : unitWord e l ≫ w l.length = t l := (hβ _).1 (by
    simp only
    rw [F.map_comp, Category.assoc, hw, map_unitWord_comp_functionPower hα, hx])
  refine ⟨w, hw, hinv, fun X f hf => ?_⟩
  let φ : b ⟶ X := Cofan.IsColimit.desc ht fun M => unitWord e M.toList ≫ f M.toList.length
  have hφ (l : List J) : t l ≫ φ = unitWord e l ≫ f l.length :=
    (Cofan.IsColimit.fac ht _ _).trans
      (unitWord_comp_eq_of_perm (Multiset.coe_eq_coe.1 (Multiset.coe_toList _)) hf)
  refine ⟨φ, hom_ext_unitWord he (f := fun m => w m ≫ φ) fun l => ?_, fun ψ hψ => ?_⟩
  · rw [← Category.assoc, hwt, hφ]
  · refine Cofan.IsColimit.hom_ext ht _ _ fun M => ?_
    obtain ⟨l, rfl⟩ := Quot.exists_rep M
    refine Eq.trans ?_ (hφ l).symm
    rw [← hψ, ← Category.assoc, hwt]
    rfl

end MainEquivalence

end
