/-
Actions of monoids in monoidal bicategories.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidAction
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidalAxioms
import Canon.Lemmas.StatementNotions.Trifunctor.SetHomomorphism

/-!
# Actions of monoids in monoidal bicategories

A monoidal bicategory `M` is a tricategory with one object, and an action of a monoid on this object
is a monoidal homomorphism from the monoid to `M`.

* `StatementNotions.actionData`: the data of an action that are given by those of a homomorphism.
* `StatementNotions.exists_monoidAction_iff`: an action with given values exists precisely if there is
  a monoidal homomorphism with these values.
-/

universe w v u u₀ t

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {X : Type t} {S : Submonoid (Function.End X)}
  {M : MonoidalBicategory B} {ι : Type u₀} (p : (indiscreteTricategory ι M).Obj) {f : S → B}

section Data

variable
  (χ : Bicategory.Equivalence (((ofFun f).prod (ofFun f)).comp M.tensor)
    ((monoidBicategory S).tensor.comp (ofFun f)))
  (i : Bicategory.Equivalence M.tensorUnit.unit (f 1))
  (ω : ∀ x y z, TensorComparison.AssocCell χ.hom x y z)
  (γ : ∀ x, TensorComparison.LeftUnitCell (U := (monoidBicategory S).tensorUnit)
    (U' := M.tensorUnit) χ.hom i.hom x)
  (δ : ∀ x, TensorComparison.RightUnitCell (U := (monoidBicategory S).tensorUnit)
    (U' := M.tensorUnit) χ.hom i.hom x)

/-- The data of an action that are given by those of a monoidal homomorphism. -/
def actionData : MonoidActionData S p where
  F := f
  χ {g h q} e := by
    subst e
    exact χ.appEquivalence (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)
  ι e := by
    subst e
    exact i
  ω {g h k _ _ _} e₁ e₂ e₃ e₄ := by
    subst e₁ e₂ e₃
    exact ωOf χ.hom p ω g h k
  γ {_ g} e e₁ := by
    subst e
    exact γOf χ.hom p i.hom γ g
  δ {_ g} e e₁ := by
    subst e
    exact δOf χ.hom p i.hom δ g

theorem hta1_iff_actionData :
    TensorComparison.HTA1 χ.hom ω (monoidBicategory S).pentagonator M.pentagonator ↔
      ∀ {g h k l gh hk kl ghk hkl q : S} (e₁ : g * h = gh) (e₂ : h * k = hk) (e₃ : k * l = kl)
        (e₄ : gh * k = ghk) (e₅ : g * hk = ghk) (e₆ : hk * l = hkl) (e₇ : h * kl = hkl)
        (e₈ : ghk * l = q) (e₉ : gh * kl = q) (e₁₀ : g * hkl = q),
        Trifunctor.hta1Left ((actionData p χ i ω γ δ).ω e₁ e₄ e₂ e₅)
            ((actionData p χ i ω γ δ).ω e₅ e₈ e₆ e₁₀) ((actionData p χ i ω γ δ).ω e₂ e₆ e₃ e₇) =
          Trifunctor.hta1Right ((actionData p χ i ω γ δ).ω e₁ e₉ e₇ e₁₀)
            ((actionData p χ i ω γ δ).ω e₄ e₈ e₃ e₉) (Iso.refl (𝟙 (f q))) := by
  refine (hta1_iff_tensorComparison χ.hom p ω).trans
    ⟨fun H g h k l _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ => ?_,
      fun H g h k l => H rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  subst e₁ e₂ e₃ e₄ e₆ e₈
  exact H g h k l

theorem hta2_iff_actionData :
    TensorComparison.HTA2 χ.hom i.hom ω γ δ (monoidBicategory S).twoUnitors M.twoUnitors ↔
      ∀ {g h j q : S} (e : j = 1) (e₁ : g * j = g) (e₂ : j * h = h) (e₃ : g * h = q),
        Trifunctor.hta2Left ((actionData p χ i ω γ δ).χ e₃).hom ((actionData p χ i ω γ δ).γ e e₂) =
          Trifunctor.hta2Right ((actionData p χ i ω γ δ).ω e₁ e₃ e₂ e₃)
            ((actionData p χ i ω γ δ).δ e e₁) (Iso.refl (𝟙 (f q))) := by
  refine (hta2_iff_tensorComparison χ.hom p i.hom ω γ δ).trans
    ⟨fun H g h j q e e₁ e₂ e₃ => ?_, fun H g h => H rfl (mul_one g) (one_mul h) rfl⟩
  subst e e₃
  exact H g h

end Data

theorem exists_monoidAction_of_homomorphism {H : MonoidalHomomorphism (monoidBicategory S) M}
    (h : H.toPseudofunctor = ofFun f) : ∃ a : MonoidAction S p, a.F = f := by
  obtain ⟨F, χ, i, ω, _, γ, _, δ, _, h₁, h₂⟩ := H
  obtain rfl : F = ofFun f := h
  exact ⟨{ actionData p χ i ω γ δ with
    hta1 := (hta1_iff_actionData p χ i ω γ δ).1 h₁
    hta2 := (hta2_iff_actionData p χ i ω γ δ).1 h₂ }, rfl⟩

theorem exists_homomorphism_of_monoidAction (a : MonoidAction S p) (ha : a.F = f) :
    ∃ H : MonoidalHomomorphism (monoidBicategory S) M, H.toPseudofunctor = ofFun f := by
  subst ha
  let f : S → B := a.F
  let χ : Bicategory.Equivalence (((ofFun f).prod (ofFun f)).comp M.tensor)
      ((monoidBicategory S).tensor.comp (ofFun f)) :=
    equivalenceOfSet fun x => a.χ (rfl : x.1.as.as * x.2.as.as = _)
  let i : Bicategory.Equivalence M.tensorUnit.unit (f 1) := a.ι rfl
  let ω₀ (g h k : S) : M.assocApp (f g) (f h) (f k) ≫ M.tensorHom (𝟙 (f g)) (χOf χ.hom h k) ≫
      χOf χ.hom g (h * k) ≅ M.tensorHom (χOf χ.hom g h) (𝟙 (f k)) ≫ χOf χ.hom (g * h) k :=
    a.ω rfl rfl rfl rfl
  let γ₀ (g : S) : M.tensorHom i.hom (𝟙 (f g)) ≫ χOf χ.hom 1 g ≅ M.tensorUnit.lApp (f g) :=
    a.γ rfl (one_mul g)
  let δ₀ (g : S) : M.tensorHom (𝟙 (f g)) i.hom ≫ χOf χ.hom g 1 ≅ M.tensorUnit.rApp (f g) :=
    a.δ rfl (mul_one g)
  let ω (x y z : LocallyDiscrete (Discrete S)) : TensorComparison.AssocCell χ.hom x y z :=
    whiskerLeftIso _ (ρ_ _) ≪≫ (ω₀ x.as.as y.as.as z.as.as).symm
  let γ (x : LocallyDiscrete (Discrete S)) : TensorComparison.LeftUnitCell
      (U := (monoidBicategory S).tensorUnit) (U' := M.tensorUnit) χ.hom i.hom x :=
    (γ₀ x.as.as).symm ≪≫ (whiskerLeftIso _ (ρ_ _)).symm
  let δ (x : LocallyDiscrete (Discrete S)) : TensorComparison.RightUnitCell
      (U := (monoidBicategory S).tensorUnit) (U' := M.tensorUnit) χ.hom i.hom x :=
    whiskerLeftIso _ (ρ_ _) ≪≫ δ₀ x.as.as
  have hω (g h k : S) : ωOf χ.hom p ω g h k = ω₀ g h k :=
    Iso.ext ((Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _)))
  have hγ (g : S) : γOf χ.hom p i.hom γ g = γ₀ g := Iso.symm_self_id_assoc _ (γ₀ g)
  have hδ (g : S) : δOf χ.hom p i.hom δ g = δ₀ g := Iso.symm_self_id_assoc _ (δ₀ g)
  exact ⟨{
    toPseudofunctor := ofFun f
    χ := χ
    ι := i
    ω := ω
    ω_naturality := assocCellNatural χ.hom ω
    γ := γ
    γ_naturality := leftUnitCellNatural (U := (monoidBicategory S).tensorUnit) χ.hom i.hom γ
    δ := δ
    δ_naturality := rightUnitCellNatural (U := (monoidBicategory S).tensorUnit) χ.hom i.hom δ
    hta1 := (hta1_iff_tensorComparison χ.hom p ω).2 fun g h k l => by
      simp only [hω]
      exact a.hta1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hta2 := (hta2_iff_tensorComparison χ.hom p i.hom ω γ δ).2 fun g h => by
      rw [hω, hγ, hδ]
      exact a.hta2 rfl rfl rfl rfl }, rfl⟩

theorem exists_monoidAction_iff : (∃ a : MonoidAction S p, a.F = f) ↔
    ∃ H : MonoidalHomomorphism (monoidBicategory S) M, H.toPseudofunctor = ofFun f :=
  ⟨fun ⟨a, ha⟩ => exists_homomorphism_of_monoidAction p a ha,
    fun ⟨_, h⟩ => exists_monoidAction_of_homomorphism p h⟩

end StatementNotions
