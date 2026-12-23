/-
The axioms of a trifunctor from a monoid to a monoidal bicategory.
-/
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.StatementNotions.Trifunctor.OfFun
import Canon.Lemmas.StatementNotions.Trifunctor.Pastings
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# The axioms of a trifunctor, for monoidal homomorphisms

A monoid is a monoidal bicategory with identities only. A monoidal homomorphism from it to a
monoidal bicategory `M` has constraint cells `ω`, `γ` and `δ`; with `M` as a tricategory these are
constraint cells of a trifunctor, up to identities.

* `StatementNotions.monoidBicategory`: a monoid of functions as a monoidal bicategory.
* `StatementNotions.ωOf`, `StatementNotions.γOf`, `StatementNotions.δOf`: the constraint cells.
* `StatementNotions.hta1_iff_tensorComparison`, `StatementNotions.hta2_iff_tensorComparison`: the axioms
  (HTA1) and (HTA2) of a monoidal homomorphism are those of a trifunctor.
-/

universe u v w u₀ t

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {X : Type t}

/-- The mate of a right unit cell, with the right unitors around it in two places. -/
theorem mate_eq {a b c : B} {r' : a ⟶ b} {r : b ⟶ a} {y : b ⟶ c} {z : c ⟶ a} (e : r' ≫ r ≅ 𝟙 a)
    (δ : y ≫ z ≫ 𝟙 a ≅ r) {t : 𝟙 a ≫ 𝟙 a ≅ 𝟙 a} (ht : t = λ_ (𝟙 a)) :
    e.symm ≪≫ whiskerLeftIso r' ((whiskerLeftIso y (ρ_ z)).symm ≪≫ δ).symm =
      (λ_ _).symm ≪≫ whiskerRightIso e.symm (𝟙 a) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso r' (whiskerRightIso δ.symm (𝟙 a) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso y (α_ _ _ _ ≪≫ whiskerLeftIso z t ≪≫ ρ_ z)) := by
  subst ht
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv]
  bicategory

/-- A monoid of functions, as a monoidal bicategory. -/
abbrev monoidBicategory (S : Submonoid (Function.End X)) :
    MonoidalBicategory (LocallyDiscrete (Discrete S)) :=
  LocallyDiscrete.monoidalBicategory (Discrete S)

variable {S : Submonoid (Function.End X)} {M : MonoidalBicategory B} {f : S → B}
  (χ : ((ofFun f).prod (ofFun f)).comp M.tensor ⟶ (monoidBicategory S).tensor.comp (ofFun f))
  {ι : Type u₀} (p : (indiscreteTricategory ι M).Obj)

/-- The component of `χ` at two elements of the monoid. -/
abbrev χOf (g h : S) : M.tensorObj (f g) (f h) ⟶ f (g * h) :=
  χ.app (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)

/-- An associativity cell of a monoidal homomorphism, as one of a trifunctor. -/
def ωOf (ω : ∀ a b c, TensorComparison.AssocCell χ a b c) (g h k : S) :
    Trifunctor.AssocCell (a := p) (b := p) (c := p) (d := p) (χOf χ g h) (χOf χ (g * h) k)
      (χOf χ h k) (χOf χ g (h * k)) :=
  ((ω ⟨⟨g⟩⟩ ⟨⟨h⟩⟩ ⟨⟨k⟩⟩).symm ≪≫ whiskerLeftIso _ (ρ_ (χOf χ (g * h) k)) :)

/-- The naturality cell of `χ` at an identity is that of the unit of the tensor product. -/
theorem naturality_id_inv (g h : S) :
    (show χOf χ g h ≫ 𝟙 _ ⟶ M.tensorHom (𝟙 (f g)) (𝟙 (f h)) ≫ χOf χ g h from
      (χ.naturality (𝟙 (⟨⟨g⟩⟩, ⟨⟨h⟩⟩))).inv ≫
        (M.tensorHomIso (Iso.refl (𝟙 (f g))) (Iso.refl (𝟙 (f h)))).hom ▷ χOf χ g h) =
      (ρ_ (χOf χ g h)).hom ≫ (λ_ (χOf χ g h)).inv ≫
        (M.tensorIdIso (f g) (f h)).inv ▷ χOf χ g h := by
  have h₀ : (M.tensorHomIso (Iso.refl (𝟙 (f g))) (Iso.refl (𝟙 (f h)))).hom = 𝟙 _ :=
    M.tensor.map₂_id _
  have h₁ : (((monoidBicategory S).tensor.comp (ofFun f)).mapId (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)).hom = 𝟙 _ :=
    Category.id_comp _
  have h₂ : ((((ofFun f).prod (ofFun f)).comp M.tensor).mapId (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)).hom =
      (M.tensorIdIso (f g) (f h)).hom :=
    (congrArg (· ≫ _) (M.tensor.map₂_id _)).trans (Category.id_comp _)
  have h₃ := χ.naturality_id (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)
  erw [h₁, h₂, Bicategory.whiskerLeft_id, Category.comp_id] at h₃
  have h₄ : χ.naturality (𝟙 (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)) =
      (show M.tensorHom (𝟙 (f g)) (𝟙 (f h)) ≫ χOf χ g h ≅ χOf χ g h ≫ 𝟙 (f (g * h)) from
        whiskerRightIso (M.tensorIdIso (f g) (f h)) (χOf χ g h) ≪≫ λ_ _ ≪≫
          (ρ_ (χOf χ g h)).symm) := Iso.ext h₃
  rw [h₀, Bicategory.id_whiskerRight]
  exact (Category.comp_id _).trans ((congrArg Iso.inv h₄).trans (Category.assoc _ _ _))

theorem hta1Left_eq_hta1Right_iff (ω : ∀ a b c, TensorComparison.AssocCell χ a b c) (a b c d : S) :
    TensorComparison.hta1Left χ ω M.pentagonator ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ =
        TensorComparison.hta1Right χ ω (monoidBicategory S).pentagonator ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ ↔
      Trifunctor.hta1Left (ωOf χ p ω a b c) (ωOf χ p ω a (b * c) d) (ωOf χ p ω b c d) =
        Trifunctor.hta1Right (ωOf χ p ω a b (c * d)) (ωOf χ p ω (a * b) c d)
          (Iso.refl (𝟙 (f (a * b * c * d)))) := by
  let w (x y z : S) : M.assocApp (f x) (f y) (f z) ≫ M.tensorHom (𝟙 (f x)) (χOf χ y z) ≫
      χOf χ x (y * z) ≅ M.tensorHom (χOf χ x y) (𝟙 (f z)) ≫ χOf χ (x * y) z := ωOf χ p ω x y z
  have h₁ (x y z : S) : w x y z ≪≫ (whiskerLeftIso _ (ρ_ (χOf χ (x * y) z))).symm =
      TensorComparison.ωFig χ ω ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ :=
    Iso.ext ((Category.assoc _ _ _).trans
      ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _)))
  refine Iff.trans (Eq.congr ?_ ?_) ((assocImageLeft_eq_iff M (w a b c) (w a b (c * d))
    (w a (b * c) d) (w (a * b) c d) (w b c d)).trans (hta1_iff M p _ _ _ _ _).symm)
  · rw [h₁, h₁, h₁, ← naturality_id_inv, ← naturality_id_inv]
    rfl
  · have h₀ (x : LocallyDiscrete (Discrete S)) : ((ofFun f).mapComp₃ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫
        (ofFun f).map₂ (λ_ (𝟙 x ≫ 𝟙 x)).hom ≫ ((ofFun f).mapComp (𝟙 x) (𝟙 x)).hom =
          (λ_ (𝟙 (f x.as.as) ≫ 𝟙 (f x.as.as))).hom := by
      change (𝟙 (f x.as.as) ◁ (λ_ (𝟙 (f x.as.as))).hom ≫ (λ_ (𝟙 (f x.as.as))).hom) ≫ 𝟙 _ ≫
        (λ_ (𝟙 (f x.as.as))).inv = _
      bicategory
    have h₂ := congr (congr (congrArg (assocImageRight M (x₁ := f a) (x₂ := f b) (x₃ := f c)
      (x₄ := f d) (χ₀₁₂ := χOf χ a b) (χ₀₁₄ := χOf χ a (b * c * d)) (χ₀₂₃ := χOf χ (a * b) c)
      (χ₀₂₄ := χOf χ (a * b) (c * d)) (χ₀₃₄ := χOf χ (a * b * c) d) (χ₁₂₄ := χOf χ b (c * d))
      (χ₂₃₄ := χOf χ c d)) (h₀ ⟨⟨a * b * c * d⟩⟩)) (h₁ a b (c * d)).symm) (h₁ (a * b) c d).symm
    exact h₂

theorem hta1_iff_tensorComparison (ω : ∀ a b c, TensorComparison.AssocCell χ a b c) :
    TensorComparison.HTA1 χ ω (monoidBicategory S).pentagonator M.pentagonator ↔
      ∀ a b c d : S,
        Trifunctor.hta1Left (ωOf χ p ω a b c) (ωOf χ p ω a (b * c) d) (ωOf χ p ω b c d) =
          Trifunctor.hta1Right (ωOf χ p ω a b (c * d)) (ωOf χ p ω (a * b) c d)
            (Iso.refl (𝟙 (f (a * b * c * d)))) :=
  ⟨fun h a b c d => (hta1Left_eq_hta1Right_iff χ p ω a b c d).1 (h ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩),
    fun h ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ => (hta1Left_eq_hta1Right_iff χ p ω a b c d).2 (h a b c d)⟩

variable (i : M.tensorUnit.unit ⟶ f 1)

/-- A left unit cell of a monoidal homomorphism, as one of a trifunctor. -/
def γOf (γ : ∀ a, TensorComparison.LeftUnitCell (U := (monoidBicategory S).tensorUnit)
      (U' := M.tensorUnit) χ i a) (g : S) :
    Trifunctor.LeftCell (a := p) (b := p) i (χOf χ 1 g) :=
  ((whiskerLeftIso _ (ρ_ (χOf χ 1 g))).symm ≪≫ (γ ⟨⟨g⟩⟩).symm :)

/-- A right unit cell of a monoidal homomorphism, as one of a trifunctor. -/
def δOf (δ : ∀ a, TensorComparison.RightUnitCell (U := (monoidBicategory S).tensorUnit)
      (U' := M.tensorUnit) χ i a) (g : S) :
    Trifunctor.RightCell (a := p) (b := p) i (χOf χ g 1) :=
  ((whiskerLeftIso _ (ρ_ (χOf χ g 1))).symm ≪≫ δ ⟨⟨g⟩⟩ :)

theorem hta2Left_eq_hta2Right_iff (ω : ∀ a b c, TensorComparison.AssocCell χ a b c)
    (γ : ∀ a, TensorComparison.LeftUnitCell (U := (monoidBicategory S).tensorUnit)
      (U' := M.tensorUnit) χ i a)
    (δ : ∀ a, TensorComparison.RightUnitCell (U := (monoidBicategory S).tensorUnit)
      (U' := M.tensorUnit) χ i a) (a b : S) :
    TensorComparison.hta2Left χ i ω γ δ M.twoUnitors ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ =
        TensorComparison.hta2Right χ (monoidBicategory S).twoUnitors ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ↔
      Trifunctor.hta2Left (χOf χ a b) (γOf χ p i γ b) =
        Trifunctor.hta2Right (ωOf χ p ω a 1 b) (δOf χ p i δ a) (Iso.refl (𝟙 (f (a * b)))) := by
  let w : M.assocApp (f a) (f 1) (f b) ≫ M.tensorHom (𝟙 (f a)) (χOf χ 1 b) ≫ χOf χ a b ≅
      M.tensorHom (χOf χ a 1) (𝟙 (f b)) ≫ χOf χ a b := ωOf χ p ω a 1 b
  let g : M.tensorHom i (𝟙 (f b)) ≫ χOf χ 1 b ≅ M.tensorUnit.lApp (f b) := γOf χ p i γ b
  let d : M.tensorHom (𝟙 (f a)) i ≫ χOf χ a 1 ≅ M.tensorUnit.rApp (f a) := δOf χ p i δ a
  have h₁ : w ≪≫ (whiskerLeftIso _ (ρ_ (χOf χ a b))).symm =
      TensorComparison.ωFig χ ω ⟨⟨a⟩⟩ ⟨⟨1⟩⟩ ⟨⟨b⟩⟩ :=
    Iso.ext ((Category.assoc _ _ _).trans
      ((congrArg _ (Iso.hom_inv_id _)).trans (Category.comp_id _)))
  have h₂ : whiskerLeftIso _ (ρ_ (χOf χ 1 b)) ≪≫ g = TensorComparison.γFig
      (U := (monoidBicategory S).tensorUnit) (U' := M.tensorUnit) χ i γ ⟨⟨b⟩⟩ :=
    Iso.ext (Iso.hom_inv_id_assoc _ _)
  have h₃ : (M.tensorUnit.rCounitIso (f a)).symm ≪≫ whiskerLeftIso _ d.symm =
      TensorComparison.δFig (U := (monoidBicategory S).tensorUnit) (U' := M.tensorUnit)
        χ i δ ⟨⟨a⟩⟩ :=
    mate_eq (M.tensorUnit.rCounitIso (f a)) (δ ⟨⟨a⟩⟩)
      (Iso.ext ((congrArg _ (Category.comp_id _)).trans (Category.comp_id (λ_ (𝟙 (f a))).hom)))
  refine Iff.trans (Eq.congr ?_ ?_)
    ((unitImageLeft_eq_iff M w g d).trans (hta2_iff M p _ _ _).symm)
  · rw [h₁, h₂, h₃, ← naturality_id_inv]
    rfl
  · have h₀ (x : LocallyDiscrete (Discrete S)) : ((ofFun f).mapComp₃ (𝟙 x) (𝟙 x) (𝟙 x)).inv ≫
        (ofFun f).map₂ ((λ_ (𝟙 x ≫ 𝟙 x)).hom ≫ (λ_ (𝟙 x)).hom) ≫ ((ofFun f).mapId x).hom =
          (λ_ (𝟙 (f x.as.as) ≫ 𝟙 (f x.as.as))).hom ≫ (λ_ (𝟙 (f x.as.as))).hom := by
      change (𝟙 (f x.as.as) ◁ (λ_ (𝟙 (f x.as.as))).hom ≫ (λ_ (𝟙 (f x.as.as))).hom) ≫ 𝟙 _ ≫
        𝟙 _ = _
      bicategory
    exact congrArg (unitImageRight M (χOf χ a b)) (h₀ ⟨⟨a * b⟩⟩)

theorem hta2_iff_tensorComparison (ω : ∀ a b c, TensorComparison.AssocCell χ a b c)
    (γ : ∀ a, @TensorComparison.LeftUnitCell _ _ _ _ _ _ _ χ (monoidBicategory S).tensorUnit
      M.tensorUnit i a)
    (δ : ∀ a, @TensorComparison.RightUnitCell _ _ _ _ _ _ _ χ (monoidBicategory S).tensorUnit
      M.tensorUnit i a) :
    TensorComparison.HTA2 χ i ω γ δ (monoidBicategory S).twoUnitors M.twoUnitors ↔
      ∀ a b : S, Trifunctor.hta2Left (χOf χ a b) (γOf χ p i γ b) =
        Trifunctor.hta2Right (ωOf χ p ω a 1 b) (δOf χ p i δ a) (Iso.refl (𝟙 (f (a * b)))) :=
  ⟨fun h a b => (hta2Left_eq_hta2Right_iff χ p i ω γ δ a b).1 (h ⟨⟨a⟩⟩ ⟨⟨b⟩⟩),
    fun h ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ => (hta2Left_eq_hta2Right_iff χ p i ω γ δ a b).2 (h a b)⟩

end StatementNotions
