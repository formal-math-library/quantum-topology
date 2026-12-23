/-
A balanced functor from a functor of two variables whose values on generators carry a
balancing.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.RexDense
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.Lemmas.TensorCat.LineatorGenerators

/-!
# Balanced functors from balancings on generators

Let `W` be a linear monoidal category acting on `M` from the right and on `N` from the left,
and let `U : X ⥤ W`, `V : Y ⥤ M`, `V' : Y' ⥤ N` be dense functors from categories without
linear structure, with `U` monoidal and `V`, `V'` commuting with actions of `X` through `U`.
A functor `F : M × N → L`, right exact linear in each variable, whose values
`F (V y, V' y')` on generators are identified with those of a functor `Φ` with a balancing
over `X`, is a `W`-balanced functor whose restriction to generators is `Φ`.

* `TensorCat.PreBalancing W F`: isomorphisms `F (m ⊙ᵣ w, n) ≅ F (m, w ⊙ₗ n)` natural in the
  three variables, with no coherence asked.
* `TensorCat.PreBalancing.pentagon_of_generators`,
  `TensorCat.PreBalancing.triangle_of_generators`: the pentagon and the triangle of a
  balanced functor hold for all objects as soon as they hold at the objects `V y`, `U x`,
  `V' y'`.
* `TensorCat.BalancedData.transport`, `TensorCat.BalancedData.generatorIso`: the balancing
  of `Φ` carried to the values of `F` at the generators.
* `TensorCat.BalancedData.exists_balancedFunctor`,
  `TensorCat.BalancedData.exists_balancedFunctor_functor_eq`: the balanced functor, with
  underlying functor `F`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section PreBalancing

variable {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {M : Type u} [Category.{v} M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L]

/-- A functor of two variables, evaluated at an object of the second variable, takes a
commutative square of the first variable to a commutative square. -/
private theorem map_app_comm (F : M ⥤ N ⥤ L) {m₁ m₂ m₃ m₄ : M} {a : m₁ ⟶ m₂} {b : m₂ ⟶ m₄}
    {c : m₁ ⟶ m₃} {d : m₃ ⟶ m₄} (h : a ≫ b = c ≫ d) (n : N) :
    (F.map a).app n ≫ (F.map b).app n = (F.map c).app n ≫ (F.map d).app n := by
  rw [← NatTrans.comp_app, ← F.map_comp, h, F.map_comp, NatTrans.comp_app]

variable (W) in
/-- A family of isomorphisms `F (m ⊙ᵣ w, n) ≅ F (m, w ⊙ₗ n)` for a functor of two variables
`F`, natural in each of the three variables. Nothing is asked about the pentagon and the
triangle of a balanced functor. -/
structure PreBalancing (F : M ⥤ N ⥤ L) where
  /-- The isomorphism `F (m ⊙ᵣ w, n) ≅ F (m, w ⊙ₗ n)`. -/
  iso (m : M) (w : W) (n : N) : (F.obj (m ⊙ᵣ w)).obj n ≅ (F.obj m).obj (w ⊙ₗ n)
  /-- The isomorphisms are natural in the object of `M`. -/
  naturality₁ {m m' : M} (φ : m ⟶ m') (w : W) (n : N) :
    (F.map (φ ⊵ᵣ w)).app n ≫ (iso m' w n).hom = (iso m w n).hom ≫ (F.map φ).app (w ⊙ₗ n)
  /-- The isomorphisms are natural in the object of `W`. -/
  naturality₂ (m : M) {w w' : W} (ψ : w ⟶ w') (n : N) :
    (F.map (m ⊴ᵣ ψ)).app n ≫ (iso m w' n).hom = (iso m w n).hom ≫ (F.obj m).map (ψ ⊵ₗ n)
  /-- The isomorphisms are natural in the object of `N`. -/
  naturality₃ (m : M) (w : W) {n n' : N} (h : n ⟶ n') :
    (F.obj (m ⊙ᵣ w)).map h ≫ (iso m w n').hom = (iso m w n).hom ≫ (F.obj m).map (w ⊴ₗ h)

namespace PreBalancing

attribute [reassoc] naturality₁ naturality₂ naturality₃

variable {F : M ⥤ N ⥤ L} (b : PreBalancing W F)

/-- The isomorphisms are natural in the three variables at once, in the form asked of the
balancing of a balanced functor. -/
theorem naturality {m m' : M} {w w' : W} {n n' : N} (φ : m ⟶ m') (ψ : w ⟶ w') (h : n ⟶ n') :
    (F.map (φ ⊙ᵣₘ ψ)).app n ≫ (F.obj (m' ⊙ᵣ w')).map h ≫ (b.iso m' w' n').hom =
      (b.iso m w n).hom ≫ (F.map φ).app (w ⊙ₗ n) ≫ (F.obj m').map (ψ ⊙ₗₘ h) := by
  rw [MonoidalRightAction.actionHom_def, F.map_comp, NatTrans.comp_app, Category.assoc,
    b.naturality₃, b.naturality₂_assoc, b.naturality₁_assoc, MonoidalLeftAction.actionHom_def,
    Functor.map_comp]

/-- The first side of the pentagon of a balanced functor, from `F ((m ⊙ᵣ w) ⊙ᵣ w', n)`:
move `w'`, then `w`. -/
def pentagonLeft (m : M) (w w' : W) (n : N) :
    (F.obj ((m ⊙ᵣ w) ⊙ᵣ w')).obj n ⟶ (F.obj m).obj (w ⊙ₗ w' ⊙ₗ n) :=
  (b.iso (m ⊙ᵣ w) w' n).hom ≫ (b.iso m w (w' ⊙ₗ n)).hom

/-- The second side of the pentagon of a balanced functor, from `F ((m ⊙ᵣ w) ⊙ᵣ w', n)`:
move `w ⊗ w'` at once, between the associators of the two actions. -/
def pentagonRight (m : M) (w w' : W) (n : N) :
    (F.obj ((m ⊙ᵣ w) ⊙ᵣ w')).obj n ⟶ (F.obj m).obj (w ⊙ₗ w' ⊙ₗ n) :=
  (F.map (αᵣ m w w').inv).app n ≫ (b.iso m (w ⊗ w') n).hom ≫ (F.obj m).map (αₗ w w' n).hom

/-- The first side of the pentagon is natural in the object of `M`. -/
theorem pentagonLeft_naturality₁ {m m' : M} (φ : m ⟶ m') (w w' : W) (n : N) :
    (F.map ((φ ⊵ᵣ w) ⊵ᵣ w')).app n ≫ b.pentagonLeft m' w w' n =
      b.pentagonLeft m w w' n ≫ (F.map φ).app (w ⊙ₗ w' ⊙ₗ n) := by
  unfold pentagonLeft
  rw [b.naturality₁_assoc, b.naturality₁, Category.assoc]

/-- The first side of the pentagon is natural in the first object of `W`. -/
theorem pentagonLeft_naturality₂ (m : M) {w w₁ : W} (ψ : w ⟶ w₁) (w' : W) (n : N) :
    (F.map ((m ⊴ᵣ ψ) ⊵ᵣ w')).app n ≫ b.pentagonLeft m w₁ w' n =
      b.pentagonLeft m w w' n ≫ (F.obj m).map (ψ ⊵ₗ (w' ⊙ₗ n)) := by
  unfold pentagonLeft
  rw [b.naturality₁_assoc, b.naturality₂, Category.assoc]

/-- The first side of the pentagon is natural in the second object of `W`. -/
theorem pentagonLeft_naturality₃ (m : M) (w : W) {w' w₁' : W} (ψ : w' ⟶ w₁') (n : N) :
    (F.map ((m ⊙ᵣ w) ⊴ᵣ ψ)).app n ≫ b.pentagonLeft m w w₁' n =
      b.pentagonLeft m w w' n ≫ (F.obj m).map (w ⊴ₗ (ψ ⊵ₗ n)) := by
  unfold pentagonLeft
  rw [b.naturality₂_assoc, b.naturality₃, Category.assoc]

/-- The first side of the pentagon is natural in the object of `N`. -/
theorem pentagonLeft_naturality₄ (m : M) (w w' : W) {n n' : N} (h : n ⟶ n') :
    (F.obj ((m ⊙ᵣ w) ⊙ᵣ w')).map h ≫ b.pentagonLeft m w w' n' =
      b.pentagonLeft m w w' n ≫ (F.obj m).map (w ⊴ₗ (w' ⊴ₗ h)) := by
  unfold pentagonLeft
  rw [b.naturality₃_assoc, b.naturality₃, Category.assoc]

/-- The second side of the pentagon is natural in the object of `M`. -/
theorem pentagonRight_naturality₁ {m m' : M} (φ : m ⟶ m') (w w' : W) (n : N) :
    (F.map ((φ ⊵ᵣ w) ⊵ᵣ w')).app n ≫ b.pentagonRight m' w w' n =
      b.pentagonRight m w w' n ≫ (F.map φ).app (w ⊙ₗ w' ⊙ₗ n) := by
  unfold pentagonRight
  have h1 := map_app_comm F (show (φ ⊵ᵣ w) ⊵ᵣ w' ≫ (αᵣ m' w w').inv =
      (αᵣ m w w').inv ≫ φ ⊵ᵣ (w ⊗ w') by
    rw [MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]) n
  rw [reassoc_of% h1, b.naturality₁_assoc, ← (F.map φ).naturality]
  simp only [Category.assoc]

/-- The second side of the pentagon is natural in the first object of `W`. -/
theorem pentagonRight_naturality₂ (m : M) {w w₁ : W} (ψ : w ⟶ w₁) (w' : W) (n : N) :
    (F.map ((m ⊴ᵣ ψ) ⊵ᵣ w')).app n ≫ b.pentagonRight m w₁ w' n =
      b.pentagonRight m w w' n ≫ (F.obj m).map (ψ ⊵ₗ (w' ⊙ₗ n)) := by
  unfold pentagonRight
  have h1 := map_app_comm F (show (m ⊴ᵣ ψ) ⊵ᵣ w' ≫ (αᵣ m w₁ w').inv =
      (αᵣ m w w').inv ≫ m ⊴ᵣ (ψ ▷ w') by
    rw [MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]) n
  have h2 : (ψ ▷ w') ⊵ₗ n ≫ (αₗ w₁ w' n).hom = (αₗ w w' n).hom ≫ ψ ⊵ₗ (w' ⊙ₗ n) := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h1, b.naturality₂_assoc, ← Functor.map_comp, h2, Functor.map_comp]
  simp only [Category.assoc]

/-- The second side of the pentagon is natural in the second object of `W`. -/
theorem pentagonRight_naturality₃ (m : M) (w : W) {w' w₁' : W} (ψ : w' ⟶ w₁') (n : N) :
    (F.map ((m ⊙ᵣ w) ⊴ᵣ ψ)).app n ≫ b.pentagonRight m w w₁' n =
      b.pentagonRight m w w' n ≫ (F.obj m).map (w ⊴ₗ (ψ ⊵ₗ n)) := by
  unfold pentagonRight
  have h1 := map_app_comm F (show (m ⊙ᵣ w) ⊴ᵣ ψ ≫ (αᵣ m w w₁').inv =
      (αᵣ m w w').inv ≫ m ⊴ᵣ (w ◁ ψ) by
    rw [MonoidalRightAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]) n
  have h2 : (w ◁ ψ) ⊵ₗ n ≫ (αₗ w w₁' n).hom = (αₗ w w' n).hom ≫ w ⊴ₗ (ψ ⊵ₗ n) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h1, b.naturality₂_assoc, ← Functor.map_comp, h2, Functor.map_comp]
  simp only [Category.assoc]

/-- The second side of the pentagon is natural in the object of `N`. -/
theorem pentagonRight_naturality₄ (m : M) (w w' : W) {n n' : N} (h : n ⟶ n') :
    (F.obj ((m ⊙ᵣ w) ⊙ᵣ w')).map h ≫ b.pentagonRight m w w' n' =
      b.pentagonRight m w w' n ≫ (F.obj m).map (w ⊴ₗ (w' ⊴ₗ h)) := by
  unfold pentagonRight
  have h1 : (F.obj ((m ⊙ᵣ w) ⊙ᵣ w')).map h ≫ (F.map (αᵣ m w w').inv).app n' =
      (F.map (αᵣ m w w').inv).app n ≫ (F.obj (m ⊙ᵣ (w ⊗ w'))).map h :=
    (F.map (αᵣ m w w').inv).naturality h
  have h2 : (w ⊗ w') ⊴ₗ h ≫ (αₗ w w' n').hom = (αₗ w w' n).hom ≫ w ⊴ₗ (w' ⊴ₗ h) := by
    rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h1, b.naturality₃_assoc, ← Functor.map_comp, h2, Functor.map_comp]
  simp only [Category.assoc]

/-- The first side of the triangle of a balanced functor, from `F (m ⊙ᵣ 𝟙, n)`: move the
unit object, then remove it with the unitor of the left action. -/
def triangleLeft (m : M) (n : N) : (F.obj (m ⊙ᵣ 𝟙_ W)).obj n ⟶ (F.obj m).obj n :=
  (b.iso m (𝟙_ W) n).hom ≫ (F.obj m).map (λₗ n).hom

/-- The first side of the triangle is natural in the object of `M`. -/
theorem triangleLeft_naturality₁ {m m' : M} (φ : m ⟶ m') (n : N) :
    (F.map (φ ⊵ᵣ 𝟙_ W)).app n ≫ b.triangleLeft m' n =
      b.triangleLeft m n ≫ (F.map φ).app n := by
  unfold triangleLeft
  rw [b.naturality₁_assoc, ← (F.map φ).naturality, Category.assoc]

/-- The first side of the triangle is natural in the object of `N`. -/
theorem triangleLeft_naturality₂ (m : M) {n n' : N} (h : n ⟶ n') :
    (F.obj (m ⊙ᵣ 𝟙_ W)).map h ≫ b.triangleLeft m n' =
      b.triangleLeft m n ≫ (F.obj m).map h := by
  unfold triangleLeft
  rw [b.naturality₃_assoc, ← Functor.map_comp, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
    Functor.map_comp, Category.assoc]

end PreBalancing

end PreBalancing

section Density

variable {k : Type w} [Field k] {X : Type u} [Category.{v} X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type u} [Category.{v} Y] {Y' : Type u} [Category.{v} Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} {V : Y ⥤ M} {V' : Y' ⥤ N}

namespace PreBalancing

variable {F : M ⥤ N ⥤ L} (b : PreBalancing W F)

/-- The two sides of the pentagon agree at all objects as soon as they agree at the objects
in the images of dense functors, when the right action and `F` are right exact linear in
each variable. -/
theorem pentagonLeft_eq_pentagonRight
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hF : IsRightExactBilinear k F) (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hV' : IsRexDense k V')
    (h : ∀ (y : Y) (x x' : X) (y' : Y'),
      b.pentagonLeft (V.obj y) (U.obj x) (U.obj x') (V'.obj y') =
        b.pentagonRight (V.obj y) (U.obj x) (U.obj x') (V'.obj y'))
    (m : M) (w w' : W) (n : N) : b.pentagonLeft m w w' n = b.pentagonRight m w w' n := by
  have epiL : ∀ {m m' : M} (π : m ⟶ m') (_ : Epi π) (w : W), Epi (π ⊵ᵣ w) := fun π _ w =>
    have := (hM.1 w).preservesEpimorphisms
    ((MonoidalRightAction.curriedAction W M).obj w).map_epi π
  have epiR : ∀ (m : M) {w w' : W} (π : w ⟶ w') (_ : Epi π), Epi (m ⊴ᵣ π) := fun m _ _ π _ =>
    have := (hM.2 m).preservesEpimorphisms
    ((MonoidalRightAction.curriedAction W M).flip.obj m).map_epi π
  have epiF : ∀ {m m' : M} (π : m ⟶ m') (_ : Epi π) (n : N), Epi ((F.map π).app n) :=
    fun π _ n =>
      have := (hF.2 n).preservesEpimorphisms
      (F.flip.obj n).map_epi π
  have epiF' : ∀ (m : M) {n n' : N} (π : n ⟶ n') (_ : Epi π), Epi ((F.obj m).map π) :=
    fun m _ _ π _ =>
      have := (hF.1 m).preservesEpimorphisms
      (F.obj m).map_epi π
  have h₁ : ∀ (m : M) (x x' : X) (y' : Y'),
      b.pentagonLeft m (U.obj x) (U.obj x') (V'.obj y') =
        b.pentagonRight m (U.obj x) (U.obj x') (V'.obj y') := by
    intro m x x' y'
    obtain ⟨y, π, hπ⟩ := hV.1 m
    have := epiF _ (epiL _ (epiL π hπ (U.obj x)) (U.obj x')) (V'.obj y')
    rw [← cancel_epi ((F.map ((π ⊵ᵣ U.obj x) ⊵ᵣ U.obj x')).app (V'.obj y')),
      b.pentagonLeft_naturality₁, b.pentagonRight_naturality₁, h]
  have h₂ : ∀ (m : M) (w : W) (x' : X) (y' : Y'),
      b.pentagonLeft m w (U.obj x') (V'.obj y') =
        b.pentagonRight m w (U.obj x') (V'.obj y') := by
    intro m w x' y'
    obtain ⟨x, π, hπ⟩ := hU.1 w
    have := epiF _ (epiL _ (epiR m π hπ) (U.obj x')) (V'.obj y')
    rw [← cancel_epi ((F.map ((m ⊴ᵣ π) ⊵ᵣ U.obj x')).app (V'.obj y')),
      b.pentagonLeft_naturality₂, b.pentagonRight_naturality₂, h₁]
  have h₃ : ∀ (m : M) (w w' : W) (y' : Y'),
      b.pentagonLeft m w w' (V'.obj y') = b.pentagonRight m w w' (V'.obj y') := by
    intro m w w' y'
    obtain ⟨x', π, hπ⟩ := hU.1 w'
    have := epiF _ (epiR (m ⊙ᵣ w) π hπ) (V'.obj y')
    rw [← cancel_epi ((F.map ((m ⊙ᵣ w) ⊴ᵣ π)).app (V'.obj y')),
      b.pentagonLeft_naturality₃, b.pentagonRight_naturality₃, h₂]
  obtain ⟨y', π, hπ⟩ := hV'.1 n
  have := epiF' ((m ⊙ᵣ w) ⊙ᵣ w') π hπ
  rw [← cancel_epi ((F.obj ((m ⊙ᵣ w) ⊙ᵣ w')).map π),
    b.pentagonLeft_naturality₄, b.pentagonRight_naturality₄, h₃]

/-- The pentagon of a balanced functor holds at all objects as soon as it holds, in the form
`pentagonLeft = pentagonRight`, at the objects in the images of dense functors. -/
theorem pentagon_of_generators
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hF : IsRightExactBilinear k F) (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hV' : IsRexDense k V')
    (h : ∀ (y : Y) (x x' : X) (y' : Y'),
      b.pentagonLeft (V.obj y) (U.obj x) (U.obj x') (V'.obj y') =
        b.pentagonRight (V.obj y) (U.obj x) (U.obj x') (V'.obj y'))
    (m : M) (w w' : W) (n : N) :
    (F.map (αᵣ m w w').hom).app n ≫ (b.iso (m ⊙ᵣ w) w' n).hom ≫ (b.iso m w (w' ⊙ₗ n)).hom =
      (b.iso m (w ⊗ w') n).hom ≫ (F.obj m).map (αₗ w w' n).hom := by
  have h1 := b.pentagonLeft_eq_pentagonRight hM hF hU hV hV' h m w w' n
  unfold pentagonLeft pentagonRight at h1
  rw [h1, ← NatTrans.comp_app_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  simp

/-- The triangle of a balanced functor holds at all objects as soon as it holds at the
objects in the images of dense functors. -/
theorem triangle_of_generators
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hF : IsRightExactBilinear k F) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (h : ∀ (y : Y) (y' : Y'), b.triangleLeft (V.obj y) (V'.obj y') =
      (F.map (ρᵣ (V.obj y)).hom).app (V'.obj y'))
    (m : M) (n : N) :
    (b.iso m (𝟙_ W) n).hom ≫ (F.obj m).map (λₗ n).hom = (F.map (ρᵣ m).hom).app n := by
  have h₁ : ∀ (m : M) (y' : Y'),
      b.triangleLeft m (V'.obj y') = (F.map (ρᵣ m).hom).app (V'.obj y') := by
    intro m y'
    obtain ⟨y, π, hπ⟩ := hV.1 m
    have e₁ := (hM.1 (𝟙_ W)).preservesEpimorphisms
    have e₂ := (hF.2 (V'.obj y')).preservesEpimorphisms
    have e₃ : Epi (π ⊵ᵣ 𝟙_ W) := ((MonoidalRightAction.curriedAction W M).obj (𝟙_ W)).map_epi π
    have : Epi ((F.map (π ⊵ᵣ 𝟙_ W)).app (V'.obj y')) := (F.flip.obj (V'.obj y')).map_epi _
    rw [← cancel_epi ((F.map (π ⊵ᵣ 𝟙_ W)).app (V'.obj y')), b.triangleLeft_naturality₁, h,
      map_app_comm F (MonoidalRightAction.actionUnitIso_hom_naturality π) (V'.obj y')]
  obtain ⟨y', π, hπ⟩ := hV'.1 n
  have e₁ := (hF.1 (m ⊙ᵣ 𝟙_ W)).preservesEpimorphisms
  have : Epi ((F.obj (m ⊙ᵣ 𝟙_ W)).map π) := (F.obj (m ⊙ᵣ 𝟙_ W)).map_epi π
  change b.triangleLeft m n = _
  rw [← cancel_epi ((F.obj (m ⊙ᵣ 𝟙_ W)).map π), b.triangleLeft_naturality₂, h₁]
  exact ((F.map (ρᵣ m).hom).naturality π).symm

end PreBalancing

end Density

section Generators

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

namespace BalancedData

variable (Φ : BalancedData X Y Y' L) {F : M ⥤ N ⥤ L}
  (f : ∀ (y : Y) (y' : Y'), (F.obj (V.obj y)).obj (V'.obj y') ≅ (Φ.functor.obj y).obj y')

/-- The balancing of `Φ`, carried to the values of `F` at the generators by isomorphisms
`F (V y, V' y') ≅ Φ (y, y')`: an isomorphism
`F (V (y ⊙ᵣ x), V' y') ≅ F (V y, V' (x ⊙ₗ y'))`. -/
def transport (y : Y) (x : X) (y' : Y') :
    (F.obj (V.obj (y ⊙ᵣ x))).obj (V'.obj y') ≅ (F.obj (V.obj y)).obj (V'.obj (x ⊙ₗ y')) :=
  f (y ⊙ᵣ x) y' ≪≫ Φ.balancing y x y' ≪≫ (f y (x ⊙ₗ y')).symm

/-- The forward direction of the transported balancing. -/
theorem transport_hom (y : Y) (x : X) (y' : Y') :
    (Φ.transport f y x y').hom =
      (f (y ⊙ᵣ x) y').hom ≫ (Φ.balancing y x y').hom ≫ (f y (x ⊙ₗ y')).inv :=
  rfl

variable (hf₁ : ∀ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (y' : Y'),
    (F.map (V.map g)).app (V'.obj y') ≫ (f y₂ y').hom =
      (f y₁ y').hom ≫ (Φ.functor.map g).app y')
  (hf₂ : ∀ (y : Y) {y₁' y₂' : Y'} (g : y₁' ⟶ y₂'),
    (F.obj (V.obj y)).map (V'.map g) ≫ (f y y₂').hom =
      (f y y₁').hom ≫ (Φ.functor.obj y).map g)

include hf₁ in
/-- The transported balancing is natural in the first variable. -/
theorem transport_naturality₁ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (x : X) (y' : Y') :
    (F.map (V.map (g ⊵ᵣ x))).app (V'.obj y') ≫ (Φ.transport f y₂ x y').hom =
      (Φ.transport f y₁ x y').hom ≫ (F.map (V.map g)).app (V'.obj (x ⊙ₗ y')) := by
  have s3 : (Φ.functor.map (g ⊵ᵣ x)).app y' ≫ (Φ.balancing y₂ x y').hom =
      (Φ.balancing y₁ x y').hom ≫ (Φ.functor.map g).app (x ⊙ₗ y') := by
    simpa using Φ.balancing_naturality g (𝟙 x) (𝟙 y')
  have s4 : (Φ.functor.map g).app (x ⊙ₗ y') ≫ (f y₂ (x ⊙ₗ y')).inv =
      (f y₁ (x ⊙ₗ y')).inv ≫ (F.map (V.map g)).app (V'.obj (x ⊙ₗ y')) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hf₁]
  rw [transport_hom, transport_hom, reassoc_of% (hf₁ (g ⊵ᵣ x) y'), reassoc_of% s3, s4]
  simp only [Category.assoc]

include hf₁ hf₂ in
/-- The transported balancing is natural in the second variable. -/
theorem transport_naturality₂ (y : Y) {x₁ x₂ : X} (g : x₁ ⟶ x₂) (y' : Y') :
    (F.map (V.map (y ⊴ᵣ g))).app (V'.obj y') ≫ (Φ.transport f y x₂ y').hom =
      (Φ.transport f y x₁ y').hom ≫ (F.obj (V.obj y)).map (V'.map (g ⊵ₗ y')) := by
  have s3 : (Φ.functor.map (y ⊴ᵣ g)).app y' ≫ (Φ.balancing y x₂ y').hom =
      (Φ.balancing y x₁ y').hom ≫ (Φ.functor.obj y).map (g ⊵ₗ y') := by
    simpa using Φ.balancing_naturality (𝟙 y) g (𝟙 y')
  have s4 : (Φ.functor.obj y).map (g ⊵ₗ y') ≫ (f y (x₂ ⊙ₗ y')).inv =
      (f y (x₁ ⊙ₗ y')).inv ≫ (F.obj (V.obj y)).map (V'.map (g ⊵ₗ y')) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hf₂]
  rw [transport_hom, transport_hom, reassoc_of% (hf₁ (y ⊴ᵣ g) y'), reassoc_of% s3, s4]
  simp only [Category.assoc]

include hf₂ in
/-- The transported balancing is natural in the third variable. -/
theorem transport_naturality₃ (y : Y) (x : X) {y₁' y₂' : Y'} (h : y₁' ⟶ y₂') :
    (F.obj (V.obj (y ⊙ᵣ x))).map (V'.map h) ≫ (Φ.transport f y x y₂').hom =
      (Φ.transport f y x y₁').hom ≫ (F.obj (V.obj y)).map (V'.map (x ⊴ₗ h)) := by
  have s3 : (Φ.functor.obj (y ⊙ᵣ x)).map h ≫ (Φ.balancing y x y₂').hom =
      (Φ.balancing y x y₁').hom ≫ (Φ.functor.obj y).map (x ⊴ₗ h) := by
    simpa using Φ.balancing_naturality (𝟙 y) (𝟙 x) h
  have s4 : (Φ.functor.obj y).map (x ⊴ₗ h) ≫ (f y (x ⊙ₗ y₂')).inv =
      (f y (x ⊙ₗ y₁')).inv ≫ (F.obj (V.obj y)).map (V'.map (x ⊴ₗ h)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hf₂]
  rw [transport_hom, transport_hom, reassoc_of% (hf₂ (y ⊙ᵣ x) h), reassoc_of% s3, s4]
  simp only [Category.assoc]

include hf₁ hf₂ in
/-- The transported balancing satisfies the pentagon. -/
theorem transport_pentagon (y : Y) (x x' : X) (y' : Y') :
    (F.map (V.map (αᵣ y x x').hom)).app (V'.obj y') ≫ (Φ.transport f (y ⊙ᵣ x) x' y').hom ≫
        (Φ.transport f y x (x' ⊙ₗ y')).hom =
      (Φ.transport f y (x ⊗ x') y').hom ≫ (F.obj (V.obj y)).map (V'.map (αₗ x x' y').hom) := by
  have s4 : (Φ.functor.obj y).map (αₗ x x' y').hom ≫ (f y (x ⊙ₗ x' ⊙ₗ y')).inv =
      (f y ((x ⊗ x') ⊙ₗ y')).inv ≫ (F.obj (V.obj y)).map (V'.map (αₗ x x' y').hom) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hf₂]
  rw [transport_hom, transport_hom, transport_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (hf₁ (αᵣ y x x').hom y'), reassoc_of% (Φ.pentagon y x x' y'), s4]

include hf₁ hf₂ in
/-- The transported balancing satisfies the triangle. -/
theorem transport_triangle (y : Y) (y' : Y') :
    (Φ.transport f y (𝟙_ X) y').hom ≫ (F.obj (V.obj y)).map (V'.map (λₗ y').hom) =
      (F.map (V.map (ρᵣ y).hom)).app (V'.obj y') := by
  have s4 : (f y (𝟙_ X ⊙ₗ y')).inv ≫ (F.obj (V.obj y)).map (V'.map (λₗ y').hom) =
      (Φ.functor.obj y).map (λₗ y').hom ≫ (f y y').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hf₂]
  rw [transport_hom, Category.assoc, Category.assoc, s4, reassoc_of% (Φ.triangle y y'),
    ← Category.assoc, ← hf₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (r : RightLinearOver U V) (l : LeftLinearOver U V')

/-- The isomorphism `F (V y ⊙ᵣ U x, V' y') ≅ F (V y, U x ⊙ₗ V' y')` at generators that the
balancing of `Φ` gives, through the isomorphisms `V (y ⊙ᵣ x) ≅ V y ⊙ᵣ U x` and
`V' (x ⊙ₗ y') ≅ U x ⊙ₗ V' y'`. -/
def generatorIso (y : Y) (x : X) (y' : Y') :
    (F.obj (V.obj y ⊙ᵣ U.obj x)).obj (V'.obj y') ≅
      (F.obj (V.obj y)).obj (U.obj x ⊙ₗ V'.obj y') :=
  (F.mapIso (r.iso y x).symm).app (V'.obj y') ≪≫ Φ.transport f y x y' ≪≫
    (F.obj (V.obj y)).mapIso (l.iso x y')

/-- The forward direction of the isomorphism at generators. -/
theorem generatorIso_hom (y : Y) (x : X) (y' : Y') :
    (Φ.generatorIso f r l y x y').hom =
      (F.map (r.iso y x).inv).app (V'.obj y') ≫ (Φ.transport f y x y').hom ≫
        (F.obj (V.obj y)).map (l.iso x y').hom :=
  rfl

include hf₁ in
/-- The isomorphism at generators is natural in the first generator. -/
theorem generatorIso_naturality₁ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (x : X) (y' : Y') :
    (F.map (V.map g ⊵ᵣ U.obj x)).app (V'.obj y') ≫ (Φ.generatorIso f r l y₂ x y').hom =
      (Φ.generatorIso f r l y₁ x y').hom ≫ (F.map (V.map g)).app (U.obj x ⊙ₗ V'.obj y') := by
  have s1 := map_app_comm F (show V.map g ⊵ᵣ U.obj x ≫ (r.iso y₂ x).inv =
      (r.iso y₁ x).inv ≫ V.map (g ⊵ᵣ x) by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, r.naturality_left]) (V'.obj y')
  rw [generatorIso_hom, generatorIso_hom, reassoc_of% s1,
    reassoc_of% (Φ.transport_naturality₁ f hf₁ g x y'), ← (F.map (V.map g)).naturality]
  simp only [Category.assoc]

include hf₁ hf₂ in
/-- The isomorphism at generators is natural in the second generator. -/
theorem generatorIso_naturality₂ (y : Y) {x₁ x₂ : X} (g : x₁ ⟶ x₂) (y' : Y') :
    (F.map (V.obj y ⊴ᵣ U.map g)).app (V'.obj y') ≫ (Φ.generatorIso f r l y x₂ y').hom =
      (Φ.generatorIso f r l y x₁ y').hom ≫ (F.obj (V.obj y)).map (U.map g ⊵ₗ V'.obj y') := by
  have s1 := map_app_comm F (show V.obj y ⊴ᵣ U.map g ≫ (r.iso y x₂).inv =
      (r.iso y x₁).inv ≫ V.map (y ⊴ᵣ g) by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, r.naturality_right]) (V'.obj y')
  rw [generatorIso_hom, generatorIso_hom, reassoc_of% s1,
    reassoc_of% (Φ.transport_naturality₂ f hf₁ hf₂ y g y'), ← Functor.map_comp,
    l.naturality_left, Functor.map_comp]
  simp only [Category.assoc]

include hf₂ in
/-- The isomorphism at generators is natural in the third generator. -/
theorem generatorIso_naturality₃ (y : Y) (x : X) {y₁' y₂' : Y'} (h : y₁' ⟶ y₂') :
    (F.obj (V.obj y ⊙ᵣ U.obj x)).map (V'.map h) ≫ (Φ.generatorIso f r l y x y₂').hom =
      (Φ.generatorIso f r l y x y₁').hom ≫ (F.obj (V.obj y)).map (U.obj x ⊴ₗ V'.map h) := by
  have s1 : (F.obj (V.obj y ⊙ᵣ U.obj x)).map (V'.map h) ≫
      (F.map (r.iso y x).inv).app (V'.obj y₂') =
      (F.map (r.iso y x).inv).app (V'.obj y₁') ≫ (F.obj (V.obj (y ⊙ᵣ x))).map (V'.map h) :=
    (F.map (r.iso y x).inv).naturality (V'.map h)
  rw [generatorIso_hom, generatorIso_hom, reassoc_of% s1,
    reassoc_of% (Φ.transport_naturality₃ f hf₂ y x h), ← Functor.map_comp,
    l.naturality_right, Functor.map_comp]
  simp only [Category.assoc]

end BalancedData

namespace PreBalancing

variable {F : M ⥤ N ⥤ L} (b : PreBalancing W F) (Φ : BalancedData X Y Y' L)
  (f : ∀ (y : Y) (y' : Y'), (F.obj (V.obj y)).obj (V'.obj y') ≅ (Φ.functor.obj y).obj y')
  (hf₁ : ∀ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (y' : Y'),
    (F.map (V.map g)).app (V'.obj y') ≫ (f y₂ y').hom =
      (f y₁ y').hom ≫ (Φ.functor.map g).app y')
  (hf₂ : ∀ (y : Y) {y₁' y₂' : Y'} (g : y₁' ⟶ y₂'),
    (F.obj (V.obj y)).map (V'.map g) ≫ (f y y₂').hom =
      (f y y₁').hom ≫ (Φ.functor.obj y).map g)
  (r : RightLinearOver U V) (l : LeftLinearOver U V')
  (hb : ∀ (y : Y) (x : X) (y' : Y'),
    b.iso (V.obj y) (U.obj x) (V'.obj y') = Φ.generatorIso f r l y x y')

include hf₁ hf₂ hb in
/-- A family of natural isomorphisms that is given at the generators by the balancing of `Φ`
satisfies the pentagon at the generators. -/
theorem pentagonLeft_eq_pentagonRight_generators (y : Y) (x x' : X) (y' : Y') :
    b.pentagonLeft (V.obj y) (U.obj x) (U.obj x') (V'.obj y') =
      b.pentagonRight (V.obj y) (U.obj x) (U.obj x') (V'.obj y') := by
  -- the three isomorphisms of the pentagon in terms of those at the generators
  have hi : (b.iso (V.obj y ⊙ᵣ U.obj x) (U.obj x') (V'.obj y')).hom =
      (F.map ((r.iso y x).inv ⊵ᵣ U.obj x')).app (V'.obj y') ≫
        (b.iso (V.obj (y ⊙ᵣ x)) (U.obj x') (V'.obj y')).hom ≫
          (F.map (r.iso y x).hom).app (U.obj x' ⊙ₗ V'.obj y') := by
    rw [b.naturality₁_assoc, ← NatTrans.comp_app, ← F.map_comp, Iso.inv_hom_id, F.map_id,
      NatTrans.id_app, Category.comp_id]
  have hii : (b.iso (V.obj y) (U.obj x) (U.obj x' ⊙ₗ V'.obj y')).hom =
      (F.obj (V.obj y ⊙ᵣ U.obj x)).map (l.iso x' y').inv ≫
        (b.iso (V.obj y) (U.obj x) (V'.obj (x' ⊙ₗ y'))).hom ≫
          (F.obj (V.obj y)).map (U.obj x ⊴ₗ (l.iso x' y').hom) := by
    rw [b.naturality₃_assoc, ← Functor.map_comp, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have hiii : (b.iso (V.obj y) (U.obj x ⊗ U.obj x') (V'.obj y')).hom =
      (F.map (V.obj y ⊴ᵣ μ U x x')).app (V'.obj y') ≫
        (b.iso (V.obj y) (U.obj (x ⊗ x')) (V'.obj y')).hom ≫
          (F.obj (V.obj y)).map (δ U x x' ⊵ₗ V'.obj y') := by
    rw [b.naturality₂_assoc, ← Functor.map_comp, ← MonoidalLeftAction.comp_actionHomLeft,
      Functor.Monoidal.μ_δ, MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
      Category.comp_id]
  -- the isomorphisms of `V` and `V'` in the middle cancel
  have mid : (F.obj (V.obj (y ⊙ᵣ x))).map (l.iso x' y').hom ≫
      (F.map (r.iso y x).hom).app (U.obj x' ⊙ₗ V'.obj y') ≫
        (F.obj (V.obj y ⊙ᵣ U.obj x)).map (l.iso x' y').inv ≫
          (F.map (r.iso y x).inv).app (V'.obj (x' ⊙ₗ y')) = 𝟙 _ := by
    rw [← (F.map (r.iso y x).hom).naturality_assoc, ← NatTrans.comp_app, ← F.map_comp,
      Iso.hom_inv_id, F.map_id, NatTrans.id_app, Category.comp_id, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  -- associativity of the isomorphisms of `V`
  have lp : (F.map ((r.iso y x).inv ⊵ᵣ U.obj x')).app (V'.obj y') ≫
      (F.map (r.iso (y ⊙ᵣ x) x').inv).app (V'.obj y') =
      (F.map (αᵣ (V.obj y) (U.obj x) (U.obj x')).inv).app (V'.obj y') ≫
        (F.map (V.obj y ⊴ᵣ μ U x x')).app (V'.obj y') ≫
          (F.map (r.iso y (x ⊗ x')).inv).app (V'.obj y') ≫
            (F.map (V.map (αᵣ y x x').hom)).app (V'.obj y') := by
    have e : (r.iso y x).inv ⊵ᵣ U.obj x' ≫ (r.iso (y ⊙ᵣ x) x').inv =
        (αᵣ (V.obj y) (U.obj x) (U.obj x')).inv ≫ V.obj y ⊴ᵣ μ U x x' ≫
          (r.iso y (x ⊗ x')).inv ≫ V.map (αᵣ y x x').hom := by
      have h := r.associativity y x x'
      rw [← cancel_epi (αᵣ (V.obj y) (U.obj x) (U.obj x')).hom,
        ← cancel_epi (V.obj y ⊴ᵣ δ U x x'), ← cancel_epi (r.iso y (x ⊗ x')).hom]
      simp only [Iso.hom_inv_id_assoc]
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.δ_μ,
        MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc,
        reassoc_of% h, MonoidalRightAction.hom_inv_actionHomLeft_assoc, Iso.hom_inv_id,
        Category.comp_id]
    have e' := congrArg (fun t => (F.map t).app (V'.obj y')) e
    simpa only [Functor.map_comp, NatTrans.comp_app] using e'
  -- associativity of the isomorphisms of `V'`
  have rp : (F.obj (V.obj y)).map (V'.map (αₗ x x' y').hom) ≫
      (F.obj (V.obj y)).map (l.iso x (x' ⊙ₗ y')).hom ≫
        (F.obj (V.obj y)).map (U.obj x ⊴ₗ (l.iso x' y').hom) =
      (F.obj (V.obj y)).map (l.iso (x ⊗ x') y').hom ≫
        (F.obj (V.obj y)).map (δ U x x' ⊵ₗ V'.obj y') ≫
          (F.obj (V.obj y)).map (αₗ (U.obj x) (U.obj x') (V'.obj y')).hom := by
    simp only [← Functor.map_comp]
    rw [l.associativity]
  unfold pentagonLeft pentagonRight
  rw [hi, hii, hiii, hb, hb, hb]
  simp only [BalancedData.generatorIso_hom, Category.assoc]
  rw [reassoc_of% mid, reassoc_of% lp, reassoc_of% (Φ.transport_pentagon f hf₁ hf₂ y x x' y'),
    rp]

include hf₁ hf₂ hb in
/-- A family of natural isomorphisms that is given at the generators by the balancing of `Φ`
satisfies the triangle at the generators. -/
theorem triangleLeft_generators (y : Y) (y' : Y') :
    b.triangleLeft (V.obj y) (V'.obj y') = (F.map (ρᵣ (V.obj y)).hom).app (V'.obj y') := by
  have hiv : (b.iso (V.obj y) (𝟙_ W) (V'.obj y')).hom =
      (F.map (V.obj y ⊴ᵣ ε U)).app (V'.obj y') ≫
        (b.iso (V.obj y) (U.obj (𝟙_ X)) (V'.obj y')).hom ≫
          (F.obj (V.obj y)).map (η U ⊵ₗ V'.obj y') := by
    rw [b.naturality₂_assoc, ← Functor.map_comp, ← MonoidalLeftAction.comp_actionHomLeft,
      Functor.Monoidal.ε_η, MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have lu : (F.obj (V.obj y)).map (l.iso (𝟙_ X) y').hom ≫
      (F.obj (V.obj y)).map (η U ⊵ₗ V'.obj y') ≫ (F.obj (V.obj y)).map (λₗ (V'.obj y')).hom =
      (F.obj (V.obj y)).map (V'.map (λₗ y').hom) := by
    simp only [← Functor.map_comp]
    rw [l.unitality]
  have ru : (F.map (V.obj y ⊴ᵣ ε U)).app (V'.obj y') ≫
      (F.map (r.iso y (𝟙_ X)).inv).app (V'.obj y') ≫
        (F.map (V.map (ρᵣ y).hom)).app (V'.obj y') =
      (F.map (ρᵣ (V.obj y)).hom).app (V'.obj y') := by
    have e : V.obj y ⊴ᵣ ε U ≫ (r.iso y (𝟙_ X)).inv ≫ V.map (ρᵣ y).hom =
        (ρᵣ (V.obj y)).hom := by
      rw [← r.unitality, Iso.inv_hom_id_assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.ε_η,
        MonoidalRightAction.actionHomRight_id, Category.id_comp]
    have e' := congrArg (fun t => (F.map t).app (V'.obj y')) e
    simpa only [Functor.map_comp, NatTrans.comp_app] using e'
  unfold triangleLeft
  rw [hiv, hb]
  simp only [BalancedData.generatorIso_hom, Category.assoc]
  rw [lu, Φ.transport_triangle f hf₁ hf₂ y y', ru]

end PreBalancing

end Generators

section Existence

variable {k : Type w} [Field k] {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A functor of two variables `F`, right exact linear in each variable, whose values
`F (V y, V' y')` at generators are identified, naturally in `y` and `y'`, with the values of
a functor `Φ` with a balancing over `X`, underlies a `W`-balanced functor whose restriction
to the generators is isomorphic to `Φ`. Here `U`, `V`, `V'` are dense, the actions of `W` are
right exact linear in each variable and `V`, `V'` commute with the actions through `U`. -/
theorem BalancedData.exists_balancedFunctor_functor_eq
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (Φ : BalancedData X Y Y' L)
    (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F)
    (f : ∀ (y : Y) (y' : Y'), (F.obj (V.obj y)).obj (V'.obj y') ≅ (Φ.functor.obj y).obj y')
    (hf₁ : ∀ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (y' : Y'),
      (F.map (V.map g)).app (V'.obj y') ≫ (f y₂ y').hom =
        (f y₁ y').hom ≫ (Φ.functor.map g).app y')
    (hf₂ : ∀ (y : Y) {y₁' y₂' : Y'} (g : y₁' ⟶ y₂'),
      (F.obj (V.obj y)).map (V'.map g) ≫ (f y y₂').hom =
        (f y y₁').hom ≫ (Φ.functor.obj y).map g) :
    ∃ B : BalancedFunctor k W M N L,
      B.functor = F ∧ Nonempty ((B.restrictData r l).Iso Φ) := by
  obtain ⟨γ, hγ⟩ := hV.exists_natIso₃ hU hV' hL
    (F := bifunctorComp₁₂ (MonoidalRightAction.curriedAction W M).flip F)
    (G := bifunctorComp₂₃ F (MonoidalLeftAction.curriedAction W N))
    (IsRightExactBilinear.bifunctorComp₁₂ ⟨hM.2, hM.1⟩ hF)
    (IsRightExactBilinear.bifunctorComp₂₃ hF hN)
    (fun y x y' => Φ.generatorIso f r l y x y')
    (fun g x y' => Φ.generatorIso_naturality₁ f hf₁ r l g x y')
    (fun y _ _ g y' => Φ.generatorIso_naturality₂ f hf₁ hf₂ r l y g y')
    (fun y x _ _ h => Φ.generatorIso_naturality₃ f hf₂ r l y x h)
  let b : PreBalancing W F :=
    { iso := fun m w n => ((γ.app m).app w).app n
      naturality₁ := fun φ w n => congrArg (fun t => (t.app w).app n) (γ.hom.naturality φ)
      naturality₂ := fun m _ _ ψ n => congrArg (fun t => t.app n) ((γ.hom.app m).naturality ψ)
      naturality₃ := fun m w _ _ h => ((γ.hom.app m).app w).naturality h }
  have hb : ∀ (y : Y) (x : X) (y' : Y'),
      b.iso (V.obj y) (U.obj x) (V'.obj y') = Φ.generatorIso f r l y x y' :=
    fun y x y' => Iso.ext (hγ y x y')
  refine ⟨{ functor := F
            isRightExactBilinear := hF
            balancing := b.iso
            balancing_naturality := fun φ ψ h => b.naturality φ ψ h
            pentagon := b.pentagon_of_generators hM hF hU hV hV'
              (b.pentagonLeft_eq_pentagonRight_generators Φ f hf₁ hf₂ r l hb)
            triangle := b.triangle_of_generators hM hF hV hV'
              (b.triangleLeft_generators Φ f hf₁ hf₂ r l hb) }, rfl, ⟨?_⟩⟩
  refine { iso := f
           naturality_left := fun g y' => hf₁ g y'
           naturality_right := fun y _ _ g => hf₂ y g
           comm := fun y x y' => ?_ }
  rw [BalancedFunctor.restrictData_balancing_hom]
  change ((F.map (r.iso y x).hom).app (V'.obj y') ≫
    (b.iso (V.obj y) (U.obj x) (V'.obj y')).hom ≫
      (F.obj (V.obj y)).map (l.iso x y').inv) ≫ (f y (x ⊙ₗ y')).hom = _
  rw [hb, BalancedData.generatorIso_hom, BalancedData.transport_hom]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, NatTrans.id_app,
    Category.id_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A functor of two variables `F`, right exact linear in each variable, whose values
`F (V y, V' y')` at generators are identified, naturally in `y` and `y'`, with the values of
a functor `Φ` with a balancing over `X`, gives a `W`-balanced functor whose restriction to
the generators is isomorphic to `Φ`. -/
theorem BalancedData.exists_balancedFunctor
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (Φ : BalancedData X Y Y' L)
    (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F)
    (f : ∀ (y : Y) (y' : Y'), (F.obj (V.obj y)).obj (V'.obj y') ≅ (Φ.functor.obj y).obj y')
    (hf₁ : ∀ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (y' : Y'),
      (F.map (V.map g)).app (V'.obj y') ≫ (f y₂ y').hom =
        (f y₁ y').hom ≫ (Φ.functor.map g).app y')
    (hf₂ : ∀ (y : Y) {y₁' y₂' : Y'} (g : y₁' ⟶ y₂'),
      (F.obj (V.obj y)).map (V'.map g) ≫ (f y y₂').hom =
        (f y y₁').hom ≫ (Φ.functor.obj y).map g) :
    ∃ B : BalancedFunctor k W M N L, Nonempty ((B.restrictData r l).Iso Φ) := by
  obtain ⟨B, -, hB⟩ :=
    Φ.exists_balancedFunctor_functor_eq hL hM hN hU hV hV' r l F hF f hf₁ hf₂
  exact ⟨B, hB⟩

end Existence

end TensorCat
