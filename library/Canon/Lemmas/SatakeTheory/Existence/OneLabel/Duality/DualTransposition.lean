import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.Transpose
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.Transposition

/-!
# The transposition given by a duality

Transposes of classes for a duality of the derived category are linear when the duality is, and
bijective where it is fully faithful.  So a duality gives a transposition of classes between the
objects with an isomorphism to their duals.

## Main definitions

* `SatakeTheory.Transposition.ofDuality`
-/

noncomputable section

universe t w w' v u

open CategoryTheory Limits Opposite Pretriangulated.Opposite DerivedCategory Abelian

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{w'} C]
  {D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C} [D.CommShift ℤ] {M M' N N' : C}
  (e : D.obj (op ((singleFunctor C 0).obj M)) ≅ (singleFunctor C 0).obj M')
  (f : D.obj (op ((singleFunctor C 0).obj N)) ≅ (singleFunctor C 0).obj N')

/-- The transpose of a map. -/
theorem transpose_mk₀ {φ : M ⟶ N} {ψ : N' ⟶ M'}
    (h : f.hom ≫ (singleFunctor C 0).map ψ = D.map ((singleFunctor C 0).map φ).op ≫ e.hom) :
    transpose e f (mk₀ φ) = mk₀ ψ := by
  ext
  rw [transpose_hom, mk₀_hom, mk₀_hom, ShiftedHom.opEquiv_mk₀, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀, ← h, Iso.inv_hom_id_assoc]

/-- The transpose through the map of the duality. -/
theorem transpose_eq {n : ℕ} (x : Ext M N n) : transpose e f x =
    homEquiv.symm (f.homCongr ((D.commShiftIso (n : ℤ)).app (op ((singleFunctor C 0).obj M)) ≪≫
      (shiftFunctor (DerivedCategory C) (n : ℤ)).mapIso e)
        (D.map (ShiftedHom.opEquiv (n : ℤ) x.hom))) := by
  refine congrArg homEquiv.symm ((ShiftedHom.mk₀_comp _ _ _ _).trans (congrArg _ ?_))
  exact (ShiftedHom.comp_mk₀ _ _ _ _).trans (Category.assoc _ _ _)

/-- Transposes are bijective where the duality is. -/
theorem bijective_transpose {n : ℕ} (h : Function.Bijective (D.map :
    (op ((singleFunctor C 0).obj N) ⟶ (op ((singleFunctor C 0).obj M))⟦(n : ℤ)⟧) → _)) :
    Function.Bijective (transpose e f (n := n)) := by
  rw [funext (transpose_eq e f)]
  exact homEquiv.symm.bijective.comp ((Iso.homCongr _ _).bijective.comp (h.comp
    ((ShiftedHom.opEquiv (n : ℤ)).bijective.comp homEquiv.bijective)))

/-- Transposes are additive. -/
theorem transpose_add [D.Additive] {n : ℕ} (x y : Ext M N n) :
    transpose e f (x + y) = transpose e f x + transpose e f y := by
  have h (z : (singleFunctor C 0).obj N' ⟶ ((singleFunctor C 0).obj M')⟦(n : ℤ)⟧) :
      (homEquiv.symm z : Ext N' M' n).hom = z := Equiv.apply_symm_apply _ _
  ext
  rw [add_hom, transpose_eq, transpose_eq, transpose_eq, h, h, h, add_hom,
    ShiftedHom.opEquiv_add, D.map_add]
  simp only [Iso.homCongr_apply, Preadditive.add_comp, Preadditive.comp_add]

/-- Transposes are linear when the duality keeps the multiples of the identities. -/
theorem transpose_smul {k : Type t} [Ring k] [Linear k C]
    (hD : ∀ (r : k) (A : DerivedCategory C), D.map (r • 𝟙 A).op = r • 𝟙 (D.obj (op A))) (r : k)
    {n : ℕ} (x : Ext M N n) : transpose e f (r • x) = r • transpose e f x := by
  rw [smul_eq_comp_mk₀, transpose_comp e f f,
    transpose_mk₀ f f (φ := r • 𝟙 N) (ψ := r • 𝟙 N') (by
      rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, hD]
      simp), mk₀_smul, smul_comp, mk₀_id_comp]

end CategoryTheory.Abelian.Ext

namespace SatakeTheory

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] [HasDerivedCategory.{w'} C] (D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C)
  [D.CommShift ℤ] [D.Additive]
  (hD : ∀ (r : k) (A : DerivedCategory C), D.map (r • 𝟙 A).op = r • 𝟙 (D.obj (op A)))
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
  (hP : ∀ A B, P A → P B → ∀ n : ℕ, Function.Bijective (D.map :
    (op ((singleFunctor C 0).obj B) ⟶ (op ((singleFunctor C 0).obj A))⟦(n : ℤ)⟧) → _))

/-- **The transposition given by a duality** of the derived category that is fully faithful on a
class of objects. -/
def Transposition.ofDuality : Transposition.{t, w', w} k C where
  Dual A := { _e : D.obj (op ((singleFunctor C 0).obj A)) ≅ (singleFunctor C 0).obj A // P A }
  map δ ε n :=
    { toFun := Ext.transpose δ.1 ε.1
      map_add' := Ext.transpose_add _ _
      map_smul' := fun r x => Ext.transpose_smul _ _ hD r x }
  bijective_map δ ε n := Ext.bijective_transpose _ _ (hP _ _ δ.2 ε.2 n)
  map_id δ := Ext.transpose_mk₀ _ _ (by simp)
  map_comp δ ε ζ a b c x y h := Ext.transpose_comp _ _ _ x y h
  ofIso δ e f := ⟨(D.mapIso ((singleFunctor C 0).mapIso e).op).symm ≪≫ δ.1 ≪≫
    (singleFunctor C 0).mapIso f, P.prop_of_iso e.symm δ.2⟩
  map_ofIso δ e f := Ext.transpose_mk₀ _ _ (by simp)

end SatakeTheory

end
