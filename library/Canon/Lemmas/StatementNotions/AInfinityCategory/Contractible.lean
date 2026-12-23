/-
A∞ categories with zero composition.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Existence

/-!
# A∞ `1`-categories with zero composition

If the complexes of morphisms are contractible, then the zero maps are the composition of an A∞
`1`-category, and the same holds for modules.

## Main results

* `PLBlob.AInfinityCategory.exists_zero`, `PLBlob.AInfinityCategory.exists_rightModule_zero`,
  `PLBlob.AInfinityCategory.exists_leftModule_zero`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

noncomputable section

namespace PLBlob.AInfinityCategory

variable {K : Type w} [CommRing K] {Obj : Type}

theorem nonempty_homotopy_id {X : ChainComplex (ModuleCat.{w} K) ℕ}
    (h : Nonempty (Homotopy (𝟙 X) 0)) (t : X ⟶ X) : Nonempty (Homotopy t (𝟙 X)) := by
  obtain ⟨h⟩ := h
  exact ⟨(Homotopy.ofEq (Category.comp_id t).symm).trans ((h.compLeft t).trans
    ((Homotopy.ofEq comp_zero).trans h.symm))⟩

theorem isNatural_zero {F G H : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} :
    GluingMap.IsNatural (F := F) (G := G) (H := H) fun _ _ _ _ _ => 0 := by
  intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [zero_comp, comp_zero]

/-- Contractible complexes with **zero composition** form an A∞ `1`-category. -/
theorem exists_zero {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (h : ∀ x y, Nonempty (Homotopy (𝟙 ((hom x y).obj .unit)) 0)) :
    ∃ A : AInfinityCategory hom, A.comp = (fun _ _ _ _ _ _ _ _ => 0) ∧ A.product = fun _ _ => 0 :=
  exists_of_homotopy (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ => isNatural_zero)
    (fun _ _ _ _ _ _ _ _ _ _ _ => by rw [comp_zero, comp_zero, comp_zero]) (fun _ _ => 0)
    (fun _ _ _ _ => zero_comp) (fun _ _ _ _ _ _ => by rw [comp_zero, comp_zero])
    fun x y _ _ _ _ _ _ => nonempty_homotopy_id (h x y) _

variable {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (A : AInfinityCategory hom)
  {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  (h : ∀ x, Nonempty (Homotopy (𝟙 ((M x).obj .unit)) 0))
include h

/-- Contractible complexes with zero action form a right module. -/
theorem exists_rightModule_zero : ∃ R : A.RightModule M, R.act = fun _ _ _ _ _ _ _ => 0 :=
  A.exists_rightModule_of_homotopy (fun _ _ _ _ _ _ _ => 0) (fun _ _ => isNatural_zero)
    (fun _ _ _ _ _ _ _ _ _ _ => by rw [comp_zero, comp_zero, comp_zero])
    fun x _ _ _ _ => nonempty_homotopy_id (h x) _

/-- Contractible complexes with zero action form a left module. -/
theorem exists_leftModule_zero : ∃ L : A.LeftModule M, L.act = fun _ _ _ _ _ _ _ => 0 :=
  A.exists_leftModule_of_homotopy (fun _ _ _ _ _ _ _ => 0) (fun _ _ => isNatural_zero)
    (fun _ _ _ _ _ _ _ _ _ _ => by rw [comp_zero, comp_zero, comp_zero])
    fun x _ _ _ _ => nonempty_homotopy_id (h x) _

end PLBlob.AInfinityCategory

end
