import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.LanglandsSatake.Convolution.DerivedSupportedSections

/-!
# The parts shifted by one number

Let a space be the union of disjoint opens, and shift complexes on each of them by a number of its
own.  There is a map from this to the shift by `n` that is invertible on the opens with number `n`.

## Main results

* `CategoryTheory.SplitFamily.bijective_comp`
* `SatakeTheory.exists_componentShift_toShift`
-/

noncomputable section

universe w w' u t

open CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands

namespace CategoryTheory.SplitFamily

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {ι : Type*} [Finite ι]
  {D : ι → Type*} [∀ i, Category* (D i)] [∀ i, Preadditive (D i)] {r : ∀ i, C ⥤ D i}
  {e : ∀ i, D i ⥤ C} (S : SplitFamily r e)

include S

/-- Composition with a map is bijective on the maps from an object that vanishes on the parts where
the map is not invertible. -/
theorem bijective_comp {A X Y : C} (σ : X ⟶ Y)
    (h : ∀ i, IsZero ((r i).obj A) ∨ IsIso ((r i).map σ)) :
    Function.Bijective fun f : A ⟶ X => f ≫ σ := by
  classical
  refine ⟨fun f g hfg => S.hom_ext fun i => ?_, fun g => ?_⟩
  · rcases h i with h | h
    · exact h.eq_of_src _ _
    · refine (cancel_mono ((r i).map σ)).1 ?_
      exact ((r i).map_comp f σ).symm.trans ((congrArg (r i).map hfg).trans ((r i).map_comp g σ))
  · have hg (i) : ∃ f : (r i).obj A ⟶ (r i).obj X, f ≫ (r i).map σ = (r i).map g := by
      rcases h i with h | h
      · exact ⟨0, h.eq_of_src _ _⟩
      · exact ⟨(r i).map g ≫ inv ((r i).map σ), by simp⟩
    choose f hf using hg
    exact ⟨S.glue f, S.hom_ext fun i => ((r i).map_comp _ _).trans
      ((congrArg (· ≫ _) (S.map_glue f i)).trans (hf i))⟩

end CategoryTheory.SplitFamily

namespace SatakeTheory

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  {ι : Type t} {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤) [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))]

/-- **The parts shifted by one number**: a componentwise shift maps to the shift by `n`, bijectively
on the maps from objects that vanish on the parts shifted by other numbers. -/
theorem exists_componentShift_toShift (d : ι → ℤ) (n : ℤ) :
    ∃ σ : componentShift R hdisj hcov d ⟶ shiftFunctor (DerivedCategory (SheafOfModules.{u} R)) n,
      ∀ A K, (∀ i, d i ≠ n → IsZero ((restrictModules (W i) R).mapDerivedCategory.obj A)) →
        Function.Bijective fun f : A ⟶ (componentShift R hdisj hcov d).obj K => f ≫ σ.app K := by
  classical
  have := finite_nonempty_of_cover hdisj hcov
  let S := nonemptyPartsSplitFamily (R := R) hdisj hcov
  let φ (i : {i // W i ≠ ⊥}) :
      componentShift R hdisj hcov d ⋙ (restrictModules (W i.1) R).mapDerivedCategory ⟶
        shiftFunctor _ n ⋙ (restrictModules (W i.1) R).mapDerivedCategory :=
    if h : d i.1 = n then (componentShiftRestrictIso hdisj hcov d i.1 le_rfl ≪≫
      eqToIso (by rw [h]) ≪≫
        ((restrictModules (W i.1) R).mapDerivedCategory.commShiftIso n).symm).hom
    else 0
  have hφ (i : {i // W i ≠ ⊥}) (h : d i.1 = n) : IsIso (φ i) := by
    simp only [φ, dif_pos h]
    infer_instance
  have hσ (K i) : (restrictModules (W i.1) R).mapDerivedCategory.map
      (S.glue fun i => (φ i).app K) = (φ i).app K := S.map_glue _ i
  refine ⟨{ app K := S.glue fun i => (φ i).app K
            naturality K L f := S.hom_ext fun i => ?_ },
    fun A K hA => S.bijective_comp _ fun i => ?_⟩
  · refine (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) (hσ L i)).trans
      (((φ i).naturality f).trans ((congrArg (· ≫ _) (hσ K i).symm).trans
        (Functor.map_comp _ _ _).symm)))
  · by_cases h : d i.1 = n
    · have := hφ i h
      exact Or.inr ((hσ K i).symm ▸ inferInstanceAs (IsIso ((φ i).app K)))
    · exact Or.inl (hA i.1 h)

end SatakeTheory

end
