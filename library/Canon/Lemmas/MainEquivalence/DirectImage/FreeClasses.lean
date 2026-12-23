import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection

/-!
# Objects with free classes are coproducts of copies of the generator

Let `O` be a compact object of a triangulated category with coproducts that detects zero objects
and has no maps between different shifts of itself.  If all maps from the shifts of `O` to `V` are
of degree zero and these are free over the endomorphisms of `O`, then a basis makes `V` a coproduct
of copies of `O`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_isColimit_of_free`
-/

universe w

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] {O V : C}

/-- **Objects with free classes are coproducts of copies of the generator.** -/
theorem nonempty_isColimit_of_free (hO : factorsFiniteSums.{w} C O)
    (hdet : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hO' : ∀ n : ℤ, n ≠ 0 → ∀ f : O⟦n⟧ ⟶ O, f = 0)
    (hV : ∀ n : ℤ, n ≠ 0 → ∀ f : O⟦n⟧ ⟶ V, f = 0) {Λ : Type w} {t : Λ → (O ⟶ V)}
    (ht : Function.Bijective fun c : Λ →₀ End O => c.sum fun l a => (a : O ⟶ O) ≫ t l) :
    Nonempty (IsColimit (Cofan.mk V t)) := by
  let F : Λ → C := fun _ => O
  let π : ∐ F ⟶ V := Sigma.desc t
  let Φ : (Λ →₀ End O) →+ (O ⟶ ∐ F) := Finsupp.liftAddHom fun l =>
    AddMonoidHom.mk' (fun a => (a : O ⟶ O) ≫ Sigma.ι F l)
      fun _ _ => Preadditive.add_comp _ _ _ _ _ _
  have hΦ : Function.Surjective Φ := fun u => by
    obtain ⟨s, hs⟩ := hO F u
    refine ⟨∑ l ∈ s, Finsupp.single l (u ≫ sigmaProj F l), (map_sum Φ _ _).trans (Eq.trans ?_ hs)⟩
    rw [sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun l _ =>
      (Finsupp.liftAddHom_apply_single _ _ _).trans (Category.assoc _ _ _)
  have hπ : (fun u : O ⟶ ∐ F => u ≫ π) ∘ Φ =
      fun c => c.sum fun l a => (a : O ⟶ O) ≫ t l := funext fun c => by
    refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (Category.assoc _ _ _).trans (congrArg _ (Sigma.ι_desc _ _))
  rw [← hπ] at ht
  have : IsIso π := isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
    (fun a m => ⟨a + m, ⟨(shiftFunctorAdd C a m).app O⟩⟩) hdet π fun n => by
      obtain rfl | hn := eq_or_ne n 0
      · let e := (shiftFunctorZero C ℤ).app O
        have h : (fun u : O⟦(0 : ℤ)⟧ ⟶ ∐ F => u ≫ π) =
            e.homFromEquiv.symm ∘ (fun u : O ⟶ ∐ F => u ≫ π) ∘ e.homFromEquiv := by
          ext u
          simp [Iso.homFromEquiv_apply, Iso.homFromEquiv_symm_apply]
        rw [h]
        exact e.homFromEquiv.symm.bijective.comp
          (.comp ⟨ht.1.of_comp_right hΦ, ht.2.of_comp⟩ e.homFromEquiv.bijective)
      · have h (u : O⟦n⟧ ⟶ ∐ F) : u = 0 := by
          obtain ⟨s, hs⟩ := (factorsFiniteSums.{w} C).le_shift n _ hO F u
          rw [← hs, sigmaRestrict, Preadditive.comp_sum]
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [← Category.assoc, hO' n hn (u ≫ sigmaProj F l), zero_comp]
        exact ⟨fun u v _ => (h u).trans (h v).symm, fun v => ⟨0, zero_comp.trans (hV n hn v).symm⟩⟩
  exact ⟨@Cofan.isColimitOfIsIsoSigmaDesc _ _ _ F _ (Cofan.mk V t) this⟩

end SatakeTheory.MainEquivalence
