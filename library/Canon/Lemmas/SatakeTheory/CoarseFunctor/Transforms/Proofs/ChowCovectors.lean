import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Characteristic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChowGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TransportedActions

/-!
# Covectors of direct images along a proper factor

A crystal on a product with a proper scheme is built from its tensor products with direct images
from closed subschemes of products of projective lines.  So a characteristic covector of its direct
image belongs to that of such a tensor product.

## Main results

* `SatakeTheory.Transforms.IsPushed.exists_isCharacteristic_of_chow`: the statement.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Spec Scheme projectiveLine IsClosedImmersion IsProper)

namespace SatakeTheory.Transforms

open Crystals

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Γ : Over (Spec (.of k))} [IsProper Γ.hom] {E Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {P : Crystals E}
  {π : A →ₐ[k] End P} {V : Crystals Z} {β : A →ₐ[k] End V} {z : Z.obj} [IsDomain (Z.p.obj z)]
  {χ : A →ₐ[k] Z.p.obj z} {ξ : Covector z}

/-- **Covectors of direct images along a proper factor** come from tensor products with direct
images from closed subschemes of products of projective lines. -/
theorem IsPushed.exists_isCharacteristic_of_chow (hV : IsPushed s π β) (hβ : IsCharacteristic β χ ξ)
    (hs : HasDirectImages s) (t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory)
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of k)) → Prop) (hline : C (projectiveLine k).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of k)) (r : R ⟶ Spec (.of k)),
      C q → C r → C (pullback.fst q r ≫ q)) :
    ∃ (S T : Over (Spec (.of k))) (g : S ⟶ Γ) (i : S ⟶ T) (L : Crystals (schemePoints S))
      (K : Crystals (schemePoints Γ)) (W : Crystals Z) (γ : A →ₐ[k] End W), IsProper g.left ∧
        IsClosedImmersion i.left ∧ C T.hom ∧ IsDirectImage (schemeMap g) L K ∧
        IsPushed s (tensorAction ((pull t).obj K) π) γ ∧ IsCharacteristic γ χ ξ := by
  by_contra H
  let Q : ObjectProperty (Crystals (schemePoints Γ)) := fun K => ∀ (n : ℤ) (W : Crystals Z)
    (γ : A →ₐ[k] End W), IsPushed s (tensorAction ((pull t).obj (K⟦n⟧)) π) γ →
      ¬ IsCharacteristic γ χ ξ
  have hiso {K K' : Crystals (schemePoints Γ)} (e : K ≅ K') {W : Crystals Z}
      {γ : A →ₐ[k] End W} (h : IsPushed s (tensorAction ((pull t).obj K) π) γ) :
      IsPushed s (tensorAction ((pull t).obj K') π) γ :=
    h.of_actionIso (.tensor ((pull t).mapIso e) (.refl π)) (.refl γ)
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h n W γ hW => h n W γ (hiso ((shiftFunctor _ n).mapIso e.symm) hW)⟩
  have hQ (J : Type u) : Q.IsClosedUnderColimitsOfShape (Discrete J) := by
    refine .mk' ?_
    rintro _ ⟨F, hF⟩ n W γ hW hγ
    let M (j : J) := F.obj ⟨j⟩
    let Φ := shiftFunctor (Crystals (schemePoints Γ)) n ⋙ pull t ⋙ tensorRight P
    have e₁ : ∐ M ≅ colimit F := HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)
    let e : Φ.obj (∐ M) ≅ ∐ fun j => Φ.obj (M j) := (asIso (sigmaComparison Φ M)).symm
    choose W' γ' hW' using fun j =>
      hs.exists_isPushed (tensorAction ((pull t).obj ((M j)⟦n⟧)) π)
    obtain ⟨j, hj⟩ := IsPushed.exists_isCharacteristic_of_coproduct
      (α' := fun j => tensorAction ((pull t).obj ((M j)⟦n⟧)) π) (fun j a => by
        have h : Sigma.ι (fun j => Φ.obj (M j)) j ≫ e.inv = Φ.map (Sigma.ι M j) :=
          ι_comp_sigmaComparison Φ M j
        have h' := whisker_exchange ((pull t).map ((shiftFunctor _ n).map (Sigma.ι M j))) (π a)
        have h'' : Φ.map (Sigma.ι M j) ≫ e.hom = Sigma.ι (fun j => Φ.obj (M j)) j := by
          rw [← h, Category.assoc, e.inv_hom_id, Category.comp_id]
        exact (congrArg (_ ≫ ·) h''.symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom) h').trans ((Category.assoc _ _ _).trans
            ((congrArg (· ≫ _ ≫ e.hom) h.symm).trans (Category.assoc _ _ _))))))
      ((hiso ((shiftFunctor _ n).mapIso e₁.symm) hW).of_actionIso
        ⟨e, comp_hom_transportAction e _⟩ (.refl γ)) hW' hγ
    exact hF ⟨j⟩ n _ _ (hW' j) hj
  have : Q.IsTriangulated :=
    { exists_zero := ⟨∐ (PEmpty.elim : PEmpty → Crystals (schemePoints Γ)),
        (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j => j.elim),
        Q.prop_colimit _ fun j => j.as.elim⟩
      isStableUnderShiftBy := fun m => ⟨fun K hK n W γ hW =>
        hK (m + n) W γ (hiso ((shiftFunctorAdd _ m n).symm.app K) hW)⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n W γ hW hγ => by
        let T' := (tensorRight P).mapTriangle.obj ((pull t).mapTriangle.obj
          ((Triangle.shiftFunctor _ n).obj T))
        have hT' : T' ∈ distTriang _ := (tensorRight P).map_distinguished _
          ((pull t).map_distinguished _ (Triangle.shift_distinguished T hT n))
        obtain ⟨W₁, γ₁, hW₁⟩ := hs.exists_isPushed (tensorAction ((pull t).obj (T.obj₁⟦n⟧)) π)
        obtain ⟨W₃, γ₃, hW₃⟩ := hs.exists_isPushed (tensorAction ((pull t).obj (T.obj₃⟦n⟧)) π)
        exact (IsPushed.isCharacteristic_of_distinguished hs hT'
          (fun a => whisker_exchange ((pull t).map _) (π a))
          (fun a => whisker_exchange ((pull t).map _) (π a)) hW₁ hW hW₃ hγ).elim
            (h₁ n _ _ hW₁) (h₃ n _ _ hW₃) }
  exact prop_of_chow C hline hprod Q (fun S T g i hg hi hT L K hK n W γ hW hγ => H
    ⟨S, T, g, i, L⟦n⟧, K⟦n⟧, W, γ, hg, hi, hT, hK.shift n, hW, hγ⟩) (𝟙_ _) 0 V β
      (hiso ((shiftFunctorZero _ ℤ).symm.app _) (hV.of_actionIso
        (actionIso_tensor_unit π t) (.refl β))) hβ

end SatakeTheory.Transforms

end
