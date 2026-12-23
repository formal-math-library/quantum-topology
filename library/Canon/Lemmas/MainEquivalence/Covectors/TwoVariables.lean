import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Covectors of the values of functors of two variables

An algebra acts on the first argument of a functor of two variables with values in modules over the
operators, which is homological in the second one and preserves coproducts there. If the second
argument is built from some objects, then the covectors of the value are covectors of the values on
the translates of these objects.

## Main definition

* `DerivedGeometry.argumentAction`: the action on the value.

## Main result

* `DerivedGeometry.CoordinateSystem.IsCharacteristic.exists_of_localizing`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated TensorProduct ZeroObject

namespace DerivedGeometry

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] {n : ℕ} {c : CoordinateSystem k R (Fin n)} {K : Type*} [CommRing K] [IsDomain K]
  {q : A ⊗[k] R →+* K} {η : Fin n → K} {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞]
  [Linear k 𝒞] {T : 𝒞 ⥤ 𝒟 ⥤ ModuleCat.{u} (differentialOperators k R)}
  [∀ N, (T.flip.obj N).Additive] [∀ N, (T.flip.obj N).Linear k] {F : 𝒞} (α : A →ₐ[k] End F)

variable (T) in
/-- The action on a value of a functor of two variables. -/
abbrev argumentAction (N : 𝒟) : A →ₐ[k] End ((T.obj F).obj N) :=
  ((T.flip.obj N).mapEndAlgHom F).comp α

namespace CoordinateSystem

variable {α}

/-- Isomorphic second arguments. -/
theorem isCharacteristic_argumentAction_iff {N N' : 𝒟} (e : N ≅ N') :
    c.IsCharacteristic (argumentAction T α N) q η ↔
      c.IsCharacteristic (argumentAction T α N') q η :=
  isCharacteristic_iff_of_iso ((T.obj F).mapIso e) fun a => ((T.map (α a)).naturality e.hom).symm

variable [Preadditive 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟] [(T.obj F).IsHomological]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) (T.obj F)] [IsNoetherianRing (A ⊗[k] R)]

/-- **Covectors of values on objects that are built from some others** are covectors of the values
on the translates of these. -/
theorem IsCharacteristic.exists_of_localizing {ι : Type u} {G : ι → 𝒟} {N : 𝒟}
    (hN : Triangulated.localizing G N) (h : c.IsCharacteristic (argumentAction T α N) q η) :
    ∃ (i : ι) (m : ℤ), c.IsCharacteristic (argumentAction T α ((G i)⟦m⟧)) q η := by
  by_contra! hG
  let P : ObjectProperty 𝒟 := fun N => ∀ m : ℤ, ¬c.IsCharacteristic (argumentAction T α (N⟦m⟧)) q η
  have h₁ : P.IsClosedUnderIsomorphisms := ⟨fun {N N'} e hN m h =>
    hN m ((isCharacteristic_argumentAction_iff ((shiftFunctor 𝒟 m).mapIso e)).2 h)⟩
  have h₂ (J : Type u) : P.IsClosedUnderColimitsOfShape (Discrete J) := ⟨fun X ⟨p⟩ m h => by
    let V := shiftFunctor 𝒟 m ⋙ T.obj F
    have hc : IsColimit (Cofan.mk (V.obj X) fun j => V.map (p.ι.app ⟨j⟩)) :=
      .ofIsoColimit ((IsColimit.precomposeInvEquiv Discrete.natIsoFunctor _).symm
        (isColimitOfPreserves V p.isColimit)) (Cocone.ext (Iso.refl _))
    obtain ⟨j, h⟩ := h.exists_of_iSup_range (γ := fun j => argumentAction T α ((p.diag.obj ⟨j⟩)⟦m⟧))
      (fun j a => ((T.map (α a)).naturality _).symm) (ModuleCat.iSup_range_eq_top_of_isColimit hc)
    exact p.prop_diag_obj ⟨j⟩ m h⟩
  have h₃ : P.IsStableUnderShift ℤ := ⟨fun j => ⟨fun N hN m h => hN (j + m)
    ((isCharacteristic_argumentAction_iff ((shiftFunctorAdd 𝒟 j m).app N)).2 h)⟩⟩
  have h₄ : P.IsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ m h => by
    let := Functor.ShiftSequence.tautological (T.obj F) ℤ
    have hex := (T.obj F).homologySequence_exact₂ S hS m
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
    exact (h.of_exact (fun a => ((T.map (α a)).naturality _).symm)
      (fun a => ((T.map (α a)).naturality _).symm) hex).elim (h₁ m) (h₃ m)
  have h₅ : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero 𝒟, fun m h => by
        have h₀ := (Submodule.subsingleton_iff (differentialOperators k R)).2
          (ModuleCat.isZero_iff_subsingleton.1
            ((shiftFunctor 𝒟 m ⋙ T.obj F).map_isZero (isZero_zero 𝒟)))
        obtain ⟨⟨⟩, -⟩ := h.exists_of_iSup_range (J := Empty) (P := fun _ => .of _ PUnit)
          (γ := nofun) (f := nofun) nofun (h₀.elim _ _)⟩ }
  exact hN P h₅ h₁ h₂ hG 0 ((isCharacteristic_argumentAction_iff ((shiftFunctorZero 𝒟 ℤ).app N)).2
    h)

end CoordinateSystem

end DerivedGeometry

end
