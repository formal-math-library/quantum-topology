import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BesideProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TimesFirstFactor
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemSpaces

/-!
# Direct images of values on local systems as universal maps

Let a symmetric sheaf on tuples of points be the direct image of the values of a symmetric sheaf
near tuples at local systems, times a sheaf.  Then it is universal for maps from crystals on tuples
beside the structure sheaf to the value of the symmetric colour.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valueTimesSheaf`, `SatakeTheory.MainEquivalence.valueBeside`: values
  times a sheaf on local systems, and times a sheaf on local systems without points.
* `SatakeTheory.MainEquivalence.exists_systemUnit`: direct images as universal maps.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- The values of a symmetric sheaf near tuples at local systems, times a sheaf on local systems. -/
abbrev valueTimesSheaf {ι : Type u} (hev : ∀ σ : Equiv.Perm ι,
      Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ) ≫ restrictToTuple X W _ =
        restrictToTuple X W _ ≫ spreadDiagonal X W σ)
    (Q : ActedSheaf (s := fun σ : Equiv.Perm ι => spreadDiagonal X W σ)
      fun σ τ => (spreadDiagonal_comp X W τ σ).symm) (E : sheafColours (localSystems X W)) :
    ActedSheaf (s := fun σ : Equiv.Perm ι => Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ))
      fun σ τ => prodMap_of_comp (localSystems X W) (tuplesDiagonal_comp X τ σ).symm :=
  ActedSheaf.timesFst (s := fun σ : Equiv.Perm ι => tuplesDiagonal X σ)
    (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (Q.pullback _ (restrictToTuple X W _) hev) E

variable {n : ℕ} (hev : ∀ σ : Equiv.Perm (Labels.{u} n),
    Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ) ≫ restrictToTuple X W _ =
      restrictToTuple X W _ ≫ spreadDiagonal X W σ)
  {Q : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X W σ)
    fun σ τ => (spreadDiagonal_comp X W τ σ).symm}

/-- The values of a symmetric sheaf near tuples at local systems, times a sheaf on local systems
without points. -/
abbrev valueBeside (D : sheafColours (localSystemsWithTuples X W (ULift.{u} (Fin 0)))) :
    ActedSheaf (BundleRead.relabel_mul (G := systemSpaces X W) (labelPerm.{u} n)) :=
  (ActedSheaf.pullback Q _ (restrictToTuple X W _) hev).tensor
    (.ofBase (fun σ => (systemSpaces X W).relabel_elim0 (labelPerm n σ)) D)

variable {hev} {E : sheafColours (localSystems X W)}
  {M : MainEquivalence.TupleSheaf X (Labels.{u} n)}
  {α : (colourPullback (Prestack.prod.snd (localSystems X W) _)).obj M.obj ⟶
    (valueTimesSheaf hev Q E).obj} (hα : IsDirectImage _ α)
  (hM : ∀ σ : Equiv.Perm (Labels.{u} n),
    (colourPullback (Prestack.prod.snd (localSystems X W) _)).map (M.move σ).hom ≫
      pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) α =
        α ≫ ((valueTimesSheaf hev Q E).move σ).hom)
  {N : ActedSheaf (BundleRead.relabel_mul (G := systemSpaces X W) (labelPerm.{u} n))}
  {θ : N.obj ≅ (valueBeside hev (Q := Q) ((colourPullback (forgetTuple X W _)).obj E)).obj}

include hα hM in
/-- **Direct images of values on local systems** are universal for maps from crystals beside the
structure sheaf. -/
theorem exists_systemUnit
    (hθ : N.IsEquivariant (valueBeside hev (Q := Q) ((colourPullback (forgetTuple X W _)).obj E))
      θ.hom) :
    ∃ β : ((systemSpaces X W).beside M (𝟙_ _)).obj ⟶ N.obj,
      (∀ A, Function.Bijective fun φ : A ⟶ M.obj =>
        (colourPullback ((systemSpaces X W).tuple (n + 1))).map φ ▷ _ ≫ β) ∧
      ((systemSpaces X W).beside M (𝟙_ _)).IsEquivariant N β := by
  have h : (systemSpaces X W).relabel (Fin.elim0 : Fin 0 → Fin (n + 1)) ≫
      forgetTuple X W (ULift.{u} (Fin 0)) = Prestack.prod.fst (localSystems X W) _ :=
    tupleChange_forgetTuple X W _
  have h₁ := ActedSheaf.isEquivariant_besideIso (ht := BundleRead.relabel_mul
    (G := systemSpaces X W) (labelPerm.{u} n)) h (Iso.refl ((colourPullback _).obj E))
      (fun σ => (systemSpaces X W).relabel_elim0 (labelPerm n σ))
        (fun σ : Equiv.Perm (Labels.{u} n) => prodMap_fst (localSystems X W)
          (tuplesDiagonal X σ)) (ActedSheaf.pullback Q _ (restrictToTuple X W _) hev)
  exact ActedSheaf.exists_besideUnit (hs := BundleRead.relabel_mul (G := systemSpaces X W)
    (labelPerm.{u} n)) (fun σ => (systemSpaces X W).relabel_tuple (labelPerm n σ))
      (fun σ => (systemSpaces X W).relabel_elim0 (labelPerm n σ)) hα hM
        (θ := (θ ≪≫ ActedSheaf.besideIso h (Iso.refl _) _).symm)
        (ActedObject.IsEquivariant.inv (hθ.comp h₁))

end SatakeTheory.MainEquivalence
