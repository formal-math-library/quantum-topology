import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.StrictHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CompletionDescent
import Canon.PrTensor.Presentation.MoritaPr
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.ModelEquivalence
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# Properties of cells along levelwise equivalences

A property of symmetric monoidal complete fold Segal spaces that depends on their cells alone goes
along natural families of maps that are equivalences of cells, also between universes.  If it also
lifts along levelwise trivial fibrations, it goes along levelwise equivalences.

## Main results

* `PrTensor.GoesAlongCells`: the property goes along equivalences of cells.
* `PrTensor.GoesAlongCells.of_isLevelwiseEquivalent`: it goes along levelwise equivalences.
-/

universe a b v v'

open CategoryTheory HigherCat
open BraidedDualizability.BrTensModel.Small (UTrans isSymmetricMonoidalComplete_target)
open BraidedDualizability.FFTEngine (isSymmetricMonoidalComplete_of_families)
open BraidedDualizability.Transport (IsLevelTrivialFibration isEquivalentObj_self
  isSymmetricMonoidalComplete_of_levelwise)
open ComparisonTheorems.TCPresentation (ofHom exists_gammaSpan_of_eqvGen)

namespace PrTensor

/-- A bijective family of maps of spaces with Kan levels is an equivalence of cells. -/
theorem isCellEquivalence_of_isBijective : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{a} n}
    {Y : NUpleSimplicialSpace.{b} n} {T : UTrans X Y} (_ : T.IsBijective)
    (_ : ∀ K, SSet.KanComplex (X.obj K)), UTrans.IsCellEquivalence T
  | n, X, Y, T, hT, kX => by
    have h₁ : ∀ y, ∃ x, IsEquivalentObj Y (T.obj x) y := fun y => by
      obtain ⟨x, rfl⟩ := T.obj_surjective hT y
      exact ⟨x, isEquivalentObj_self Y _⟩
    have h₂ : ∀ x x', IsEquivalentObj Y (T.obj x) (T.obj x') → IsEquivalentObj X x x' :=
      fun x x' h => (T.inv hT).isEquivalentObj (T.inv_obj hT x) (T.inv_obj hT x') h
    cases n with
    | zero =>
      have : SSet.KanComplex X.core := kX _
      exact ⟨h₁, h₂, BraidedDualizability.BrTensModel.Small.isHomotopyDiscrete_of_bijective
        (T.app _) (hT _)⟩
    | succ n =>
      exact ⟨h₁, h₂, fun x y => isCellEquivalence_of_isBijective
        (UTrans.isBijective_homSpace _ hT _ _) (kanComplex_homSpace_obj kX x y)⟩

/-- Two properties of functors from Segal's category, each of one universe, of which the first goes
to the second along natural families of maps to symmetric monoidal complete fold Segal spaces that
are equivalences of the cells of the values at `⟨1⟩`. -/
def GoesAlongCells {n : ℕ} (Φ : (SegalGamma ⥤ NUpleSimplicialSpace.{a} n) → Prop)
    (Ψ : (SegalGamma ⥤ NUpleSimplicialSpace.{b} n) → Prop) : Prop :=
  ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} n} {B : SegalGamma ⥤ NUpleSimplicialSpace.{b} n}
    (U : ∀ m, UTrans (A.obj m) (B.obj m)),
    (∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (B.map φ)) →
      IsSymmetricMonoidalComplete B → UTrans.IsCellEquivalence (U (1 : ℕ)) → Φ A → Ψ B

variable {n : ℕ} {Φ : (SegalGamma ⥤ NUpleSimplicialSpace.{v} n) → Prop}
  {Θ : (SegalGamma ⥤ NUpleSimplicialSpace.{v'} n) → Prop}

/-- A property that goes along equivalences of cells goes along natural bijections. -/
theorem GoesAlongCells.of_isBijective (h : GoesAlongCells Φ Θ)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} n}
    (U : ∀ m, UTrans (A.obj m) (B.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (B.map φ))
    (hb : ∀ m, (U m).IsBijective) (hA : IsSymmetricMonoidalComplete A) (hΦ : Φ A) : Θ B :=
  h U hU (isSymmetricMonoidalComplete_of_families U hU hb hA)
    (isCellEquivalence_of_isBijective (hb _) fun K => (hA.2 _).2.1 K.unop) hΦ

/-- A property that goes along equivalences of cells and lifts along levelwise trivial fibrations
goes along levelwise equivalences, whatever the universes of the spaces. -/
theorem GoesAlongCells.of_isLevelwiseEquivalent
    {Ψ : (SegalGamma ⥤ NUpleSimplicialSpace.{max v v'} n) → Prop} (h₁ : GoesAlongCells Θ Ψ)
    (h₂ : GoesAlongCells Ψ Ψ) (h₃ : GoesAlongCells Ψ Φ)
    (hΨ : ∀ {A B : SegalGamma ⥤ NUpleSimplicialSpace.{max v v'} n} (b : A ⟶ B),
      (∀ m, IsLevelTrivialFibration (b.app m)) → IsSymmetricMonoidalComplete A → Ψ B → Ψ A)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} n}
    (h : IsLevelwiseEquivalent A B) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (hB : IsSymmetricMonoidalComplete B) (hΘ : Θ B) : Φ A := by
  obtain ⟨C, f, g, h⟩ := h
  let A' := A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v'}
  let B' := B ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v}
  let U : ∀ m, UTrans (B.obj m) (B'.obj m) :=
    fun _ => ⟨fun _ => ⟨fun _ => ULift.up, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have hU : ∀ m, (U m).IsBijective := fun _ _ _ => Equiv.ulift.symm.bijective
  have hB' : IsSymmetricMonoidalComplete B' :=
    isSymmetricMonoidalComplete_of_families U (fun _ _ _ _ => rfl) hU hB
  have kA' : ∀ m K, SSet.KanComplex ((A'.obj m).obj K) :=
    fun m K => (SSet.Ulift.kanComplex_iff.{v'} _).2 (kA m K)
  obtain ⟨E, s, t, kE, hs, ht⟩ := exists_gammaSpan_of_eqvGen (X := A') (Y := B')
    (.trans _ _ _ (.rel _ _ ⟨f, fun m K ↦ (h m K).1⟩)
      (.symm _ _ (.rel _ _ ⟨g, fun m K ↦ (h m K).2⟩))) kA' fun m K => (hB'.2 m).2.1 K.unop
  obtain ⟨F, -, p, q, -, -, kF, hp, hq⟩ := FusionFieldTheory.exists_trivialFibration_factorisation
    t ht kE fun m K => (hB'.2 m).2.1 K.unop
  have hF := isSymmetricMonoidalComplete_of_levelwise q kF
    (fun m => (hq m).isWeakEquivalence_app) hB'
  have hr : ∀ m K, IsWeakEquivalence (((p ≫ s).app m).app K) :=
    fun m K => ((hp m).isWeakEquivalence_app K).comp (hs m K)
  have hA' := isSymmetricMonoidalComplete_target (p ≫ s) kA' hr hF
  have key : Ψ A' := h₂ (fun m => ofHom ((p ≫ s).app m))
    (fun φ K m x => ConcreteCategory.congr_hom (congr_app (congr_app ((p ≫ s).naturality φ) K) m) x)
    hA' (UTrans.isCellEquivalence_of_factor.{max v v', max v v'} (D := ofHom (𝟙 (A'.obj (1 : ℕ))))
      (fun _ _ _ => rfl) (fun _ _ => Function.bijective_id) ⟨hF.2 _, hA'.2 _, hr _⟩)
    (hΨ q hq hF (h₁.of_isBijective U (fun _ _ _ _ => rfl) hU hB hΘ))
  exact h₃.of_isBijective (fun m => UTrans.down (A.obj m)) (fun _ _ _ _ => rfl)
    (fun _ => UTrans.isBijective_down _) hA' key

end PrTensor
