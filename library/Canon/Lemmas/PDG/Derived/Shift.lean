import Canon.Lemmas.PDG.Derived.Compact
import Canon.Lemmas.PDG.Derived.ModCategory
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The shift on the derived category

The shift of p-DG modules descends to the homotopy category and to the derived category, where it
is an equivalence with the opposite shift as inverse (`PDG.derivedShiftEquiv`). It preserves
compactness when there are coproducts (`PDG.IsCompact.shift`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- The shift on the homotopy category. -/
def homotopyShift (A : Alg k p δ) (t : ℤ) : HomotopyCategory A ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift _ (Mod.shiftFunctor A t ⋙ toHomotopy A)
    fun _ _ _ _ h =>
    (functor_map_eq_iff _ _).2
      ((Mod.isNullHomotopic_shift t (R := A.carrier) h).congr fun _ => rfl)

/-- The shift of a quasi-isomorphism is one. -/
theorem isQuasiIso_shift {M N : Mod A} {f : M ⟶ N} (t : ℤ) (hf : IsQuasiIso f) :
    IsQuasiIso ((Mod.shiftFunctor A t).map f) := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ := hf
  exact ⟨g, fun i n hn => hg _ n hn, hgd, Mod.isNullHomotopic_shift t h₁,
    Mod.isNullHomotopic_shift t h₂⟩

/-- The shift followed by localisation inverts the quasi-isomorphisms. -/
theorem homotopyShift_inverts (A : Alg k p δ) (t : ℤ) :
    (quasiIso A).IsInvertedBy (homotopyShift A t ⋙ (derivedQ A)) := by
  rintro X Y φ ⟨f, hf, rfl⟩
  exact Localization.inverts (derivedQ A) (quasiIso A)
    ((homotopyShift A t).map ((toHomotopy A).map f))
    ⟨(Mod.shiftFunctor A t).map f, isQuasiIso_shift t hf, rfl⟩

/-- The shift on the derived category. -/
def derivedShift (A : Alg k p δ) (t : ℤ) : DerivedCategory A ⥤ DerivedCategory A :=
  Localization.lift (homotopyShift A t ⋙ (derivedQ A)) (homotopyShift_inverts A t) (derivedQ A)

instance (t : ℤ) : Localization.Lifting (derivedQ A) (quasiIso A)
    (homotopyShift A t ⋙ (derivedQ A)) (derivedShift A t) :=
  ⟨Localization.fac _ (homotopyShift_inverts A t) _⟩

/-- The shift in the derived category of a module. -/
def derivedShiftIso (M : Mod A) (t : ℤ) :
    (derivedShift A t).obj (toDerived M) ≅ toDerived (M.shift t) :=
  (Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ (derivedQ A))
    (derivedShift A t)).app _

/-- Two shifts of modules make one, naturally. -/
def Mod.shiftFunctorCompIso (A : Alg k p δ) (s t r : ℤ) (h : t + s = r) :
    Mod.shiftFunctor A s ⋙ Mod.shiftFunctor A t ≅ Mod.shiftFunctor A r :=
  NatIso.ofComponents (fun M => Mod.shiftShiftIso M s t r h) fun _ => rfl

/-- The shift by zero is the identity, naturally. -/
def Mod.shiftFunctorZeroIso (A : Alg k p δ) : Mod.shiftFunctor A 0 ≅ 𝟭 (Mod A) :=
  NatIso.ofComponents Mod.shiftZeroIso fun _ => rfl

/-- Two shifts make one on the homotopy category. -/
def homotopyShiftCompIso (A : Alg k p δ) (s t r : ℤ) (h : t + s = r) :
    homotopyShift A s ⋙ homotopyShift A t ≅ homotopyShift A r :=
  CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (Mod.shiftFunctorCompIso A s t r h) (toHomotopy A))

/-- The shift by zero is the identity on the homotopy category. -/
def homotopyShiftZeroIso (A : Alg k p δ) : homotopyShift A 0 ≅ 𝟭 (HomotopyCategory A) :=
  CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (Mod.shiftFunctorZeroIso A) (toHomotopy A))

/-- Two shifts make one on the derived category. -/
def derivedShiftCompIso (A : Alg k p δ) (s t r : ℤ) (h : t + s = r) :
    derivedShift A s ⋙ derivedShift A t ≅ derivedShift A r :=
  have : Localization.Lifting (derivedQ A) (quasiIso A)
      (homotopyShift A s ⋙ homotopyShift A t ⋙ (derivedQ A))
      (derivedShift A s ⋙ derivedShift A t) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.Lifting.iso (derivedQ A) (quasiIso A)
        (homotopyShift A s ⋙ (derivedQ A)) (derivedShift A s)) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Localization.Lifting.iso (derivedQ A) (quasiIso A)
        (homotopyShift A t ⋙ (derivedQ A)) (derivedShift A t))⟩
  Localization.liftNatIso (derivedQ A) (quasiIso A)
    (homotopyShift A s ⋙ homotopyShift A t ⋙ (derivedQ A))
    (homotopyShift A r ⋙ (derivedQ A)) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (homotopyShiftCompIso A s t r h) _)

/-- The shift by zero is the identity on the derived category. -/
def derivedShiftZeroIso (A : Alg k p δ) : derivedShift A 0 ≅ 𝟭 (DerivedCategory A) :=
  Localization.liftNatIso (derivedQ A) (quasiIso A) (homotopyShift A 0 ⋙ (derivedQ A))
    (derivedQ A) _ _
    (Functor.isoWhiskerRight (homotopyShiftZeroIso A) _ ≪≫ Functor.leftUnitor _)

/-- The shift is an equivalence of the derived category. -/
def derivedShiftEquiv (A : Alg k p δ) (t : ℤ) : DerivedCategory A ≌ DerivedCategory A :=
  CategoryTheory.Equivalence.mk (derivedShift A t) (derivedShift A (-t))
    ((derivedShiftZeroIso A).symm ≪≫ (derivedShiftCompIso A t (-t) 0 (neg_add_cancel t)).symm)
    (derivedShiftCompIso A (-t) t 0 (add_neg_cancel t) ≪≫ derivedShiftZeroIso A)

/-- The shift preserves compactness. -/
theorem IsCompact.shift [HasCoproducts.{u} (DerivedCategory A)] {M : Mod A}
    (h : IsCompact.{u} (toDerived M)) (t : ℤ) : IsCompact.{u} (toDerived (M.shift t)) :=
  (h.map (derivedShiftEquiv A t)).of_iso (derivedShiftIso M t)

end PDG
