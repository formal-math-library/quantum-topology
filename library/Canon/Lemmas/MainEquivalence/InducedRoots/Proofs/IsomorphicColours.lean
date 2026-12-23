import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComposedColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingColours

/-!
# Comparisons of isomorphic colours on the chains that lose a given degree

Let comparisons of colours commute with isomorphisms of the colours.  If one of them is an
isomorphism on the chains that lose a given degree, so is the other one.

## Main results

* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.isIso_map_letter_iff`
* `SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.of_commutes`,
  `SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.precomp`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad InfinityCat
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence

section Readings

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂}
  {C C' : FactorisationOperad.{u + 1}}

/-- The map of colours beside given labels is over the identity. -/
theorem isHomLift_besideHom {f : T₁ ⟶ K₁} (hf : P₁.IsHomLift (𝟙 C) f) {X : PlainOperator.{u + 1}}
    (h : P₁.obj T₁ = X.points) (h' : P₁.obj K₁ = X.points)
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (Y : RootTuple ρ)
    (e : PlainOperator.toHecke.obj X = Y.tuple.whole) :
    (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 Y)) (ColourComparison.besideHom hf h h') :=
  IsHomLift.of_fac' (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke) _ _ e e (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (PlainOperator.toHecke.map_id X).trans (eqToHom_trans e e.symm).symm)

/-- An isomorphism of colours, beside given labels. -/
def besideIso {f : T₁ ⟶ K₁} [IsIso f] (hf : P₁.IsHomLift (𝟙 C) f) {X : PlainOperator.{u + 1}}
    (h : P₁.obj T₁ = X.points) (h' : P₁.obj K₁ = X.points)
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (Y : RootTuple ρ)
    (e : PlainOperator.toHecke.obj X = Y.tuple.whole) :
    (⟨Y, ⟨X, T₁, h⟩, e⟩ : BaseChange (RootTuple.operator ρ)
      (BaseChange.toBase PlainOperator.colours P₁ ⋙ PlainOperator.toHecke)) ≅
        ⟨Y, ⟨X, K₁, h'⟩, e⟩ where
  hom := ⟨𝟙 Y, ColourComparison.besideHom hf h h', isHomLift_besideHom hf h h' Y e⟩
  inv :=
    have hf' : P₁.IsHomLift (𝟙 C) (inv f) := inferInstance
    ⟨𝟙 Y, ColourComparison.besideHom hf' h' h, isHomLift_besideHom hf' h' h Y e⟩
  hom_inv_id := BaseChange.Hom.ext (Category.comp_id _)
    (BaseChange.Hom.ext (Category.comp_id _) (IsIso.hom_inv_id f))
  inv_hom_id := BaseChange.Hom.ext (Category.comp_id _)
    (BaseChange.Hom.ext (Category.comp_id _) (IsIso.inv_hom_id f))

/-- **Comparisons that commute with isomorphisms of colours** are isomorphisms in the same
places. -/
theorem ColourComparison.Commutes.isIso_map_letter_iff {c : ColourComparison R₁ R₂ T₁ T₂}
    {d : ColourComparison R₁ R₂ K₁ K₂} {f₁ : T₁ ⟶ K₁} {f₂ : T₂ ⟶ K₂} [IsIso f₁] [IsIso f₂]
    (h : c.Commutes d f₁ f₂) (e₁ : P₁.IsHomLift (𝟙 C) f₁) (e₂ : P₂.IsHomLift (𝟙 C') f₂) {n : ℕ}
    (h₁ : P₁.obj T₁ = (heckeObject n).points) (h₂ h₁' h₂') {D : Type*} [Category* D] (F : _ ⥤ D) :
    IsIso (F.map (c.letter h₁ h₂)) ↔ IsIso (F.map (d.letter h₁' h₂')) :=
  let X : PlainOperator.{u + 1} := ⟨(heckeObject.{u + 1} n).points, 0⟩
  let Y := RootTuple.single (toActingColour (heckeMap.{u + 1} n) (i := (0 : Fin 1)) rfl)
  Comparison.Commutes.isIso_map_app_iff (c := c.app (X := X) h₁ h₂)
    (d := d.app (X := X) h₁' h₂') rfl
    (h (𝟙 X) h₁ h₂ h₁' h₂' (besideHom (X := X) e₁ h₁ h₁').isHomLift
      (besideHom (X := X) e₂ h₂ h₂').isHomLift)
    ((R₁.read _).mapIso (besideIso (X := X) e₁ h₁ h₁' Y rfl)).isIso_hom
    ((R₂.read _).mapIso (besideIso (X := X) e₂ h₂ h₂' Y rfl)).isIso_hom F

end Readings

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂} {T₁ K₁ : 𝒳₁} {T₂ K₂ : 𝒳₂}
  {κ : ColourComparison R₁ R₂ K₁ K₂} {W : FDComod.{u, u} k H₁} {w : ℤ}
  {C C' : FactorisationOperad.{u + 1}}

/-- **A comparison that commutes with isomorphisms of colours** is an isomorphism on the chains that
lose a degree if the other one is. -/
theorem _root_.SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.of_commutes
    (hκ : κ.IsIsoLosing hG hM W w) {c : ColourComparison R₁ R₂ T₁ T₂} {f₁ : T₁ ⟶ K₁} {f₂ : T₂ ⟶ K₂}
    [IsIso f₁] [IsIso f₂] (h : c.Commutes κ f₁ f₂) (e₁ : P₁.IsHomLift (𝟙 C) f₁)
    (e₂ : P₂.IsHomLift (𝟙 C') f₂) : c.IsIsoLosing hG hM W w :=
  fun h₁ h₂ => (h.isIso_map_letter_iff e₁ e₂ h₁ h₂
    ((ColourComparison.obj_eq_of_isHomLift_id e₁).symm.trans h₁)
    ((ColourComparison.obj_eq_of_isHomLift_id e₂).symm.trans h₂) _).2 (hκ _ _)

/-- **A comparison after an isomorphism of colours** is an isomorphism where it was one. -/
theorem _root_.SatakeTheory.MainEquivalence.ColourComparison.IsIsoLosing.precomp
    (hκ : κ.IsIsoLosing hG hM W w) {f : T₁ ⟶ K₁} [IsIso f] (hf : P₁.IsHomLift (𝟙 C) f) :
    (κ.precomp f hf).IsIsoLosing hG hM W w :=
  have h : (κ.precomp f hf).Commutes κ (𝟙 T₁ ≫ f) (𝟙 K₂) :=
    (ColourComparison.commutes_precomp_iff hf).1 fun g => (κ.precomp f hf).commutes g
  hκ.of_commutes hG hM h (C := C) (inferInstanceAs (P₁.IsHomLift (𝟙 C) (𝟙 T₁ ≫ f)))
    (IsHomLift.id rfl)

end MainEquivalence

end
