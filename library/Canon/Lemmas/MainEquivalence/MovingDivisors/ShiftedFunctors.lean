import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Functors and shifts

Squares of functors with equivalences and endofunctors, such as shifts.

## Main results

* `CategoryTheory.Functor.nonempty_leftAdjoint_square`: left adjoints commute with equivalences.
* `CategoryTheory.Functor.nonempty_iso_of_restriction`: direct images of objects that are seen after
  restriction.
-/

open SatakeTheory.OneLabel

namespace CategoryTheory.Functor

variable {H H' C C' : Type*} [Category* H] [Category* H'] [Category* C] [Category* C'] {L : H ⥤ C}
  [L.IsEquivalence] {L' : H' ⥤ C'} [L'.IsEquivalence] {σ : H ⥤ H} {σ' : H' ⥤ H'}

/-- Conjugates of endofunctors commute with a functor if the endofunctors do. -/
theorem nonempty_conjugate_square {F : H ⥤ H'} {G : C ⥤ C'} (i : F ⋙ L' ≅ L ⋙ G)
    (c : σ ⋙ F ≅ F ⋙ σ') :
    Nonempty ((L.inv ⋙ σ ⋙ L) ⋙ G ≅ G ⋙ L'.inv ⋙ σ' ⋙ L') := by
  let e : L.inv ⋙ F ≅ G ⋙ L'.inv :=
    isoWhiskerLeft L.inv (isoWhiskerLeft F L'.asEquivalence.unitIso ≪≫ isoWhiskerRight i L'.inv) ≪≫
      isoWhiskerRight L.asEquivalence.counitIso (G ⋙ L'.inv)
  exact ⟨isoWhiskerLeft (L.inv ⋙ σ) i.symm ≪≫ isoWhiskerLeft L.inv (isoWhiskerRight c L') ≪≫
    isoWhiskerRight e (σ' ⋙ L')⟩

/-- Squares with equivalences and their inverses. -/
theorem nonempty_square_inv {F : H ⥤ H'} {G : C ⥤ C'} (i : L ⋙ G ≅ F ⋙ L') :
    Nonempty (G ⋙ L'.inv ≅ L.inv ⋙ F) :=
  ⟨isoWhiskerRight L.asEquivalence.counitIso.symm (G ⋙ L'.inv) ≪≫
    isoWhiskerLeft L.inv (isoWhiskerRight i L'.inv ≪≫
      isoWhiskerLeft F L'.asEquivalence.unitIso.symm)⟩

/-- Conjugates of endofunctors after the inverse. -/
theorem nonempty_conjugate_inv {D : Type*} [Category* D] {T : H ⥤ D} {τ : D ⥤ D}
    (c : σ ⋙ T ≅ T ⋙ τ) : Nonempty ((L.inv ⋙ σ ⋙ L) ⋙ L.inv ⋙ T ≅ (L.inv ⋙ T) ⋙ τ) :=
  ⟨isoWhiskerLeft (L.inv ⋙ σ) (isoWhiskerRight L.asEquivalence.unitIso.symm T) ≪≫
    isoWhiskerLeft L.inv c⟩

/-- Conjugates of equivalences are equivalences. -/
theorem isEquivalence_conjugate [σ.IsEquivalence] : (L.inv ⋙ σ ⋙ L).IsEquivalence :=
  inferInstance

/-- **A left adjoint commutes with equivalences** if its right adjoint does. -/
theorem nonempty_leftAdjoint_square {R : C ⥤ C'} {G : C' ⥤ C} (adj : R ⊣ G) {τ : C ⥤ C}
    {τ' : C' ⥤ C'} [τ.IsEquivalence] [τ'.IsEquivalence] (e : τ' ⋙ G ≅ G ⋙ τ) :
    Nonempty (τ ⋙ R ≅ R ⋙ τ') := by
  let i : τ'.inv ⋙ G ≅ G ⋙ τ.inv :=
    isoWhiskerLeft (τ'.inv ⋙ G) τ.asEquivalence.unitIso ≪≫
      isoWhiskerLeft τ'.inv (isoWhiskerRight e.symm τ.inv) ≪≫
        isoWhiskerRight τ'.asEquivalence.counitIso (G ⋙ τ.inv)
  exact ⟨(τ.asEquivalence.toAdjunction.comp adj).leftAdjointUniq
    ((adj.comp τ'.asEquivalence.toAdjunction).ofNatIsoRight i)⟩

/-- Shifts can be moved to the other side. -/
theorem nonempty_iso_shift_sub {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟] [HasShift 𝒟 ℤ]
    {F G : 𝒜 ⥤ 𝒟} {a b : ℤ} (e : F ⋙ shiftFunctor 𝒟 a ≅ G ⋙ shiftFunctor 𝒟 b) :
    Nonempty (F ≅ G ⋙ shiftFunctor 𝒟 (b - a)) :=
  ⟨F.rightUnitor.symm ≪≫
    isoWhiskerLeft F (shiftFunctorCompIsoId 𝒟 a (-a) (add_neg_cancel a)).symm ≪≫
      isoWhiskerRight e (shiftFunctor 𝒟 (-a)) ≪≫
        isoWhiskerLeft G (shiftFunctorAdd' 𝒟 b (-a) (b - a) (sub_eq_add_neg b a).symm).symm⟩

variable {ℳ 𝒮 ℬ 𝒟 : Type*} [Category* ℳ] [Category* 𝒮] [Category* ℬ] [Category* 𝒟] [HasShift 𝒟 ℤ]
  {A : ObjectProperty ℳ} {z : ℳ ⥤ ℬ}
  (hz : ∀ {M N}, A M → A N → Function.Bijective (z.map : (M ⟶ N) → _))

include hz in
/-- **Direct images of objects that are seen after restriction.**  Let `T` be an endofunctor that is
`σ` after restriction along `z`.  Then direct images of objects with the property `A` are those of
their values under `T`, up to `σ`. -/
theorem nonempty_iso_of_restriction {T σ : ℳ ⥤ ℳ} (hT : ∀ M, A M → A (T.obj M))
    (hσ : ∀ M, A M → A (σ.obj M)) (j : T ⋙ z ≅ σ ⋙ z) {R : ℳ ⥤ 𝒮} {σ' : 𝒮 ⥤ 𝒮}
    (l : σ ⋙ R ≅ R ⋙ σ') {c : 𝒮 ⥤ 𝒟} {a b : ℤ} (l' : σ' ⋙ c ≅ c ⋙ shiftFunctor 𝒟 a)
    {D : ℳ ⥤ 𝒟} (t : T ⋙ R ⋙ c ≅ D ⋙ shiftFunctor 𝒟 b) :
    Nonempty (A.ι ⋙ R ⋙ c ≅ A.ι ⋙ D ⋙ shiftFunctor 𝒟 (b - a)) := by
  have hE : IsEquivalenceOnto z A ⊥ := ⟨hz, fun h => h.elim⟩
  obtain ⟨m, -⟩ := hE.existsUnique_isoWhiskerRight (F := A.ι ⋙ T) (F' := A.ι ⋙ σ)
    (fun M => hT _ M.property) (fun M => hσ _ M.property) (isoWhiskerLeft A.ι j)
  exact nonempty_iso_shift_sub (F := A.ι ⋙ R ⋙ c) (G := A.ι ⋙ D)
    (isoWhiskerLeft (A.ι ⋙ R) l'.symm ≪≫ isoWhiskerLeft A.ι (isoWhiskerRight l.symm c) ≪≫
      isoWhiskerRight m.symm (R ⋙ c) ≪≫ isoWhiskerLeft A.ι t)

end CategoryTheory.Functor
