import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedMaps
import Canon.Lemmas.MainEquivalence.Reducible.DescendedFunctors

/-!
# Functors between crystals on open parts

An exact functor on half-twisted crystals gives one from the crystals on an open part `U'` to those
on an open part `U` if its values vanish over `U` at the crystals that vanish over `U'`.

## Main result

* `MainEquivalence.exists_comp_pullHalfTwisted_iso`
-/

universe u

open CategoryTheory Limits Pretriangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement SatakeTheory SatakeTheory.MainEquivalence
open SatakeTheory.OneLabel (ZeroOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k} {L : StackLine B}
  {U U' : ObjectProperty B.obj}

/-- The inverse image of a crystal that vanishes over a part to this part is zero. -/
theorem isZero_pullHalfTwisted_restrictPointsι (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b)
    {A : StableHomotopy (isStableCategory_halfTwisted L)}
    (hA : ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj A)) :
    IsZero ((pullHalfTwisted (restrictPointsι B U hU)
      (.refl (L.pullback (restrictPointsι B U hU)))).obj A) := by
  let ι := restrictPointsι B U hU
  have h : IsZero ((pullbackCrystals (squareRootGerbeMap ι (.refl (L.pullback ι)))).obj
      ((ofHalfTwisted L).obj A)) := isZero_iff_zeroOver_univ.2 <|
    (zeroOver_pullback_iff (O := Set.univ)).2 fun y hy => hA y <| by
      obtain ⟨-, z, hz⟩ := hy
      exact hz ▸ (SquareRootPoint.point z).2
  exact IsZero.of_full_of_faithful_of_isZero (ofHalfTwisted (L.pullback ι)) _
    (h.of_iso (eqToIso (Functor.congr_obj (pullHalfTwisted_comp_ofHalfTwisted ι (.refl _)) A)))

/-- **Exact functors descend to open parts**, from `U'` to `U`, if they take the crystals that
vanish over `U'` to crystals that vanish over `U`. -/
theorem exists_comp_pullHalfTwisted_iso (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b)
    (hU' : B.IsOpenPart U')
    (hB : ∀ a : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj a) →
      ∃ x : (squareRootGerbe L).obj,
        Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧ Nonempty (x ⟶ a))
    {F : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ A, ZeroOver {y | U' (SquareRootPoint.point y)} ((ofHalfTwisted L).obj A) →
      ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj (F.obj A))) :
    ∃ S, Nonempty (F ⋙ pullHalfTwisted (restrictPointsι B U hU)
        (.refl (L.pullback (restrictPointsι B U hU))) ≅
      pullHalfTwisted (restrictPointsι B U' hU'.of_hom)
        (.refl (L.pullback (restrictPointsι B U' hU'.of_hom))) ⋙ S) := by
  let R := pullHalfTwisted (restrictPointsι B U hU) (.refl (L.pullback (restrictPointsι B U hU)))
  let R' := pullHalfTwisted (restrictPointsι B U' hU'.of_hom)
    (.refl (L.pullback (restrictPointsι B U' hU'.of_hom)))
  have h₀ : B.IsOpenPart fun a => Subsingleton (B.p.obj a) :=
    { of_hom := fun f _ => (B.p.map f).hom.toRingHom.codomain_trivial
      exists_ideal := fun x => ⟨⊥, fun y f => by
        rw [Ideal.map_bot]
        exact (Submodule.subsingleton_iff _).symm.trans subsingleton_iff_bot_eq_top.symm⟩ }
  refine Functor.exists_iso_comp_of_bijective (R := R') (F := F ⋙ R) (fun K => ?_)
    fun {A A'} f hf => ?_
  · obtain ⟨S, -, h, hS⟩ := exists_pullHalfTwisted_iso h₀ hU' hB (K := K) zeroOver_subsingleton
    exact ⟨S, h, hS⟩
  · obtain ⟨C, q, d, hC⟩ := distinguished_cocone_triangle f
    have h₁ : IsZero (R'.obj C) := (Triangle.isZero₃_iff_isIso₁ _ (R'.map_distinguished _ hC)).2 hf
    have h₂ := isZero_pullHalfTwisted_restrictPointsι hU
      (hF C (zeroOver_of_isZero_pullHalfTwisted hU'.of_hom h₁))
    exact (Triangle.isZero₃_iff_isIso₁ _ ((F ⋙ R).map_distinguished _ hC)).1 h₂

end MainEquivalence
