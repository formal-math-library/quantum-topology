import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.DeltaPoints

/-!
# Delta crystals along embeddings

A morphism of prestacks in groupoids that is an embedding on reduced points is injective on
isomorphism classes of rational points, and delta crystals pull back to delta crystals along it.

## Main results

* `MainEquivalence.nonempty_iso_of_iso_obj`: rational points with isomorphic images are isomorphic.
* `MainEquivalence.isDeltaCrystal_pullback`: pullbacks of delta crystals.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

namespace MainEquivalence

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hΦ : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

include hΦ

/-- **Rational points with isomorphic images are isomorphic**, for an embedding on reduced
points. -/
theorem nonempty_iso_of_iso_obj {a b : E.obj} (ha : Nonempty (E.p.obj a ≅ CommAlgCat.of k k))
    (e : Φ.obj a ≅ Φ.obj b) : Nonempty (a ≅ b) := by
  obtain ⟨ε⟩ := ha
  have hred (c : E.obj) (i : Φ.obj a ≅ Φ.obj c) : IsReduced (E.p.obj c) :=
    let j := CommAlgCat.algEquivOfIso
      (eqToIso (Φ.w_obj c).symm ≪≫ P.p.mapIso i.symm ≪≫ eqToIso (Φ.w_obj a) ≪≫ ε)
    isReduced_of_injective j.toRingEquiv j.injective
  obtain ⟨u, hu⟩ := (hΦ a b (hred b e)).2 e.hom
  obtain ⟨v, hv⟩ := (hΦ b a (hred a (Iso.refl _))).2 e.inv
  refine ⟨u, v, (hΦ a a (hred a (Iso.refl _))).1 ?_, (hΦ b b (hred b e)).1 ?_⟩
  · rw [Φ.map_comp, hu, hv, e.hom_inv_id, Φ.map_id]
  · rw [Φ.map_comp, hu, hv, e.inv_hom_id, Φ.map_id]

/-- **Delta crystals pull back to delta crystals** along embeddings on reduced points. -/
theorem isDeltaCrystal_pullback [IsAlgClosed k] [CharZero k] {b : E.obj} {c : P.obj}
    (e : c ≅ Φ.obj b) {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsDeltaCrystal P c F) :
    IsDeltaCrystal E b ((dmodPullback Φ).app _ F) := by
  have hfin := fun a => SatakeTheory.hasFiniteRationalFibres_obj Φ
    (fun _ _ hb ⟨i⟩ => nonempty_iso_of_iso_obj hΦ hb i) (a := a)
  refine ⟨h.1.map fun i => eqToIso (Φ.w_obj b).symm ≪≫ P.p.mapIso e.symm ≪≫ i,
    SatakeTheory.isSupportedIn_pullback Φ hfin ?_ h.2.1, fun y hy ⟨i⟩ =>
    (SatakeTheory.valueIsLine_dmodPullback Φ).2 (h.2.2 _ ⟨LanglandsTheory.algebra_dgPointsMap
      (deRhamMap Φ) y ▸ hy.1, hfin _ hy.2⟩ ⟨Φ.mapIso i ≪≫ e.symm⟩)⟩
  rintro b' d ⟨i⟩ ⟨j⟩ ⟨l⟩
  exact (nonempty_iso_of_iso_obj hΦ ⟨eqToIso (Φ.w_obj b').symm ≪≫ P.p.mapIso l ≪≫ j⟩
    (l ≪≫ i.symm ≪≫ e)).map Iso.symm

end MainEquivalence
