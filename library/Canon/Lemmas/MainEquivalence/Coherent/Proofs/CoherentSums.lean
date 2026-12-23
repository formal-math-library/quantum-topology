import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Lemmas.MainEquivalence.Coherent.Proofs.SmoothPoints
import Canon.Lemmas.MainEquivalence.Finiteness.FiniteValues
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartHomology

/-!
# Coherent sheaves see finitely many summands

On a quasi-smooth perfect Artin stack a sheaf is coherent if it is bounded and each map from it to a
coproduct of sheaves, which are bounded below by one number, factors through finitely many summands.
Such a coproduct is bounded below by the same number.

## Main results

* `SatakeTheory.MainEquivalence.ge_sigma_of_isQuasiSmoothStack`: coproducts.
* `SatakeTheory.MainEquivalence.mem_supportedCoherent_of_forall_sigma`: coherent sheaves.
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} (hYq : IsQuasiSmoothStack Y)
  {T : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
  (hT : ∀ M, T.le 0 M ↔ M.as.as ∈ connectiveSheaves Y)

include hYq hT

/-- **Coproducts of sheaves of degrees at least `n`** are of degrees at least `n`. -/
theorem ge_sigma_of_isQuasiSmoothStack (hY : IsArtinStack Y) {J : Type u}
    {E : J → StableHomotopy (isStableCategory_qcoh Y)} [HasCoproduct E] {n : ℤ}
    (hE : ∀ j, T.ge n (E j)) : T.ge n (∐ E) := by
  refine (ge_iff_ge_zero T _ _).2 ((ge_zero_iff_smoothPoints hT hY _).2 fun y m hm => ?_)
  obtain ⟨A, _, _, H, _, _, hH⟩ := exists_moduleHomology (y := y.1)
    (noetherian_isCoherent_smoothPoints hYq y).1
  have key (M : StableHomotopy (isStableCategory_qcoh Y)) := (hH M (-m)).1
  rw [neg_neg] at key
  refine (key _).1 ((IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves
    (shiftFunctor _ n ⋙ shiftFunctor _ (-m) ⋙ H) (coproductIsCoproduct E)).hom_ext fun ⟨j⟩ =>
      IsZero.eq_of_src ((key _).2 ?_) _ _))
  exact (ge_zero_iff_smoothPoints hT hY _).1 ((ge_iff_ge_zero T _ _).1 (hE j)) y m hm

/-- **Bounded sheaves that see finitely many summands** are coherent. -/
theorem mem_supportedCoherent_of_forall_sigma (hY : IsPerfectArtinStack Y)
    {F : StableHomotopy (isStableCategory_qcoh Y)} {a b : ℤ} (ha : T.le a F) (hb : T.ge b F)
    (h : ∀ (E : ULift.{u} ℕ → StableHomotopy (isStableCategory_qcoh Y)) [HasCoproduct E] (n : ℤ),
      (∀ i, T.ge n (E i)) → ∀ f : F ⟶ ∐ E, ∃ s : Finset _, f ≫ sigmaRestrict E s = f) :
    F.as.as ∈ (supportedCoherent Y ⊤).obj (op ⦋0⦌) := by
  refine mem_supportedCoherent_top_iff.2 fun y => ?_
  obtain ⟨A, _, _, H, _, _, hH⟩ := exists_moduleHomology (y := y.1)
    (noetherian_isCoherent_smoothPoints hYq y).1
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  have := hY.2.1.1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    locallySmall_hoFunctor hY.2.1.2.2.1
  obtain ⟨ι, G, hG, hG'⟩ := exists_compact_generators (isStableCategory_qcoh Y) hY.2.1
  have hle {M : StableHomotopy (isStableCategory_qcoh Y)} {m n : ℤ} (hM : T.le m M) (hmn : m < n) :
      IsZero (H.obj (M⟦n⟧)) := by
    refine (H.mapIso ((shiftFunctorAdd' _ m (n - m) n (by lia)).app M)).isZero_iff.2
      ((hH _ _).1.2 fun a => ?_)
    exact (hT _).1 ((le_iff_le_zero T _ _).1 hM) y.1 a _ (by lia)
  have hge {M : StableHomotopy (isStableCategory_qcoh Y)} {m n : ℤ} (hM : T.ge m M) (hmn : n < m) :
      IsZero (H.obj (M⟦n⟧)) := by
    refine (H.mapIso ((shiftFunctorAdd' _ m (n - m) n (by lia)).app M)).isZero_iff.2
      ((hH _ _).1.2 fun a => ?_)
    exact (ge_zero_iff_smoothPoints hT hY.1 _).1 ((ge_iff_ge_zero T _ _).1 hM) y _ (by lia) a
  have hfin (n : ℤ) : Module.Finite A (H.obj (F⟦n⟧)) := by
    have : (shiftFunctor _ n ⋙ H).IsHomological := isHomological_shift H n
    refine finite_obj_of_forall_sigmaProj (shiftFunctor _ n ⋙ H) hG hG' (fun i m => ?_)
      fun E hE f => ?_
    · have hE := mem_supportedCoherent_top_iff.1 (mem_supportedCoherent_of_isPerfectObject
        (N := ⊤) (noetherian_isCoherent_smoothPoints hYq)
        (fun _ => Set.subset_univ _) (isPerfectObject_of_isDualisable Y ((hY.2.2 _).1
          ((Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_qcoh Y) _).1
            ((factorsFiniteSums.{u} _).le_shift m _ (hG i))))))
      exact (hH ((G i)⟦m⟧) n).2.2 fun a => (hE y a).2 (-n)
    · obtain ⟨s, hs⟩ := h E n (fun i => ((T.isGE_iff_orthogonal (n - 1) n (by lia) _).2
        fun X f hX => hE i X (hle hX.le (by lia)) f).ge) f
      obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
      exact ⟨i, Vanishing.comp_sigmaProj_eq_zero hs hi⟩
  refine fun c => ⟨⟨-a, -b, fun n hn => ?_⟩, fun n => ?_⟩
  · have h := (hH F (-n)).1.1 (hn.elim (fun hn => hle ha (by lia)) fun hn => hge hb (by lia)) c
    rwa [neg_neg] at h
  · have h := (hH F (-n)).2.1 (hfin _) c
    rwa [neg_neg] at h

end SatakeTheory.MainEquivalence

end
