import Canon.Lemmas.StatementNotions.Supercohomology.SuperWittTheory

/-!
# Classes of `sW` modulo those of the point

Let `(G, ε)` be a finite supergroup.  The classes of `BG` with coefficients in a superspace with the
properties of `sW`, modulo those of the point, are the supercohomology classes modulo the point.

* `StatementNotions.SuperWittTheory.exists_surjective_modPoint`: this identification, naturally in
  the finite supergroup.
-/

open CategoryTheory HigherFusion

namespace StatementNotions.SuperWittTheory

/-- The classes of `BG` in `sW` modulo those of the point are the supercohomology classes modulo the
point, naturally in the finite supergroup. -/
theorem exists_surjective_modPoint (T : SuperWittTheory) :
    ∃ r : ∀ S, SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space) →+
        SupercohomologyModPoint S,
      (∀ S, Function.Surjective (r S)) ∧
      (∀ S a, r S a = 0 ↔ ∃ w, T.pullback (classifyingMap S.toPoint) w = a) ∧
      ∀ {S S' : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S S') a,
        r S (T.pullback (classifyingMap f) a) = SupercohomologyModPoint.pullback f (r S' a) := by
  let q (S : FiniteSupergroup.{0}) := T.pullback (classifyingMap S.toPoint)
  let p (S) := QuotientAddGroup.mk' (q S).range
  let restrict {S S' : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S S') :
      _ ⧸ (q S').range →+ _ ⧸ (q S).range :=
    QuotientAddGroup.map _ _ (T.pullback (classifyingMap f)) (by
      rintro _ ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective w
      rfl)
  obtain ⟨e, -, he⟩ := T.exists_natural_addEquiv_ker_anomaly p (fun _ => (0 : _ →+ PUnit.{1}))
    restrict (fun S a => QuotientAddGroup.eq_zero_iff a)
    (fun S r => ⟨fun _ => QuotientAddGroup.mk'_surjective _ r, fun _ => rfl⟩) fun f a => rfl
  let c (S) : _ →+ (0 : _ ⧸ (q S).range →+ PUnit.{1}).ker := (p S).codRestrict _ fun _ => rfl
  refine ⟨fun S => (e S).symm.toAddMonoidHom.comp (c S), fun S ω => ?_, fun S a => ?_,
    fun {S S'} f a => ?_⟩
  · obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e S ω).1
    exact ⟨a, (e S).symm_apply_eq.2 (Subtype.ext ha)⟩
  · exact (map_eq_zero_iff _ (e S).symm.injective).trans
      (Subtype.ext_iff.trans (QuotientAddGroup.eq_zero_iff a))
  · refine (e S).symm_apply_eq.2 (Subtype.ext (Eq.trans ?_ (he f _).symm))
    exact (congrArg (fun x => restrict f x.1) ((e S').apply_symm_apply (c S' a))).symm

end StatementNotions.SuperWittTheory
