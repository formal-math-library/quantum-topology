import Canon.Lemmas.StatementNotions.Supercohomology.ReducedSequence
import Canon.Lemmas.StatementNotions.Supercohomology.SuperWittTheory

/-!
# The exact sequence of reduced classes of `sW`

A reduced class of `BG` is a pair `(α, β)`: the anomaly `α` is a phase on the point, and `β` is a
cochain on `BG` whose coboundary is the pullback of `α`.  These classes continue the sequence of the
classes of the point and of `BG` with values in every superspace with the layers of `sW`.

* `StatementNotions.SuperWittTheory.exists_exact_reducedClass`: the exact sequence, natural in the
  finite supergroup `(G, ε)`.
-/

open CategoryTheory Opposite HigherFusion

namespace StatementNotions.SuperWittTheory

open AdditionalLemmas (connecting reducedMap)

/-- The pullback of reduced classes along a homomorphism of finite supergroups. -/
noncomputable def reducedPullback {R S : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom R S) :
    AdditionalLemmas.ReducedClass (classifyingMap S.toPoint) →+
      AdditionalLemmas.ReducedClass (classifyingMap R.toPoint) :=
  QuotientAddGroup.map _ _ (reducedMap (classifyingMap φ)) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    rfl)

theorem exists_exact_of_supergroup (T : SuperWittTheory) (S : FiniteSupergroup.{0}) :
    ∃ r : SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space) →+
        AdditionalLemmas.ReducedClass (classifyingMap S.toPoint),
      Function.Exact (T.pullback (classifyingMap S.toPoint)) r ∧
      Function.Exact r (connecting (classifyingMap S.toPoint)) ∧
      ∀ a, r (T.ofClass _ a) = AdditionalLemmas.toReduced (classifyingMap S.toPoint) a := by
  let f := classifyingMap S.toPoint
  let q := T.pullback f
  obtain ⟨e, he⟩ := T.exists_addEquiv_ker_anomaly S (QuotientAddGroup.mk' q.range)
    (0 : _ →+ PUnit.{1}) (fun a => QuotientAddGroup.eq_zero_iff a)
    fun r => ⟨fun _ => QuotientAddGroup.mk'_surjective _ r, fun _ => rfl⟩
  let l : SupercohomologyModPoint S →+ AdditionalLemmas.ReducedClass f :=
    QuotientAddGroup.lift _ (AdditionalLemmas.toReduced f) fun a ha =>
      (AdditionalLemmas.map_exact_toReduced f a).2 ha
  have hl : Function.Injective l := (injective_iff_map_eq_zero l).2 fun a h => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact (QuotientAddGroup.eq_zero_iff _).2 ((AdditionalLemmas.map_exact_toReduced f a).1 h)
  let p : SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space) →+
      (0 : _ ⧸ q.range →+ PUnit.{1}).ker :=
    (QuotientAddGroup.mk' q.range).codRestrict _ fun _ => rfl
  have hp (a) : l (e.symm (p a)) = 0 ↔ a ∈ Set.range q := by
    rw [map_eq_zero_iff l hl, map_eq_zero_iff _ e.symm.injective]
    exact Subtype.ext_iff.trans (QuotientAddGroup.eq_zero_iff a)
  have hm (a) : e.symm (p (T.ofClass _ a)) = QuotientAddGroup.mk a :=
    e.symm_apply_eq.2 (Subtype.ext (he a).symm)
  refine ⟨(l.comp e.symm.toAddMonoidHom).comp p, hp, fun r => ?_, fun a => congrArg l (hm a)⟩
  refine (AdditionalLemmas.toReduced_exact_connecting f r).trans ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨T.ofClass _ a, congrArg l (hm a)⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (e.symm (p a))
    exact ⟨b, congrArg l hb⟩

/-- **The exact sequence of reduced classes.**  The classes of the point and of `BG` with values in
a superspace with the layers of `sW`, the reduced classes `(α, β)` and their anomalies `α` form an
exact sequence, naturally in the finite supergroup `(G, ε)`. -/
theorem exists_exact_reducedClass (T : SuperWittTheory) :
    ∃ r : ∀ S, SSet.π₀ (Superspace.mapSpace (classifyingSuperspace S) T.space) →+
        AdditionalLemmas.ReducedClass (classifyingMap S.toPoint),
      (∀ S, Function.Exact (T.pullback (classifyingMap S.toPoint)) (r S)) ∧
      (∀ S, Function.Exact (r S) (connecting (classifyingMap S.toPoint))) ∧
      (∀ S a, r S (T.ofClass _ a) = AdditionalLemmas.toReduced (classifyingMap S.toPoint) a) ∧
      ∀ {R S : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom R S) a,
        reducedPullback φ (r S a) = r R (T.pullback (classifyingMap φ) a) := by
  choose r h1 h2 h3 using T.exists_exact_of_supergroup
  refine ⟨r, h1, h2, h3, fun {R S} φ a => ?_⟩
  obtain ⟨b, w, rfl⟩ := exists_add_pullback a
  have hw : T.pullback (classifyingMap φ) (T.pullback (classifyingMap S.toPoint) w) =
      T.pullback (classifyingMap R.toPoint) w := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective w
    rfl
  simp only [map_add, hw, (h1 _).apply_apply_eq_zero, add_zero, h3, pullback_ofClass]
  exact congrArg QuotientAddGroup.mk (AdditionalLemmas.ofClass_map (classifyingMap φ) b).symm

end StatementNotions.SuperWittTheory
