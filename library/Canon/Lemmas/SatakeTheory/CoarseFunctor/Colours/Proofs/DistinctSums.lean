import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses

/-!
# Sheaves over tuples of distinct points are sums of their parts

Let sheaves on products with a perfect stack `B` split into weights with dualisable classes, as for
the classifying stack of a reductive group, by its irreducible representations.  Over the tuples of
distinct points the spread prestack `B_{X^K}` is the product with the power of `B`.  So sheaves
there split by the families of these classes and are the sums of their parts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_isColimit_of_weights`: sheaves as sums of their parts.
* `SatakeTheory.CoarseFunctor.isZero_of_distinctWeights`: families detect zero sheaves.
* `SatakeTheory.CoarseFunctor.isIso_sigmaDesc_distinctWeights`: tuples of distinct points.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori AlgebraicGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {B D Y : Prestack k}

/-- **Sheaves are the sums of their parts**: morphisms to `V` out of twists of pullbacks with
dualisable classes, through which all such morphisms factor uniquely, make `V` a coproduct. -/
theorem nonempty_isColimit_of_weights {L : Type u} {c : L → SheafClasses Y} {q : Y ⟶ B} {p : Y ⟶ D}
    (hc : HasWeightsAlong p c) (hd : ∀ l, c l ∈ dualisableClasses Y) (hB : IsPerfectArtinStack B)
    (h : IsPointwiseEquivalence (prod.lift q p)) {V : qcohHo.obj (op Y)} {E : L → qcohHo.obj (op D)}
    (a : ∀ l, (sheafPullback p ⋙ tensorClass (c l)).obj (E l) ⟶ V)
    (ha : ∀ l N, Function.Bijective fun f : N ⟶ E l =>
      (sheafPullback p ⋙ tensorClass (c l)).map f ≫ a l) :
    Nonempty (IsColimit (Cofan.mk V a)) := by
  obtain ⟨_, _, _, _, _, _, -, -, _, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  have hs := fun l => (exists_commShift_tensorClass hψ (c l)).some
  obtain ⟨R, ⟨adj⟩, hR⟩ := exists_pushforward_of_perfect hB h
  choose c' adj' using fun l => exists_adjunction_tensorClass (hd l)
  have := fun l => preservesCoproducts_tensorClass (c' l) L
  exact hc.isSplitFamily.nonempty_isColimit (fun l => adj.comp (adj' l).some) a ha

variable (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] (hB : IsDerivedStack B.obj)
  {L : Type u} {c : L → SheafClasses B} (hc : HasWeights B c) {K : Type u} [Fintype K]

include hB hc in
/-- **Over the tuples of distinct points** sheaves split into weights by families. -/
theorem hasWeightsAlong_distinctSpreadProj :
    HasWeightsAlong (distinctSpreadProj X B K) fun l : K → L =>
      pullbackClass (distinctSpreadInclusion X B K) (spreadClass X (c ∘ l)) := by
  have := hasFiniteProducts_prestack k
  have hP := productIsProduct fun _ : K => B
  refine (hc.pi K hP _ _ (isPointwiseEquivalence_distinctSpread (X := X) hB hP)).reindex
    (Equiv.refl _) fun l => ?_
  rw [spreadClass, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine (pullbackClass_pullbackClass _ _ _).trans (Eq.trans ?_
    (pullbackClass_pullbackClass _ _ _).symm)
  exact congrArg (pullbackClass · _) (hP.fac (Fan.mk _ fun i =>
    distinctSpreadInclusion X B K ≫ entryValue X B i) ⟨i⟩).symm

include hB hc in
/-- **Families detect zero sheaves** over the tuples of distinct points. -/
theorem isZero_of_distinctWeights {G : qcohHo.obj (op (distinctSpread X B K))}
    (h : ∀ (l : K → L) N, Subsingleton ((distinctFunctor X (c ∘ l)).obj N ⟶ G)) : IsZero G :=
  (hasWeightsAlong_distinctSpreadProj X hB hc).isSplitFamily.isZero G h

include hB hc in
/-- **Sheaves over the tuples of distinct points are the sums of their parts.** -/
theorem isIso_sigmaDesc_distinctWeights (hP : IsPerfectArtinStack B)
    (hd : ∀ l, c l ∈ dualisableClasses B) {V : qcohHo.obj (op (distinctSpread X B K))}
    (E : (K → L) → qcohHo.obj (op (distinctTuples X K)))
    [HasCoproduct fun m => (distinctFunctor X (c ∘ m)).obj (E m)]
    (a : ∀ m, (distinctFunctor X (c ∘ m)).obj (E m) ⟶ V) (ha : ∀ m N, Function.Bijective
      fun f : N ⟶ E m => (distinctFunctor X (c ∘ m)).map f ≫ a m) :
    IsIso (Sigma.desc a) := by
  have := hasFiniteProducts_prestack k
  have hK := productIsProduct fun _ : K => B
  exact (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk V a)).1
    (nonempty_isColimit_of_weights (hasWeightsAlong_distinctSpreadProj X hB hc)
      (fun m => pullbackClass_mem_dualisableClasses _
        (spreadClass_mem_dualisableClasses X fun i => hd (m i))) (isPerfectArtinStack_power hP K hK)
      (isPointwiseEquivalence_distinctSpread hB hK) a ha)

end SatakeTheory.CoarseFunctor

end
