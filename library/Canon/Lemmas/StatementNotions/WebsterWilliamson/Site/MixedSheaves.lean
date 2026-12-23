import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Summands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteFiltrations
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointwiseWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkEigenvalues

/-!
# Mixed Weil sheaves

The eigenvalues on the stalks of a mixed Weil sheaf have its pointwise weights. Subobjects,
extensions and direct summands of mixed sheaves are mixed. If a sheaf has one weight on every member
of a finite partition, then it is mixed.

## Main results

* `WebsterWilliamson.HasPointwiseWeights.hasStalkWeights`
* `WebsterWilliamson.HasPointwiseWeights.of_isSummandUpTo`
* `WebsterWilliamson.hasPointwiseWeights_of_openParts`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {V W : WeilSystem S F O}
  {U : Set ℤ}

instance : Module.Flat O (AlgebraicClosure (FractionRing O)) :=
  have : Module.Flat O (FractionRing O) := IsLocalization.flat _ (nonZeroDivisors O)
  .trans O (FractionRing O) _

variable (S F O U) in
/-- The sheaves that are pointwise pure of a weight in the set `U`. -/
abbrev hasPureWeight : ObjectProperty (WeilSystem S F O) := fun V ↦ ∃ u ∈ U, IsPointwisePure V u

instance : (hasPureWeight S F O U).IsClosedUnderSubobjects where
  prop_of_mono g _ := fun ⟨u, hu, h⟩ ↦ ⟨u, hu, fun P n f hn α hα ↦
    h P n f hn α (withEigenvalue_frobeniusStalk_of_mono f g hα)⟩

theorem hasPointwiseWeights_of_isZero (hV : IsZero V) (U : Set ℤ) : HasPointwiseWeights V U :=
  hasFiniteFiltration_of_isZero (Q := hasPureWeight S F O U) hV

/-- A sheaf with one weight is pointwise pure. -/
theorem HasStalkWeights.hasPointwiseWeights {u : ℤ} (h : HasStalkWeights V {u}) (hu : u ∈ U) :
    HasPointwiseWeights V U :=
  hasFiniteFiltration_of_prop (Q := hasPureWeight S F O U) ⟨u, hu, isPointwisePure_iff.2 h⟩

/-- The weights of an extension. -/
theorem hasPointwiseWeights_of_shortExact {T : ShortComplex (WeilSystem S F O)} (hT : T.ShortExact)
    (h₁ : HasPointwiseWeights T.X₁ U) (h₃ : HasPointwiseWeights T.X₃ U) :
    HasPointwiseWeights T.X₂ U :=
  (HasFiniteFiltration (hasPureWeight S F O U)).prop_X₂_of_shortExact hT h₁ h₃

namespace HasPointwiseWeights

theorem mono (h : HasPointwiseWeights V U) {U' : Set ℤ} (hU : U ⊆ U') : HasPointwiseWeights V U' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨h, u, hu, h'⟩ ↦ ⟨h, u, hU hu, h'⟩) _ _ h

/-- The weights of a subobject. -/
theorem of_mono (h : HasPointwiseWeights W U) (g : V ⟶ W) [Mono g] : HasPointwiseWeights V U :=
  (HasFiniteFiltration (hasPureWeight S F O U)).prop_of_mono g h

theorem of_iso (h : HasPointwiseWeights W U) (e : V ≅ W) : HasPointwiseWeights V U :=
  h.of_mono e.hom

/-- The weights after an exact functor that takes pure sheaves to pure sheaves. -/
theorem map {S' : QuotientStack k} (h : HasPointwiseWeights V U)
    (G : WeilSystem S F O ⥤ WeilSystem S' F O) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G]
    (hG : ∀ {V u}, HasStalkWeights V {u} → HasStalkWeights (G.obj V) {u}) :
    HasPointwiseWeights (G.obj V) U :=
  HasFiniteFiltration.map_functor (Q := hasPureWeight S' F O U) (Q' := hasPureWeight S F O U)
    (fun _ ⟨u, hu, h⟩ ↦ ⟨u, hu, isPointwisePure_iff.2 (hG (isPointwisePure_iff.1 h))⟩) h

/-- The eigenvalues on the stalks of a mixed sheaf have its weights. -/
theorem hasStalkWeights (h : HasPointwiseWeights V U) : HasStalkWeights V U := by
  let R : ObjectProperty (WeilSystem S F O) := fun V ↦ HasStalkWeights V U
  have : R.IsClosedUnderIsomorphisms := ⟨fun e h ↦ h.of_iso e.symm⟩
  refine HasFiniteFiltration.induction (R := R) (Q := hasPureWeight S F O U)
    (fun V hV ↦ hasStalkWeights_of_isZero hV U) ?_ h
  rintro T hT h₁ ⟨u, hu, h₃⟩ P n f hn α hα
  exact (withEigenvalue_frobeniusStalk_of_shortExact f hT hα).elim (h₁ P n f hn α)
    fun hα ↦ ⟨u, hu, h₃ P n f hn α hα⟩

/-- The weights of a direct summand up to powers of `ℓ`. -/
theorem of_isSummandUpTo {ℓ : ℕ} (hℓ : ℓ ≠ 0) (h : IsSummandUpTo ℓ V W)
    (hW : HasPointwiseWeights W U) (hU : U.Nonempty) : HasPointwiseWeights V U := by
  let N : AddSubgroup (V ⟶ V) :=
    { carrier := {g | ∃ (Z : WeilSystem S F O) (i : V ⟶ Z) (p : Z ⟶ V),
        HasPointwiseWeights Z U ∧ i ≫ p = g}
      add_mem' := by
        rintro _ _ ⟨Z, i, p, hZ, rfl⟩ ⟨Z', i', p', hZ', rfl⟩
        exact ⟨Z ⊞ Z', biprod.lift i i', biprod.desc p p',
          (HasFiniteFiltration (hasPureWeight S F O U)).prop_biprod hZ hZ', by simp⟩
      zero_mem' := ⟨0, 0, 0, hasPointwiseWeights_of_isZero (isZero_zero _) U, comp_zero⟩
      neg_mem' := by
        rintro _ ⟨Z, i, p, hZ, rfl⟩
        exact ⟨Z, i, -p, hZ, by simp⟩ }
  obtain ⟨m, Z, i, p, hZ, hm⟩ := h N fun f g ↦ ⟨W, f, g, hW, rfl⟩
  obtain ⟨u, hu⟩ := hU
  refine hasPointwiseWeights_of_shortExact (T := .mk _ _ (cokernel.condition (kernel.ι i)))
    { exact := ShortComplex.exact_cokernel _ } (HasStalkWeights.hasPointwiseWeights ?_ hu)
      (hZ.of_mono (Abelian.factorThruCoimage i))
  refine (hasStalkWeights_of_isZero (isZero_zero _) {u}).of_comp_eq (i := 0) (p := 0)
    (pow_ne_zero m hℓ) ?_
  rw [comp_zero, ← cancel_mono (kernel.ι i), zero_comp, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id (kernel.ι i), ← Preadditive.comp_nsmul, ← hm, kernel.condition_assoc,
    zero_comp]

end HasPointwiseWeights

/-- A sheaf is mixed, if it has one weight on every intersection of finitely many open substacks and
of their complements. -/
theorem hasPointwiseWeights_of_openParts (L : List (OpenPart S))
    (h : ∀ J : Set (OpenPart S), ∃ u ∈ U, ∀ (P : GeometricPoint S F) (n : ℕ)
      (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 → (∀ c ∈ L, P.point ∈ c.1 F ↔ c ∈ J) →
        ∀ α : AlgebraicClosure (FractionRing O), withEigenvalue α ((frobeniusStalk f).obj V) →
          IsWeilNumber (Nat.card k ^ n) u α) :
    HasPointwiseWeights V U := by
  induction L generalizing V with
  | nil =>
    obtain ⟨u, hu, h⟩ := h ∅
    exact HasStalkWeights.hasPointwiseWeights
      (fun P n f hn α hα ↦ ⟨u, rfl, h P n f hn (by simp) α hα⟩) hu
  | cons c L ih =>
    refine hasPointwiseWeights_of_shortExact
      (shortExact_counit (.ofIsRightAdjoint (Weil.restriction F c O)) V)
        (ih fun J ↦ ?_) (ih fun J ↦ ?_)
    · obtain ⟨u, hu, h⟩ := h (insert c J)
      refine ⟨u, hu, fun P n f hn hP α hα ↦ ?_⟩
      by_cases hc : P.point ∈ c.1 F
      · refine h P n f hn (fun c' hc' ↦ ?_) α (withEigenvalue_frobeniusStalk_of_mono f
          ((Adjunction.ofIsRightAdjoint (Weil.restriction F c O)).counit.app V) hα)
        obtain rfl | hc' := List.mem_cons.1 hc'
        · exact iff_of_true hc (Set.mem_insert _ _)
        · rw [Set.mem_insert_iff, ← hP c' hc']
          exact ⟨.inr, fun h ↦ h.elim (fun h ↦ h ▸ hc) id⟩
      · exact absurd hα (not_withEigenvalue_frobeniusStalk f (isZero_sheafFiber_leftAdjoint hc _))
    · obtain ⟨u, hu, h⟩ := h (J \ {c})
      refine ⟨u, hu, fun P n f hn hP α hα ↦ ?_⟩
      by_cases hc : P.point ∈ c.1 F
      · exact absurd hα (not_withEigenvalue_frobeniusStalk f (isZero_memberStalk_closed hc V))
      · let π := (cokernel.π (Adjunction.ofIsRightAdjoint (Weil.restriction F c O)).counit).app V
        have := isIso_systemStalk_map f π (isIso_memberStalk_cokernel_π hc V)
        refine h P n f hn (fun c' hc' ↦ ?_) α (((withEigenvalue α).prop_iff_of_iso
          ((mapEndomorphism lim).mapIso (asIso ((systemStalk f).map π)))).2 hα)
        obtain rfl | hc' := List.mem_cons.1 hc'
        · exact iff_of_false hc fun h ↦ h.2 rfl
        · rw [Set.mem_sdiff_singleton, ← hP c' hc']
          exact ⟨fun h ↦ ⟨h, fun h' ↦ hc (h' ▸ h)⟩, And.left⟩

end WebsterWilliamson
