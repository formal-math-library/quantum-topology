import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidPerverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.QuotientWeights

/-!
# The weights of the sheaf of a closed braid

The weights lie between minus the number of the signs `false` and the number of the signs `true`.

## Main results

* `WebsterWilliamson.hasWeight_braidSheaf`
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The pointwise weights of the sheaf of a closed braid. -/
theorem hasPointwiseWeights_braidSheaf (r : SquareRoot E k) (j : ℤ) :
    HasPointwiseWeights ((Plus.homologyFunctor _ j).obj ((toSystem _ F _).mapDerivedPlus.obj
      ((twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
        (integralBraidSheaf w F ℓ)))) (Set.Iic (w.countP (·.2) + j)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let T := toSystem (braidStack w k) F (IntegerRing E)
  have key (J : Finset (Fin w.length)) (K : Plus (WeilSheaf (braidStack w k) F (IntegerRing E))) :
      Nonempty ((Plus.homologyFunctor _ j).obj
        (Weil.stratumPart J false (T.mapDerivedPlus.obj K)) ≅
          T.obj ((Plus.homologyFunctor _ j).obj (stratumPart J false K))) := by
    obtain ⟨e⟩ := nonempty_stratumPart_toSystem_iso J false K
    exact ⟨(Plus.homologyFunctor _ j).mapIso e.symm ≪≫ (T.mapDerivedPlusHomologyIso j).app _⟩
  refine hasPointwiseWeights_of_stratumPart fun J ↦ ?_
  obtain ⟨e⟩ := key J ((twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
    (integralBraidSheaf w F ℓ))
  obtain h₀ | ⟨p, ⟨i⟩⟩ := exists_homology_stratumPart_iso (F := F) (ℓ := ℓ) r.2 J false j
  · exact ⟨_, Set.self_mem_Iic, (hasStalkWeights_of_isZero (T.map_isZero h₀) _).of_iso e⟩
  · obtain ⟨v, hv, hp⟩ := exists_isPureSum_wordComplex (w := w) (k := k) (F := F) (ℓ := ℓ) p
    obtain ⟨m, S, u, hu, e₁⟩ := hp.exists_iso r.2
    have h := (hasStalkWeights_iff_stratumPart _ j).1
      (hasStalkWeights_sum j (fun i ↦ (S i).finite_toSet.image _) hu e₁) J
    obtain ⟨e₂⟩ := key J _
    exact ⟨_, by simpa using hv.2, h.of_iso (e ≪≫ T.mapIso i ≪≫ e₂.symm)⟩

/-- The pointwise weights of the dual of the sheaf of a closed braid. -/
theorem hasPointwiseWeights_dual_braidSheaf (r : SquareRoot E k) (j : ℤ) :
    HasPointwiseWeights ((Weil.dualHomology _ F _ ℓ j).obj (.op ((toSystem _ F _).mapDerivedPlus.obj
      ((twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
        (integralBraidSheaf w F ℓ))))) (Set.Iic (w.countP (!·.2) + j)) := by
  let Φ := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus ⋙
    (toSystem _ F _).mapDerivedPlus
  let H := Φ.op ⋙ Weil.dualHomology _ F _ ℓ j
  have : H.rightOp.IsHomological :=
    inferInstanceAs (Φ ⋙ (Weil.dualHomology _ F (IntegerRing E) ℓ j).rightOp).IsHomological
  obtain ⟨B, hB, h⟩ := exists_isGradedComplex_wordComplex w F ℓ (k := k)
  rw [hB]
  refine (h.shift w.length).prop_obj_op H (P := HasFiniteFiltration (hasPureWeight _ F _ _))
    fun p Y g _ ↦ ?_
  obtain ⟨v, hv, hp⟩ := exists_isPureSum_wordComplex (w := w) (k := k) (F := F) (ℓ := ℓ) p
  obtain ⟨_, _, _, hu, e⟩ := hp.exists_iso r.2
  refine (hasStalkWeights_of_isKilledBy (U := {-v + j}) (fun P r f hr ↦ ?_) g).hasPointwiseWeights
    (Set.mem_Iic.2 (by have := hv.1; lia))
  simp only [Set.mem_singleton_iff, exists_eq_left]
  exact isKilledBy_dualHomology_sum f hu e j hr

/-- The numbers of the signs bound the weights of the sheaf of a closed braid. -/
theorem hasWeight_braidSheaf (r : SquareRoot E k) :
    Weil.HasWeightLE (w.countP (·.2)) (Weil.braidSheaf w F r) ∧
      Weil.HasWeightGE (-(w.countP (!·.2))) (Weil.braidSheaf w F r) := by
  obtain ⟨h, ⟨e⟩⟩ := exists_braidSheaf_iso (F := F) (w := w) r
  obtain ⟨Ψ, _, _, _, -, ⟨i⟩⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  obtain ⟨e'⟩ := nonempty_braidSheaf_iso w F r i
  let X := (toSystemComplex _ F E).obj ⟨_, h⟩
  let t : Retract (Weil.braidSheaf w F r) ((Weil.ofLattice _ F E).obj X) :=
    .ofIso (e'.symm ≪≫ Ψ.mapIso e ≪≫ i.app _)
  exact ⟨Weil.hasLattice_iff.2 ⟨X, hasPointwiseWeights_braidSheaf r, ⟨t⟩⟩,
    Weil.hasLattice_iff.2 ⟨X, fun j ↦ by
      rw [neg_neg]
      exact hasPointwiseWeights_dual_braidSheaf r j, ⟨t⟩⟩⟩

end WebsterWilliamson
