import Canon.Bridge.Proofs.WRT.WittenValueUnique
import Canon.Export.Invariant.WittenSUValue
import Canon.Lemmas.SharedLemmasB.Proofs.LevelValues
import Canon.Manifold3.RationalHomologySphere

/-!
# Two normalisations of the invariant of `SU(2)`

The library has the quantum invariant of `SU(2)` at a level twice: from the Kauffman bracket, in
the normalisation of Kirby and Melvin, and from the quantum group of `sl_n` for `n = 2`, with the
value `1` on the 3-sphere.  At the level `k ≥ 1`, that is for `r = k + 2`, the first is the second
times the power of `√(2/r) sin(π/r)` whose exponent is the first Betti number of the manifold.  In
particular the two agree on rational homology spheres.

## Main results

* `SharedLemmasB.SUTwoNormalisations.isWittenSUValue_iff_isValue`: the quantum group of `sl_2` gives
  the number of the Kauffman bracket.
* `SharedLemmasB.SUTwoNormalisations.isKirbyMelvinValue_iff_exists`: the comparison of the two
  normalisations.
* `SharedLemmasB.SUTwoNormalisations.isKirbyMelvinValue_iff_isWittenSUValue`: rational homology
  spheres.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Canon

namespace SharedLemmasB.SUTwoNormalisations

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- At a level `k ≥ 1` the invariant of `SU(n)` for `n = 2` has on a closed connected oriented
3-manifold the values that the Kauffman bracket of level `k + 2` gives. -/
theorem isWittenSUValue_iff_isValue {k : ℕ} (hk : 0 < k) (o : Manifold.Orientation (𝓡 3) M)
    (z : ℂ) : Export.IsWittenSUValue 2 k M o z ↔
      WRT.IsValue (k + 2) (WRT.wittenRoot (k + 2)) M o z := by
  rw [← LevelValues.isLevelValue_iff_isValue hk]
  exact ⟨fun ⟨_, N, ρ, col, w₀, m, w, hρ, hw, hz⟩ => ⟨QuantumInvariant.isSimple_typeA_one, hk,
      fun _ => AddSubgroup.mem_top _, N, ρ, col, w₀, m, w, hρ, Or.inl rfl, hw, hz⟩,
    fun ⟨_, _, _, N, ρ, col, w₀, m, w, hρ, _, hw, hz⟩ =>
      ⟨le_rfl, N, ρ, col, w₀, m, w, hρ, hw, hz⟩⟩

/-- **The two normalisations**: for `r = k + 2` the value of Kirby and Melvin is the invariant of
`SU(2)` at the level `k ≥ 1` times `√(2/r) sin(π/r)` to the power the first Betti number. -/
theorem isKirbyMelvinValue_iff_exists {k : ℕ} (hk : 0 < k) (o : Manifold.Orientation (𝓡 3) M)
    (t : ℂ) : WRT.IsKirbyMelvinValue (k + 2) M o t ↔ ∃ z, Export.IsWittenSUValue 2 k M o z ∧
      t = ((√(2 / (k + 2 : ℕ)) * Real.sin (π / (k + 2 : ℕ)) : ℝ) : ℂ) ^
        (bettiNumber ℚ 1 M).toNat * z := by
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  have key : ∀ {t : ℂ}, WRT.IsKirbyMelvinValue (k + 2) M o t → ∃ z,
      Export.IsWittenSUValue 2 k M o z ∧
        t = ((√(2 / (k + 2 : ℕ)) * Real.sin (π / (k + 2 : ℕ)) : ℝ) : ℂ) ^
          (bettiNumber ℚ 1 M).toNat * z := fun h => by
    obtain ⟨s, hs, rfl⟩ := WRT.IsKirbyMelvinValue.exists_isValue (M := X) h
    exact ⟨s, (isWittenSUValue_iff_isValue hk o s).2 hs, rfl⟩
  refine ⟨key, ?_⟩
  rintro ⟨z, hz, rfl⟩
  obtain ⟨t, ht⟩ := WRT.exists_isKirbyMelvinValue (by omega : 3 ≤ k + 2) X
  obtain ⟨s, hs, rfl⟩ := key ht
  obtain ⟨u, -, hu⟩ := WRT.existsUnique_isValue
    (.inr ⟨by omega, WRT.isPrimitiveRoot_suLevelRoot_two k⟩) X
  rw [isWittenSUValue_iff_isValue hk, WRT.wittenRoot_eq_neg_suLevelRoot] at hz hs
  rwa [hu z hz, ← hu s hs]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The first Betti number of a rational homology sphere is zero. -/
theorem toNat_bettiNumber_one_eq_zero (h : Manifold3.IsRationalHomologySphere (𝓡 3) M) :
    (bettiNumber ℚ 1 M).toNat = 0 := by
  obtain ⟨-, -, -, -, -, hfin⟩ := h
  let e : singularHomology 1 M ≃ₗ[ℤ] _ := (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} ℤ) 1).mapIso (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).app
      (TopCat.of M)).toLinearEquiv
  have : Finite (singularHomology 1 M) := Finite.of_equiv _ e.symm.toEquiv
  rw [toNat_bettiNumber_rat]
  exact Module.finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.2 fun x =>
    ⟨addOrderOf x, by exact_mod_cast (addOrderOf_pos x).ne',
      (int_smul_eq_zsmul _ _ x).trans ((natCast_zsmul x _).trans (addOrderOf_nsmul_eq_zero x))⟩)

/-- On a rational homology sphere the two normalisations agree. -/
theorem isKirbyMelvinValue_iff_isWittenSUValue {k : ℕ} (hk : 0 < k)
    (h : Manifold3.IsRationalHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M) (t : ℂ) :
    WRT.IsKirbyMelvinValue (k + 2) M o t ↔ Export.IsWittenSUValue 2 k M o t := by
  rw [isKirbyMelvinValue_iff_exists hk, toNat_bettiNumber_one_eq_zero h]
  simp

end SharedLemmasB.SUTwoNormalisations

end
