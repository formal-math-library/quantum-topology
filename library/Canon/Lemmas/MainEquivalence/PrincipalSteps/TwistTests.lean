import Canon.Lemmas.MainEquivalence.PrincipalSteps.CellPosition
import Canon.Lemmas.MainEquivalence.PrincipalSteps.LocalJets
import Canon.Lemmas.MainEquivalence.PrincipalSteps.OpenCells
import Canon.Lemmas.MainEquivalence.PrincipalSteps.ReducedCohomology
import Canon.Lemmas.MainEquivalence.PrincipalSteps.ReducedValues
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TestSubspaces
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TwistedValues

/-!
# Finitely many subspaces test the bundles of all twists

Torsors on a curve that come from the centraliser of a cocharacter may be twisted by it along the
zeros of the coordinate. The sections of the bundles of a representation are then determined by
their values near these zeros, and these are a complement of one of finitely many subspaces. The
number of the subspaces does not depend on the cocharacter.

## Main result

* `MainEquivalence.exists_subspaces`
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra PositiveGradedBialgebra LanglandsSpectral SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}
  {χ : Fin n → X}

/-- The values of the sections of a twisted bundle near the zeros of the coordinate are a translate
of a space in general position. -/
theorem exists_range_values_eq_map [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [IsLocalRing (C.Jets 1)] (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {ν : X →+ ℤ}
    {A B m₀ m : ℤ} {b e : ℕ} (hA : ∀ i, A + ν (χ i) ≤ m)
    (hB : ∀ i, 0 ≤ m - ν (χ i) + B ∧ m - ν (χ i) + B ≤ e)
    (hm₀ : ∀ i, 0 ≤ m - ν (χ i) - m₀ ∧ m - ν (χ i) - m₀ ≤ e) {S : Set (Points k H k)}
    (hS : ∀ g : Points k H (C.Jets e), ∃ h ∈ S, ∃ p u : Points k H (C.Jets e),
      (∀ a ∈ attractorIdeal (innerAction φ) ν, pointHom p a = 0) ∧
      (∀ a ∈ unipotentIdeal (innerAction φ) (-ν), pointHom u a = 0) ∧
      p * u * pointsMap k H (Algebra.ofId k _) h = g)
    {F : TwoChartTorsor (H ⧸ fixedIdeal (innerAction φ) ν) C k} {T₀ T : TwoChartTorsor H C k}
    (r₀ : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T₀ F)
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T F.divisorTwist)
    (h₁ : Function.Surjective (T₀.cech c A)) (h₂ : T₀.sections c (-B) = ⊥)
    (h₃ : T₀.CohomologyLE c m₀ b) (f : T.JetFrame e) :
    Function.Injective (f.values c m) ∧ ∃ h ∈ S, ∃ Γ : Submodule k (Fin n → C.Jets e),
      LinearMap.range (f.values c m) =
        Γ.map (vecMulEquiv hc (pointsMap k H (Algebra.ofId k _) h)).toLinearMap ∧
      Γ ⊔ C.multiples e (fun i ↦ (m - ν (χ i) - A).toNat) = ⊤ ∧
      Disjoint Γ (C.multiples e fun i ↦ (m - ν (χ i) + B).toNat) ∧
      Module.finrank k (_ ⧸ Γ ⊔ C.multiples e fun i ↦ (m - ν (χ i) - m₀).toNat) ≤ b := by
  have := SatakeTheory.CoarseFunctor.finite_quotient_span_s_pow C e
  obtain ⟨σ, g, hg⟩ := TwoChartTorsor.exists_range_values_eq Ideal.Quotient.mk_surjective r f
  obtain ⟨hinj, hr⟩ := hg hc m
  obtain ⟨H₁, H₂, H₃, H₄⟩ := values_divisorTwist hc hχ F σ m
  obtain ⟨hinj', H₃⟩ := H₃ B hB ((r₀.sections_eq_bot_iff hc).2 h₂)
  have H₂ := H₂ A hA ((r₀.surjective_cech_iff hc A).2 h₁)
  have H₄ := H₄ m₀ b hm₀ ((r₀.cohomologyLE_iff hc).2 h₃)
  obtain ⟨h, hh, p, u, hp, hu, rfl⟩ := hS g
  change _ = Submodule.map (vecMulEquiv hc _).toLinearMap (LinearMap.range (σ.values
    (fun i j ↦ Ideal.Quotient.mk (fixedIdeal (innerAction φ) ν) (c i j)) m)) at hr
  generalize LinearMap.range (σ.values (fun i j ↦ Ideal.Quotient.mk (fixedIdeal (innerAction φ) ν)
    (c i j)) m) = Γ at H₁ H₂ H₃ H₄ hr
  refine ⟨hinj hinj', h, hh, Γ.map (vecMulEquiv hc (p * u)).toLinearMap, ?_, ?_,
    (position_vecMulEquiv hc hχ (fun i j hij ↦ by omega) hp hu H₁).1 H₃,
    (position_vecMulEquiv hc hχ (fun i j hij ↦ by omega) hp hu H₁).2.trans H₄⟩
  · rw [← Submodule.map_comp, hr]
    exact congrArg (Submodule.map · Γ) (LinearMap.ext fun v ↦ vecMulEquiv_mul hc (p * u) _ v)
  · have h5 := (position_vecMulEquiv hc hχ (d := fun i ↦ (m - ν (χ i) - A).toNat)
      (fun i j hij ↦ by omega) hp hu H₁).2
    have := Submodule.Quotient.subsingleton_iff.2 H₂
    exact Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 (Nat.le_zero.1
      (h5.trans_eq Module.finrank_zero_of_subsingleton)))

/-- **Finitely many subspaces test the bundles of all twists.** -/
theorem exists_subspaces [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [IsLocalRing (C.Jets 1)] {r : ℕ} (V : WeightRep φ r)
    (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {A B m₀ : ℤ} (hA : m₀ ≤ A) (hB : -B ≤ m₀) (b : ℕ) :
    ∃ N : ℕ, ∀ (ν : X →+ ℤ) (a m : ℤ) (e : ℕ), e ≠ 0 → (∀ i, ν (χ i) ≤ a) → A + a ≤ m →
      (∀ i, m - ν (χ i) + B ≤ e) → ∃ 𝓛 : Fin N → Submodule k (Fin n → C.Jets e),
        (∀ i, Module.finrank k ((𝓛 i).map (C.multiples e fun _ ↦ (m - m₀ - a).toNat).mkQ) ≤ b) ∧
        ∀ (F : TwoChartTorsor (H ⧸ fixedIdeal (innerAction φ) ν) C k) (T₀ T : TwoChartTorsor H C k),
          Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T₀ F) →
          Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T F.divisorTwist) →
          Function.Surjective (T₀.cech c A) → T₀.sections c (-B) = ⊥ → T₀.CohomologyLE c m₀ b →
          ∀ f : T.JetFrame e, Function.Injective (f.values c m) ∧
            ∃ i, IsCompl (LinearMap.range (f.values c m)) (𝓛 i) := by
  classical
  obtain ⟨S, hS⟩ := exists_finite_cells V
  obtain ⟨N, hN⟩ := exists_tests (C := C) n hA hB b
  refine ⟨Fintype.card (Fin N × S), fun ν a m e he ha hm hme ↦ ?_⟩
  obtain ⟨𝓛, h𝓛, hΓ⟩ := hN (fun i ↦ ν (χ i)) m e (fun i ↦ by linarith [ha i])
  obtain ⟨_, ⟨ε⟩⟩ := isLocalRing_jets (C := C) he
  have := SatakeTheory.CoarseFunctor.finite_quotient_span_s_pow C e
  let E := Fintype.equivFin (Fin N × S)
  let η (h : Points k H k) := vecMulEquiv hc (pointsMap k H (Algebra.ofId k (C.Jets e)) h)
  refine ⟨fun i ↦ (𝓛 (E.symm i).1).map (η (E.symm i).2.1).toLinearMap, fun i ↦ ?_,
    fun F T₀ T ⟨r₀⟩ ⟨r⟩ hA' hB' hb f ↦ ?_⟩
  · have hle : (C.multiples e fun i ↦ (m - ν (χ i) - m₀).toNat) ≤ (C.multiples e fun _ ↦
        (m - m₀ - a).toNat).comap (η (E.symm i).2.1).toLinearMap := fun v hv ↦
      map_vecMulEquiv_const_le hc _ ⟨v, fun i ↦ dvd_trans (map_dvd _ (pow_dvd_pow _ (by
        have := ha i
        dsimp only
        omega))) (hv i), rfl⟩
    refine le_trans (le_of_eq_of_le ?_ (Submodule.finrank_map_le (Submodule.mapQ _ _ _ hle) _))
      (h𝓛 (E.symm i).1)
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  obtain ⟨hinj, h, hh, Γ, hr, h1, h2, h3⟩ := exists_range_values_eq_map hc hχ (m₀ := m₀)
    (fun i ↦ by linarith [ha i]) (fun i ↦ ⟨by linarith [ha i], hme i⟩)
    (fun i ↦ ⟨by linarith [ha i], by linarith [hme i]⟩) (hS ν ε) r₀ r hA' hB' hb f
  obtain ⟨i, hi⟩ := hΓ Γ h1 h2 h3
  refine ⟨hinj, E (i, ⟨h, hh⟩), ?_⟩
  rw [hr]
  simp only [E.symm_apply_apply]
  exact (Submodule.orderIsoMapComap (η h)).isCompl hi

end MainEquivalence

end
