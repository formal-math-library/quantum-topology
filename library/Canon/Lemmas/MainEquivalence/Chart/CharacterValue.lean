import Canon.Lemmas.MainEquivalence.Chart.FrameTransition
import Canon.Lemmas.MainEquivalence.Chart.RootCoordinates

/-!
# The character of `Bun_N` on bundles glued by root elements

The character of `Bun_N` given by extension classes is linear in the parameters of the root elements
that glue a bundle.  The linear form of a positive root kills the trivial cocycles of the line of
the root, and it is not zero exactly for the simple roots.

## Main results

* `LanglandsStatement.TorusFrame.exists_lineValue_eq`: the value of the character.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct BunUnipotent
open PositiveGradedBialgebra
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι Y : Type u}
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y}

/-- **The character of `Bun_N` on the bundles glued by root elements is linear.** -/
theorem exists_lineValue_eq {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) (hG : IsReductive k H) (hD : D.torus = P.torus)
    (w : TorusFrame F) :
    ∃ l : ι → Module.Dual k w.curve.A, (∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j)) ∧
      (∀ j, l j ≠ 0 ↔ D.P.root j ∈ P.simpleRoots) ∧
      ∀ (a : BunUnipotentPoint P.toBorelTorus X F) {n : ℕ} (i : Fin n → ι)
        (f : Fin n → w.curve.A) (x : Fin n → a.borel.algebra),
        (∀ t, D.P.root (i t) ∈ P.positiveRoots) → w.IsGluedBy a (w.gluing D i f x) →
          lineValue χ a = ∑ t, l (i t) (f t) • x t := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨ξ, b, l, hl, hv⟩ := hχ.exists_linearForm w.twoCharts hG hr
  choose c hc hc' using fun α ↦ (hl α).1.exists_pointHom_ofFn hG hD
  refine ⟨fun j ↦ if h : D.P.root j ∈ P.simpleRoots then c ⟨_, h⟩ j • l ⟨_, h⟩ else 0,
    fun j ↦ ?_, fun j ↦ ?_, fun a n i f x hi ha ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · have h₀ {z} (hz : ∃ o₀ o₁, z = w.curve.i₀ o₀ - w.point (ofAdd (D.P.root j)) *
          w.curve.i₁ o₁) : (c ⟨_, h⟩ j • l ⟨_, h⟩) z = 0 := by
        rw [LinearMap.smul_apply, ((hl ⟨_, h⟩).2.2 z).2 hz, smul_zero]
      refine sup_le ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact h₀ ⟨z, 0, by simp⟩
      · rintro _ ⟨z, rfl⟩
        exact h₀ ⟨0, -z, by simp⟩
    · rw [LinearMap.ker_zero]
      exact le_top
  · dsimp only
    split_ifs with h
    · exact iff_of_true (smul_ne_zero
        ((hc ⟨_, h⟩ j (P.toBorelTorus.simpleRoots_subset h)).2 rfl) (hl _).2.1) h
    · exact iff_of_false (by simp) h
  · choose N hN using fun t ↦ exists_subgroupPoints_eq P.radical
      (g := D.x (i t) (f t ⊗ₜ[k] x t)) fun b hb ↦ (congrArg (Polynomial.aeval _)
        (D.root_eq_zero_of_mem_radical hG hD (hi t) hb)).trans (map_zero _)
    have hN' : subgroupPoints P.radical (List.ofFn N).prod =
        (List.ofFn fun t ↦ D.x (i t) (f t ⊗ₜ[k] x t)).prod := by
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (fun g ↦ (List.ofFn g).prod) (funext hN)
    obtain ⟨e₀, e₁, ht⟩ := ha.exists_isTransition hinj hr (n := (List.ofFn N).prod) (by
      rw [hN', gluing, map_mul, map_list_prod, List.map_ofFn, CellDatum.tor, pointsMap_torusPoint,
        hD]
      refine congrArg₂ (fun g t ↦ (List.ofFn g).prod * HopfAlgebra.torusPoint _ t)
        (funext fun t ↦ pointsMap_rootPoint ..) (MonoidHom.ext fun _ ↦ rfl))
    have h₀ (α : P.simpleRoots) (t : Fin n) (h : D.P.root (i t) ≠ α) :
        c α (i t) • l α (f t) • x t = 0 := by
      rw [not_not.1 fun h' ↦ h ((hc α (i t) (hi t)).1 h'), zero_smul]
    rw [hv a e₀ e₁ _ ht]
    have hα (α) := hc' α hi hN'
    simp only [hα, map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rw [finsum_sum_comm _ _ fun t _ ↦ ?_]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with h
      · exact (finsum_eq_single _ ⟨_, h⟩ fun α hα ↦ h₀ α t fun h ↦ hα (Subtype.ext h.symm)).trans
          (smul_assoc _ _ _).symm
      · exact (finsum_eq_zero_of_forall_eq_zero fun α ↦ h₀ α t fun h' ↦ h (h' ▸ α.2)).trans
          (zero_smul _ _).symm
    · have (α) (hα : c α (i t) • l α (f t) • x t ≠ 0) : D.P.root (i t) = α :=
        not_not.1 fun h ↦ hα (h₀ α t h)
      exact Set.Subsingleton.finite fun α hα β hβ ↦
        Subtype.ext ((this α hα).symm.trans (this β hβ))

end LanglandsStatement.TorusFrame
