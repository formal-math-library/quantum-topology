/-
States equivalent up to a constant.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.Lemmas.QuantisationTheory.BVBFV.FramingGroup

/-!
# States equivalent up to a constant

The states of different data on one manifold agree up to a change of data and a series in `ħ` that
starts with a sign.  On manifolds with boundary the series may be replaced by the sign, except in BF
theory.  On closed manifolds the states agree up to the series and an exact term.

## Main definitions

* `QuantisationTheory.BVBFV.AreEquivalentUpTo`: equivalence up to a constant.

## Main results

* `QuantisationTheory.BVBFV.IsStateChange.trans_areEquivalentUpTo`: changes and equivalences compose.
* `QuantisationTheory.BVBFV.AreEquivalentUpTo.constantTerm`: **signs are enough on manifolds with
  boundary.**
* `QuantisationTheory.BVBFV.AreEquivalentUpTo.exists_isExactState`,
  `QuantisationTheory.BVBFV.isStateChange_of_isExactState`: closed manifolds.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} (V : Interaction n P.M ι)

/-- **Equivalence up to a constant**: a change of data takes the state `φ` for the propagator `η`
into the state `ψ` for that of `W`, times a constant of `Z` that starts with a sign. -/
def AreEquivalentUpTo (η : P.PairForm n) (W : ResidualSpace P) (Z : Set (LaurentSeries ℂ))
    (φ ψ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ z ∈ Z ∩ framingConstants, IsStateChange V W η W.propagator φ (z • ψ)

variable {V} {W : ResidualSpace P} {η η' : P.PairForm n} {Z Z' : Set (LaurentSeries ℂ)}
  {φ ψ χ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ} {t : LaurentSeries ℂ}

/-- The set of constants may be enlarged. -/
theorem AreEquivalentUpTo.mono (hZ : Z ⊆ Z') (h : AreEquivalentUpTo V η W Z φ ψ) :
    AreEquivalentUpTo V η W Z' φ ψ :=
  h.imp fun _ hz => ⟨⟨hZ hz.1.1, hz.1.2⟩, hz.2⟩

/-- A constant may be moved into the state. -/
theorem areEquivalentUpTo_singleton (ht : t ∈ framingConstants) :
    AreEquivalentUpTo V η W {t} φ ψ ↔ IsStateChange V W η W.propagator φ (t • ψ) :=
  ⟨fun ⟨_, ⟨hz, _⟩, h⟩ => Set.mem_singleton_iff.1 hz ▸ h, fun h => ⟨t, ⟨rfl, ht⟩, h⟩⟩

/-- Changes of states are equivalences with constant one. -/
theorem IsStateChange.areEquivalentUpTo (h : IsStateChange V W η W.propagator φ ψ) :
    AreEquivalentUpTo V η W {1} φ ψ :=
  (areEquivalentUpTo_singleton one_mem_framingConstants).2 (by rwa [one_smul])

/-- Equivalences up to a constant are equivalences of states. -/
theorem AreEquivalentUpTo.areEquivalentStates {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {W₀ : ResidualSpace P} (h : AreEquivalentUpTo V.toInteraction W₀.propagator W {t} φ ψ) :
    AreEquivalentStates V W₀ W φ (t • ψ) := by
  obtain ⟨_, ⟨rfl, -⟩, h⟩ := h
  exact h.areEquivalentBy.areEquivalentStates

/-- **A change of states and an equivalence compose.** -/
theorem IsStateChange.trans_areEquivalentUpTo (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V W.gaugeData) (h : IsStateChange V W η η' φ ψ)
    (h' : AreEquivalentUpTo V η' W Z ψ χ) : AreEquivalentUpTo V η W Z φ χ :=
  h'.imp fun _ hz => ⟨hz.1, h.trans hn h3 hwords hz.2⟩

/-- Multiples of equivalent states are equivalent, with other constants. -/
theorem AreEquivalentUpTo.series_smul (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V W.gaugeData) (h : AreEquivalentUpTo V η W Z φ ψ)
    (ht : t ∈ framingConstants) (hZ : ∀ z ∈ Z, t * z ∈ Z') :
    AreEquivalentUpTo V η W Z' (t • φ) ψ := by
  obtain ⟨z, ⟨hz, hzf⟩, h⟩ := h
  refine ⟨t * z, ⟨hZ z hz, mul_mem_framingConstants ht hzf⟩, ?_⟩
  rw [mul_smul]
  exact h.series_smul hn h3 hwords t

/-- **On a manifold with boundary the constant may be replaced by its constant term**, if some
vertex has no more `A` than `B`. -/
theorem AreEquivalentUpTo.constantTerm [Nonempty P.N] (hV : ¬HasMoreA V.field) (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V W.gaugeData)
    (hZ : ∀ z ∈ Z ∩ framingConstants, HahnSeries.C (z.coeff 0) ∈ Z')
    (h : AreEquivalentUpTo V η W Z φ ψ) : AreEquivalentUpTo V η W Z' φ ψ := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨hss, hsz, hs⟩ : (HahnSeries.C (z.coeff 0) : LaurentSeries ℂ) * HahnSeries.C (z.coeff 0) =
      1 ∧ (HahnSeries.C (z.coeff 0) * z).coeff 0 = 1 ∧
      HahnSeries.C (z.coeff 0) ∈ framingConstants := by
    rcases hz.2.2 with h | h
    · simpa [h] using one_mem_framingConstants
    · exact ⟨by simp [h], by simp [h], fun e he => by simp [h, HahnSeries.coeff_one, he.ne],
        Or.inr (by simp [h])⟩
  have hsZ := hZ z hz
  generalize (HahnSeries.C (z.coeff 0) : LaurentSeries ℂ) = s at hsZ hss hsz hs
  have hw := mul_mem_framingConstants hs hz.2
  have hw' := inv_mem_framingConstants hw
  have hne := (ne_zero_and_order_eq_zero hw).1
  have hw₀ : (s * z)⁻¹.coeff 0 = 1 := by
    have := coeff_zero_mul hw.1 hw'.1
    rwa [mul_inv_cancel₀ hne, hsz, one_mul, HahnSeries.coeff_one, if_pos rfl, eq_comm] at this
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, IsBoundaryEndomorphism V W W.propagator Ω := by
    obtain ⟨⟨-, Ω, -, -, -, hΩ, -⟩, -⟩ := h
    exact ⟨Ω, hΩ⟩
  refine ⟨s, ⟨hsZ, hs⟩, ?_⟩
  have h' := h.trans hn h3 hwords
    (isStateChange_series_smul hV hn h3 hΩ h.mem.2 h.closed.2 hw'.1 hw₀)
  have hsz' : (s * z)⁻¹ * z = s := by
    rw [inv_mul_eq_iff_eq_mul₀ hne, mul_right_comm, hss, one_mul]
  rwa [smul_smul, hsz'] at h'

variable [IsEmpty P.N]

/-- **On closed manifolds equivalent states agree up to a constant and an exact term.** -/
theorem AreEquivalentUpTo.exists_isExactState (h : AreEquivalentUpTo V η W Z φ ψ) :
    ∃ z ∈ Z ∩ framingConstants, IsExactState V W (z • ψ - φ) :=
  h.imp fun _ hz => ⟨hz.1, hz.2.2 ‹_›⟩

/-- **On closed manifolds exact differences of closed states are changes.** -/
theorem isStateChange_of_isExactState (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hφ : IsStateChange V W η η φ φ) (hψ : IsStateChange V W η' η' ψ ψ)
    (he : IsExactState V W (ψ - φ)) : IsStateChange V W η η' φ ψ := by
  obtain ⟨ξ, hξ, hξd, he⟩ := he
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, IsBoundaryEndomorphism V W η Ω := by
    obtain ⟨⟨Ω, -, -, -, hΩ, -⟩, -⟩ := hφ
    exact ⟨Ω, hΩ⟩
  have hm : ∀ η₁ η₂ : P.PairForm n, ∀ F : List (W.gaugeData.variables ι).Point → StateRing,
      masterOperator V { W.gaugeData with eta := η₁ } P.boundaryOrientation F =
        masterOperator V { W.gaugeData with eta := η₂ } P.boundaryOrientation F := fun η₁ η₂ F =>
    (masterOperator_eta_eq_of_isEmpty η₁ F).trans (masterOperator_eta_eq_of_isEmpty η₂ F).symm
  have hb : ∀ F : List (W.gaugeData.variables ι).Point → StateRing,
      boundaryOperator V { W.gaugeData with eta := η } P.boundaryOrientation F =
        boundaryOperator V { W.gaugeData with eta := η' } P.boundaryOrientation F := fun F =>
    funext fun l => add_left_cancel (congrFun (hm η η' F) l)
  exact (isStateChange_congr V W (η := η) (η₁ := η) (η' := η) (η₂ := η') (fun _ => rfl) hb).1
    (isStateChange_of_exact hn h3 hΩ hφ.mem.1 hφ.closed.1 hψ.mem.1
      ((BoundaryGerm.isFormalImage_congr (hm η' η) ψ 0).1 hψ.closed.1) hξ hξd
      ((BoundaryGerm.isFormalImage_congr (hm W.propagator η) ξ _).1 he))

end QuantisationTheory.BVBFV
