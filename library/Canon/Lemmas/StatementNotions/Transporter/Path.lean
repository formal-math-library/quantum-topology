/-
A path of regular slices.
-/
import Canon.Lemmas.StatementNotions.Transporter.Gauge
import Canon.Lemmas.StatementNotions.Transporter.Homotopy

/-!
# A path from the Kostant slice to another slice

Let `κ` be a polynomial map from the vector space of a Kostant slice `e + ker (ad f)` to the Lie
algebra, with regular values, such that the invariant functions have the same values at `κ v` and
at `e + v`.  A conjugate of `κ` is joined to the Kostant slice by a polynomial path of such maps.

## Main results

* `StatementNotions.exists_path`: the path.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The multiples of the conjugates of an element have centralisers of the same dimension. -/
theorem finrank_ker_ad_smul_adjoint {c : k} (hc : c ≠ 0) (g : WithConv (H →ₐ[k] k))
    (x : PointDerivation k H) :
    finrank k (LinearMap.ker (ad k (PointDerivation k H)
      (c • lieAdjointRepresentation k H g x))) =
      finrank k (LinearMap.ker (ad k (PointDerivation k H) x)) := by
  have key (g : WithConv (H →ₐ[k] k)) (x : PointDerivation k H) :
      finrank k (LinearMap.ker (ad k (PointDerivation k H) (lieAdjointRepresentation k H g x))) ≤
        finrank k (LinearMap.ker (ad k (PointDerivation k H) x)) := by
    refine (Submodule.finrank_mono (fun z hz ↦ ?_)).trans (Submodule.finrank_map_le
      (lieAdjointRepresentation k H g) (LinearMap.ker (ad k _ x)))
    refine ⟨lieAdjointRepresentation k H g⁻¹ z, ?_,
      (lieAdjointRepresentation k H).self_inv_apply g z⟩
    have h0 := PointDerivation.adjoint_bracket (g⁻¹).ofConv (lieAdjointRepresentation k H g x) z
    rw [show ⁅lieAdjointRepresentation k H g x, z⁆ = 0 from hz, map_zero] at h0
    exact (congrArg (⁅·, lieAdjointRepresentation k H g⁻¹ z⁆)
      ((lieAdjointRepresentation k H).inv_self_apply g x)).symm.trans h0.symm
  rw [map_smul, LinearMap.ker_smul _ _ hc]
  refine le_antisymm (key g x) ?_
  conv_lhs => rw [← (lieAdjointRepresentation k H).inv_self_apply g x]
  exact key _ _

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- **A path from the Kostant slice to another slice.** -/
theorem exists_path {κ : SliceSpace f → PointDerivation k H} (hκ : IsPolynomialMap k κ)
    (hreg : ∀ v, finrank k (LinearMap.ker (ad k (PointDerivation k H) (κ v))) =
      rank k (PointDerivation k H))
    (hP : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ v,
      P (κ v) = P (e + v)) :
    ∃ (g : SliceSpace f → WithConv (H →ₐ[k] k))
      (m : FunctionRing k (k × SliceSpace f) ⊗[k] PointDerivation k H), IsPolynomialFamily g ∧
      (∀ v, valueAt (0, v) m = e + v) ∧
      (∀ v, valueAt (1, v) m = lieAdjointRepresentation k H (g v) (κ v)) ∧
      (∀ s v, finrank k (LinearMap.ker (ad k (PointDerivation k H) (valueAt (s, v) m))) =
        rank k (PointDerivation k H)) ∧
      ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ s v,
        P (valueAt (s, v) m) = P (e + v) := by
  -- the value at the origin is `e` after a conjugation
  obtain ⟨g₀, hg₀⟩ := exists_adjoint_eq_of_forall_eq t he (hreg 0).le (v := 0) fun P hP' ↦
    (hP P hP' 0).symm
  obtain ⟨n, hn⟩ := exists_homotopy t he
  obtain ⟨g, hg, q, hq, hgq⟩ := exists_gauge t he
    (κ := fun v ↦ lieAdjointRepresentation k H g₀ (κ v))
    ((isPolynomialMap_linear (lieAdjointRepresentation k H g₀)).comp hκ)
    (by simpa using hg₀) (Submodule.subtype _)
    (fun P hP' v ↦ (hP'.2 g₀ _).trans (hP P hP' v)) n
  obtain ⟨m, hm0, hm1, hms⟩ := hn q hq
  have hgq' (v : SliceSpace f) : lieAdjointRepresentation k H (g v * g₀) (κ v) =
      e + v + valueAt v q := by
    rw [map_mul]
    exact hgq v
  have hconst : IsPolynomialFamily fun _ : SliceSpace f ↦ g₀ := fun a ↦
    algebraMap_mem (polynomialFunctions k (SliceSpace f)) (g₀.ofConv a)
  refine ⟨fun v ↦ g v * g₀, m, hg.mul hconst, hm0, fun v ↦ (hm1 v).trans (hgq' v).symm,
    fun s v ↦ ?_, fun P hP' s v ↦ ?_⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · obtain ⟨g', hg'⟩ := exists_adjoint_eq_of_forall_eq t he (hreg v).le fun P hP' ↦
        (hP P hP' v).symm
      rw [hm0, ← hg', ← one_smul k (lieAdjointRepresentation k H g' _),
        finrank_ker_ad_smul_adjoint one_ne_zero, hreg]
    · obtain ⟨g', c, v', hc, -, h⟩ := hms s v hs
      rw [h, finrank_ker_ad_smul_adjoint hc, ← hgq', ← one_smul k (lieAdjointRepresentation k H _ _),
        finrank_ker_ad_smul_adjoint one_ne_zero, hreg]
  · rcases eq_or_ne s 0 with rfl | hs
    · rw [hm0]
    · obtain ⟨g', c, v', hc, hv, h⟩ := hms s v hs
      have hPc : (fun x ↦ P (c • x)) ∈
          (lieAdjointRepresentation k H).polynomialInvariantFunctions :=
        ⟨((isPolynomialMap_id (k := k)).smul c).comp_mem hP'.1, fun g x ↦ by
          beta_reduce
          rw [← map_smul, hP'.2]⟩
      rw [h, hv, ← hgq']
      exact (hPc.2 _ _).trans ((hPc.2 _ _).trans ((hP _ hPc v').trans (hPc.2 _ _).symm))

end StatementNotions
