import Canon.Other.Proofs.FiniteType.LMO.Omega
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Circle
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedRationality
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaBaseChange
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KnotValue

/-!
# `Ω_n` is rational

The modified Kontsevich integral is rational, so its class under `ι_n` comes from the rational
truncated algebra, and so do the inverses of the normalising classes. Hence every part of `Ω_n`
is the complexification of a rational combination of trivalent graphs.

## Main results

* `Canon.FiniteType.LMO.IsOmega.exists_mapCoeff_eq_component`
-/

noncomputable section

namespace Canon

open FiniteType

/-- Every part of the modified integral is rational. -/
theorem SpatialFramedLink.isModifiedKontsevichIntegral_mem_span {F : SpatialFramedLink}
    {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}
    (hJ : F.IsModifiedKontsevichIntegral J) (m : ℕ) :
    J m ∈ Submodule.span ℚ (Set.range (FramedChordSpace.ofDiagram ℂ)) := by
  obtain ⟨J', H, ν, hJ', hH, hν, rfl⟩ := hJ
  rw [actOnComponents]
  induction List.finRange F.numComponents generalizing m with
  | nil => exact isFramedKontsevichIntegral_mem_span hJ' m
  | cons i l ih =>
    refine CircleChordSeries.connectSumAt_mem_span _ (fun l => ?_) ih m
    rw [UnframedCircleSeries.deframe, CircleChordSeries.component_mk,
      ← ChordSpace.deframeOnComponents_eq_deframe]
    exact ChordSpace.deframeOnComponents_mem_span
      (Kontsevich.component_nu_mem_span hH hν l)

namespace FiniteType

/-- A unit of the truncated algebra that comes from coefficients in a field has an inverse that
does. -/
theorem TruncatedTrivalentAlgebra.inv_mem_range {K S : Type} [Field K] [CommRing S] (f : K →+* S)
    {n : ℕ} (a : (TruncatedTrivalentAlgebra S n)ˣ)
    (ha : (a : TruncatedTrivalentAlgebra S n) ∈ (mapRingHom f n).range) :
    ((a⁻¹ : (TruncatedTrivalentAlgebra S n)ˣ) : TruncatedTrivalentAlgebra S n) ∈
      (mapRingHom f n).range := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem x
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [map_zero, sub_zero] at hr
    have hnil : IsNilpotent (a : TruncatedTrivalentAlgebra S n) := by
      rw [← hu]
      exact ⟨n + 1, by
        rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2
          (degreeGTIdeal_zero_pow_le n (Ideal.pow_mem_pow hr _)), map_zero]⟩
    rcases subsingleton_or_nontrivial (TruncatedTrivalentAlgebra S n) with h | h
    · exact ⟨0, Subsingleton.elim _ _⟩
    · exact absurd a.isUnit hnil.not_isUnit
  · obtain ⟨v, hv⟩ := TruncatedTrivalentAlgebra.isUnit_mk (n := n) (IsUnit.mk0 r hr0) hr
    refine ⟨((v⁻¹ : (TruncatedTrivalentAlgebra K n)ˣ) : TruncatedTrivalentAlgebra K n), ?_⟩
    have : Units.map (mapRingHom f n).toMonoidHom v = a := Units.ext (by
      show mapRingHom f n v = a
      rw [hv, hu])
    rw [← this]
    rfl

namespace LMO

variable {n : ℕ}

/-- The class `[ι_n Ž(F)]` comes from the rational truncated algebra. -/
theorem IsIotaValue.mem_range {F : SpatialFramedLink} {w : TruncatedTrivalentAlgebra ℂ n}
    (h : IsIotaValue n F w) :
    w ∈ (TruncatedTrivalentAlgebra.mapRingHom (algebraMap ℚ ℂ) n).range := by
  obtain ⟨G, J, -, hJ, rfl⟩ := h
  exact iotaSeries_mem_range (SpatialFramedLink.isModifiedKontsevichIntegral_mem_span hJ)

/-- `Ω_n` comes from the rational truncated algebra. -/
theorem IsOmega.mem_range {L : SpatialFramedLink} {x : TruncatedTrivalentAlgebra ℂ n}
    (h : IsOmega n L x) :
    x ∈ (TruncatedTrivalentAlgebra.mapRingHom (algebraMap ℚ ℂ) n).range := by
  obtain ⟨a, b, w, ⟨U, -, -, ha⟩, ⟨V, -, -, hb⟩, hw, rfl⟩ := h
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact mul_mem (mul_mem (pow_mem (TruncatedTrivalentAlgebra.inv_mem_range _ a ha.mem_range) _)
    (pow_mem (TruncatedTrivalentAlgebra.inv_mem_range _ b hb.mem_range) _)) hw.mem_range

/-- Every part of `Ω_n` is the complexification of a rational combination of trivalent graphs. -/
theorem IsOmega.exists_mapCoeff_eq_component {L : SpatialFramedLink}
    {x : TruncatedTrivalentAlgebra ℂ n} (h : IsOmega n L x) (k : ℕ) :
    ∃ z : TrivalentSpace ℚ, JacobiModule.mapCoeff (algebraMap ℚ ℂ) z =
      TruncatedTrivalentAlgebra.component ℂ n k x := by
  obtain ⟨u, rfl⟩ := h.mem_range
  exact ⟨_, (TruncatedTrivalentAlgebra.component_mapRingHom _ n k u).symm⟩

end LMO

end FiniteType

end Canon

end
