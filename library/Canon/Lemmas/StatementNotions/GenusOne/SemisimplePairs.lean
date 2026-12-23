import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.GenusOne.FixedFunctional
import Canon.Lemmas.StatementNotions.GenusOne.TorusNormaliser

/-!
# Commuting pairs of semisimple points

Two commuting semisimple points of a connected reductive group are conjugate to a point of a given
maximal torus `T` and a point of its normaliser.  Indeed, a general translate of the first point by
the points of a maximal torus `S` that both fix is regular, so it is conjugate into `T`.  The same
element moves `S` into `T`, and what commutes with a regular point of `T` normalises `T`.  A root of
`T` with the value one at the first point is not trivial on the conjugate of `S`, which the second
point fixes.

## Main results

* `StatementNotions.GenusOne.exists_conj_weylGroup`: the pair, up to conjugation.
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **Commuting semisimple pairs**: one point lies in the torus, the other one normalises it and
fixes enough regular points. -/
theorem exists_conj_weylGroup (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H)
    {s t : Points ℂ H ℂ} (hst : Commute s t)
    (hs : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom))
    (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom)) :
    ∃ (g : Points ℂ H ℂ) (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ),
      g * s * g⁻¹ = torusPoints φ₀ τ ∧ g * t * g⁻¹ ∈ torusNormaliser φ₀ ∧
      ∃ w ∈ Subgroup.closure (Set.range R.reflection),
        (∀ l : Λ →+ ℂ, PointDerivation.adjoint (g * t * g⁻¹).hom (torusLie φ₀ l) =
          torusLie φ₀ (l.comp (w : Λ →+ Λ))) ∧
        (∀ x, characterValue (w x) τ = characterValue x τ) ∧
        ∀ i, characterValue (R.root i) τ = 1 → ∃ l, w l = l ∧ R.coroot' i l ≠ 0 := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  obtain ⟨X, _, _, _, φ, hφ⟩ := exists_isFixedTorus hH hst.symm ht hs
  -- a regular point of the translate, conjugate into the torus of the root decomposition
  obtain ⟨τ', hτ'⟩ := exists_isLieAbelian_fixedLie hH hst.symm hs hφ
  set y := s * torusPoints φ τ'
  obtain ⟨g, σ, hσ⟩ :=
    exists_conj_eq_torusPoints F hH (isSemisimple_adjoint_mul_torusPoints hs hφ τ')
  have hσρ (x) : ρ (torusPoints φ₀ σ) (PointDerivation.map φ₀ x) = PointDerivation.map φ₀ x :=
    adjoint_comp_map_eq_self σ.hom x
  have habσ {ξ η} (hξ : ρ (torusPoints φ₀ σ) ξ = ξ) (hη : ρ (torusPoints φ₀ σ) η = η) :
      ⁅ξ, η⁆ = 0 := lie_eq_zero_of_conj hτ' hσ hξ hη
  have hmem {ξ} (hξ : ρ (torusPoints φ₀ σ) ξ = ξ) : ξ ∈ (PointDerivation.map φ₀).range := by
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := F.isRootSpanned.exists_regular
    exact F.isRootSpanned.mem_of_lie_eq_zero hx (habσ (hσρ x) hξ)
  -- the other point acts on the torus as an element of the Weyl group
  have htσ : Commute (g * t * g⁻¹) (torusPoints φ₀ σ) :=
    hσ ▸ (Commute.conj_iff g).2 (hst.symm.mul_right (hφ.commute τ').1.symm)
  have htφ (x) : ρ (g * t * g⁻¹) (PointDerivation.map φ₀ x) ∈ (PointDerivation.map φ₀).range :=
    hmem (by
      rw [← Module.End.mul_apply, ← map_mul, ← htσ.eq, map_mul, Module.End.mul_apply, hσρ])
  obtain ⟨w, hw, hwl⟩ := exists_weylGroup_adjoint F htφ
  -- the fixed torus, moved into the torus of the root decomposition
  obtain ⟨c₁, hc₁⟩ := exists_exp_eq_characterValue τ'
  have htc : ρ t (torusLie φ c₁) = torusLie φ c₁ := map_torusVector φ c₁ ▸ (hφ.map_mem _).1
  have hyc : ρ y (torusLie φ c₁) = torusLie φ c₁ := by
    rw [← map_torusVector, map_mul, Module.End.mul_apply]
    exact (congrArg (ρ s) (adjoint_comp_map_eq_self τ'.hom _)).trans (hφ.map_mem _).2
  obtain ⟨x, hx⟩ := hmem (ξ := ρ g (torusLie φ c₁)) (by
    rw [← hσ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Module.End.mul_apply, hyc])
  obtain ⟨c, rfl⟩ := exists_torusVector_eq x
  have hx : torusLie φ₀ c = ρ g (torusLie φ c₁) := (map_torusVector φ₀ c).symm.trans hx
  obtain ⟨τ'', hτ''⟩ := exists_characterValue_eq_exp c
  have hgτ : g * torusPoints φ τ' * g⁻¹ = torusPoints φ₀ τ'' := conj_torusPoints_eq hx.symm hc₁ hτ''
  have hcw (χ) : c (w χ) = c χ := by
    have h : ρ (g * t * g⁻¹) (torusLie φ₀ c) = torusLie φ₀ c := by
      rw [hx, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
        Module.End.mul_apply, htc]
    exact DFunLike.congr_fun (torusLieHom_injective φ₀ F.surjective ((hwl c).symm.trans h)) χ
  -- the first point of the pair
  obtain ⟨τ, rfl⟩ : ∃ τ, τ * τ'' = σ := ⟨σ * τ''⁻¹, inv_mul_cancel_right σ τ''⟩
  have hτ : g * s * g⁻¹ = torusPoints φ₀ τ := by
    rw [eq_mul_inv_of_mul_eq (map_mul (torusPoints φ₀) τ τ'').symm, ← hσ, ← hgτ]
    group
  have htτ : Commute (g * t * g⁻¹) (torusPoints φ₀ τ) := hτ ▸ (Commute.conj_iff g).2 hst.symm
  refine ⟨g, τ, hτ, mem_normalizer_of_adjoint_mem F.surjective htφ, w, hw, hwl, ?_,
    fun i hi => ⟨_, apply_sum_pow w (R.root i),
      coroot'_sum_range_pow_ne_zero hw (pow_orderOf_eq_one w) fun h0 => ?_⟩⟩
  · obtain ⟨l, hl⟩ := exists_exp_eq_characterValue τ
    obtain ⟨τ₁, hτ₁⟩ := exists_characterValue_eq_exp (l.comp (w : Λ →+ Λ))
    have h : τ = τ₁ := torusPoints_injective F.surjective (by
      rw [← conj_torusPoints_eq (hwl l) hl hτ₁, htτ.eq, mul_inv_cancel_right])
    exact fun χ => (hl (w χ)).trans (by rw [h, hτ₁]; rfl)
  · -- a root without a fixed weight would have the value one at the regular point
    have h1 (k : ℕ) : c ((w ^ k) (R.root i)) = c (R.root i) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, hcw, ih]
    have h2 := congrArg c h0
    rw [map_sum, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_range,
      map_zero, smul_eq_zero] at h2
    refine characterValue_root_ne_one F habσ i ?_
    rw [map_mul, hi, hτ'', h2.resolve_left (isOfFinOrder_of_mem_closure hw).orderOf_pos.ne',
      Complex.exp_zero, mul_one]

end StatementNotions.GenusOne

end
