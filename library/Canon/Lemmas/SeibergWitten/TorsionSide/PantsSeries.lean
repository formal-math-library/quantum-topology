/-
The series of a pair of pants times a circle on the whole of its homology.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Separation
import Canon.Lemmas.SeibergWitten.TorsionSide.PantsValue

/-!
# The series of a pair of pants times a circle

The values along the classes which are one on the fibre `h` fix the value along every class not
zero on it as that of one monomial times `h - 1`.  The series is constant on each half space, so
it is this polynomial itself.

* `SeibergWitten.TorsionSide.Valuation.exists_series_eq_of_pants`: the series.
* `GroupRing.mapSeries_coprod_prodSeries_coeff`: a product with a polynomial factor.
-/

open GroupRing AddMonoidAlgebra

namespace GroupRing

/-- The push-forward of a product with a polynomial is the action of its image. -/
theorem mapSeries_coprod_prodSeries_coeff {G₁ G₂ H R : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup H] [CommRing R] (i₁ : G₁ →+ H) (i₂ : G₂ →+ H) {ψ : H →+ ℤ} {f : G₁ → R}
    (hf : IsFiniteBelow (ψ.comp i₁) f) (x : AddMonoidAlgebra R G₂) :
    mapSeries (i₁.coprod i₂) (prodSeries f ⇑x.coeff) =
      seriesAction (mapDomain i₂ x) (mapSeries i₁ f) := by
  have h := mapSeries_mapSeries_coprod (π := AddMonoidHom.id H) (i₁ := i₁) (i₂ := i₂) (ψ := ψ)
    (f := f) (g := ⇑x.coeff) hf (isFiniteBelow_of_finite x.coeff.hasFiniteSupport)
  rw [AddMonoidHom.coe_id, mapSeries_id, AddMonoidHom.id_comp, AddMonoidHom.id_comp] at h
  rw [h, mapSeries_coeff, mapSeries_add_prodSeries_coeff]

end GroupRing

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

/-- **The series of a pair of pants times a circle** is, along every class not zero on the fibre
`h`, one monomial times `h - 1`. -/
theorem Valuation.exists_series_eq_of_pants {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}
    {P : 𝒯.Piece} (e : 𝒯.H P ≃+ ℤ × ℤ × ℤ)
    (hadm : ∀ α : 𝒯.H P →+ ℤ,
      (α (e.symm (1, 0, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) →
      (α (e.symm (0, 1, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) →
      (α (e.symm (1, 1, 0)) ≠ 0 ∨ α (e.symm (0, 0, 1)) ≠ 0) → 𝒯.IsAdmissible P α)
    (hgen : ∀ ψ : 𝒯.H P →+ ℤ, ψ (e.symm (0, 0, 1)) = 1 → ∃ (b : ℤ) (ε : ℤˣ),
      J.valueAlong P ψ = ⇑(single b (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (p : 𝒯.H P) (ε : ℤˣ), ∀ φ : 𝒯.H P →+ ℤ, φ (e.symm (0, 0, 1)) ≠ 0 →
      J.series P φ = ⇑(single p (ε : ℤ) * (single (e.symm (0, 0, 1)) 1 - 1) :
        AddMonoidAlgebra ℤ (𝒯.H P)).coeff := by
  obtain ⟨p, ε, hp⟩ := J.exists_valueAlong_eq_of_pants e hadm hgen
  have := Module.Free.of_equiv e.symm.toIntLinearEquiv
  have := Module.Finite.equiv e.symm.toIntLinearEquiv
  refine ⟨p, ε, fun φ₀ hφ₀ => ?_⟩
  set h := e.symm (0, 0, 1)
  have hfib : ∀ α : 𝒯.H P →+ ℤ, α h ≠ 0 → 𝒯.IsAdmissible P α := fun α hα =>
    hadm α (Or.inr hα) (Or.inr hα) (Or.inr hα)
  let U : Set (𝒯.H P →+ ℤ) := {φ | ∀ _ : Unit, 0 < φ (φ₀ h • h)}
  have hpos : ∀ {φ}, φ ∈ U → 0 < φ₀ h * φ h := fun {φ} hφ => by simpa [map_zsmul] using hφ ()
  have hconst : ∀ φ ∈ U, J.series P φ = J.series P φ₀ := fun φ hφ =>
    J.series_eq fun m n hmn => hfib _ fun h0 => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h0
      have h1 := congrArg (φ₀ h * ·) h0
      have h2 := hpos hφ
      have h3 : (0 : ℤ) < φ₀ h * φ₀ h := mul_self_pos.2 hφ₀
      rcases hmn with hm | hn
      · have : (0 : ℤ) < m := by omega
        nlinarith
      · have : (0 : ℤ) < n := by omega
        nlinarith
  refine eq_of_forall_mapSeries_eq (isOpenCone_setOf_forall_pos fun _ : Unit => φ₀ h • h)
    (U := U) ⟨φ₀, fun _ => by simpa [map_zsmul] using mul_self_pos.2 hφ₀⟩
    (fun φ hφ => hconst φ hφ ▸ J.isFiniteBelow (hfib φ (right_ne_zero_of_mul (hpos hφ).ne')))
    (fun φ _ => isFiniteBelow_of_finite (Finsupp.hasFiniteSupport _)) fun φ hφ => ?_
  rw [← hconst φ hφ, mapSeries_coeff]
  refine (hp φ (right_ne_zero_of_mul (hpos hφ).ne')).trans ?_
  rw [← mapDomainRingHom_apply, map_mul, map_sub, map_one]
  simp [mapDomainRingHom, h]

end SeibergWitten.TorsionSide
