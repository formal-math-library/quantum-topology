/-
The value of the solid torus from that of the product of a torus and the line.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# The value of the solid torus

A datum with one monopole gives a monomial value.  The product of a torus and the line fills to
the exterior of the unknot along a meridian, so when all its values are signed monomials the
value of the solid torus times `t - 1` is one.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.valueAlong_eq_single`: one monopole.
* `SeibergWitten.TorsionSide.Unknot.exists_solid_of_cylinder`: the solid torus.
-/

open GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

open Classical in
/-- **One monopole gives a monomial.** -/
theorem MonopoleCounts.valueAlong_eq_single {K : Comparison} (D : MonopoleCounts K) {P : K.Piece}
    {α : P.manifold.H →+ ℤ} (hα : P.manifold.IsAdmissible α) {d : D.Datum P}
    (hd : D.cl d = intClass (D.basis P) α) (z₀ : D.Zero d) (hz : ∀ z, z = z₀) {ε : ℤˣ}
    (hε : D.sgn z₀ = ε) :
    D.valuation.valueAlong P α =
      ⇑(single (α (D.cls z₀)) (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff := by
  have hdat : ∀ h, D.datumSeries d h = if D.cls z₀ = h then (ε : ℤ) else 0 := fun h => by
    split_ifs with hh
    · refine (mapSeries_eq_sum {z₀} (fun z _ _ => Finset.mem_singleton.2 (hz z))
        fun z hz' => ?_).trans (Finset.sum_singleton _ _ |>.trans hε)
      rwa [Finset.mem_singleton.1 hz']
    · refine (mapSeries_eq_sum ∅ (fun z _ h' => absurd ((congrArg D.cls (hz z)).symm.trans h') hh)
        (by simp)).trans (by simp)
  funext k
  show mapSeries α (D.series P α) k = _
  rw [D.series_eq_datumSeries hα hd, coeff_single]
  by_cases hk : α (D.cls z₀) = k
  · refine (mapSeries_eq_sum {D.cls z₀} (fun h hne _ => ?_) fun h hh => ?_).trans ?_
    · rw [Finset.mem_singleton]
      by_contra hne'
      exact hne (by rw [hdat, if_neg (Ne.symm hne')])
    · rw [Finset.mem_singleton.1 hh, hk]
    · rw [Finset.sum_singleton, hdat, if_pos rfl, hk, Finsupp.single_eq_same]
  · refine (mapSeries_eq_sum ∅ (fun h hne hhk => absurd ?_ hk) (by simp)).trans ?_
    · by_cases hh : D.cls z₀ = h
      · rwa [hh]
      · exact absurd (by rw [hdat, if_neg hh]) hne
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk)]
      simp

namespace Unknot

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {J : Valuation (geometricSystem (Comparison.ofDegree fillSign glueSign))}

/-- **The solid torus from the product of a torus and the line.**  When the values of every
decorated product of a torus and the line are signed monomials, the value at the exterior of the
unknot along a class one on the meridian times `t - 1` is one. -/
theorem exists_solid_of_cylinder
    (hcentre : ∃ m : cylinder.H, cylinder.IsCentre m)
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hfill : ∀ m, cylinder.IsCentre m → piece.IsCentre (filling.inclH m + filling.core))
    (hfillSign : ∃ σ, fillSign filling σ)
    (hcyl : ∀ (bW : (Comparison.ofDegree fillSign glueSign).Base cylinder)
      (φ : cylinder.H →+ ℤ), cylinder.IsAdmissible φ → ∃ (e : ℤ) (η : ℤˣ),
        J.valueAlong ⟨cylinder, bW⟩ φ = ⇑(single e (η : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (b : (Comparison.ofDegree fillSign glueSign).Base piece) (c : piece.H →+ ℤ)
    (hc : c (narrowTube.pieceMeridian 0) = 1) :
    ∃ (b₁ : ℤ) (ε : ℤˣ), seriesAction (single 1 1 - 1) (J.valueAlong ⟨piece, b⟩ c) =
      ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff := by
  obtain ⟨m, hm⟩ := hcentre
  have : PathConnectedSpace piece.carrier := pathConnectedSpace_piece
  obtain ⟨s, hs⟩ := heven piece _ b.1 inferInstance (hfill m hm) b.2.2
  obtain ⟨σ, hσ⟩ := hfillSign
  let f : (Comparison.ofDegree fillSign glueSign).Fill ⟨cylinder, ⟨m, connectedSpace_cylinder, hm⟩⟩
      ⟨piece, b⟩ := ⟨filling, s, σ, by rw [hs]; abel, hσ⟩
  have hW : cylinder.IsAdmissible (c.comp filling.inclH) := (isAdmissible_cylinder c hc).2
  obtain ⟨e, η, hv⟩ := hcyl ⟨m, connectedSpace_cylinder, hm⟩ _ hW
  have h := Valuation.valueAlong_of_fill (J := J) f (c := c) (φ := c.comp filling.inclH) rfl hW
  have h2 : ⇑(single e (η : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff =
      seriesAction (single (c s) (σ : ℤ) * (single (c filling.core) 1 - 1))
        (J.valueAlong ⟨piece, b⟩ c) := hv.symm.trans h
  rw [core_filling, hc, map_mul, Module.End.mul_apply] at h2
  refine ⟨-c s + e, σ * η, ?_⟩
  have h1 := congrArg (seriesAction (single (-c s) (σ : ℤ))) h2
  rw [seriesAction_coeff, single_mul_single, ← Module.End.mul_apply, ← map_mul,
    single_mul_single, show -c s + c s = 0 from neg_add_cancel _,
    show (σ : ℤ) * (σ : ℤ) = 1 from Int.units_coe_mul_self σ, ← one_def, map_one,
    Module.End.one_apply] at h1
  rw [Units.val_mul]
  exact h1.symm

end Unknot

end SeibergWitten.TorsionSide

end
