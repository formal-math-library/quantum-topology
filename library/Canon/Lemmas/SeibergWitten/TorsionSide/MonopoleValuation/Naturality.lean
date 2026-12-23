/-
Naturality of the monopole valuation.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# Naturality of the monopole valuation

An identification of two pieces, as by a diffeomorphism carrying the ends, gives an isomorphism
of homology and matches the monopoles of corresponding data, translating classes by the shift
of the base structures and multiplying signs by that of the orientations.  The values along a
class then differ by that monomial, and the centred values by that sign.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.series_eq_of_equiv`,
  `valueAlong_eq_of_equiv`: the series and the values along a class.
* `SeibergWitten.TorsionSide.MonopoleCounts.value_eq_of_equiv`: the centred values.
-/

open GroupRing AddMonoidAlgebra Module

noncomputable section

namespace SeibergWitten.TorsionSide.MonopoleCounts

/-- The group structure on the homology of a piece of the geometric system. -/
@[implicit_reducible]
def homologyGroup {K : Comparison} (E : K.Piece) : AddCommGroup ((geometricSystem K).H E) :=
  inferInstanceAs (AddCommGroup E.manifold.H)

attribute [local instance] TorusSystem.addCommGroupH homologyGroup

variable {K : Comparison} (D : MonopoleCounts K) {E M : K.Piece}
  (j : E.manifold.H ≃+ M.manifold.H) {α : M.manifold.H →+ ℤ} {s : M.manifold.H} {ν : ℤˣ}
  (hE : E.manifold.IsAdmissible (α.comp j.toAddMonoidHom)) (hM : M.manifold.IsAdmissible α)
  {d₀ : D.Datum E} (hd₀ : D.cl d₀ = intClass (D.basis E) (α.comp j.toAddMonoidHom))
  {d : D.Datum M} (hd : D.cl d = intClass (D.basis M) α) (e : D.Zero d₀ ≃ D.Zero d)
  (hcls : ∀ z, D.cls (e z) = s + j (D.cls z)) (hsgn : ∀ z, D.sgn (e z) = (ν : ℤ) * D.sgn z)
include hE hM hd₀ hd hcls hsgn

/-- **The series of identified pieces** differ by the shift and the sign. -/
theorem series_eq_of_equiv :
    D.series M α = seriesAction (single s (ν : ℤ))
      (mapSeries j.toAddMonoidHom (D.series E (α.comp j.toAddMonoidHom))) := by
  funext h
  have : Finite {z : D.Zero d₀ // D.cls z = j.symm (h - s)} :=
    ((D.finite_cls_le hd₀ ((α.comp j.toAddMonoidHom) (j.symm (h - s)))).subset
    (fun z (hz : D.cls z = j.symm (h - s)) =>
      show (α.comp j.toAddMonoidHom) (D.cls z) ≤ _ from le_of_eq (congrArg _ hz))).to_subtype
  rw [D.series_eq_datumSeries hM hd, D.series_eq_datumSeries hE hd₀, seriesAction_single,
    show h - s = j.toAddMonoidHom (j.symm (h - s)) from (j.apply_symm_apply _).symm,
    mapSeries_eq_apply (π := ⇑j.toAddMonoidHom) fun a _ ha => j.injective ha,
    D.datumSeries_apply, D.datumSeries_apply, mul_finsum' _ _ (Set.toFinite _),
    ← finsum_comp_equiv (e.subtypeEquiv (p := fun z => D.cls z = j.symm (h - s))
      (q := fun z => D.cls z = h) fun z => by
        rw [hcls, ← j.injective.eq_iff, j.apply_symm_apply, eq_sub_iff_add_eq, add_comm])]
  exact finsum_congr fun z => hsgn z.1

/-- **The values along a class of identified pieces** differ by the monomial of the shift and
the sign. -/
theorem valueAlong_eq_of_equiv :
    D.valuation.valueAlong M α = seriesAction (single (α s) (ν : ℤ))
      (D.valuation.valueAlong E (α.comp j.toAddMonoidHom)) := by
  have hf : IsFiniteBelow (fun a => α (j.toAddMonoidHom a))
      (D.series E (α.comp j.toAddMonoidHom)) := D.isFiniteBelow_series hE
  show mapSeries α (D.series M α) = seriesAction (single (α s) (ν : ℤ))
    (mapSeries (α.comp j.toAddMonoidHom) (D.series E (α.comp j.toAddMonoidHom)))
  rw [D.series_eq_of_equiv j hE hM hd₀ hd e hcls hsgn,
    mapSeries_seriesAction (ψ := AddMonoidHom.id ℤ) (IsFiniteBelow.mapSeries (ψ := α) hf),
    mapDomain_single, mapSeries_comp fun c => hf.finite_fibre_of_factor
      (π := fun a => α (j.toAddMonoidHom a)) (ψ := id) c]
  rfl

/-- **The centred values of identified pieces** differ by the sign when the centres correspond
under the shift. -/
theorem value_eq_of_equiv (Z : Centring (geometricSystem K))
    (hc : Z.centre M α + 2 * α s = Z.centre E (α.comp j.toAddMonoidHom)) :
    Z.value D.valuation M α =
      HahnSeries.single 0 (ν : ℤ) * Z.value D.valuation E (α.comp j.toAddMonoidHom) := by
  show HahnSeries.single (Z.centre M α) (1 : ℤ) * doubledSeries (D.valuation.valueAlong M α) =
    HahnSeries.single 0 (ν : ℤ) * (HahnSeries.single (Z.centre E (α.comp j.toAddMonoidHom)) 1 *
      doubledSeries (D.valuation.valueAlong E (α.comp j.toAddMonoidHom)))
  have key : doubledSeries (seriesAction (single (α s) (ν : ℤ))
        (D.valuation.valueAlong E (α.comp j.toAddMonoidHom))) =
      doubleHom (single (α s) (ν : ℤ)) *
        doubledSeries (D.valuation.valueAlong E (α.comp j.toAddMonoidHom)) :=
    doubledSeries_seriesAction (D.valuation.isFiniteBelow_valueAlong hE) _
  rw [D.valueAlong_eq_of_equiv j hE hM hd₀ hd e hcls hsgn, key, doubleHom_single,
    ← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single, HahnSeries.single_mul_single, hc,
    zero_add, one_mul, mul_one]

end SeibergWitten.TorsionSide.MonopoleCounts
