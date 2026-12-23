import Canon.Lemmas.MainEquivalence.Separated.CocharacterPosition
import Canon.Lemmas.MainEquivalence.Slice.GenericMember

/-!
# Connections at points that are integral after a translation

The element of a connection at a point with values in Laurent series is a loop over the dual
numbers. If a loop carries the point to one with values in power series, then its gauge
transformation carries the element to an arc.

## Main result

* `MainEquivalence.exists_arc_eq_loopGauge`
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra
open LaurentSeries (ofPowerSeriesAlgHom)
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {S R F : Type u}
  [CommRing S] [Algebra k S] [CommRing R] [Algebra k R] [Field F] [Algebra k F]
  {T : AffineTorsor k H S} {d : Derivation k S S} {δ : Derivation k T.A T.A}
  {D₀ : Derivation k R R} {x : T.A →ₐ[k] R} {c : Points k H (DualNumber R)} {D : Derivation k F F}

private theorem exists_arc_eq {O B : Type u} [CommRing O] [Algebra k O] [CommRing B] [Algebra k B]
    (hδ : T.IsConnectionOver d δ) {Do : Derivation k O O} {Db : Derivation k B B}
    {y : T.A →ₐ[k] O} (hy : IsHorizontalOver y d Do)
    (hc : IsConnectionAt T.isAlgebraCoaction δ D₀ x c) {i : O →ₐ[k] B}
    (hi : ∀ a, Db (i a) = i (Do a)) {χ : R →ₐ[k] B} (hχ : ∀ a, Db (χ a) = χ (D₀ a))
    {g : Points k H B} (hg : χ.comp x = T.isAlgebraCoaction.act (i.comp y) g) {φ : B →ₐ[k] F⸨X⸩}
    (hφ : ∀ x m, D ((φ x).coeff m) = (φ (Db x)).coeff m) (hφi : ∀ a, ∃ f : F⟦X⟧, φ (i a) = f) :
    ∃ c' : ArcGroup k H (DualNumber F), ArcGroup.toLoopGroup k H _ c' =
      loopGauge D (pointsMap k H (dualSeries (φ.comp χ)) c) (pointsMap k H φ g⁻¹) := by
  obtain ⟨c₁, hc₁, -⟩ := hy.existsUnique hδ
  have h₁ := (hc.comp_left χ hχ).act hδ.isEquivariant g⁻¹
  have h₂ : T.isAlgebraCoaction.act (χ.comp x) (g⁻¹ : Points k H B) = i.comp y := by
    rw [hg, T.isAlgebraCoaction.act_act, ← Units.val_mul, mul_inv_cancel]
    exact T.isAlgebraCoaction.act_one _
  rw [h₂] at h₁
  have h₃ := congrArg (fun c => (pointsMap k H (dualSeries φ) c : LoopGroup k H (DualNumber F)))
    (((hy.comp hi).existsUnique hδ).unique (hc₁.comp_left i hi) h₁)
  have h₄ {A : Type u} [CommRing A] [Algebra k A] (f : A →ₐ[k] B) (x : DualNumber A) :
      dualSeries φ (DualNumber.mapAlgHom f 1 x) = dualSeries (φ.comp f) x :=
    HahnSeries.ext (funext fun m => by simp [coeff_dualSeries])
  have h₅ : (pointsMap k H (dualSeries φ) (pointsMap k H (DualNumber.mapAlgHom χ 1) c) :
      LoopGroup k H (DualNumber F)) = pointsMap k H (dualSeries (φ.comp χ)) c :=
    Points.toAlgHom_injective (AlgHom.ext fun a => h₄ χ (c.toAlgHom a))
  have h₆ := pointsMap_dualSeries_gauge φ hφ (pointsMap k H (DualNumber.mapAlgHom χ 1) c) g⁻¹
  rw [h₅] at h₆
  obtain ⟨c', hc'⟩ := CellDatum.exists_pointsMap_eq (φ := ofPowerSeriesAlgHom k (DualNumber F))
    HahnSeries.ofPowerSeries_injective (pointsMap k H (dualSeries (φ.comp i)) c₁) fun a => by
      obtain ⟨u, hu⟩ := hφi (c₁.toAlgHom a).fst
      obtain ⟨v, hv⟩ := hφi (c₁.toAlgHom a).snd
      obtain ⟨w, hw, -⟩ := exists_eq_dualSeries (φ := φ.comp i) hu hv
      exact ⟨w, hw⟩
  refine ⟨c', hc'.trans (Eq.trans ?_ (h₃.trans h₆))⟩
  exact Points.toAlgHom_injective (AlgHom.ext fun a => (h₄ i (c₁.toAlgHom a)).symm)

/-- **The connection at a point with values in Laurent series that a loop makes integral.** -/
theorem exists_arc_eq_loopGauge (hδ : T.IsConnectionOver d δ) {y : T.A →ₐ[k] F⟦X⟧}
    (hy : IsHorizontalOver y d (powerDerivation D))
    (hc : IsConnectionAt T.isAlgebraCoaction δ D₀ x c) {χ : R →ₐ[k] F⸨X⸩}
    (hχ : ∀ a, laurentDerivation D (χ a) = χ (D₀ a)) {g : LoopGroup k H F}
    (hg : χ.comp x = T.isAlgebraCoaction.act ((ofPowerSeriesAlgHom k F).comp y) g) :
    ∃ c' : ArcGroup k H (DualNumber F),
      ArcGroup.toLoopGroup k H _ c' = loopGauge D (pointsMap k H (dualSeries χ) c) g⁻¹ :=
  exists_arc_eq hδ hy hc (laurentDerivation_ofPowerSeries D) hχ hg (φ := AlgHom.id k F⸨X⸩)
    (fun _ _ => rfl) fun a => ⟨a, rfl⟩

end MainEquivalence
