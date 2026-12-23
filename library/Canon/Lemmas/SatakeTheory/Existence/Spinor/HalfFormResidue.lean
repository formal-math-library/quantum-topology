import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscResidue
import Canon.Lemmas.SatakeTheory.Existence.Spinor.HalfFormAtlas

/-!
# The residue of the square of a half form

On the punctured disc of one point, a function times the square of the generator of the half
forms of a chart has a residue.  It is natural in the parameters, and another chart changes it by
the square of the quotient of the generators.

## Main definitions

* `SatakeTheory.residue`

## Main results

* `SatakeTheory.exists_residue_dual`: the residue makes the powers of the coordinate and of its
  inverse dual.
* `SatakeTheory.residue_change`: change of the parameters and of the chart.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral PowerSeries LaurentSeries
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] [CharZero k] (𝒜 : HalfFormAtlas X)

open Classical in
/-- The residue at the point of a function times the square of the half form. -/
def residue (i : 𝒜.Chart) (D : PuncturedDiscData X) :
    (functionsFunctor.obj (punctureAll D) : Type u) →ₗ[(punctureAll D).algebra]
      (punctureAll D).algebra :=
  if h : ∃ E : DiscExpansion D, E.series (𝒜.coordinate i D) = PowerSeries.X then
    h.choose.residue ∘ₗ LinearMap.mulLeft (punctureAll D).algebra
      ((functionsFunctor.map (toPunctureAll D)).hom (𝒜.density i D))
  else 0

variable {𝒜} {i j : 𝒜.Chart} {D D' : PuncturedDiscData X}

omit [IsAlgClosed k] in
/-- The residue in an expansion in the coordinate of the chart. -/
theorem residue_eq {E : DiscExpansion D} (hE : E.series (𝒜.coordinate i D) = PowerSeries.X)
    (z : (functionsFunctor.obj (punctureAll D) : Type u)) :
    residue 𝒜 i D z =
      E.residue ((functionsFunctor.map (toPunctureAll D)).hom (𝒜.density i D) * z) := by
  have h₁ : ∃ E : DiscExpansion D, E.series (𝒜.coordinate i D) = PowerSeries.X := ⟨E, hE⟩
  rw [residue, dif_pos h₁]
  refine (E.residue_eq h₁.choose (one_mul 1) ?_ _).trans ?_
  · exact (congrArg E.series (h₁.choose.series.symm_apply_eq.2 h₁.choose_spec.symm)).trans
      (hE.trans (mul_one _).symm)
  · rw [mul_one, derivative_X, map_one, map_one, mul_one]
    rfl

/-- Functions on the disc have no residue. -/
theorem residue_map (h : 𝒜.mem i D) (hD : D.punctured = ∅) (hone : D.points.card = 1)
    (q : D ⟶ punctureAll D) (hq : q.map = 𝟙 D.algebra) (a : (functionsFunctor.obj D : Type u)) :
    residue 𝒜 i D ((functionsFunctor.map q).hom a) = 0 := by
  obtain ⟨E, hE⟩ := DiscExpansion.exists_series_eq_X hD hone (𝒜.span_coordinate h hD hone)
  obtain rfl : q = toPunctureAll D := PuncturedDiscData.Hom.ext hq
  rw [residue_eq hE, ← map_mul, E.residue_map]

/-- The powers of the coordinate, up to a unit, are dual to those of its inverse. -/
theorem exists_residue_dual (h : 𝒜.mem i D) (hD : D.punctured = ∅) (hone : D.points.card = 1)
    (q : D ⟶ punctureAll D) (hq : q.map = 𝟙 D.algebra)
    {w : (functionsFunctor.obj (punctureAll D) : Type u)}
    (hw : w * (functionsFunctor.map q).hom (𝒜.coordinate i D) = 1) :
    ∃ u : (functionsFunctor.obj D : Type u), IsUnit u ∧ ∀ a b : ℕ,
      residue 𝒜 i D ((functionsFunctor.map q).hom (u * 𝒜.coordinate i D ^ b) * w ^ (a + 1)) =
        if a = b then 1 else 0 := by
  obtain ⟨E, hE⟩ := DiscExpansion.exists_series_eq_X hD hone (𝒜.span_coordinate h hD hone)
  obtain rfl : q = toPunctureAll D := PuncturedDiscData.Hom.ext hq
  refine ⟨↑(𝒜.density i D)⁻¹, Units.isUnit _, fun a b => ?_⟩
  rw [residue_eq hE, ← mul_assoc, ← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hw' : E.laurent w = HahnSeries.single (-1 : ℤ) 1 := by
    have h₁ := congrArg E.laurent hw
    rw [map_mul E.laurent, E.laurent_map, hE, map_one] at h₁
    have h₂ : HahnSeries.single (-1 : ℤ) (1 : D.algebra) *
        LaurentSeries.ofPowerSeriesAlgHom k _ PowerSeries.X = 1 := by
      refine (congrArg _ coe_X).trans ?_
      rw [HahnSeries.single_mul_single]
      simp
    linear_combination HahnSeries.single (-1 : ℤ) (1 : D.algebra) * h₁ - E.laurent w * h₂
  rw [E.residue_apply, map_mul E.laurent, map_pow E.laurent, hw', E.laurent_map,
    map_pow E.series, hE, mul_comm]
  exact (coeff_single_pow_mul a _).trans (coeff_X_pow a b)

/-- **Residues are natural in the parameters and the chart.** -/
theorem residue_change (f : D ⟶ D') (f' : punctureAll D ⟶ punctureAll D') (hf : f'.map = f.map)
    (hi : 𝒜.mem i D) (hj : 𝒜.mem j D') (hD : D.punctured = ∅) (hone : D.points.card = 1)
    (hD' : D'.punctured = ∅) (hone' : D'.points.card = 1) (q' : D' ⟶ punctureAll D')
    (hq' : q'.map = 𝟙 D'.algebra) (z : (functionsFunctor.obj (punctureAll D) : Type u)) :
    residue 𝒜 j D' ((functionsFunctor.map q').hom (𝒜.change i j D') ^ 2 *
      (functionsFunctor.map f').hom z) = f.map.hom (residue 𝒜 i D z) := by
  obtain ⟨E, hE⟩ := DiscExpansion.exists_series_eq_X hD hone (𝒜.span_coordinate hi hD hone)
  have hi' := 𝒜.mem_of_hom f hi
  obtain ⟨E₁, hE₁⟩ := DiscExpansion.exists_series_eq_X hD' hone' (𝒜.span_coordinate hi' hD' hone')
  obtain ⟨E₂, hE₂⟩ := DiscExpansion.exists_series_eq_X hD' hone' (𝒜.span_coordinate hj hD' hone')
  obtain rfl : q' = toPunctureAll D' := PuncturedDiscData.Hom.ext hq'
  rw [residue_eq hE, residue_eq hE₂]
  have hi₁ := 𝒜.span_coordinate hi' hD' hone'
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (hi₁ ▸ 𝒜.span_coordinate hj hD' hone' ▸
    Ideal.mem_span_singleton_self _ : 𝒜.coordinate j D' ∈ Ideal.span {𝒜.coordinate i D'})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (𝒜.span_coordinate hj hD' hone' ▸ hi₁ ▸
    Ideal.mem_span_singleton_self _ : 𝒜.coordinate i D' ∈ Ideal.span {𝒜.coordinate j D'})
  have h₁ : E₁.series (𝒜.coordinate j D') = PowerSeries.X * E₁.series a := by
    rw [ha, map_mul, hE₁]
  have hab : E₁.series a * E₁.series b = 1 := by
    have h₂ := congrArg E₁.series hb
    rw [map_mul, h₁, hE₁, mul_assoc] at h₂
    exact PowerSeries.X_mul_cancel (h₂.symm.trans (mul_one _).symm)
  have h₂ : E₂.series.symm PowerSeries.X = 𝒜.coordinate j D' := E₂.series.symm_apply_eq.2 hE₂.symm
  have h₃ : E.series.symm PowerSeries.X = 𝒜.coordinate i D := E.series.symm_apply_eq.2 hE.symm
  rw [E₁.residue_eq E₂ hab (h₂ ▸ h₁)]
  have hf' := E.residue_natural E₁ hD hone (h₃ ▸ 𝒜.span_coordinate hi hD hone) hf
    (by rw [h₃, 𝒜.map_coordinate f hi hone hone', hE₁])
    ((functionsFunctor.map (toPunctureAll D)).hom (𝒜.density i D) * z)
  refine Eq.trans (congrArg E₁.residue ?_) hf'
  have h₄ := 𝒜.density_eq hi' hj hone' E₁.derivation
  rw [E₁.derivation_apply, E₁.derivation_apply, hE₁, derivative_X, map_one, mul_one, h₁] at h₄
  have h₅ : (functionsFunctor.map f').hom ((functionsFunctor.map (toPunctureAll D)).hom
      (𝒜.density i D)) = (functionsFunctor.map (toPunctureAll D')).hom (𝒜.density i D') := by
    have h₆ : toPunctureAll D ≫ f' = f ≫ toPunctureAll D' :=
      PuncturedDiscData.Hom.ext ((Category.id_comp _).trans (hf.trans (Category.comp_id _).symm))
    have h₇ := congrArg (fun m => (functionsFunctor.map m).hom
      (𝒜.density i D : functionsFunctor.obj D)) h₆
    rw [functionsFunctor.map_comp, functionsFunctor.map_comp] at h₇
    exact h₇.trans (congrArg (functionsFunctor.map (toPunctureAll D')).hom (𝒜.map_density f hi))
  let ψ := (functionsFunctor.map (toPunctureAll D')).hom
  rw [map_mul (functionsFunctor.map f').hom, h₅, h₄, map_mul ψ, map_mul ψ, map_pow ψ]
  ring

end SatakeTheory

end
