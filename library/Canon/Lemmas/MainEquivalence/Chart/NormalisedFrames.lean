import Canon.MainEquivalence.NormalisedFrame

/-!
# Normalised frames after a change of the parameters

A frame of a torus bundle on a disc that is normalised by differentials stays so after a change of
the algebra of parameters.

## Main results

* `PowerSeries.pullbackForm_map`: inverse images of differentials are natural.
* `LanglandsStatement.TorusFrame.IsNormalised.map`: normalised frames are natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra KaehlerDifferential
open Multiplicative (ofAdd)

/-- Inverse images of differentials on power series are natural in the coefficients. -/
theorem PowerSeries.pullbackForm_map {k A A' B : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B] (φ : B →ₐ[k] PowerSeries A)
    (f : A →ₐ[k] A') (η : Ω[B⁄k]) :
    pullbackForm ((mapAlgHom f).comp φ) η = mapAlgHom f (pullbackForm φ η) := by
  induction KaehlerDifferential.span_range_derivation k B ▸ Submodule.mem_top (x := η) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [pullbackForm_D, pullbackForm_D]
    ext n
    simp [coeff_derivative, mapAlgHom_apply]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul a x _ hx => rw [pullbackForm_smul, pullbackForm_smul, hx, map_mul]; rfl

/-- **Normalised frames** stay normalised after a change of the parameters. -/
theorem LanglandsStatement.TorusFrame.IsNormalised.map {k : Type u} [Field k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}
    {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
    {η : b.support → Ω[w.curve.A₁⁄k]} {A A' : CommAlgCat.{u} k} {f : discOver k A ⟶ F.tot}
    (hf : w.IsNormalised η f) (g : A ⟶ A') : w.IsNormalised η (discOverMap g ≫ f) := by
  obtain ⟨φ, θ, rfl, h⟩ := hf
  refine ⟨(PowerSeries.mapAlgHom g.hom).comp φ,
    ((PowerSeries.mapAlgHom g.hom : _ →ₐ[k] _) : _ →* _).comp θ, ?_, fun i => ?_⟩
  · refine (comp_lift_assoc _ _ _ _).trans (congrArg (· ≫ F.act) (congrArg₂ lift
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w.sect₁) (algHomEquivSpec_comp _ _).symm))
      ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_))))
    exact AddMonoidAlgebra.algHom_ext (fun a => by simp) (by ext)
  · rw [PowerSeries.pullbackForm_map, MonoidHom.comp_apply]
    exact (map_mul _ _ _).symm.trans ((congrArg _ (h i)).trans (map_one _))

end
