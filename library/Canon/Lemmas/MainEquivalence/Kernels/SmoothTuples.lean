import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover

/-!
# Smooth tuples of points

A tuple of points of a smooth scheme over a field is a map to a power of the scheme.  If this map is
smooth, then so is that of each part of the tuple.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.smooth_powerMap`: projections of powers.
* `MainEquivalence.smooth_tuple_comp`: parts of smooth tuples.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld

namespace AlgebraicGeometry.BeilinsonDrinfeld

/-- The projection of a power of a smooth scheme to another one is smooth. -/
theorem smooth_powerMap {k : CommRingCat.{u}} {X : Over (Spec k)} (hX : Smooth X.hom) {ι κ : Type u}
    [Finite ι] [Finite κ] {e : κ → ι} (he : Function.Injective e) : Smooth (powerMap X e).left := by
  classical
  let R := {i : ι // i ∉ Set.range e}
  let f : power X κ ⊗ power X R ⟶ power X ι := tuple fun i =>
    if h : i ∈ Set.range e then coord (fst _ _) h.choose else coord (snd _ _) ⟨i, h⟩
  let g : power X ι ⟶ power X κ ⊗ power X R := lift (powerMap X e) (powerMap X Subtype.val)
  have hfg : f ≫ g = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine power_hom_ext fun j => ?_
      have hj : e j ∈ Set.range e := ⟨j, rfl⟩
      rw [coord_comp_powerMap, coord_tuple, dif_pos hj, he hj.choose_spec]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine power_hom_ext fun j => ?_
      rw [coord_comp_powerMap, coord_tuple, dif_neg j.2]
  have hgf : g ≫ f = 𝟙 _ := power_hom_ext fun i => by
    rw [coord_comp, coord_tuple]
    split_ifs with h
    · rw [← coord_comp, lift_fst, powerMap, coord_tuple, h.choose_spec]
    · rw [← coord_comp, lift_snd, powerMap, coord_tuple]
  have : IsIso g := ⟨f, hgf, hfg⟩
  have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have := property_power_hom @Smooth hX R
  have : Smooth (fst (power X κ) (power X R)).left :=
    inferInstanceAs (Smooth (Limits.pullback.fst (power X κ).hom (power X R).hom))
  rw [← lift_fst (powerMap X e) (powerMap X (Subtype.val : R → ι)), Over.comp_left]
  exact smooth_comp g.left (fst (power X κ) (power X R)).left

end AlgebraicGeometry.BeilinsonDrinfeld

namespace MainEquivalence

/-- **Parts of smooth tuples** of points of a curve are smooth. -/
theorem smooth_tuple_comp {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {ι κ : Type u} [Finite ι] [Finite κ]
    {T : Over (Spec (CommRingCat.of k))} {x : ι → (T ⟶ X)} (hx : Smooth (tuple x).left)
    {e : κ → ι} (he : Function.Injective e) : Smooth (tuple fun i => x (e i)).left := by
  have h : tuple (fun i => x (e i)) = tuple x ≫ powerMap X e := power_hom_ext fun j => by
    rw [coord_comp_powerMap, coord_tuple, coord_tuple]
  have := smooth_powerMap (SmoothOfRelativeDimension.smooth (n := 1) X.hom) he
  rw [h, Over.comp_left]
  infer_instance

end MainEquivalence
