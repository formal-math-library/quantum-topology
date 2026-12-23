/-
Rational representations of the group of order three.
-/
import Canon.ModifiedTrace
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Rational representations with scalar endomorphisms of the group of order three

Over the rationals the group of order three acts by the identity on every representation whose
endomorphisms are the scalars, and the regular representation is no direct sum of such
representations.

## Main results

* `RelativeModular.CyclicThree.act_of_isSimple`: the group acts by the identity on a
  representation with scalar endomorphisms.
* `RelativeModular.CyclicThree.not_exists_bicone_regular`: the regular representation is not a
  direct sum of representations with scalar endomorphisms.
-/

namespace RelativeModular.CyclicThree

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

/-- The rational representations of the group of order three. -/
abbrev Rep : Type 1 := FDRep ℚ (Multiplicative (ZMod 3))

/-- The regular representation. -/
abbrev regular : Rep :=
  FDRep.of (Representation.ofMulAction ℚ (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)))

/-- The action of an element of the commutative group is an endomorphism. -/
def act (V : Rep) (g : Multiplicative (ZMod 3)) : V ⟶ V where
  hom := Action.ρ V g
  comm h := by
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

/-- The group acts by the identity on a representation whose endomorphisms are the scalars. -/
theorem act_of_isSimple {V : Rep} (h : ModifiedTrace.IsSimple ℚ V) (g : Multiplicative (ZMod 3)) :
    act V g = 𝟙 V := by
  obtain ⟨c, hc : c • 𝟙 V = act V g⟩ := h.2 (act V g)
  have hg : ∀ g : Multiplicative (ZMod 3), g * g * g = 1 := by decide
  have h3 : act V g ≫ act V g ≫ act V g = 𝟙 V := by
    refine Action.Hom.ext ?_
    change Action.ρ V g ≫ Action.ρ V g ≫ Action.ρ V g = 𝟙 V.V
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, hg, map_one]
    rfl
  have h1 : c * c * c = 1 := h.1 <| by
    change (c * c * c) • 𝟙 V = (1 : ℚ) • 𝟙 V
    rw [← hc] at h3
    simpa [mul_smul] using h3
  have h2 : c = 1 := by nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1), sq_nonneg c]
  rw [← hc, h2, one_smul]

/-- The regular representation is not a direct sum of representations whose endomorphisms are the
scalars. -/
theorem not_exists_bicone_regular :
    ¬∃ (n : ℕ) (W : Fin n → Rep) (b : Bicone W), b.pt = regular ∧ Nonempty b.IsBilimit ∧
      ∀ i, ModifiedTrace.IsSimple ℚ (W i) := by
  rintro ⟨n, W, b, hb, ⟨hl⟩, hW⟩
  have hnat (g : Multiplicative (ZMod 3)) {X Y : Rep} (f : X ⟶ Y) : f ≫ act Y g = act X g ≫ f :=
    Action.Hom.ext (f.comm g).symm
  have hfix (g : Multiplicative (ZMod 3)) : act b.pt g = 𝟙 b.pt := by
    rw [← Category.id_comp (act b.pt g), ← IsBilimit.total hl, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, hnat, act_of_isSimple (hW i), Category.id_comp]
  rw [hb] at hfix
  have h1 : Representation.ofMulAction ℚ (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative.ofAdd 1) = LinearMap.id :=
    congrArg (fun f : regular ⟶ regular => f.hom.hom.hom) (hfix (Multiplicative.ofAdd 1))
  have h2 := LinearMap.congr_fun h1 (MonoidAlgebra.single 1 1)
  rw [Representation.ofMulAction_single, smul_eq_mul, mul_one, LinearMap.id_apply] at h2
  exact absurd (MonoidAlgebra.single_left_injective one_ne_zero h2) (by decide)

end
end RelativeModular.CyclicThree
