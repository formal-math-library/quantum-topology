import Canon.Algebra.Lie.UniversalEnveloping
import Canon.Lemmas.LieSuper.Enveloping

/-!
# Enveloping algebras of purely even Lie superalgebras

The universal enveloping superalgebra `LieSuper.UniversalEnveloping g` of a Lie superalgebra is a
quotient of the tensor algebra; `LieHom.IsUniversalEnveloping` says that a homomorphism from a Lie
algebra to an associative algebra is universal. When the odd part of `g` is zero, so that `g` is a
Lie algebra, they agree.

## Main result

* `exists_isUniversalEnveloping`: the canonical map of a purely even Lie superalgebra is a universal
  enveloping algebra of the Lie algebra.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open LieSuper

namespace SharedLemmasB.EvenEnveloping

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The enveloping superalgebra of a Lie algebra.** If the odd part of a Lie superalgebra is zero,
its canonical map to the universal enveloping superalgebra is a universal enveloping algebra of the
Lie algebra with the same bracket. -/
theorem exists_isUniversalEnveloping (g : LieSuperalgebraB R L) (h0 : g.part 0 = ⊤)
    (hg : ∀ x y, g.bracket x y = ⁅x, y⁆) :
    ∃ ε : L →ₗ⁅R⁆ UniversalEnveloping g, (∀ x, ε x = UniversalEnveloping.ι g x) ∧
      ε.IsUniversalEnveloping := by
  have hmem : ∀ x, x ∈ g.part 0 := fun x => h0 ▸ Submodule.mem_top
  have hodd : ∀ x ∈ g.part 1, x = 0 := fun x hx =>
    Submodule.disjoint_def.1 g.isCompl.disjoint x (hmem x) hx
  refine ⟨{ UniversalEnveloping.ι g with
    map_lie' := fun {x y} => ?_ }, fun x => rfl, fun B _ _ φ => ?_⟩
  · have h := UniversalEnveloping.ι_mul_ι (hmem x) (hmem y)
    rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, hg] at h
    exact (sub_eq_iff_eq_add'.2 h).symm
  · have hφ : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j → φ.toLinearMap x *
        φ.toLinearMap y = (-1 : R) ^ (i.val * j.val) • (φ.toLinearMap y * φ.toLinearMap x) +
          φ.toLinearMap (g.bracket x y) := by
      intro i j x y hx hy
      have hz : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      obtain rfl | rfl := hz i
      · obtain rfl | rfl := hz j
        · rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, hg]
          exact sub_eq_iff_eq_add'.1 (φ.map_lie x y).symm
        · rw [hodd y hy]
          simp
      · rw [hodd x hx]
        simp
    refine ⟨UniversalEnveloping.lift φ.toLinearMap hφ,
      LieHom.ext fun x => UniversalEnveloping.lift_ι φ.toLinearMap hφ x, fun ψ hψ => ?_⟩
    exact UniversalEnveloping.hom_ext (LinearMap.ext fun x => (LieHom.congr_fun hψ x).trans
      (UniversalEnveloping.lift_ι φ.toLinearMap hφ x).symm)

end SharedLemmasB.EvenEnveloping
