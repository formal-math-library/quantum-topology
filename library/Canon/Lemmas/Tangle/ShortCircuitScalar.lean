/-
An abelian invariant of the closures of stable pure braids: the scalar of a framed tangle under
a ribbon functor to a pointed category is a character on the stable pure braid group, so it is
constant on the classes of the commutator subgroup.
-/
import Canon.Tangle.StableShortCircuit
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedTwoPow
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The scalar of the closure of a stable pure braid

The pointed category of the bicharacter `(m, n) ↦ 2 ^ (m n)` on the integers is a ribbon
category whose morphisms are rational numbers. A ribbon functor from the category of framed
tangles that sends the strand directed downwards to the object of degree `1` gives every framed
tangle a rational number, its scalar: composites have the product of the scalars, the full turn
of the strand and the crossing of two strands have the scalar `2`.

The scalar of the closure of a stable pure braid is multiplicative in the braid, because the
arcs below and above the braid contribute two factors with product `1`. So it takes the same
value on two stable pure braids whose quotient lies in the commutator subgroup, and in every
later term of the lower central series.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TangleB

namespace FT

/-- A rational-valued function on the morphisms of the category of framed tangles that turns
composites into products and takes the value `2` at the full turn of a strand directed downwards
and at the crossing of two such strands: the scalar of the image under a ribbon functor to the
pointed category of the bicharacter `(m, n) ↦ 2 ^ (m n)` that sends the strand to the object of
degree `1`. -/
theorem exists_scalar :
    ∃ ψ : ∀ {v w : FT}, (v ⟶ w) → ℚ,
      (∀ v : FT, ψ (𝟙 v) = 1) ∧
      (∀ {u v w : FT} (f : u ⟶ v) (g : v ⟶ w), ψ (f ≫ g) = ψ f * ψ g) ∧
      ψ (FT.twist.hom.app (of [true])) = 2 ∧
      ψ (β_ (of [true]) (of [true])).hom = 2 := by
  let _ : RigidCategory (Pointed Bicharacter.twoPow) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨F, iF, hF, hX⟩ := exists_isRibbonFunctor (Pointed.quadraticTwist Bicharacter.twoPow)
    (Pointed.isRibbon_quadraticTwist _) (⟨1⟩ : Pointed Bicharacter.twoPow)
  have hdeg : (F.obj ([true] : List Bool)).deg = 1 := congrArg Pointed.deg hX
  refine ⟨fun f => Pointed.scalar (F.map f), fun v => ?_, fun f g => ?_, ?_, ?_⟩
  · simp
  · simp
  · show Pointed.scalar (F.map (FT.twist.hom.app (of [true]))) = 2
    rw [hF.2.2 (of [true])]
    show Pointed.scalar ((Pointed.quadraticTwist Bicharacter.twoPow).hom.app
      (F.obj ([true] : List Bool))) = 2
    rw [Pointed.quadraticTwist, Pointed.scalar_autOfUnits_hom_app, Bicharacter.quadratic, hdeg,
      Bicharacter.twoPow_toFun]
    norm_num
  · show Pointed.scalar (F.map (β_ (of [true]) (of [true])).hom) = 2
    have h1 : Pointed.scalar (Functor.OplaxMonoidal.δ F (of [true]) (of [true])) *
        Pointed.scalar (Functor.LaxMonoidal.μ F (of [true]) (of [true])) = 1 := by
      rw [← Pointed.scalar_comp, Functor.Monoidal.δ_μ, Pointed.scalar_id]
    rw [Functor.map_braiding, Pointed.scalar_comp, Pointed.scalar_comp,
      Pointed.scalar_braiding_hom]
    show _ * (((Bicharacter.twoPow.toFun (F.obj ([true] : List Bool)).deg
      (F.obj ([true] : List Bool)).deg : ℚˣ) : ℚ) * _) = 2
    rw [hdeg, Bicharacter.twoPow_toFun]
    calc _ = (Pointed.scalar (Functor.OplaxMonoidal.δ F (of [true]) (of [true])) *
          Pointed.scalar (Functor.LaxMonoidal.μ F (of [true]) (of [true]))) * 2 := by
          norm_num; ring
      _ = 2 := by rw [h1, one_mul]

/-- The closure map sends the unit of the stable pure braid group to the trivial string link. -/
theorem framedStableShortCircuitClosure_one (m : ℕ) :
    framedStableShortCircuitClosure m 1 = 𝟙 (of (List.replicate m true)) := by
  rw [← map_one (Braid.StablePureBraidGroup.of m 0)]
  exact framedShortCircuitClosure_one m 0

section Multiplicative

variable (ψ : ∀ {v w : FT}, (v ⟶ w) → ℚ) (hid : ∀ v : FT, ψ (𝟙 v) = 1)
  (hcomp : ∀ {u v w : FT} (f : u ⟶ v) (g : v ⟶ w), ψ (f ≫ g) = ψ f * ψ g)

include hid hcomp

/-- A function on the morphisms of the category of framed tangles that turns composites into
products is multiplicative on the closures of stable pure braids: the arcs below and above the
braid contribute two factors with product `1`. -/
theorem scalar_framedStableShortCircuitClosure_mul (m : ℕ) (x y : Braid.StablePureBraidGroup m) :
    ψ (framedStableShortCircuitClosure m (x * y)) =
      ψ (framedStableShortCircuitClosure m x) * ψ (framedStableShortCircuitClosure m y) := by
  obtain ⟨k, a, b, rfl, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq_of_eq x y
  rw [← map_mul]
  let c := Pivotal.zigzagCups (of (List.replicate m true)) (of (List.replicate m true))ᘁ k
  let d := Pivotal.zigzagCaps (of (List.replicate m true)) (of (List.replicate m true))ᘁ k
  show ψ (c ≫ colouredBraid (shortCircuitWord m k)
      (length_shortCircuitWord m k) (a * b) ≫ d) =
    ψ (c ≫ colouredBraid (shortCircuitWord m k)
      (length_shortCircuitWord m k) a ≫ d) *
    ψ (c ≫ colouredBraid (shortCircuitWord m k)
      (length_shortCircuitWord m k) b ≫ d)
  have h1 : ψ c * ψ d = 1 := by
    have h := congrArg (fun f => ψ f) (framedShortCircuitClosure_one m k)
    have h' : ψ (c ≫ colouredBraid (shortCircuitWord m k)
        (length_shortCircuitWord m k) 1 ≫ d) = 1 := h.trans (hid _)
    rw [colouredBraid_one, hcomp, hcomp, hid] at h'
    rw [← h']
    ring
  rw [colouredBraid_mul, hcomp, hcomp, hcomp, hcomp, hcomp, hcomp, hcomp]
  linear_combination (-(ψ c * ψ d *
    ψ (colouredBraid (shortCircuitWord m k) (length_shortCircuitWord m k) a) *
    ψ (colouredBraid (shortCircuitWord m k) (length_shortCircuitWord m k) b))) * h1

/-- A function on the morphisms of the category of framed tangles that turns composites into
products takes the same value on the closures of two stable pure braids whose quotient lies in
the term `n ≥ 1` of the lower central series, numbered from `0`, of the stable pure braid group:
in the commutator subgroup or in a later term. -/
theorem scalar_framedStableShortCircuitClosure_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {x y : Braid.StablePureBraidGroup m}
    (h : x * y⁻¹ ∈ (⊤ : Subgroup (Braid.StablePureBraidGroup m)).lowerCentralSeries n) :
    ψ (framedStableShortCircuitClosure m x) = ψ (framedStableShortCircuitClosure m y) := by
  let Ψ : Braid.StablePureBraidGroup m →* ℚ :=
    { toFun := fun z => ψ (framedStableShortCircuitClosure m z)
      map_one' := (congrArg (fun f => ψ f) (framedStableShortCircuitClosure_one m)).trans (hid _)
      map_mul' := scalar_framedStableShortCircuitClosure_mul ψ hid hcomp m }
  have h1 : x * y⁻¹ ∈ commutator (Braid.StablePureBraidGroup m) :=
    Subgroup.lowerCentralSeries_antitone _ hn h
  have h2 : Ψ.toHomUnits (x * y⁻¹) = 1 :=
    Abelianization.commutator_subset_ker Ψ.toHomUnits h1
  have h3 : Ψ.toHomUnits x = Ψ.toHomUnits y := by
    rw [map_mul, map_inv, mul_inv_eq_one] at h2
    exact h2
  exact congrArg Units.val h3

/-- A function on the morphisms of the category of framed tangles that turns composites into
products and takes the value `2` at the full turn of the strand directed downwards takes the
value `1 / 4` at two full turns the other way. -/
theorem scalar_twist_inv_app_sq (hθ : ψ (FT.twist.hom.app (of [true])) = 2) :
    ψ (FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true])) = 1 / 4 := by
  have h := hcomp (FT.twist.hom.app (of [true])) (FT.twist.inv.app (of [true]))
  rw [Iso.hom_inv_id_app, hid, hθ] at h
  have h' : ψ (FT.twist.inv.app (of [true])) = 1 / 2 := by linarith
  rw [hcomp, h']
  norm_num

end Multiplicative

end FT

end TangleB
