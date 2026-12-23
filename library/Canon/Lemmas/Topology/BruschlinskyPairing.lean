/-
The pairing of classes of maps to the circle with classes of loops.
-/
import Canon.Lemmas.GroupTheory.FreeOfPairing
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleClass
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Maps to the circle against loops

A map `u : N → S¹` sends a loop of `N` to a loop of the circle, which has a winding number.
This gives a biadditive pairing of the Bruschlinsky group `[N, S¹]` with the abelianised
fundamental group, the pairing of `H¹(N; ℤ)` with `H₁(N; ℤ)`.  On a path connected, locally path
connected space no nonzero class of maps pairs to zero with every loop (the lifting criterion
for the covering of the circle by the line).  Hence the first homology of such a space is free
as soon as it has at most as many generators as the rank of the Bruschlinsky group.

## Main definitions and results

* `Bruschlinsky.loopDegree`: the homomorphism `π₁(N, x₀) → ℤ` of a map to the circle.
* `Bruschlinsky.loopPairing`: the pairing `H¹(N) × π₁(N, x₀)^ab → ℤ`.
* `Bruschlinsky.eq_zero_of_loopPairing_eq_zero`: it has no kernel in the first argument.
* `Bruschlinsky.nonempty_addEquiv_abelianization_of_closure_eq_top`: if `r` elements generate
  `π₁(N, x₀)^ab` and the Bruschlinsky group has rank at least `r`, then `π₁(N, x₀)^ab ≃+ ℤ ^ r`.
-/

noncomputable section

namespace Bruschlinsky

variable {N : Type*} [TopologicalSpace N]

/-- The homomorphism `π₁(N, x₀) → ℤ` induced by a map `u` to the circle: a loop class goes to
the number of times its image under `u` winds around the circle. -/
def loopDegree (x₀ : N) (u : C(N, Circle)) : FundamentalGroup N x₀ →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (u x₀)).toMonoidHom.comp (FundamentalGroup.map u x₀)

/-- The value of `loopDegree` on a loop class. -/
theorem loopDegree_apply (x₀ : N) (u : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    loopDegree x₀ u γ = Circle.fundamentalGroupEquiv (u x₀) (FundamentalGroup.map u x₀ γ) :=
  rfl

/-- The winding numbers of a pointwise product of two maps to the circle add up. -/
theorem loopDegree_mul (x₀ : N) (u v : C(N, Circle)) :
    loopDegree x₀ (u * v) = loopDegree x₀ u * loopDegree x₀ v :=
  MonoidHom.ext fun γ => Circle.fundamentalGroupEquiv_map_mul u v x₀ γ

/-- A map to the circle with a continuous logarithm has winding number zero along every loop. -/
theorem loopDegree_eq_one_of_isNull (x₀ : N) {u : C(N, Circle)} (hu : IsNull u) :
    loopDegree x₀ u = 1 := by
  obtain ⟨F, hF⟩ := hu
  refine MonoidHom.ext fun γ => ?_
  rw [loopDegree_apply, Circle.map_eq_one_of_lift u F (fun a => (hF a).symm) x₀ γ, map_one]
  rfl

/-- On a path connected, locally path connected space, a map to the circle with winding number
zero along every loop has a continuous logarithm. -/
theorem isNull_of_loopDegree_eq_one [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (x₀ : N) {u : C(N, Circle)} (hu : loopDegree x₀ u = 1) : IsNull u := by
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one u x₀ fun γ =>
    (Circle.fundamentalGroupEquiv (u x₀)).injective
      ((DFunLike.congr_fun hu γ).trans (map_one _).symm)
  exact ⟨F, fun x => (hF x).symm⟩

/-- The homomorphism `π₁(N, x₀)^ab → ℤ` of winding numbers of a map to the circle. -/
def loopDegreeAb (x₀ : N) (u : C(N, Circle)) :
    Additive (Abelianization (FundamentalGroup N x₀)) →+ ℤ :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (loopDegree x₀ u))

/-- The value of `loopDegreeAb` on the class of a loop. -/
theorem loopDegreeAb_of (x₀ : N) (u : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    loopDegreeAb x₀ u (Additive.ofMul (Abelianization.of γ)) =
      Multiplicative.toAdd (loopDegree x₀ u γ) :=
  rfl

/-- Two additive characters of the abelianised fundamental group that agree on the classes of
loops are equal. -/
theorem addMonoidHom_ext_of {x₀ : N}
    {f g : Additive (Abelianization (FundamentalGroup N x₀)) →+ ℤ}
    (h : ∀ γ : FundamentalGroup N x₀, f (Additive.ofMul (Abelianization.of γ)) =
      g (Additive.ofMul (Abelianization.of γ))) : f = g := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  have ha : a = Additive.ofMul (Abelianization.of γ) := congrArg Additive.ofMul hγ.symm
  rw [ha, h γ]

/-- **The pairing of the Bruschlinsky group with the first homology.**  The class of a map
`u : N → S¹` and the class of a loop `γ` at `x₀` pair to the winding number of `u ∘ γ`; the
pairing is additive in both arguments. -/
def loopPairing (x₀ : N) : H1 N →+ Additive (Abelianization (FundamentalGroup N x₀)) →+ ℤ :=
  QuotientAddGroup.lift _
    { toFun := fun u => loopDegreeAb x₀ u.toMul
      map_zero' := addMonoidHom_ext_of fun γ => by
        rw [loopDegreeAb_of, toMul_zero, loopDegree_eq_one_of_isNull x₀ isNull_one]
        rfl
      map_add' := fun u v => addMonoidHom_ext_of fun γ => by
        rw [AddMonoidHom.add_apply, loopDegreeAb_of, loopDegreeAb_of, loopDegreeAb_of, toMul_add,
          loopDegree_mul]
        rfl }
    (fun u hu => addMonoidHom_ext_of fun γ => by
      show loopDegreeAb x₀ u.toMul _ = 0
      rw [loopDegreeAb_of, loopDegree_eq_one_of_isNull x₀ hu]
      rfl)

/-- The pairing of the class of a map to the circle with the class of a loop is the winding
number of the composite. -/
theorem loopPairing_cls (x₀ : N) (u : C(N, Circle)) (γ : FundamentalGroup N x₀) :
    loopPairing x₀ (cls u) (Additive.ofMul (Abelianization.of γ)) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (u x₀) (FundamentalGroup.map u x₀ γ)) :=
  rfl

/-- **The pairing detects the classes of maps to the circle.**  On a path connected, locally
path connected space, a class of maps to the circle that pairs to zero with every loop is
zero. -/
theorem eq_zero_of_loopPairing_eq_zero [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (x₀ : N) (h : H1 N) (hh : ∀ a, loopPairing x₀ h a = 0) : h = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective h
  refine cls_eq_zero_iff.mpr (isNull_of_loopDegree_eq_one x₀ (MonoidHom.ext fun γ => ?_))
  have := hh (Additive.ofMul (Abelianization.of γ))
  rw [loopPairing_cls] at this
  rw [loopDegree_apply]
  exact Multiplicative.toAdd.injective this

/-- **Freeness of the first homology from generators and maps to the circle.**  Let `N` be path
connected and locally path connected.  If the abelianised fundamental group is generated by `r`
elements and the Bruschlinsky group of `N` has rank at least `r`, then the abelianised
fundamental group is free of rank `r`. -/
theorem nonempty_addEquiv_abelianization_of_closure_eq_top [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (x₀ : N) {r : ℕ}
    (s : Fin r → Additive (Abelianization (FundamentalGroup N x₀)))
    (hs : AddSubgroup.closure (Set.range s) = ⊤) (hr : r ≤ Module.finrank ℤ (H1 N)) :
    Nonempty (Additive (Abelianization (FundamentalGroup N x₀)) ≃+ (Fin r → ℤ)) :=
  AddCommGroup.nonempty_addEquiv_pi_of_closure_eq_top_of_pairing s hs (loopPairing x₀)
    (eq_zero_of_loopPairing_eq_zero x₀) hr

end Bruschlinsky
