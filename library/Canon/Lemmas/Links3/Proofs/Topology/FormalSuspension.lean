import Canon.Lemmas.Links3.Proofs.Topology.ReducedCohomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableSquare

/-!
# Formal suspensions and their cohomology modulo two

A based space with `d` desuspensions is the same as an official formal suspension, of degree `-d`.
Its cohomology modulo two is the official reduced cohomology, and so is the reduced cohomology with
integral coefficients of a based space without desuspensions.

## Main results

* `Published3.Links.FormalSuspension.toFormalSuspension_bijective`: the spaces with desuspensions.
* `Published3.Links.FormalSuspension.nonempty_linearEquiv_reducedCohomology`: integral cohomology.
* `Published3.Links.FormalSuspension.nonempty_linearEquiv_cohomologyModTwo`: cohomology modulo two.
-/

noncomputable section

open AlgebraicTopology Canon.LinkHomology Canon.ModTwoCochain Opposite Simplicial

namespace Published3.Links.FormalSuspension

open StableEquivalence (toFormalSuspension)

/-- A pointed space is determined by its underlying space and its base point. -/
theorem of_right_pt (Z : PointedTopCat.{0}) : PointedTopCat.of Z.right Z.pt = Z := by
  rcases Z with ⟨⟨⟨⟩⟩, Y, f⟩
  exact congrArg CategoryTheory.Under.mk (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- **Formal suspensions.** A based space with a number of desuspensions is the same as an official
formal suspension. -/
theorem toFormalSuspension_bijective : Function.Bijective toFormalSuspension :=
  Function.bijective_iff_has_inverse.2
    ⟨fun E => ⟨E.space.right, inferInstance, E.space.pt, -E.degree⟩,
      fun P => congrArg (DesuspendedSpace.mk P.space _ P.base) (neg_neg P.shift),
      fun E => congrArg₂ Topology.FormalSuspension.mk (of_right_pt E.space) (neg_neg E.degree)⟩

variable (X : Type) [TopologicalSpace X] (x₀ : X)

/-- **Reduced cohomology of a based space.** In every integer degree it is the official reduced
cohomology of the space without desuspensions. -/
theorem nonempty_linearEquiv_reducedCohomology (i : ℤ) :
    Nonempty (Canon.LinkHomology.reducedCohomology X x₀ i ≃ₗ[ℤ]
      (toFormalSuspension ⟨X, inferInstance, x₀, 0⟩).reducedCohomology ℤ ℤ i) := by
  have h := ReducedCohomology.nonempty_linearEquiv_cohomology ⟨X, inferInstance, x₀, 0⟩ i
  rwa [DesuspendedSpace.cohomology, add_zero] at h

/-- A singular cochain modulo two as a function of the maps of the standard simplex. -/
def cochainEquiv (n : ℕ) :
    singularCochain X (ZMod 2) n ≃ₗ[ZMod 2] (Canon.SingularSimplex X n → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm

/-- The cocycles that vanish at the base point. -/
theorem cochainEquiv_mem_modTwoCocycles_iff {n : ℕ} {u : singularCochain X (ZMod 2) n} :
    cochainEquiv X n u ∈ modTwoCocycles X x₀ n ↔
      u ∈ relativeCocycles (ZMod 2) X (ZMod 2) {x₀} n := by
  rw [← relCocycles_point]
  refine and_congr isRelCochain_toOtherCochain_iff ?_
  exact (Eq.congr_left (toOtherCochain_coboundary u)).trans
    (toOtherCochain_injective.eq_iff (b := 0))

/-- The coboundaries of the cochains that vanish at the base point. -/
theorem cochainEquiv_mem_modTwoCoboundaries_iff {n : ℕ} {u : singularCochain X (ZMod 2) n} :
    cochainEquiv X n u ∈ modTwoCoboundaries X x₀ n ↔
      u ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) {x₀} n := by
  rw [← isRelCoboundary_point]
  cases n with
  | zero => exact toOtherCochain_injective.eq_iff (b := 0)
  | succ n =>
    refine ((cochainEquiv X n).surjective.exists).trans (exists_congr fun v => and_congr
      isRelCochain_toOtherCochain_iff ?_)
    exact (Eq.congr_left (toOtherCochain_coboundary v)).trans toOtherCochain_injective.eq_iff

/-- The cohomology modulo two relative to the base point. -/
def relativeEquiv (n : ℕ) :
    relativeCohomology (ZMod 2) X (ZMod 2) {x₀} n ≃ₗ[ZMod 2] reducedCohomologyModTwo X x₀ n :=
  let e := (cochainEquiv X n).ofSubmodules (relativeCocycles (ZMod 2) X (ZMod 2) {x₀} n)
    (modTwoCocycles X x₀ n) <| SetLike.ext fun f => by
      obtain ⟨u, rfl⟩ := (cochainEquiv X n).surjective f
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
        cochainEquiv_mem_modTwoCocycles_iff]
  Submodule.Quotient.equiv _ _ e <| SetLike.ext fun f => by
    obtain ⟨u, rfl⟩ := e.surjective f
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    exact (cochainEquiv_mem_modTwoCoboundaries_iff X x₀).symm

/-- **Cohomology modulo two of a formal suspension.** In every integer degree it is the official
reduced cohomology with coefficients in the field of two elements. -/
theorem nonempty_linearEquiv_cohomologyModTwo (P : DesuspendedSpace) (i : ℤ) :
    Nonempty (P.cohomologyModTwo i ≃ₗ[ZMod 2]
      (toFormalSuspension P).reducedCohomology (ZMod 2) (ZMod 2) i) := by
  unfold DesuspendedSpace.cohomologyModTwo
  generalize hk : i + P.shift = k
  rcases k with k | k
  · exact ⟨(relativeEquiv P.space P.base k).symm.trans
      (Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2)
        (toFormalSuspension P) (k := k)
        (show (k : ℤ) + -P.shift = i by rw [← Int.ofNat_eq_natCast]; omega)).symm⟩
  · have := Topology.FormalSuspension.subsingleton_reducedCohomology (ZMod 2) (ZMod 2)
      (toFormalSuspension P) (i := i) (show i < -P.shift by omega)
    exact ⟨LinearEquiv.ofBijective (0 : ModuleCat.of (ZMod 2) PUnit →ₗ[ZMod 2] _)
      ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩

end Published3.Links.FormalSuspension
