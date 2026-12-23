/-
The values of a system on loops at any point.
-/
import Canon.Lemmas.TopologicalTheories.Rank.GeneratesOfHomology
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Transfer
import Canon.Lemmas.TopologicalTheories.Rho.Transport
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.RationalDerivedSeries

/-!
# The values of a system on loops at any point

A cocycle with values in a group gives a homomorphism of the fundamental group at every point.
These commute with pulling back and are conjugate along paths, so on a path connected space a
condition on the rational derived series of the homomorphism at one point holds at all.

## Main results

* `FarTopology.Rank.rationalDerivedSeries_le_ker_loopValue`, `FarTopology.Rank.commute_loopValue`.
* `FarTopology.Rank.eq_one_of_comp_map_eq_one`: abelian characters seen on a subspace that
  carries the first homology.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Function
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank
open scoped commutatorElement

noncomputable section

namespace FarTopology.Rank

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type} [Group Γ]
  {a : singularCochain Y Γ 1}

omit [Group Γ] in
/-- The value of a pulled back cochain on a path. -/
theorem pullCochain_ofPath (f : C(X, Y)) {x x' : X} (γ : Path x x') :
    pullCochain f a (ofPath γ) = a (ofPath (γ.map f.continuous)) :=
  congrArg a (ext_toMap fun t => by
    show f (toMap (ofPath γ) t) = _
    rw [toMap_ofPath, toMap_ofPath]
    rfl)

/-- The homomorphism of a cocycle pulled back. -/
theorem loopValue_pullCochain (ha : IsGroupCocycle a) (f : C(X, Y)) (x : X)
    (g : FundamentalGroup X x) :
    Linking.cocycleHom (Rho.isGroupCocycle_pullCochain ha f) x g =
      Linking.cocycleHom ha (f x) (FundamentalGroup.map f x g) := by
  induction g using Quotient.inductionOn with
  | _ γ => exact congrArg Inv.inv (pullCochain_ofPath f γ)

/-- The homomorphism of a cocycle is the one that it induces. -/
theorem loopValue_eq_of_inducesHom (ha : IsGroupCocycle a) {y : Y}
    {φ : FundamentalGroup Y y →* Γ} (hφ : InducesHom a y φ) : Linking.cocycleHom ha y = φ := by
  refine MonoidHom.ext fun g => ?_
  induction g using Quotient.inductionOn with
  | _ γ =>
    show (a (ofPath γ))⁻¹ = _
    rw [← Rho.pathSimplex_eq_ofPath, hφ γ, inv_inv]

/-- The homomorphisms at the ends of a path are conjugate. -/
theorem loopValue_mulEquivOfPath (ha : IsGroupCocycle a) {y q : Y} (δ : Path y q)
    (g : FundamentalGroup Y y) :
    Linking.cocycleHom ha q (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      (a (ofPath δ))⁻¹ * Linking.cocycleHom ha y g * a (ofPath δ) := by
  induction g using Quotient.inductionOn with
  | _ γ =>
    show (a (ofPath (δ.symm.trans (γ.trans δ))))⁻¹ = _ * (a (ofPath γ))⁻¹ * _
    rw [(isCocycle_of_isGroupCocycle ha).ofPath_trans,
      (isCocycle_of_isGroupCocycle ha).ofPath_trans,
      (isCocycle_of_isGroupCocycle ha).ofPath_symm]
    group

/-- Being killed does not depend on the point. -/
theorem loopValue_eq_one_iff (ha : IsGroupCocycle a) {y q : Y} {φ : FundamentalGroup Y y →* Γ}
    (hφ : InducesHom a y φ) (δ : Path y q) (g : FundamentalGroup Y q) :
    Linking.cocycleHom ha q g = 1 ↔
      φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm g) = 1 := by
  obtain ⟨g, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).surjective g
  rw [MulEquiv.symm_apply_apply, loopValue_mulEquivOfPath ha, loopValue_eq_of_inducesHom ha hφ]
  constructor
  · intro h
    calc φ g = a (ofPath δ) * ((a (ofPath δ))⁻¹ * φ g * a (ofPath δ)) * (a (ofPath δ))⁻¹ := by
          group
      _ = 1 := by rw [h, mul_one, mul_inv_cancel]
  · intro h
    rw [h, mul_one, inv_mul_cancel]

variable [PathConnectedSpace Y]

/-- A homomorphism that kills a term of the rational derived series is induced by a system that
kills it at every point. -/
theorem rationalDerivedSeries_le_ker_loopValue (ha : IsGroupCocycle a) {y : Y} {t : ℕ}
    {φ : FundamentalGroup Y y →* Γ}
    (hker : rationalDerivedSeries (FundamentalGroup Y y) t ≤ φ.ker) (hφ : InducesHom a y φ)
    (q : Y) : rationalDerivedSeries (FundamentalGroup Y q) t ≤ (Linking.cocycleHom ha q).ker :=
  fun g hg => (loopValue_eq_one_iff ha hφ (PathConnectedSpace.somePath y q) g).2
    (hker (map_rationalDerivedSeries_le
      (FundamentalGroup.fundamentalGroupMulEquivOfPath _).symm.toMonoidHom t ⟨g, hg, rfl⟩))

/-- The values of such a system on one term commute when it kills the next. -/
theorem commute_loopValue (ha : IsGroupCocycle a) {y : Y} {n : ℕ}
    {φ : FundamentalGroup Y y →* Γ}
    (hker : rationalDerivedSeries (FundamentalGroup Y y) (n + 1) ≤ φ.ker) (hφ : InducesHom a y φ)
    {q : Y} {g h : FundamentalGroup Y q}
    (hg : g ∈ rationalDerivedSeries (FundamentalGroup Y q) n)
    (hh : h ∈ rationalDerivedSeries (FundamentalGroup Y q) n) :
    Commute (Linking.cocycleHom ha q g) (Linking.cocycleHom ha q h) := by
  refine commutatorElement_eq_one_iff_commute.1 ?_
  rw [← map_commutatorElement]
  exact rationalDerivedSeries_le_ker_loopValue ha hker hφ q
    (commutator_le_rationalDerivedSeries_succ n (Subgroup.commutator_mem_commutator hg hh))

omit [PathConnectedSpace Y] in
/-- **Characters seen on a subspace.** An abelian character that is trivial on a subspace which
carries the first homology is trivial. -/
theorem eq_one_of_comp_map_eq_one [PathConnectedSpace X] [PathConnectedSpace Y] (i : C(X, Y))
    (hi : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    (x : X) {A : Type} [CommGroup A] (χ : FundamentalGroup Y (i x) →* A)
    (h : χ.comp (FundamentalGroup.map i x) = 1) : χ = 1 := by
  refine MonoidHom.ext fun g => ?_
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨v, hv⟩ := hi (Hurewicz.loopClass ψ (i x) (Additive.ofMul g))
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ x v
  have hv' : Hurewicz.loopClass ψ (i x)
      (Additive.ofMul (FundamentalGroup.map i x p.toMul)) =
      Hurewicz.loopClass ψ (i x) (Additive.ofMul g) :=
    (Hurewicz.loopClass_map ψ i x p).symm.trans hv
  have hab := congrArg (Abelianization.lift χ) ((Hurewicz.loopClass_eq_iff ψ _ _ _).1 hv')
  rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at hab
  exact hab.symm.trans (DFunLike.congr_fun h p.toMul)

end FarTopology.Rank

end
