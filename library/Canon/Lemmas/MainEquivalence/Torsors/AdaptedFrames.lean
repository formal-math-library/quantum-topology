import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OppositeCells
import Canon.Lemmas.MainEquivalence.Regular.RootDifferentials
import Canon.Lemmas.MainEquivalence.Torsors.RationalTorus
import Canon.MainEquivalence.FrameDifferential

/-!
# Adapted frames of covectors

A rational frame that is adapted to a covector of the stack of bundles determines its linear map and
its coweights at the places.

## Main results

* `SatakeTheory.MainEquivalence.toLinearMap_eq_neg_ord_of_isLoop`: the coweights.
* `SatakeTheory.MainEquivalence.IsAdapted.eq_rootDifferential`: the linear map.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra CurveField MonoidalCategory
  Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)
open scoped KaehlerDifferential
open Multiplicative (ofAdd)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {s : RationalFrame X ⟨.of k k, T⟩} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

/-- **The coweight of a rational frame** at a place does not depend on the frame on the disc, up to
points of the unipotent radical. -/
theorem toLinearMap_eq_neg_ord_of_isLoop [Finite ι] [D.P.IsReduced]
    (hsurj : Function.Surjective D.torus) {b : D.P.Base} {r r' : DiscFrame ht ⟨.of k k, T⟩}
    {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b) {y : Y}
    (h : IsLoop s r (u * D.tpow (ofAdd y))) {m : Points k H (FunctionField X)}
    (hm : m ∈ D.rootSubgroup {i | b.IsPos i}) {τ : Multiplicative Λ →* FunctionField X}
    (h' : IsLoop s r' (pointsMap k H (FunctionField.expansion ht) (m * D.tor τ))⁻¹) (χ : Λ) :
    D.P.toLinearMap χ y = -ord (FunctionField.place x) (τ (ofAdd χ)) := by
  obtain ⟨c, z, hz, hc⟩ := exists_pointsMap_tor_eq D ht τ.toHomUnits
  obtain ⟨a, rfl⟩ := r'.exists_act_eq r
  have he := (existsUnique_isLoop s r').unique (isLoop_act_iff.1 h) h'
  have hcomm : ArcGroup.toLoopGroup k H k c * D.tpow (ofAdd z) =
      D.tpow (ofAdd z) * ArcGroup.toLoopGroup k H k c := by
    rw [← mul_left_inj (D.tpow (ofAdd z)), ← hc, mul_assoc, ← hc, D.map_tor]
    exact D.tor_comm _ _
  rw [map_mul, show D.tor τ = D.tor ((Units.coeHom _).comp τ.toHomUnits) from rfl, hc, hcomm] at he
  have hzy : z = -y := D.semiOrbit_unique b hsurj
    (g := pointsMap k H _ m * (D.tpow (ofAdd z) * ArcGroup.toLoopGroup k H k c))
    ⟨_, D.map_mem_rootSubgroup _ hm, _, ⟨c, rfl⟩, (mul_assoc _ _ _).symm⟩
    ⟨_, D.tpow_loopUnipotent b (ofAdd (-y)) (inv_mem hu), _, inv_mem ⟨a, rfl⟩, by
      rw [← inv_eq_iff_eq_inv.2 he, ofAdd_neg, map_inv]
      group⟩
  rw [← neg_eq_iff_eq_neg.2 hzy, map_neg, hz]
  rfl

/-- **The linear map of a covector in an adapted frame.** -/
theorem IsAdapted.eq_rootDifferential [CharZero k] [Algebra.FiniteType k H] [Fintype ι]
    [Module.Finite ℤ Λ] {r : DiscFrame ht ⟨.of k k, T⟩} {U : Subgroup (LoopGroup k H k)}
    {d : AlgebraicSet.Place k (FunctionField X) →₀ (Λ →+ ℤ)} {η : ι → Ω[FunctionField X⁄k]}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    (h : IsAdapted D U d η ξ s r)
    {φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k]}
    (hφ : IsDifferential s ξ φ) : φ = D.rootDifferential η := by
  obtain ⟨u, y, f, -, -, hf, hl, h⟩ := h
  let θ : tangentSpace k H k⸨X⸩ →+ k :=
    (loopForm r ξ).comp (tangentAdjoint (u * D.tpow (ofAdd y))).toAddMonoidHom
  have hθ := D.forall_eq_rootResidue_iff (θ := θ) (FunctionField.expansion ht)
    (D_ne_zero_of_ord_eq_one _ (FunctionField.ord_ofGerm ht)) (fun v f h a ↦ hφ hl v f h a) hf
  refine hθ.1 fun v ↦ ?_
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  exact (h c a).trans (D.rootResidue_bigCellTangent _ c a).symm

end SatakeTheory.MainEquivalence
