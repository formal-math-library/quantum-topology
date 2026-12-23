import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.MainEquivalence.SplitCovector

/-!
# Split covectors in another rational frame

A split pair describes a bundle induced from the torus with a covector of the stack of bundles, in a
rational frame. Another rational frame of the bundle under the torus gives an equivalent pair.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointsMap_tor_eq`: the expansion of a rational point of the
  torus is an arc times a translation.
* `SatakeTheory.MainEquivalence.IsSplitCovector.of_isEquivalent`: **equivalent split pairs have the
  same covectors.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  ClassicalLanglands HopfAlgebra CurveField KaehlerDifferential LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)
open Multiplicative (ofAdd)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι Λ Y : Type*}
  [AddCommGroup Λ] [AddCommGroup Y]

/-- **A rational point of the torus** is at each place an arc times a translation. -/
theorem exists_pointsMap_tor_eq (D : CellDatum k H ι Λ Y)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    (g : Multiplicative Λ →* (FunctionField X)ˣ) :
    ∃ (c : ArcGroup k H k) (y : Y),
      (∀ m, D.P.toLinearMap m y = ord (FunctionField.place x) (g (ofAdd m) : FunctionField X)) ∧
      pointsMap k H (FunctionField.expansion ht) (D.tor ((Units.coeHom _).comp g)) =
        ArcGroup.toLoopGroup k H k c * D.tpow (ofAdd y) := by
  let e := FunctionField.expansion ht
  let l : Λ →+ ℤ := AddMonoidHom.mk' (fun m => ord (FunctionField.place x)
    (g (ofAdd m) : FunctionField X)) fun m n => by
      rw [ofAdd_add, map_mul, Units.val_mul, ord_mul _ (g _).ne_zero (g _).ne_zero]
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right D.P.toLinearMap).2 l.toIntLinearMap
  have hy' (m : Λ) : D.P.toLinearMap m y = ord (FunctionField.place x)
      (g (ofAdd m) : FunctionField X) := congrArg (fun f => f m) hy
  let φ : Multiplicative Λ →* k⸨X⸩ := (e : FunctionField X →* k⸨X⸩).comp ((Units.coeHom _).comp g)
  let ψ : Multiplicative Λ →* k⸨X⸩ := φ * cocharacterPoint (D.P.toLinearMap.flip (-y)) (unitT k)
  have hψ : D.tor ψ ∈ D.torusArcs := by
    refine ⟨ψ, fun m => ?_, rfl⟩
    have h1 : e (g m : FunctionField X) ∈ degreeGE (k := k) (D.P.toLinearMap m.toAdd y) :=
      fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_eq ((hy' m.toAdd).trans
        (FunctionField.order_expansion ht (g m).ne_zero).symm))
    have h2 := mul_mem_degreeGE h1 (single_mem_degreeGE (-D.P.toLinearMap m.toAdd y) (1 : k))
    rw [add_neg_cancel, ← coe_unitT_zpow] at h2
    have h3 : ψ m = e (g m : FunctionField X) *
        ((unitT k ^ (-D.P.toLinearMap m.toAdd y) : k⸨X⸩ˣ) : k⸨X⸩) := by
      simp [ψ, φ, cocharacterPoint]
    exact h3 ▸ h2
  obtain ⟨c, hc⟩ := D.torusArcs_le_range hψ
  refine ⟨c, y, hy', ?_⟩
  rw [hc, D.map_tor]
  refine Eq.trans (congrArg D.tor (MonoidHom.ext fun m => ?_)) (torusPoint_mul _ _ _)
  simp [ψ, φ, cocharacterPoint, e, inv_mul_cancel_right₀ (zpow_ne_zero _ (unitT k).ne_zero)]

/-- **Another rational frame of a split covector.** -/
theorem IsSplitCovector.of_isEquivalent [CharZero k] [Algebra.FiniteType k H] [Fintype ι]
    {D : CellDatum k H ι Λ Y}
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {b : D.P.Base} {p q : RootPair X D b}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    (hp : IsSplitCovector p ξ) (h : p.IsEquivalent q) : IsSplitCovector q ξ := by
  obtain ⟨s, η, hη, hη', hs⟩ := hp
  obtain ⟨g, hd, hf⟩ := h
  let τ := D.tor ((Units.coeHom (FunctionField X)).comp g)
  refine ⟨s.act τ, fun i => (g (ofAdd (D.P.root i)) : FunctionField X) • η i, fun i => ?_,
    fun i hi => ?_, fun x t ht => ?_⟩
  · show _ • η i = _
    rw [hη, hf, smul_smul, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_neg_cancel]
    simp
  · show _ • η i = _
    rw [hη' i hi, smul_zero]
  · obtain ⟨r, u, y, f, hu, hy, hft, hl, hform⟩ := hs x t ht
    obtain ⟨c, z, hz, hc⟩ := exists_pointsMap_tor_eq D ht g
    obtain rfl : u = 1 := Subgroup.mem_bot.1 hu
    let e := FunctionField.expansion ht
    have h1 : 1 * D.tpow (ofAdd y) * pointsMap k H e τ =
        ArcGroup.toLoopGroup k H k c * (1 * D.tpow (ofAdd (z + y))) := by
      rw [one_mul, one_mul, ofAdd_add, map_mul, ← mul_assoc, ← hc, D.map_tor]
      exact D.tor_comm _ _
    refine ⟨r.act c, 1, z + y, fun i => (g (ofAdd (D.P.root i)) : FunctionField X) * f i,
      one_mem _, fun m => ?_, fun i => ?_, ?_, fun l a => ?_⟩
    · rw [hd, hy, map_add, hz, add_comm]
    · rw [mul_smul, hft]
    · exact isLoop_act_iff.2 (h1 ▸ hl.act τ)
    · have h2 : tangentAdjoint (ArcGroup.toLoopGroup k H k c) (tangentAdjoint
          (1 * D.tpow (ofAdd (z + y))) (bigCellTangent D.isRootHom (l, a))) =
          tangentAdjoint (1 * D.tpow (ofAdd y)) (bigCellTangent D.isRootHom
            (l, fun i => e (g (ofAdd (D.P.root i)) : FunctionField X) * a i)) := by
        rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, ← h1, tangentAdjoint_mul,
          LinearMap.comp_apply, D.map_tor]
        exact congrArg _ (tangentAdjoint_torusPoint_bigCellTangent _ _ _ _)
      refine (loopForm_act _ _ _ _).trans ((congrArg (loopForm r ξ) h2).trans
        ((hform _ _).trans (Finset.sum_congr rfl fun i _ => ?_)))
      rw [map_mul, mul_left_comm, mul_assoc]

end SatakeTheory.MainEquivalence

end
