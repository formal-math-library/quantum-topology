import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Irregular.GeneralPoints
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple
import Canon.Lemmas.MainEquivalence.Torsors.FramePairs
import Canon.Lemmas.MainEquivalence.Torsors.RootValues

/-!
# Frames for split pairs with a coordinate at a point

Every split pair of a reductive group on a curve is that of a torus bundle glued on two charts. The
charts can be chosen such that a given point lies off the first one and has a coordinate there. If
the differentials of the pair have no zero at this point, then the frame can be chosen such that the
linear forms of the simple roots are one at the simple poles there.

## Main results

* `SatakeTheory.MainEquivalence.exists_isChartCoordinate`: charts with a coordinate at the point.
* `SatakeTheory.MainEquivalence.exists_isPair_ofPoint`: the frame of a split pair.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra Module
  KaehlerDifferential LanglandsStatement TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

/-- **Charts with a coordinate at a point** for functions of given orders. -/
theorem exists_isChartCoordinate (d : Place k (FunctionField X) →₀ (Λ →+ ℤ)) :
    ∃ (C : TwoChartCover X.hom) (γ : Multiplicative Λ →* C.toTwoChartCurve.A)
      (t : X.left.presheaf.stalk (ratPointImage x)) (τ : C.toTwoChartCurve.Aˣ),
      IsUniformizerAt x t ∧ IsChartCoordinate C t τ ∧ ∀ y : Place k (FunctionField X),
        (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ y.ring → d y = 0) ∧
        (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring → ∀ m, d y m =
          -ord y (FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd m)))) := by
  classical
  let d' : Place k (FunctionField X) →₀ (Λ × ℤ →+ ℤ) :=
    d.mapRange (fun f ↦ f.comp (.fst Λ ℤ)) rfl + .single (FunctionField.place x) (-.snd Λ ℤ)
  have hd (y m) : d' y (m, 0) = d y m := by
    simp only [d', Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hd' (y) : d' y (0, 1) = if FunctionField.place x = y then -1 else 0 := by
    simp only [d', Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> simp
  obtain ⟨C, γ, h⟩ := TorusFrame.exists_cover_hom d'
  have hx : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉
      (FunctionField.place x).ring := fun hx ↦ by
    have h' := hd' (FunctionField.place x)
    rw [(h _).1 hx, if_pos rfl] at h'
    exact absurd h' (by simp)
  have ho {y} (hy : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring) :
      ord y (FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd (0, 1)))) =
        if FunctionField.place x = y then 1 else 0 := by
    have h' := ((h y).2 hy (0, 1)).symm.trans (hd' y)
    split_ifs at h' ⊢
    all_goals omega
  have h₁ := (ho hx).trans (if_pos rfl)
  obtain ⟨t, ht⟩ : ∃ t : X.left.presheaf.stalk (ratPointImage x), FunctionField.ofGerm t =
    FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd (0, 1))) := mem_ring_of_ord_nonneg _ (h₁ ▸ zero_le_one)
  refine ⟨C, γ.comp (AddMonoidHom.toMultiplicative (.inl Λ ℤ)), t, γ.toHomUnits (ofAdd (0, 1)),
    isUniformizerAt_of_ord_eq_one (ht ▸ h₁),
    ⟨fun h' ↦ hx ((coord_mem_ring_iff C x).1.2 h'), ht.symm,
      fun hy hy' ↦ (ho hy).trans (if_neg hy'.symm)⟩, fun y ↦ ⟨fun hy ↦ ?_, fun hy m ↦ ?_⟩⟩
  · exact AddMonoidHom.ext fun m ↦ (hd y m).symm.trans (DFunLike.congr_fun ((h y).1 hy) _)
  · exact (hd y m).symm.trans ((h y).2 hy _)

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (P : BorelTorus k H Λ) {ι Y : Type u} [Fintype ι] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base}

/-- **Each split pair is the pair of a frame** with a given point off the first chart. If the pair
has no zero there, the linear forms are one at the simple poles at this point. -/
theorem exists_isPair_ofPoint {p : RootPair X D b}
    (hp : ∀ i, p.zeros i (FunctionField.place x) = 0) :
    ∃ (C : TwoChartCover X.hom) (γ : Multiplicative Λ →* C.toTwoChartCurve.A)
      (l : ι → Dual k C.toTwoChartCurve.A) (t : X.left.presheaf.stalk (ratPointImage x))
      (_ : IsUniformizerAt x t) (τ : C.toTwoChartCurve.Aˣ),
      (TorusFrame.ofPoint P C γ).IsPair l p ∧ IsChartCoordinate C t τ ∧
        (∀ j, (TorusFrame.ofPoint P C γ).coboundaries (D.P.root j) ≤ LinearMap.ker (l j)) ∧
        (∀ j, l j ≠ 0 ↔ b.height j = 1) ∧
        ∀ i : b.support, l i (γ (ofAdd (D.P.root i)) * (τ⁻¹ : C.toTwoChartCurve.Aˣ)) = 1 := by
  classical
  obtain ⟨C, γ, t, τ, ht, hτ, h⟩ := exists_isChartCoordinate (x := x) p.divisor
  let ψ : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
    (FunctionField.ofOverlap C).comp Algebra.TensorProduct.includeRight
  have hγ (m) : ψ (γ m) ≠ 0 := ((Group.isUnit m).map γ |>.map ψ).ne_zero
  have hτ₀ : ψ τ ≠ 0 := (τ.isUnit.map ψ).ne_zero
  have hinv : ψ (τ⁻¹ : C.toTwoChartCurve.Aˣ) = (ψ τ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hx : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉
      (FunctionField.place x).ring := fun h ↦ hτ.notMem ((coord_mem_ring_iff C x).1.1 h)
  -- the forms of the pair in the frame on the second chart
  have hz {y} (hy : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring)
      (i : b.support) : formOrder y (ψ (γ (ofAdd (D.P.root i))) • p.form i) = p.zeros i y := by
    rw [← formDivisor_apply, formDivisor_smul (hγ _) (p.form_ne_zero i), Finsupp.add_apply,
      principal_apply, SplitPair.zeros, map_neg, (h y).2 hy, neg_neg, add_comm]
    rfl
  have hreg {y} (hy : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring)
      (i : b.support) : ψ (γ (ofAdd (D.P.root i))) • p.form i ∈ regularForms y := by
    rw [← one_smul (FunctionField X) (_ • _), smul_mem_regularForms_iff y
      (smul_ne_zero (hγ _) (p.form_ne_zero i)), hz hy, mem_ordGE, ord_one]
    exact .inr (neg_nonpos.2 (p.nonneg i y))
  let c (i : b.support) : k :=
    placeResidue (FunctionField.place x) ((ψ τ)⁻¹ • ψ (γ (ofAdd (D.P.root i))) • p.form i)
  have hc (i) : c i ≠ 0 := fun h' ↦ formOrder_ne_zero_of_placeResidue hτ₀
    ((congrArg _ hτ.eq_ofGerm).trans (FunctionField.ord_ofGerm ht))
    (smul_ne_zero (hγ _) (p.form_ne_zero i)) (hreg hx i) h' ((hz hx i).trans (hp i))
  -- a constant point of the torus makes the linear forms one at the simple poles
  obtain ⟨z, hz'⟩ := b.exists_hom_units_root fun i ↦ -(Units.mk0 (c i) (hc i))⁻¹
  let γ' : Multiplicative Λ →* C.toTwoChartCurve.A :=
    ((algebraMap k C.toTwoChartCurve.A : k →* _).comp ((Units.coeHom k).comp z)) * γ
  have hγ' (m) : ψ (γ' m) = algebraMap k _ (z m : k) * ψ (γ m) :=
    (map_mul ψ _ _).trans (congrArg (· * ψ (γ m)) (ψ.commutes _))
  have h' (y : Place k (FunctionField X)) (m) : ord y (ψ (γ' m)) = ord y (ψ (γ m)) := by
    rw [hγ', ord_mul y ((map_ne_zero _).2 (z m).ne_zero) (hγ m), ord_algebraMap, zero_add]
  obtain ⟨l, hl, hl', hl₀⟩ := TorusFrame.exists_isPair (w := TorusFrame.ofPoint P C γ') (p := p)
    fun y ↦ ⟨(h y).1, fun hy m ↦ ((h y).2 hy m).trans (congrArg Neg.neg (h' y (ofAdd m)).symm)⟩
  refine ⟨C, γ', l, t, ht, τ, hl, hτ, hl', fun j ↦ (hl₀ j).trans
    ⟨b.height_one_of_mem_support, b.mem_support_of_height_eq_one⟩, fun i ↦ ?_⟩
  have e : ψ (γ' (ofAdd (D.P.root i)) * (τ⁻¹ : C.toTwoChartCurve.Aˣ)) • p.form i =
      (z (ofAdd (D.P.root i)) : k) • (ψ τ)⁻¹ • ψ (γ (ofAdd (D.P.root i))) • p.form i := by
    rw [map_mul, hγ', hinv, ← algebraMap_smul (FunctionField X) (z _ : k), smul_smul, smul_smul]
    congr 1
    ring
  refine neg_injective ((hl.eq_finsum i _).trans ?_)
  refine Eq.trans (finsum_eq_single _ (FunctionField.place x) fun y hy ↦ ?_) ?_
  · refine finsum_eq_if.trans (ite_eq_right_iff.2 fun hy' ↦ ?_)
    refine placeResidue_eq_zero (e ▸ Submodule.smul_mem _ _ (smul_mem_regularForms ?_ (hreg hy' i)))
    rw [mem_ring_iff _ (inv_ne_zero hτ₀), ord_inv]
    exact (neg_eq_zero.2 (hτ.ord_eq_zero hy' hy)).ge
  · refine finsum_eq_if.trans ((if_pos hx).trans ((congrArg (placeResidue _) e).trans ?_))
    rw [map_smul, hz', smul_eq_mul]
    simp [c, hc i]

end SatakeTheory.MainEquivalence
