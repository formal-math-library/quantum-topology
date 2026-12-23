import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.Lemmas.MainEquivalence.Groups.Frame
import Canon.Lemmas.MainEquivalence.Torsors.LineIndex
import Canon.Lemmas.MainEquivalence.Torsors.MovedFrames
import Canon.MainEquivalence.OrbitLoop

/-!
# The number of cocycles of a moved frame

The cocycles of the positive roots of a torus bundle on a curve are bases of the first cohomology of
the lines of these roots. By the theorem of Riemann and Roch their number varies linearly with the
torus bundle, as soon as these lines have no global sections. So it varies as the dimension of the
orbits of the affine Grassmannian.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.number_eq`: the number in terms of the cohomology.
* `SatakeTheory.MainEquivalence.exists_forall_number_eq`: the number for dominant changes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet HopfAlgebra ClassicalLanglands CurveField
  LanglandsStatement Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι Λ : Type*} [Finite ι]
  [AddCommGroup Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}

/-- **The dimension of the orbit** of a dominant cocharacter grows linearly. -/
theorem card_orbitIndex_sub (hev : ∀ x l, D.P.toLinearMap x l = l x) {κ : Λ →+ ℤ}
    (hκ : ∀ i, b.IsPos i → 0 ≤ κ (D.P.root i)) :
    (Nat.card (D.OrbitIndex b b.height κ) : ℤ) - Nat.card (D.OrbitIndex b b.height 0) =
      ∑ᶠ (i : ι) (_ : b.IsPos i), κ (D.P.root i) := by
  classical
  have := Fintype.ofFinite ι
  have h (ν : Λ →+ ℤ) (i : ι) : D.P.root' i ν = ν (D.P.root i) := hev _ _
  rw [Nat.card_sigma, Nat.card_sigma, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ := hκ i i.2
  have h₂ : 0 < b.height i := i.2
  rw [Nat.card_fin, Nat.card_fin, h, h, AddMonoidHom.zero_apply]
  omega

end HopfAlgebra.CellDatum

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y}

/-- The cocycles of a positive root are a basis of the first cohomology of its line. -/
theorem RootCocycles.finrank_eq (c : w.RootCocycles D) {j : ι}
    (hj : D.P.root j ∈ P.positiveRoots) :
    finrank k (w.curve.A ⧸ w.coboundaries (D.P.root j)) = Nat.card {i // c.index i = j} := by
  classical
  let v (i : {i // c.index i = j}) := (w.coboundaries (D.P.root j)).mkQ (c.value i)
  have hv : LinearIndependent k v := Fintype.linearIndependent_iff.2 fun a ha i ↦ by
    have h := c.eq_zero_of_mem_coboundaries j (fun i ↦ if h : c.index i = j then a ⟨i, h⟩ else 0)
      (fun i hi ↦ dif_neg hi) ((Submodule.Quotient.mk_eq_zero _).1 (Eq.trans ?_ ha))
    · exact (dif_pos i.2).symm.trans (congrFun h i)
    · refine (map_sum (w.coboundaries (D.P.root j)).mkQ _ _).trans
        (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun i hi ↦ ?_)
          fun i ↦ ?_).symm
      · rw [dif_neg fun h ↦ hi ⟨⟨i, h⟩, rfl⟩, zero_smul, map_zero]
      · rw [dif_pos i.2, map_smul]
  have hs : ⊤ ≤ Submodule.span k (Set.range v) := by
    rw [← (Submodule.map_mkQ_eq_top (w.coboundaries (D.P.root j))
      (Submodule.span k (c.value '' {i | c.index i = j}))).2
        ((sup_comm _ _).trans (c.span_sup_coboundaries j hj)), Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  rw [finrank_eq_card_basis (Basis.mk hv hs), Nat.card_eq_fintype_card]

/-- **The number of cocycles** is the sum of the dimensions of the first cohomology of the lines. -/
theorem RootCocycles.number_eq [Finite ι] (c : w.RootCocycles D) :
    c.number = ∑ᶠ (j : ι) (_ : D.P.root j ∈ P.positiveRoots),
      finrank k (w.curve.A ⧸ w.coboundaries (D.P.root j)) := by
  classical
  have := Fintype.ofFinite ι
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv c.index)
  rw [Nat.card_sigma, Nat.card_fin] at h
  rw [← h, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finsum_eq_if]
  split_ifs with hj
  · exact (c.finrank_eq hj).symm
  · have : IsEmpty {i // c.index i = j} := ⟨fun i ↦ hj (i.2 ▸ c.root_mem i)⟩
    exact Nat.card_of_isEmpty

end LanglandsStatement.TorusFrame

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {C : TwoChartCover X.hom} {τ : C.toTwoChartCurve.Aˣ}

/-- **The degree of the line of a character** off the first chart. -/
theorem finsum_ord_movePoint (ht : IsUniformizerAt x t) (hτ : IsChartCoordinate C t τ)
    (γ : Multiplicative Λ →* C.toTwoChartCurve.A) (κ : Λ →+ ℤ) (m : Λ) :
    ∑ᶠ (y : Place k (FunctionField X))
        (_ : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring),
        ord y (FunctionField.ofOverlap C (1 ⊗ₜ movePoint γ τ κ (ofAdd m))) =
      ∑ᶠ (y : Place k (FunctionField X))
        (_ : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring),
        ord y (FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd m))) + κ m := by
  have hx : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉
      (FunctionField.place x).ring :=
    fun h ↦ hτ.notMem ((coord_mem_ring_iff C x).1.1 h)
  have hS := finite_setOf_notMem (k := k)
    (FunctionField.ofOverlap C (C.toTwoChartCurve.coord k))
  refine (finsum_congr fun y ↦ finsum_congr fun hy ↦ hτ.ord_movePoint ht γ κ hy m).trans
    ((finsum_mem_add_distrib hS).trans (congrArg _ ?_))
  rw [finsum_eq_single _ (FunctionField.place x) fun y hy ↦ by
    simp only [Finsupp.single_eq_of_ne hy, AddMonoidHom.zero_apply, finsum_zero],
    Finsupp.single_eq_same]
  exact finsum_eq_single (fun _ ↦ κ m) hx fun _ h ↦ absurd rfl h

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  {b : D.P.Base} (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb : P.HasBasedRootDatum D.P b)

include hG hev hb in
/-- **The number of cocycles** of a frame changed by a sufficiently dominant cocharacter. -/
theorem exists_forall_number_eq (ht : IsUniformizerAt x t) (hτ : IsChartCoordinate C t τ)
    (γ : Multiplicative Λ →* C.toTwoChartCurve.A) :
    ∃ c : ℕ, ∀ κ : Λ →+ ℤ, (∀ i : b.support, c ≤ κ (D.P.root i)) →
      ∀ c' : (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).RootCocycles D,
        (c'.number : ℤ) = (TorusFrame.ofPoint P.toBorelTorus C γ).excess D +
          (Nat.card (D.OrbitIndex b b.height κ) - Nat.card (D.OrbitIndex b b.height 0)) := by
  classical
  obtain ⟨-, R, hR⟩ := _root_.MainEquivalence.exists_rootVectors hG hb
  have hpos (i : ι) : D.P.root i ∈ P.positiveRoots ↔ b.IsPos i := by
    rw [R.positiveRoots_eq hR]
    exact D.P.root.injective.mem_set_image
  let d (m : Λ) : ℤ := ∑ᶠ (y : Place k (FunctionField X))
    (_ : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring),
    ord y (FunctionField.ofOverlap C (1 ⊗ₜ γ (ofAdd m)))
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ i, 0 < d (D.P.root i) + c :=
    ⟨∑ i, (1 - d (D.P.root i)).toNat, fun i ↦ by
      have := Finset.single_le_sum (f := fun i ↦ (1 - d (D.P.root i)).toNat)
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  refine ⟨c, fun κ hκ c' ↦ ?_⟩
  have hκ' (i : ι) (hi : b.IsPos i) : c ≤ κ (D.P.root i) := by
    refine RootPairing.Base.IsPos.induction_on_add (p := fun i => c ≤ κ (D.P.root i)) hi
      (fun j hj ↦ hκ ⟨j, hj⟩) fun i j l hl hi hj ↦ ?_
    rw [hl, map_add]
    exact hi.trans (le_add_of_nonneg_right ((Int.natCast_nonneg c).trans (hκ ⟨j, hj⟩)))
  have hψ := isFunctionField_ofOverlap C
  have hf : {i | b.IsPos i}.Finite := Set.toFinite _
  rw [CellDatum.card_orbitIndex_sub hev fun i hi ↦ (Int.natCast_nonneg c).trans (hκ' i hi),
    c'.number_eq, TorusFrame.excess]
  simp only [hpos]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum_mem _ hf).trans
    (Eq.trans (finsum_congr fun i ↦ finsum_congr fun hi ↦ ?_) (finsum_mem_add_distrib hf))
  have h₀ := hψ.finrank_quotient_sub_finrank_ker ((Group.isUnit (ofAdd (D.P.root i))).map γ)
  have h₁ := hψ.finrank_quotient_sub_finrank_ker
    ((Group.isUnit (ofAdd (D.P.root i))).map (movePoint γ τ κ))
  rw [finsum_ord_movePoint ht hτ γ κ] at h₁
  have h₂ := h₁.2 ((hc i).trans_le (add_le_add_right (hκ' i hi) _))
  refine (sub_zero _).symm.trans ((congrArg (_ - Nat.cast ·) h₂.symm).trans (h₁.1.trans ?_))
  exact (add_assoc _ _ _).symm.trans (congrArg (· + κ (D.P.root i)) h₀.1.symm)

end SatakeTheory.MainEquivalence
