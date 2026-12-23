/-
The one-box rule for the category of the quantum group of type C at a root of unity.
-/
import Canon.Lemmas.BoxRule.Multiplicities
import Canon.Lemmas.BoxRule.Rows
import Canon.Lemmas.Tilting.Vector.Alcove
import Canon.Lemmas.Tilting.Vector.FusionRule
import Canon.Lemmas.Tilting.Vector.Simples
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# The one-box rule in type `C`

The dominant weights of `sp(2N)` are the weights of the Young diagrams with at most `N` rows, and
the vector representation `V` has the diagram with one box.

* `Tilting.typeCWeight`: the weight of a diagram.
* `Tilting.typeCWeight_mem_alcove_iff`: the diagrams of the Weyl alcove.
* `Tilting.quantumGroupCategory.exists_isBoxRuleLabelling_typeC`: at a root of unity whose Weyl
  alcove contains the highest weight of `V`, the simple objects of the category of the quantum group
  are labelled by the diagrams of the alcove, and the tensor product with `V` adds or removes one
  box.
-/

open Matrix

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TubaWenzl BWMAlgebra CartanDatum

/-- The weight of `sp(2N)` of a diagram with at most `N` rows: `∑ i, μ_i ε_i`. -/
def typeCWeight (N : ℕ) (μ : YoungDiagram) (i : Fin N) : ℤ :=
  (μ.rowLen i : ℤ) - μ.rowLen (i + 1)

variable {N : ℕ} (hN : 1 ≤ N) {C : CartanDatum (Fin N)}
  (hcartan : C.cartan = (CartanMatrix.C N).transpose)

/-- The standard coordinates of type C. -/
def typeCCoordinates : C.StandardCoordinates N :=
  StandardCoordinates.ofSeries (S := .C) (by decide) hN hcartan

/-- The weight of a diagram is the weight of the vector of its rows. -/
theorem typeCCoordinates_weight {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) :
    (typeCCoordinates hN hcartan).weight (fun l => μ.rowLen l) = typeCWeight N μ := by
  have hS : ClassicalSeries.C ≠ .A := by decide
  funext i
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
  · exact StandardCoordinates.ofSeries_weight_apply_of_lt (S := .C) hS hN hcartan hi _
  · have h := (typeCCoordinates hN hcartan).weight_apply_mul (fun l => μ.rowLen l) i
    have h1 : (typeCCoordinates hN hcartan).root i ⬝ᵥ (typeCCoordinates hN hcartan).root i = 4 :=
      ClassicalSeries.simpleRoot_dotProduct_self_last (S := .C) hS hN hi
    have h2 : (typeCCoordinates hN hcartan).root i ⬝ᵥ (fun l => (μ.rowLen l : ℤ)) =
      2 * μ.rowLen i := ClassicalSeries.simpleRoot_dotProduct_last (S := .C) (Or.inr rfl) hi _
    rw [h1, h2] at h
    have h3 : μ.rowLen (i + 1) = 0 := by
      refine YoungDiagram.rowLen_eq_zero fun h => ?_
      have := YoungDiagram.mem_iff_lt_colLen.1 h
      have : (i : ℕ) + 1 = N := hi
      omega
    rw [typeCWeight, h3]
    push_cast
    omega

/-- The diagrams of the Weyl alcove of type `C_N`, `N ≥ 2`: the first row is at most `ℓ / 2 - N - 1`
if `ℓ` is even, and the first two rows have together at most `ℓ - 2 N` boxes if `ℓ` is odd. -/
theorem typeCWeight_mem_alcove_iff (hN : 2 ≤ N) {C : CartanDatum (Fin N)}
    (hcartan : C.cartan = (CartanMatrix.C N).transpose) (hC : C.IsSimple) (ℓ : ℕ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) :
    typeCWeight N μ ∈ C.alcove ℓ ↔
      if 2 ∣ ℓ then μ.rowLen 0 + N + 1 ≤ ℓ / 2 else μ.rowLen 0 + μ.rowLen 1 + 2 * N ≤ ℓ := by
  have hN1 : 1 ≤ N := one_le_two.trans hN
  have h := StandardCoordinates.weight_mem_alcove_iff_typeC hN hcartan hC ℓ fun l => μ.rowLen l
  have hdom : C.IsDominant (typeCWeight N μ) := fun i =>
    sub_nonneg.2 (by exact_mod_cast μ.rowLen_anti i (i + 1) (Nat.le_succ _))
  rw [← typeCCoordinates_weight hN1 hcartan hμ] at hdom ⊢
  refine h.trans ((and_iff_right
    ((typeCCoordinates hN1 hcartan).isDominant_weight_iff.1 hdom)).trans ?_)
  split_ifs <;> simp only <;> omega

/-- Every dominant weight is the weight of a diagram with at most `N` rows. -/
theorem exists_typeCWeight_eq {x : Fin N → ℤ} (hx : C.IsDominant x) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ N ∧ typeCWeight N μ = x := by
  let f : Fin N → ℕ := fun l => ∑ i ∈ Finset.Ici l, (x i).toNat
  have hf : Antitone f := fun l m hlm =>
    Finset.sum_le_sum_of_subset (Finset.Ici_subset_Ici.2 hlm)
  refine ⟨rowsDiagram f hf, colLen_rowsDiagram_le hf 0, funext fun i => ?_⟩
  have h1 : (rowsDiagram f hf).rowLen i = f i := rowLen_rowsDiagram hf i.isLt
  have h2 : f i = (x i).toNat + (rowsDiagram f hf).rowLen (i + 1) := by
    change ∑ j ∈ Finset.Ici i, (x j).toNat = _
    rw [← Finset.Ioi_insert, Finset.sum_insert (by simp)]
    congr 1
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
    · rw [rowLen_rowsDiagram hf hi]
      refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
      simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def]
      rfl
    · rw [Finset.sum_eq_zero]
      · refine (YoungDiagram.rowLen_eq_zero fun h => ?_).symm
        obtain ⟨h', -⟩ := mem_rowsDiagram.1 h
        simp only at h'
        omega
      · intro j hj
        have := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
        have := j.isLt
        omega
  rw [typeCWeight, h1, h2]
  have := hx i
  push_cast
  omega

/-- The weight of the diagram with one box. -/
theorem typeCWeight_oneBox (hN : 1 ≤ N) :
    typeCWeight N (YoungDiagram.ofRowLens [1] (by decide)) = Pi.single ⟨0, hN⟩ 1 := by
  funext i
  rw [typeCWeight, rowLen_oneBox, rowLen_oneBox, if_neg (Nat.succ_ne_zero i), Pi.single_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- **The one-box rule in type `C`.**  Let `C` be the Cartan datum of the simple Lie algebra of type
`C_N` and `ζ` a complex unit such that the Weyl alcove at the order of `ζ ^ 2` contains the highest
weight of the vector representation.  The simple objects of the category of the quantum group are
labelled by the Young diagrams with at most `N` rows whose weights lie in the alcove, the label of
the simple object of highest weight `∑ i, μ_i ε_i` being `μ`, and the labelling obeys the one-box
rule. -/
theorem quantumGroupCategory.exists_isBoxRuleLabelling_typeC (hN : 1 ≤ N) (C : CartanDatum (Fin N))
    (hcartan : C.cartan = (CartanMatrix.C N).transpose) (hC : C.IsSimple) (ζ : ℂˣ)
    (hω : Pi.single ⟨0, hN⟩ 1 ∈ C.alcove (orderOf (ζ ^ 2))) :
    ∃ X : YoungDiagram → quantumGroupCategory C ζ,
      IsBoxRuleLabelling {μ | μ.colLen 0 ≤ N ∧ typeCWeight N μ ∈ C.alcove (orderOf (ζ ^ 2))} X ∧
        ∀ μ, μ.colLen 0 ≤ N → typeCWeight N μ ∈ C.alcove (orderOf (ζ ^ 2)) →
          quantumGroupCategory.HasHighestWeight C ζ (typeCWeight N μ) (X μ) := by
  classical
  have hS : ClassicalSeries.C ≠ .A := by decide
  set K := typeCCoordinates hN hcartan
  have hKinj : Function.Injective K.weight :=
    StandardCoordinates.ofSeries_weight_injective (S := .C) hS hN hcartan
  obtain ⟨hF, T, hT, hinj, hsurj, hunit⟩ := quantumGroupCategory.exists_simple_family hC ζ hω
  have h0 := hC.zero_mem_alcove_of_mem hω
  have hbox := typeCWeight_oneBox hN
  have hbot : typeCWeight N ⊥ = 0 := by
    funext i
    rw [typeCWeight, YoungDiagram.rowLen_bot, YoungDiagram.rowLen_bot]
    rfl
  have hcolbox : (YoungDiagram.ofRowLens [1] (by decide)).colLen 0 ≤ N := by
    rw [← YoungDiagram.hrow_one]
    exact (YoungDiagram.colLen_hrow_le 1).trans hN
  have hrows : ∀ {μ ν : YoungDiagram}, μ.colLen 0 ≤ N → ν.colLen 0 ≤ N →
      typeCWeight N μ = typeCWeight N ν → μ = ν := fun {μ ν} hμ hν h => by
    rw [← typeCCoordinates_weight hN hcartan hμ, ← typeCCoordinates_weight hN hcartan hν] at h
    have h1 := hKinj h
    rw [← rowsDiagram_rowLen μ hμ, ← rowsDiagram_rowLen ν hν]
    congr 1
    funext l
    exact_mod_cast congrFun h1 l
  refine ⟨fun μ => (quantumGroupCategory.functor C ζ).obj (T (typeCWeight N μ)), ?_, fun μ hμ hx =>
    ⟨_, (hT _ hx).1, ⟨Iso.refl _⟩⟩⟩
  refine IsBoxRuleLabelling.of_finrank (k := ℂ)
    ⟨(YoungDiagram.colLen_bot 0).trans_le N.zero_le, hbot ▸ h0⟩ ⟨hcolbox, hbox ▸ hω⟩
    (hbot ▸ hunit) (fun μ hμ => (hT _ hμ.2).2)
    (fun μ hμ ν hν h => hrows hμ.1 hν.1 (hinj _ hμ.2 _ hν.2 h)) (fun Z hZ => ?_) fun μ hμ ν hν => ?_
  · obtain ⟨x, hx, h⟩ := hsurj Z hZ
    obtain ⟨μ, hμ, rfl⟩ := exists_typeCWeight_eq (C.isDominant_of_mem_alcove hx)
    exact ⟨μ, ⟨hμ, hx⟩, h⟩
  · have he : (Pi.single (⟨0, hN⟩ : Fin N) 1 : Fin N → ℤ) ⬝ᵥ Pi.single ⟨0, hN⟩ 1 = 1 :=
      dotProduct_self_eq_one_iff.2 ⟨_, 1, rfl⟩
    have hKe : K.weight (Pi.single ⟨0, hN⟩ 1) =
        typeCWeight N (YoungDiagram.ofRowLens [1] (by decide)) := by
      rw [← typeCCoordinates_weight hN hcartan hcolbox]
      refine congrArg K.weight (funext fun l => ?_)
      rw [rowLen_oneBox, Pi.single_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> rfl
    have hωe : K.weight (Pi.single ⟨0, hN⟩ 1) ∈ C.alcove (orderOf (ζ ^ 2)) := by
      rw [hKe, hbox]
      exact hω
    have hTe : IsIndecomposableTilting C ζ (K.weight (Pi.single ⟨0, hN⟩ 1))
        (T (typeCWeight N (YoungDiagram.ofRowLens [1] (by decide)))).obj := by
      rw [← hKe]
      exact (hT _ hωe).1
    have h := quantumGroupCategory.fusionCoeff_vector_of_minuscule ζ K hC h0 hKinj he
      (fun v hv hd => StandardCoordinates.eq_single_of_isDominant (S := .C) hS hN hcartan hv hd hN)
      hωe hμ.2 hν.2 (hT _ hμ.2).1 hTe (hT _ hν.2).1
      (fun i => (ClassicalSeries.simpleRoot_dotProduct_self (S := .C) hS hN i).trans_ne
        (by simp only [reduceCtorEq, if_false, if_true]; split_ifs <;> decide))
    refine h.trans ?_
    refine if_congr ?_ rfl rfl
    rw [adjacent_iff_exists_dotProduct hμ.1 hν.1, ← typeCCoordinates_weight hN hcartan hμ.1,
      ← typeCCoordinates_weight hN hcartan hν.1]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [← map_add, hKinj.eq_iff]

end Tilting
