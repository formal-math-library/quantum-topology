/-
The weight of a row does not drop when the genus grows.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Contraction
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.FusionWeight

/-!
# Monotonicity in the genus

A connected graph has at most one vertex more than edges.  A pair of labels of the unit does not
change the weight of a row, so the weight in genus `g + 1` is at least the weight in genus `g`.

## Main results

* `SkeinStructure.GraphBasis.card_le_card_add_one_of_isConnectedGraph`
* `SkeinStructure.GraphBasis.genusWeight_fusionWeight_mono`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Module

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

/-- A connected graph has at most one vertex more than edges. -/
theorem card_le_card_add_one_of_isConnectedGraph {V E : Type*} [Fintype V] [Fintype E]
    (src tgt : E → V) (h : IsConnectedGraph src tgt) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  classical
  suffices key : ∀ j < Fintype.card V, ∃ S : Finset V, S.card = j + 1 ∧
      j ≤ (Finset.univ.filter fun e => src e ∈ S ∧ tgt e ∈ S).card by
    by_contra hlt
    obtain ⟨S, -, hle⟩ := key (Fintype.card E + 1) (by omega)
    have := Finset.card_le_univ (Finset.univ.filter fun e => src e ∈ S ∧ tgt e ∈ S)
    omega
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 hj
    exact ⟨{v}, Finset.card_singleton v, Nat.zero_le _⟩
  | succ j ih =>
    intro hj
    obtain ⟨S, hS, hle⟩ := ih (by omega)
    obtain ⟨e, he⟩ := h S (Finset.card_pos.1 (by omega)) fun hu => by
      rw [Finset.coe_eq_univ] at hu
      rw [hu, Finset.card_univ] at hS
      omega
    rw [Finset.mem_coe, Finset.mem_coe] at he
    let w := if src e ∈ S then tgt e else src e
    have hw : w ∉ S := by
      simp only [w]
      split_ifs with hs
      · exact fun ht => he (iff_of_true hs ht)
      · exact hs
    refine ⟨insert w S, by rw [Finset.card_insert_of_notMem hw, hS], ?_⟩
    have hnot : e ∉ Finset.univ.filter fun e => src e ∈ S ∧ tgt e ∈ S := fun hm =>
      he (iff_of_true (Finset.mem_filter.1 hm).2.1 (Finset.mem_filter.1 hm).2.2)
    refine le_trans (Nat.add_le_add_right hle 1) ?_
    rw [← Finset.card_insert_of_notMem hnot]
    refine Finset.card_le_card (Finset.insert_subset_iff.2 ⟨?_, fun e' he' => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      split_ifs with hs
      · exact ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_self _ _⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (by tauto)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      exact ⟨Finset.mem_insert_of_mem he'.1, Finset.mem_insert_of_mem he'.2⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {ι : Type*} {V : ι → C}
  {dual : ι → ι}

/-- A label of the unit and its dual do not change the weight. -/
theorem fusionWeight_cons_unit (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) {i₀ : ι}
    (u : V i₀ ≅ 𝟙_ C) (A : Multiset ι) :
    fusionWeight k V (i₀ ::ₘ dual i₀ ::ₘ A) = fusionWeight k V A := by
  obtain ⟨d⟩ := hdual i₀
  let m : (V i₀)ᘁ ≅ (𝟙_ C)ᘁ :=
    { hom := (u.inv)ᘁ
      inv := (u.hom)ᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id] }
  have v : V (dual i₀) ≅ 𝟙_ C :=
    d.symm ≪≫ m ≪≫ rightDualIso HasRightDual.exact exactPairingUnit
  induction A using Quotient.inductionOn with | _ l
  change fusionWeight k V ((i₀ :: dual i₀ :: l : List ι) : Multiset ι) =
    fusionWeight k V (l : Multiset ι)
  rw [fusionWeight_coe, fusionWeight_coe, List.map_cons, List.map_cons]
  exact (Linear.homCongr k (Iso.refl _) (tensorListCons _ _ ≪≫
    whiskerRightIso u _ ≪≫ λ_ _ ≪≫ tensorListCons _ _ ≪≫ whiskerRightIso v _ ≪≫ λ_ _)).finrank_eq

/-- **The weight in a larger genus is no less**, when the unit is a member of the family. -/
theorem genusWeight_fusionWeight_mono [Fintype ι]
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) {i₀ : ι} (u : V i₀ ≅ 𝟙_ C) {g g' : ℕ}
    (hle : g ≤ g') (A : Multiset ι) :
    genusWeight dual (fusionWeight k V) g A ≤ genusWeight dual (fusionWeight k V) g' A := by
  have hins : ∀ (g : ℕ) (A : Multiset ι), genusWeight dual (fusionWeight k V) g
      (i₀ ::ₘ dual i₀ ::ₘ A) = genusWeight dual (fusionWeight k V) g A := fun g => by
    induction g with
    | zero => exact fusionWeight_cons_unit hdual u
    | succ g ih =>
      intro A
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ih (j ::ₘ dual j ::ₘ A)]
      refine congrArg (genusWeight dual (fusionWeight k V) g) ?_
      simp only [← Multiset.singleton_add]
      abel
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [← hins m A]
    exact Finset.single_le_sum (f := fun j => genusWeight dual (fusionWeight k V) m
      (j ::ₘ dual j ::ₘ A)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i₀)

end SkeinStructure.GraphBasis

end
