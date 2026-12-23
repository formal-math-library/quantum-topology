import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementSquare
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareTable.Certificate
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SubquotientSquare

/-!
# A cube functor with the edges of the table has a non-zero square

The cochain that is one on the nine generators of weight two is a cocycle. A based cocycle with
its values is, on the three straight simplices that fill the prism of the first generator, one in
sum, so by the certificate its square on the refinement by nested intervals is non-zero. Suspension
and the independence of the refinement give the other dimensions.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.SquareTable

open RealizationCohomology
open ModTwoCochain (HasSquare IsRelCocycle Cochain)

variable {F : BurnsideCubeFunctor 8} {gen : ∀ v, F.obj v ≃ {g : Fin 48 // vertex g = v}}
  (hedge : IsEdgeTable gen)

/-- A generator of weight three covers an even number of generators of weight two. -/
theorem even_covers : ∀ g, (vertexState (vertex g)).card = 3 →
    (∑ h, if (vertexState (vertex h)).card = 2 ∧ covers g h = true then (1 : ZMod 2) else 0) = 0 :=
  by
  decide +kernel

include hedge in
/-- The cochain that is one on every generator of weight two is a cocycle. -/
theorem isCellCocycle_one :
    IsCellCocycle (q := 3) (ElementComplex.ofValues fun _ => 1 : CellCochain F 1 3) := by
  have : Fintype (VertexIndex F 1 3) := Fintype.ofFinite _
  refine isCellCocycle_iff.2 fun z => ?_
  have hz : (vertexState z.1.1).card = 3 := by have := z.2; omega
  rw [apply_vertexBoundary_eq_sum]
  simp only [ElementComplex.ofValues_single, one_smul, mul_one]
  refine (Fintype.sum_of_injective (fun z' : VertexIndex F 1 3 => (gen z'.1.1 z'.1.2).1) ?_ _
    (fun h => if (vertexState (vertex h)).card = 2 ∧ covers (gen z.1.1 z.1.2).1 h = true
      then (1 : ZMod 2) else 0) ?_ fun z' => ?_).trans
        (even_covers _ (by rw [(gen z.1.1 z.1.2).2]; exact hz))
  · rintro ⟨⟨v, y⟩, hv⟩ ⟨⟨v', y'⟩, hv'⟩ e
    obtain rfl : v = v' := (gen v y).2.symm.trans ((congrArg vertex e).trans (gen v' y').2)
    obtain rfl : y = y' := (gen v).injective (Subtype.ext e)
    rfl
  · intro h hh
    refine if_neg fun hc => hh ⟨⟨⟨vertex h, element gen h⟩, ?_⟩, gen_element h⟩
    show (vertexState (vertex h)).card + 1 = 3
    omega
  · have hz' : (vertexState z'.1.1).card = 2 := by have := z'.2; omega
    rw [(gen z'.1.1 z'.1.2).2]
    by_cases hlt : z'.1.1 < z.1.1
    · rw [dif_pos hlt, hedge _ _ hlt (by omega)]
      simp [hz', apply_ite (Nat.cast : ℕ → ZMod 2)]
    · rw [dif_neg hlt, if_neg]
      rintro ⟨-, hcov⟩
      obtain ⟨hle, hc⟩ := vertex_lt_of_covers _ _ (mem_children.2 hcov)
      rw [(gen z'.1.1 z'.1.2).2, (gen z.1.1 z.1.2).2] at hle
      exact hlt (lt_of_le_of_ne hle fun e => by rw [e] at hz'; omega)

include hedge in
/-- A cube functor with the edges of the table has a non-zero square on the class of weight two. -/
theorem hasSquare_of_isEdgeTable {k : ℕ} (hk : 8 < k) (r : SpatialRefinement F k) :
    HasSquare ({{base r}} : Set (Set r.Realization)) (2 + k) := by
  obtain ⟨f, hf, hsum⟩ :=
    BurnsideCubeFunctor.NestedBoxes.exists_cocycle_straightPrism (nestedBoxes hedge)
    (a := (0 : Fin 8)) (b := 2) (u := vertex 0) (by decide) (by decide +kernel) (element gen 0)
    (fun w hw => ⟨fun x => by
      have h1 := (card_vertex (gen w x).1).1
      have h2 := Finset.card_lt_card (vertexState_ssubset hw)
      have h3 : (vertexState (vertex 0)).card = 2 := by decide +kernel
      rw [(gen w x).2] at h1
      omega⟩)
    (isCellCocycle_one hedge) (by decide +kernel)
    (by rw [ElementComplex.ofValues_single, one_smul])
  have hT : ∀ {vs : List ℕ} {v : Fin 4 → Option (Fin 8) × (Fin 1 → ℝ)},
      (∀ j, v j = corner (vs.getD j 0)) →
      (nestedBoxes hedge).straightPrism (element gen 0) v = simplex hedge 3 0 vs :=
    fun h => congrArg _ (funext h)
  have hlo : (interval 0).lower = fun _ => ((0 : ℕ) : ℝ) / 3 := rfl
  have hhi : (interval 0).upper = fun _ => ((1 : ℕ) : ℝ) / 3 := rfl
  rw [box_element, hlo, hhi, hT (vs := [0, 1, 5, 13]) (by intro j; fin_cases j <;> rfl),
    hT (vs := [0, 4, 5, 13]) (by intro j; fin_cases j <;> rfl),
    hT (vs := [0, 4, 12, 13]) (by intro j; fin_cases j <;> rfl)] at hsum
  have := ModTwoCochain.hasSquare_refinement_of_hasSquare _ (hasSquare_of_cocycle hedge hf hsum)
    (e := k - 1) (by omega) hk r
  rwa [show 3 + (k - 1) = 2 + k by omega] at this

end Canon.LinkHomology.SquareTable

end
