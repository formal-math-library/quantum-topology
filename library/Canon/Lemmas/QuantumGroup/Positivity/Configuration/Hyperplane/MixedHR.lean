/-
The mixed Hodge–Riemann property from a configuration with a hyperplane appended.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.Degree
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Lefschetz
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Inheritance

/-!
# The mixed Hodge–Riemann property descends from an appended hyperplane

The degree of a configuration is that of the configuration with a hyperplane appended at the top
power of the new class, which is nef; so the mixed Hodge–Riemann property of the latter passes to
the former.

## Main results

* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_addHyperplane`: one hyperplane.
-/

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  {k : ℕ} {arr : Fin k → c.Arrow} {v : V} {o : Option (Fin c.numNodes)}

theorem hyperGen_coneGen (x : c.Gen) : c.hyperGen v o (c.coneGen arr x) =
    (c.addHyperplane v o).coneGen (c.hyperArrows arr v o) (Sum.map Fin.castSucc id x) := by
  have hnode : ∀ p : Option (Fin c.numNodes), c.hyperGen v o (c.nodeClass p) =
      (c.addHyperplane v o).nodeClass (p.map Fin.castSucc) := fun p => by
    cases p <;> simp [hyperGen, nodeClass]
  rcases x with r | g | u
  · simp [hyperGen, coneGen]
  · simp [hyperGen, coneGen]
  · show c.hyperGen v o (MvPolynomial.X _ + ∑ a, c.nodeClass ((arr a).tgt 0)) = _
    rw [map_add, map_sum, sum_congr rfl fun a _ => hnode _]
    simp [hyperGen, coneGen]

/-- **One hyperplane.** If the configuration with a hyperplane appended has the mixed
Hodge–Riemann property on its ample cone, then so has the configuration. -/
theorem IsValidWith.isMixedHR_of_addHyperplane (h : c.IsValidWith arr) (ho : c.IsChainEnd v o)
    (h' : (c.addHyperplane v o).IsValidWith (c.hyperArrows arr v o))
    (hHR : IsMixedHR h'.lefschetz ((c.addHyperplane v o).ampleCone (c.hyperArrows arr v o)) 1
      h'.lefschetz.dim) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  rcases isEmpty_or_nonempty (c.Point arr) with hp | hp
  · have hfin := h.finite_and_finrank_cohomologyRing.1
    have : Subsingleton (c.CohomologyRing arr) :=
      Module.finrank_zero_iff.1 (h.finrank_cohomologyRing.trans Fintype.card_eq_zero)
    intro i j _ l _ x _
    have hx : (1 : c.CohomologyRing arr) * x = 0 := Subsingleton.elim _ _
    refine ⟨fun _ => hx, fun l₀ _ _ => ⟨le_of_eq ?_, fun _ => hx⟩⟩
    rw [Subsingleton.elim (1 * (∏ t, l t) * x * x) 0, map_zero, mul_zero]
  obtain ⟨l, hl⟩ : ∃ l, l + (o.map c.codim).getD 0 + 1 = #(c.blockSet v) :=
    ⟨#(c.blockSet v) - (o.map c.codim).getD 0 - 1, by have := ho.codim_lt; omega⟩
  set K' := (c.addHyperplane v o).ampleCone (c.hyperArrows arr v o)
  let π' := Ideal.Quotient.mk ((c.addHyperplane v o).radical (c.hyperArrows arr v o))
  let res := Ideal.quotientMapₐ ((c.addHyperplane v o).radical (c.hyperArrows arr v o))
    (c.hyperGen v o) (h.radical_le_comap_hyperGen ho)
  have hres : ∀ f, res (Ideal.Quotient.mk (c.radical arr) f) = π' (c.hyperGen v o f) := fun f => rfl
  have hnefGen : ∀ y, IsNef h'.lefschetz K'
      (π' ((c.addHyperplane v o).coneGen (c.hyperArrows arr v o) y)) := fun y => by
    classical
    exact isNef_of_combination (mk_mem_gradePiece (coneGen_isHomogeneous y))
      (t := fun y' => if y' = y then 1 else 0) (fun y' => by split_ifs <;> norm_num)
      (by simp [π'])
  have hsum : ∀ (s : Finset c.Gen) (t : c.Gen → ℝ), (∀ x, 0 ≤ t x) → IsNef h'.lefschetz K'
      (∑ x ∈ s, t x • π' (c.hyperGen v o (c.coneGen arr x))) := fun s t ht => by
    classical
    induction s using Finset.induction with
    | empty => exact ⟨by simp, fun u _ l hl => by simpa using hl⟩
    | insert a s ha ih =>
      rw [sum_insert ha, hyperGen_coneGen]
      obtain ⟨h₁, h₁'⟩ := hnefGen (Sum.map Fin.castSucc id a)
      refine ⟨add_mem (Submodule.smul_mem _ _ h₁) ih.1, fun u hu l hl => ?_⟩
      rw [smul_add, add_assoc, smul_smul]
      exact h₁' _ (mul_nonneg hu (ht a)) _ (ih.2 u hu l hl)
  have hC : IsNef h'.lefschetz K' (π' (c.hyperClass v o)) := hnefGen (Sum.inl (Fin.last _))
  have hdim : h'.lefschetz.dim = l + h.lefschetz.dim := by
    show ((c.addHyperplane v o).dimension (c.hyperArrows arr v o)).toNat =
      l + (c.dimension arr).toNat
    rw [dimension_addHyperplane hl]
    have := h.dimension_nonneg
    omega
  have hC' : IsMixedHR h'.lefschetz K' (π' (c.hyperClass v o) ^ l) h.lefschetz.dim := by
    have := IsMixedHR.mul_list_prod h'.isOpenCone_ampleCone (C := 1) h'.lefschetz.one_mem
      (List.replicate l (π' (c.hyperClass v o))) h.lefschetz.dim
      (fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hC)
      (by rw [List.length_replicate, zero_add, hdim])
      (by rw [List.length_replicate, ← hdim]; exact hHR)
    rwa [one_mul, List.prod_replicate] at this
  refine isMixedHR_of_decomposition (ι := Unit) h.isOpenCone_ampleCone h.lefschetz.one_mem
    (zero_add _) (B := fun _ => (c.addHyperplane v o).CohomologyRing (c.hyperArrows arr v o))
    (alg := fun _ => h'.lefschetz) (cone := fun _ => K') (fun _ => h'.isOpenCone_ampleCone)
    (res := fun _ => res) (fun _ n x hx => ?_) (fun _ a ha => ?_) (deg := fun _ => l)
    (C' := fun _ => π' (c.hyperClass v o) ^ l) (fun _ => ?_) (fun _ => hdim.symm) (fun _ => hC')
    (t := fun _ => 1) (fun _ => zero_le_one)
    (fun _ x hx => by rw [one_mul] at hx; rw [hx, map_zero, mul_zero]) (fun x => ?_)
  · obtain ⟨f, hf, rfl⟩ := exists_eq_mk_of_mem_gradePiece hx
    rw [hres]
    exact mk_mem_gradePiece hf.rename_isHomogeneous
  · obtain ⟨t, ht, rfl⟩ := ha
    simp only [map_sum, map_smul, hres]
    exact hsum univ t fun x => (ht x).le
  · rw [← map_pow]
    exact mk_mem_gradePiece (MvPolynomial.isHomogeneous_X_pow _ _)
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [one_mul, hres, Fintype.sum_unique, one_mul, mul_comm, ← map_pow, ← map_mul]
    show c.degree arr f = (c.addHyperplane v o).degree (c.hyperArrows arr v o) _
    rw [h.degree_hyperGen_mul ho f hl]

end HodgeRiemann.Configuration
