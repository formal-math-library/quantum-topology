/-
Ordered products of the entries of the loops span the moduli algebra.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Generation
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.SurfaceModel

/-!
# Ordered products of the entries of the loops

For one loop `a i` or `b i` the entries of its matrices on all objects are closed under products,
and those of a later loop can be moved to the right of those of an earlier one.  So the ordered
products `b 0, a 0, b 1, a 1, …` of entries span the moduli algebra, for every group and unit.

* `ShortProofs.CharacterVariety.Vacuum.loopEntries`: the space of the entries of a loop.
* `ShortProofs.CharacterVariety.Vacuum.prod_loopEntries_eq_top`: the ordered products span.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model (orderedLoop loopPosition orderedLoop_mem_positiveLoops)

noncomputable section

namespace ShortProofs.CharacterVariety.Vacuum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

variable (D g) in
/-- The space of the entries of the matrices of a loop. -/
def loopEntries (l : SurfaceLoop g) : Submodule ℂ (moduliAlgebra D g) :=
  ⨆ V : FreeLusztigRep G ℂ q, entrySpan (loopMatrix D g l V)

theorem entrySpan_le_loopEntries (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    entrySpan (loopMatrix D g l V) ≤ loopEntries D g l :=
  le_iSup (fun V : FreeLusztigRep G ℂ q => entrySpan (loopMatrix D g l V)) V

theorem one_le_loopEntries (l : SurfaceLoop g) : 1 ≤ loopEntries D g l := by
  refine Submodule.one_le.2 (entrySpan_le_loopEntries l (trivialFree G q) ?_)
  refine ⟨(LinearMap.id (R := ℂ) (M := ℂ)) ∘ₗ LinearMap.applyₗ (R := ℂ) (1 : ℂ), ?_⟩
  change coef (loopMatrix D g l (trivialFree G q)) (1 : ℂ) LinearMap.id = 1
  exact (congrArg (fun X => coef X _ _) (loopMatrix_trivialFree l)).trans
    ((coef_one _ _).trans (map_one _))

theorem loopEntries_mul_self_le {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    loopEntries D g l * loopEntries D g l ≤ loopEntries D g l := by
  simp only [loopEntries, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  exact fun V W => (entrySpan_loopMatrix_mul_le hl _ _).trans (entrySpan_le_loopEntries l _)

/-- A later loop in the order is one of a later handle or the second loop of the same handle. -/
theorem orderedLoop_lt {p r : Fin (2 * g)} (h : p < r) :
    (orderedLoop p).handle < (orderedLoop r).handle ∨
      ∃ i, orderedLoop p = .b i ∧ orderedLoop r = .a i := by
  have h' : p.val < r.val := h
  unfold orderedLoop
  split_ifs <;> simp only [SurfaceLoop.handle, Fin.lt_def]
  all_goals first
    | exact Or.inl (by omega)
    | exact (lt_or_ge (p.val / 2) (r.val / 2)).imp_right fun hle =>
        ⟨⟨p.val / 2, by omega⟩, rfl, congrArg SurfaceLoop.a (Fin.ext (by simp; omega))⟩

theorem loopEntries_swap_le {p r : Fin (2 * g)} (h : p < r) :
    loopEntries D g (orderedLoop r) * loopEntries D g (orderedLoop p) ≤
      loopEntries D g (orderedLoop p) * loopEntries D g (orderedLoop r) := by
  simp only [loopEntries, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro V W
  refine le_trans ?_ (le_iSup₂_of_le W V le_rfl)
  rcases orderedLoop_lt h with h | ⟨i, hp, hr⟩
  · exact entrySpan_handles_le (orderedLoop_mem_positiveLoops p)
      (orderedLoop_mem_positiveLoops r) h _ _
  · rw [hp, hr]
    exact entrySpan_handle_le i _ _

/-- **The ordered products of the entries span the moduli algebra.** -/
theorem prod_loopEntries_eq_top :
    (List.ofFn fun p => loopEntries D g (orderedLoop p)).prod = ⊤ := by
  set N := (List.ofFn fun p => loopEntries D g (orderedLoop p)).prod with hNdef
  have hN : N * N ≤ N := by
    refine list_prod_mul_prod_le _ (List.pairwise_ofFn.2 fun p r h => loopEntries_swap_le h)
      fun a ha => ?_
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 ha
    exact loopEntries_mul_self_le (orderedLoop_mem_positiveLoops p)
  obtain ⟨hN1, hNM⟩ :=
    one_le_list_prod (List.ofFn fun p => loopEntries D g (orderedLoop p)) fun a ha => by
      obtain ⟨p, rfl⟩ := List.mem_ofFn.1 ha
      exact one_le_loopEntries _
  have hpos : ∀ l ∈ positiveLoops g, loopEntries D g l ≤ N := fun l hl => by
    have he : orderedLoop (loopPosition l) = l := by
      obtain ⟨i, rfl | rfl⟩ := hl <;> unfold orderedLoop loopPosition <;> split_ifs <;>
        simp at * <;> exact Fin.ext (by simp; omega)
    exact he ▸ hNM _ (List.mem_ofFn.2 ⟨_, rfl⟩)
  have hgen : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q),
      entrySpan (loopMatrix D g l V) ≤ N := fun l V => by
    cases l with
    | a i => exact (entrySpan_le_loopEntries _ V).trans (hpos _ ⟨i, .inl rfl⟩)
    | b i => exact (entrySpan_le_loopEntries _ V).trans (hpos _ ⟨i, .inr rfl⟩)
    | aInv i =>
      exact (entrySpan_loopMatrix_inv_le (l := .a i) ⟨i, .inl rfl⟩ V).trans
        ((entrySpan_le_loopEntries _ _).trans (hpos _ ⟨i, .inl rfl⟩))
    | bInv i =>
      exact (entrySpan_loopMatrix_inv_le (l := .b i) ⟨i, .inr rfl⟩ V).trans
        ((entrySpan_le_loopEntries _ _).trans (hpos _ ⟨i, .inr rfl⟩))
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  refine eq_top_iff.2 fun a h => ?_
  clear h
  obtain ⟨t, ht⟩ := RingQuot.mkAlgHom_surjective ℂ
    (PresentedRel (ModuliGenerators.action G q g) {r | ModuliGenerators.Relator D g r}) a
  obtain rfl : moduliAlgebra.mk D g t = a := ht
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact hN1 (Submodule.algebraMap_mem c)
  | mul s t hs ht => rw [map_mul]; exact hN (Submodule.mul_mem_mul hs ht)
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | ι e =>
    induction e using DFinsupp.induction with
    | h0 => simp
    | ha j ξ f _ _ hf =>
      obtain ⟨m, W⟩ := j
      have : Module.Finite ℂ W.obj.V := W.property.1
      have hgen' : moduliAlgebra.mk D g (TensorAlgebra.ι ℂ (DFinsupp.single (m, W) ξ)) =
          entriesOf (loopMatrix D g m W) ξ := by
        rw [loopMatrix, entriesOf_map, ModuliGenerators.matrix, universalMatrix,
          entriesOf_ofEntries, LinearMap.comp_apply, DFinsupp.lsingle_apply]
      rw [map_add, map_add, hgen']
      exact add_mem (hgen m W ⟨ξ, rfl⟩) hf

end ShortProofs.CharacterVariety.Vacuum

end
