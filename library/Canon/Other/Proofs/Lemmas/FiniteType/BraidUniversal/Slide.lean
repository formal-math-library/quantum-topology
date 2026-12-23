import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapMoves
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Closing
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.AntipodeJoin

/-!
# Sliding a crossing round a closed braid

In the closing of a braid a crossing of two neighbouring braid strands above the braid may be
carried over the caps to the return strands, past the braid and round the cups, and so appears
below the braid. All this holds modulo the relations of the caps and the cups.

## Main results

* `Canon.FiniteType.StrandBlocks.topEq_slide`, `bottomEq_slide`: past the caps, past the cups.
* `Canon.FiniteType.StrandBlocks.sideEq_conjugation`: round the closed braid.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion StrandLoop

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The return strands at a set of places. -/
def returnBlock (A : Finset (Fin n)) : Finset (Fin (n + n)) :=
  A.map (Fin.natAddEmb n)

/-- A permutation of the places, moving the braid strands and the return strands. -/
def bothPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + n)) :=
  finSumFinEquiv.permCongr (π.sumCongr π)

/-- All cap relations of a closed braid. -/
def topSubmodule : Submodule R (HorizontalChordAlgebra R (n + n)) :=
  ⨆ k : Fin n, capSubmodule (braidStrand k) (returnStrand k)

/-- All cup relations of the closed braid of permutation `π`. -/
def bottomSubmodule (π : Equiv.Perm (Fin n)) : Submodule R (HorizontalChordAlgebra R (n + n)) :=
  ⨆ k : Fin n, cupSubmodule (braidStrand (π k)) (returnStrand k)

/-- Congruence modulo the caps of a closed braid. -/
def TopEq (x y : gradedCompletion (degree R (n + n))) : Prop :=
  ∀ k, component k x - component k y ∈ topSubmodule (R := R)

/-- Congruence modulo the cups of a closed braid. -/
def BottomEq (π : Equiv.Perm (Fin n)) (x y : gradedCompletion (degree R (n + n))) : Prop :=
  ∀ k, component k x - component k y ∈ bottomSubmodule (R := R) π

/-- Congruence modulo both the caps and the cups of a closed braid. -/
def SideEq (π : Equiv.Perm (Fin n)) (x y : gradedCompletion (degree R (n + n))) : Prop :=
  ∀ k, component k x - component k y ∈ topSubmodule (R := R) ⊔ bottomSubmodule π

variable {x y z : gradedCompletion (degree R (n + n))} {π : Equiv.Perm (Fin n)}

/-- Congruence at one cap is congruence modulo all caps. -/
theorem CapEq.topEq {k : Fin n} (h : CapEq (braidStrand k) (returnStrand k) x y) : TopEq x y :=
  fun j => Submodule.mem_iSup_of_mem k (h j)

/-- Congruence modulo the caps is reflexive. -/
theorem TopEq.refl (x : gradedCompletion (degree R (n + n))) : TopEq x x := fun k => by simp

/-- Congruence modulo the caps is transitive. -/
theorem TopEq.trans (h : TopEq x y) (h' : TopEq y z) : TopEq x z := fun k => by
  rw [← sub_add_sub_cancel (component k x) (component k y) (component k z)]
  exact add_mem (h k) (h' k)

/-- Anything may be put below series congruent modulo the caps. -/
theorem TopEq.mul_right (h : TopEq x y) (w : gradedCompletion (degree R (n + n))) :
    TopEq (x * w) (y * w) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← sub_mul]
  refine Submodule.iSup_induction _ (motive := fun u => u * component p.2 w ∈ topSubmodule)
    (h p.1) (fun i u hu => Submodule.mem_iSup_of_mem i (mul_mem_capSubmodule hu _))
    (by simp) fun u v hu hv => ?_
  rw [add_mul]
  exact add_mem hu hv

/-- Anything may be put above series congruent modulo the cups. -/
theorem BottomEq.mul_left (h : BottomEq π x y) (w : gradedCompletion (degree R (n + n))) :
    BottomEq π (w * x) (w * y) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← mul_sub]
  refine Submodule.iSup_induction _ (motive := fun u => component p.1 w * u ∈ bottomSubmodule π)
    (h p.2) (fun i u hu => Submodule.mem_iSup_of_mem i (mul_mem_cupSubmodule hu _))
    (by simp) fun u v hu hv => ?_
  rw [mul_add]
  exact add_mem hu hv

/-- Congruence modulo the caps is congruence modulo caps and cups. -/
theorem TopEq.sideEq (h : TopEq x y) : SideEq π x y := fun k => Submodule.mem_sup_left (h k)

/-- Congruence modulo the cups is congruence modulo caps and cups. -/
theorem BottomEq.sideEq (h : BottomEq π x y) : SideEq π x y :=
  fun k => Submodule.mem_sup_right (h k)

/-- Congruence modulo caps and cups is transitive. -/
theorem SideEq.trans (h : SideEq π x y) (h' : SideEq π y z) : SideEq π x z := fun k => by
  rw [← sub_add_sub_cancel (component k x) (component k y) (component k z)]
  exact add_mem (h k) (h' k)

/-- Congruence modulo caps and cups is symmetric. -/
theorem SideEq.symm (h : SideEq π x y) : SideEq π y x := fun k => by
  rw [← neg_sub]
  exact neg_mem (h k)

section Symmetry

variable {m : ℕ} {a b : Fin m}

/-- Renumbering moves chords inside a set to chords inside its image. -/
theorem strandMap_symm_mem_chordsInside {S T : Finset (Fin m)} (σ : Equiv.Perm (Fin m))
    (h : ∀ s ∈ S, σ s ∈ T) {p : HorizontalChordAlgebra R m} (hp : p ∈ chordsInside (R := R) S) :
    strandMap (fun s => some (σ.symm s)) p ∈ chordsInside (R := R) T := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hy
    rw [strandMap_symm_chord]
    exact Algebra.subset_adjoin ⟨_, h i hi, _, h j hj, rfl⟩
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

/-- Renumbering moves the killed combinations of a join to those of the moved join. -/
theorem strandMap_symm_joinRelators (σ : Equiv.Perm (Fin m)) {c : HorizontalChordAlgebra R m}
    (hc : c ∈ joinRelators a b) :
    strandMap (fun s => some (σ.symm s)) c ∈ joinRelators (σ a) (σ b) := by
  rcases hc with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl (strandMap_symm_chord σ a b)
  · refine Or.inr ⟨σ k, ?_, by rw [map_add, strandMap_symm_chord, strandMap_symm_chord]⟩
    simpa [mem_avoiding] using hk

/-- Renumbering moves the strands off a pair to the strands off the moved pair. -/
theorem avoiding_image (σ : Equiv.Perm (Fin m)) :
    ∀ s ∈ avoiding a b, σ s ∈ avoiding (σ a) (σ b) := fun s hs => by
  simpa [mem_avoiding] using hs

/-- Renumbering moves the relations of a cup to those of the moved cup. -/
theorem strandMap_symm_mem_cupSubmodule (σ : Equiv.Perm (Fin m)) {u : HorizontalChordAlgebra R m}
    (hu : u ∈ cupSubmodule (R := R) a b) :
    strandMap (fun s => some (σ.symm s)) u ∈ cupSubmodule (R := R) (σ a) (σ b) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, z, rfl⟩ := hy
    rw [map_mul, map_mul]
    exact Submodule.subset_span ⟨_, strandMap_symm_mem_chordsInside σ (avoiding_image σ) hp,
      _, strandMap_symm_joinRelators σ hc, _, rfl⟩
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

end Symmetry

/-- The antipode turns congruence modulo the caps into congruence modulo the cups of no permutation.
-/
theorem TopEq.antipodeSeries (h : TopEq x y) :
    BottomEq 1 (antipodeSeries x) (antipodeSeries y) := fun k => by
  rw [component_antipodeSeries, component_antipodeSeries, ← map_sub]
  refine Submodule.iSup_induction _ (motive := fun u => antipode u ∈ bottomSubmodule 1)
    (h k) (fun i u hu => Submodule.mem_iSup_of_mem i (antipode_mem_cupSubmodule hu))
    (by simp) fun u v hu hv => ?_
  rw [map_add]
  exact add_mem hu hv

/-- Renumbering acts degree by degree. -/
theorem relabel_component {m : ℕ} (σ : Equiv.Perm (Fin m))
    (x : gradedCompletion (degree R m)) (k : ℕ) :
    component k (relabel σ x) = strandMap (fun s => some (σ.symm s)) (component k x) := by
  rw [relabel, HorizontalChordAlgebra.strandMapSeries, component_map]

/-- Renumbering carries the cups of one permutation to those of another. -/
theorem BottomEq.relabel (h : BottomEq π x y) (σ : Equiv.Perm (Fin (n + n)))
    {π' : Equiv.Perm (Fin n)} (hσ : ∀ k, ∃ l, σ (braidStrand (π k)) = braidStrand (π' l) ∧
      σ (returnStrand k) = returnStrand l) :
    BottomEq π' (StrandBlocks.relabel σ x) (StrandBlocks.relabel σ y) := fun k => by
  rw [relabel_component, relabel_component, ← map_sub]
  refine Submodule.iSup_induction _ (motive := fun u =>
    strandMap (fun s => some (σ.symm s)) u ∈ bottomSubmodule π') (h k) (fun i u hu => ?_)
    (by simp) fun u v hu hv => ?_
  · obtain ⟨l, h₁, h₂⟩ := hσ i
    refine Submodule.mem_iSup_of_mem l ?_
    rw [← h₁, ← h₂]
    exact strandMap_symm_mem_cupSubmodule σ hu
  · rw [map_add]
    exact add_mem hu hv

/-- Both rows move: a braid strand. -/
@[simp] theorem bothPerm_braidStrand (π : Equiv.Perm (Fin n)) (k : Fin n) :
    bothPerm π (braidStrand k) = braidStrand (π k) := by
  simp [bothPerm, Equiv.permCongr_apply]

/-- Both rows move: a return strand. -/
@[simp] theorem bothPerm_returnStrand (π : Equiv.Perm (Fin n)) (k : Fin n) :
    bothPerm π (returnStrand k) = returnStrand (π k) := by
  simp [bothPerm, Equiv.permCongr_apply, -Fin.natAdd_eq_addNat]

/-- The braid row moves. -/
@[simp] theorem besidePerm_braidStrand (π : Equiv.Perm (Fin n)) (k : Fin n) :
    besidePerm π (braidStrand k) = braidStrand (π k) := by
  simp [besidePerm, Equiv.permCongr_apply]

/-- The return row stays. -/
@[simp] theorem besidePerm_returnStrand (π : Equiv.Perm (Fin n)) (k : Fin n) :
    besidePerm π (returnStrand k) = returnStrand k := by
  simp [besidePerm, Equiv.permCongr_apply, -Fin.natAdd_eq_addNat]

/-- Membership among the braid strands at given places. -/
theorem mem_braidBlock {A : Finset (Fin n)} {s : Fin (n + n)} :
    s ∈ braidBlock A ↔ ∃ k ∈ A, braidStrand k = s := by
  simp [braidBlock]

/-- Membership among the return strands at given places. -/
theorem mem_returnBlock {A : Finset (Fin n)} {s : Fin (n + n)} :
    s ∈ returnBlock A ↔ ∃ k ∈ A, returnStrand k = s := by
  simp [returnBlock, -Fin.natAdd_eq_addNat]

/-- Braid strands are not return strands. -/
theorem braidStrand_ne_returnStrand (i j : Fin n) : braidStrand i ≠ returnStrand j := fun e => by
  have := congrArg Fin.val e
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- A braid strand lies in a block when its place does. -/
@[simp] theorem braidStrand_mem_braidBlock {A : Finset (Fin n)} {k : Fin n} :
    braidStrand k ∈ braidBlock A ↔ k ∈ A := by
  simp [braidBlock]

/-- Return strands lie in no braid block. -/
@[simp] theorem returnStrand_notMem_braidBlock {A : Finset (Fin n)} {k : Fin n} :
    returnStrand k ∉ braidBlock A := fun h => by
  obtain ⟨j, -, e⟩ := mem_braidBlock.1 h
  exact braidStrand_ne_returnStrand j k e

/-- A return strand lies in a block when its place does. -/
@[simp] theorem returnStrand_mem_returnBlock {A : Finset (Fin n)} {k : Fin n} :
    returnStrand k ∈ returnBlock A ↔ k ∈ A := by
  simp [mem_returnBlock, -Fin.natAdd_eq_addNat]

/-- Braid strands lie in no return block. -/
@[simp] theorem braidStrand_notMem_returnBlock {A : Finset (Fin n)} {k : Fin n} :
    braidStrand k ∉ returnBlock A := fun h => by
  obtain ⟨j, -, e⟩ := mem_returnBlock.1 h
  exact braidStrand_ne_returnStrand k j e.symm

variable (Φ : FreeSeries R (Fin 2))

/-- The product of the first `j` regroupings above a braid. -/
def topPrefix (j : ℕ) : gradedCompletion (degree R (n + n)) :=
  (((List.finRange n).take j).map (capAssoc Φ)).prod

/-- All regroupings make the top series. -/
theorem topPrefix_self : topPrefix Φ n = topSeries (n := n) Φ := by
  rw [topPrefix, topSeries, List.take_of_length_le (by simp)]

/-- One more regrouping goes below the others. -/
theorem topPrefix_succ {j : ℕ} (hj : j < n) :
    topPrefix (n := n) Φ (j + 1) = topPrefix Φ j * capAssoc Φ ⟨j, hj⟩ := by
  rw [topPrefix, topPrefix, List.take_succ_eq_append_getElem (by simpa using hj)]
  simp

variable {Φ}

/-- A regrouping lives on the strands it joins. -/
theorem capAssoc_mem {k : Fin n} {S : Finset (Fin (n + n))}
    (hS : ∀ i ≤ k, braidStrand i ∈ S) (hk : returnStrand k ∈ S) :
    capAssoc Φ k ∈ seriesInside (R := R) S := by
  refine assoc_mem_seriesInside ?_ (by simpa using hS k le_rfl) (by simpa using hk)
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_braidBlock.1 hs
  exact hS i (Finset.mem_Iio.1 hi).le

/-- The first regroupings live on the first places. -/
theorem topPrefix_mem (j : ℕ) :
    topPrefix Φ j ∈ seriesInside (R := R)
      (braidBlock (Finset.univ.filter fun k : Fin n => (k : ℕ) < j) ∪
        returnBlock (Finset.univ.filter fun k : Fin n => (k : ℕ) < j)) := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l, hl, e⟩ := List.getElem_of_mem hk
  have hkj : (k : ℕ) < j := by
    rw [← e]
    simp only [List.length_take, List.length_finRange] at hl
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  refine capAssoc_mem (fun i hi => Finset.mem_union_left _ ?_) (Finset.mem_union_right _ ?_)
  · rw [Fin.le_def] at hi
    simp only [braidStrand_mem_braidBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · simpa [-Fin.natAdd_eq_addNat] using hkj

/-- The first regroupings avoid the later caps. -/
theorem topPrefix_mem_avoiding {j : ℕ} {k : Fin n} (hk : j ≤ k) :
    topPrefix Φ j ∈ seriesInside (R := R) (avoiding (braidStrand k) (returnStrand k)) :=
  seriesInside_mono (fun s hs => by
    simp only [Finset.mem_union, mem_braidBlock, mem_returnBlock, Finset.mem_filter,
      Finset.mem_univ, true_and] at hs
    rcases hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (mem_avoiding _ _).2 ⟨fun e => by
        have := Fin.castAdd_injective _ _ e; omega, braidStrand_ne_returnStrand _ _⟩
    · exact (mem_avoiding _ _).2 ⟨(braidStrand_ne_returnStrand _ _).symm, fun e => by
        have := Fin.natAdd_injective _ _ e; omega⟩)
    (topPrefix_mem j)

/-- Renumbering a product. -/
theorem relabel_list_prod {m : ℕ} (σ : Equiv.Perm (Fin m))
    (l : List (gradedCompletion (degree R m))) :
    relabel σ l.prod = (l.map (relabel σ)).prod := map_list_prod _ l

/-- A regrouping moved with both rows. -/
theorem relabel_capAssoc (s : Equiv.Perm (Fin n)) (k : Fin n) :
    relabel (bothPerm s) (capAssoc Φ k) =
      assoc (braidBlock ((Finset.Iio k).map s.toEmbedding)) {braidStrand (s k)}
        {returnStrand (s k)} Φ := by
  rw [capAssoc, relabel_assoc, Finset.map_singleton, Finset.map_singleton]
  congr 1
  · simp only [braidBlock, Finset.map_map]
    congr 1
    ext i
    simp
  · simp
  · exact congrArg _ (bothPerm_returnStrand s k)

variable [Algebra ℚ R]

/-- A capped pair of strands may be left out of the block of a crossing. -/
theorem CapEq.blockCrossing_erase {m : ℕ} (Φ : FreeSeries R (Fin 2)) (δ : ℤ)
    {Z Z' : Finset (Fin m)} {a b x y : Fin m} (hab : a ≠ b)
    (hZ : ∀ k ∈ avoiding a b, (k ∈ Z ↔ k ∈ Z')) (h' : a ∈ Z' ∧ b ∈ Z') (h : a ∉ Z ∧ b ∉ Z)
    (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    CapEq a b (blockCrossing Z' {x} {y} δ Φ) (blockCrossing Z {x} {y} δ Φ) := by
  have e₁ : CapEq a b (assoc {y} {x} Z' Φ) (assoc {y} {x} Z Φ) :=
    CapEq.assoc_erase Φ hab (fun k hk => ⟨Iff.rfl, Iff.rfl, hZ k hk⟩)
      (by simp [blockMap, hx.1.symm, hx.2.symm, hy.1.symm, hy.2.symm, h'.1, h'.2])
      ⟨by simp [hy.1.symm], by simp [hx.1.symm], h.1⟩
      ⟨by simp [hy.2.symm], by simp [hx.2.symm], h.2⟩
  have e₂ : CapEq a b (assoc Z' {y} {x} Φ) (assoc Z {y} {x} Φ) :=
    CapEq.assoc_erase Φ hab (fun k hk => ⟨hZ k hk, Iff.rfl, Iff.rfl⟩)
      (by simp [blockMap, h'.1, h'.2])
      ⟨h.1, by simp [hy.1.symm], by simp [hx.1.symm]⟩
      ⟨h.2, by simp [hy.2.symm], by simp [hx.2.symm]⟩
  have hmem : assoc {y} {x} Z Φ * halfBraid {x} {y} δ ∈ seriesInside (R := R) (avoiding a b) :=
    mul_mem (assoc_mem_seriesInside (by simpa [mem_avoiding] using hy)
      (by simpa [mem_avoiding] using hx)
      (fun k hk => (mem_avoiding a b).2 ⟨fun e => h.1 (e ▸ hk), fun e => h.2 (e ▸ hk)⟩))
      (halfBraid_mem_seriesInside (by simpa [mem_avoiding] using hx)
        (by simpa [mem_avoiding] using hy) δ)
  exact ((e₁.mul_right _).mul_right _).trans (e₂.mul_left hmem)

variable (hΦ : IsDrinfeldSeries Φ) {b c : Fin n} (hbc : (c : ℕ) = b + 1) {δ : ℤ}
  (hδ : δ = 1 ∨ δ = -1)
include hΦ hbc hδ

/-- The regroupings up to the place `j` carry a crossing to the return strands. -/
theorem topEq_slide_prefix : ∀ j, (c : ℕ) + 1 ≤ j → j ≤ n →
    TopEq (topPrefix Φ j * blockCrossing (braidBlock (Finset.Iio b)) {braidStrand b} {braidStrand c}
        δ Φ)
      (relabel (bothPerm (Equiv.swap b c)) (topPrefix Φ j) *
        blockCrossing (braidBlock (Finset.univ.filter fun k => (k : ℕ) < j) ∪
          returnBlock (Finset.univ.filter fun k => (c : ℕ) < k ∧ (k : ℕ) < j))
          {returnStrand b} {returnStrand c} δ Φ) := by
  have hbc' : b ≠ c := fun e => by rw [e] at hbc; omega
  set s := Equiv.swap b c
  set vb := braidStrand b
  set vc := braidStrand c
  set wb := returnStrand b
  set wc := returnStrand c
  set A := braidBlock (Finset.Iio b)
  have hlt : ∀ k : Fin n, k < b → s k = k := fun k hk =>
    Equiv.swap_apply_of_ne_of_ne hk.ne fun e => by
      rw [Fin.lt_def, e] at hk; omega
  have hfix : relabel (bothPerm s) (topPrefix Φ b) = topPrefix Φ b := by
    rw [topPrefix, relabel_list_prod, List.map_map]
    refine congrArg _ (List.map_congr_left fun k hk => ?_)
    obtain ⟨l, hl, e⟩ := List.getElem_of_mem hk
    have hkb : k < b := by
      rw [Fin.lt_def, ← e]
      simp only [List.length_take, List.length_finRange] at hl
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      omega
    rw [Function.comp_apply, relabel_capAssoc, hlt k hkb, capAssoc]
    congr 2
    ext i
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
    refine ⟨?_, fun hi => ⟨i, hi, hlt i (hi.trans hkb)⟩⟩
    rintro ⟨i, hi, rfl⟩
    rwa [hlt i (hi.trans hkb)]
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    have hvbvc : vb ≠ vc := fun e => hbc' (Fin.castAdd_injective _ _ e)
    have hwbwc : wb ≠ wc := fun e => hbc' (Fin.natAdd_injective _ _ e)
    have hvw : ∀ i j : Fin n, braidStrand i ≠ returnStrand j := braidStrand_ne_returnStrand
    have hAb : vb ∉ A := by simp [vb, A]
    have hAc : vc ∉ A := by simp [vc, A, Fin.lt_def, hbc]
    have hAwb : wb ∉ A := by simp [wb, A, -Fin.natAdd_eq_addNat]
    have hAwc : wc ∉ A := by simp [wc, A, -Fin.natAdd_eq_addNat]
    have hIio : braidBlock (Finset.Iio c) = A ∪ {vb} := by
      ext x
      simp only [mem_braidBlock, Finset.mem_union, Finset.mem_singleton, A, vb, Finset.mem_Iio,
        Fin.lt_def, hbc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr (by rw [Fin.ext h])
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨b, by omega, rfl⟩
    have hT : topPrefix Φ ((c : ℕ) + 1) =
        topPrefix Φ b * assoc A {vb} {wb} Φ * assoc (A ∪ {vb}) {vc} {wc} Φ := by
      rw [topPrefix_succ Φ c.2, Fin.eta,
        show topPrefix (n := n) Φ (c : ℕ) = topPrefix Φ ((b : ℕ) + 1) from congrArg _ hbc,
        topPrefix_succ Φ b.2, Fin.eta, capAssoc, capAssoc, hIio]
    have hσb : relabel (bothPerm s) (assoc A {vb} {wb} Φ) = assoc A {vc} {wc} Φ := by
      rw [show assoc A {vb} {wb} Φ = capAssoc Φ b from rfl, relabel_capAssoc,
        show s b = c from Equiv.swap_apply_left b c]
      congr 1
      simp only [A]
      congr 1
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
      exact ⟨fun ⟨i, hi, e⟩ => by rw [← e, hlt i hi]; exact hi,
        fun hi => ⟨i, hi, hlt i hi⟩⟩
    have hσc : relabel (bothPerm s) (assoc (A ∪ {vb}) {vc} {wc} Φ) =
        assoc (A ∪ {vc}) {vb} {wb} Φ := by
      rw [relabel_assoc]
      congr 1
      · rw [Finset.map_union, Finset.map_singleton]
        congr 1
        · ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, A, mem_braidBlock, Finset.mem_Iio]
          constructor
          · rintro ⟨-, ⟨i, hi, rfl⟩, rfl⟩
            exact ⟨i, hi, by rw [bothPerm_braidStrand, hlt i hi]⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨_, ⟨i, hi, rfl⟩, by rw [bothPerm_braidStrand, hlt i hi]⟩
        · simp [vb, vc, s]
      · simp [vb, vc, s]
      · simp [wb, wc, s, -Fin.natAdd_eq_addNat]
    -- at the cap of `c`
    have hpre : topPrefix Φ b * assoc A {vb} {wb} Φ ∈ seriesInside (R := R) (avoiding vc wc) := by
      refine mul_mem (topPrefix_mem_avoiding (by omega))
        (assoc_mem_seriesInside (fun x hx => ?_) ?_ ?_)
      · exact (mem_avoiding _ _).2 ⟨fun e => hAc (e ▸ hx), fun e => hAwc (e ▸ hx)⟩
      · simp [mem_avoiding, hvbvc, vb, wc, hvw, -Fin.natAdd_eq_addNat]
      · simp [mem_avoiding, hwbwc, wb, vc, (hvw c b).symm, -Fin.natAdd_eq_addNat]
    have k₁ := (capEq_step (Y := A) hΦ hvbvc (hvw b c) (hvw c c) hAb hAc hAwc hδ).mul_left hpre
    -- the regrouping at `b` takes the capped pair into its block
    have he : CapEq vc wc (assoc (A ∪ {vc} ∪ {wc}) {vb} {wb} Φ) (assoc A {vb} {wb} Φ) := by
      refine CapEq.assoc_erase Φ (hvw c c) (fun k hk => ?_) ?_ ⟨hAc, ?_, ?_⟩ ⟨hAwc, ?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := (mem_avoiding _ _).1 hk
        simp [h₁, h₂, vc, wc, -Fin.natAdd_eq_addNat]
      · simp [blockMap]
      · simp [vc, vb, hbc'.symm]
      · simpa [vc, wb, -Fin.natAdd_eq_addNat] using hvw c b
      · simpa [wc, vb, -Fin.natAdd_eq_addNat] using (hvw b c).symm
      · simp [wc, wb, hbc'.symm, -Fin.natAdd_eq_addNat]
    have k₂ := ((he.symm.mul_left (topPrefix_mem_avoiding (Φ := Φ)
        (by omega : (b : ℕ) ≤ c))).mul_right
      (assoc A {vc} {wc} Φ * blockCrossing (A ∪ {vc}) {wc} {vb} (-δ) Φ))
    have hcomm : Commute (assoc A {vc} {wc} Φ) (assoc (A ∪ {vc} ∪ {wc}) {vb} {wb} Φ) := by
      refine commute_assoc_of_mem (assoc_mem_seriesInside
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
        (Or.inl le_rfl) ?_ ?_ ?_
      · simp [hAb, vb, vc, wc, hbc', hvw b c, -Fin.natAdd_eq_addNat]
      · simp [hAwb, wb, vc, wc, hwbwc, (hvw c b).symm, -Fin.natAdd_eq_addNat]
      · simpa [vb, wb, -Fin.natAdd_eq_addNat] using hvw b b
    have k₂' : TopEq (topPrefix Φ b * assoc A {vb} {wb} Φ *
        (assoc A {vc} {wc} Φ * blockCrossing (A ∪ {vc}) {wc} {vb} (-δ) Φ))
        (topPrefix Φ b * assoc A {vc} {wc} Φ *
          (assoc (A ∪ {vc} ∪ {wc}) {vb} {wb} Φ * blockCrossing (A ∪ {vc}) {wc} {vb} (-δ) Φ)) := by
      refine k₂.topEq.trans ?_
      convert TopEq.refl (R := R) (topPrefix Φ b * assoc A {vc} {wc} Φ *
        (assoc (A ∪ {vc} ∪ {wc}) {vb} {wb} Φ * blockCrossing (A ∪ {vc}) {wc} {vb} (-δ) Φ)) using 1
      simp only [mul_assoc]
      rw [← mul_assoc (assoc (A ∪ {vc} ∪ {wc}) {vb} {wb} Φ), ← hcomm.eq, mul_assoc]
    -- at the cap of `b`
    have hpre' : topPrefix Φ b * assoc A {vc} {wc} Φ ∈
        seriesInside (R := R) (avoiding vb wb) := by
      refine mul_mem (topPrefix_mem_avoiding le_rfl)
        (assoc_mem_seriesInside (fun x hx => ?_) ?_ ?_)
      · exact (mem_avoiding _ _).2 ⟨fun e => hAb (e ▸ hx), fun e => hAwb (e ▸ hx)⟩
      · simp [mem_avoiding, vc, vb, wb, hbc'.symm, hvw, -Fin.natAdd_eq_addNat]
      · simp [mem_avoiding, wc, vb, wb, hbc'.symm, (hvw b c).symm, -Fin.natAdd_eq_addNat]
    have k₃ := (capEq_step (Y := A ∪ {vc}) (b := wc) (c := vb) (w := wb) hΦ
      (hvw b c).symm hwbwc.symm (hvw b b) (by simp [hAwc, wc, vc, (hvw c c).symm,
        -Fin.natAdd_eq_addNat]) (by simp [hAb, hvbvc]) (by simp [hAwb, wb, vc, (hvw c b).symm,
        -Fin.natAdd_eq_addNat]) (δ := -δ) (by omega)).mul_left hpre'
    rw [neg_neg] at k₃
    have hset : (Finset.univ.filter fun k : Fin n => (c : ℕ) < k ∧ (k : ℕ) < (c : ℕ) + 1) = ∅ := by
      ext k; simp
    have hset' : braidBlock (Finset.univ.filter fun k : Fin n => (k : ℕ) < (c : ℕ) + 1) =
        A ∪ {vc} ∪ {vb} := by
      rw [Finset.union_assoc, Finset.union_comm {vc}, ← Finset.union_assoc, ← hIio]
      ext x
      simp only [mem_braidBlock, Finset.mem_union, Finset.mem_singleton, vc, Finset.mem_Iio,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr (by rw [Fin.ext h])
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨c, by omega, rfl⟩
    rw [hT, map_mul, map_mul, hfix, hσb, hσc, hset, hset',
      show returnBlock (∅ : Finset (Fin n)) = ∅ from rfl, Finset.union_empty]
    rw [mul_assoc (topPrefix Φ b * assoc A {vb} {wb} Φ)]
    rw [mul_assoc (topPrefix Φ b * assoc A {vc} {wc} Φ) (assoc (A ∪ {vc}) {vb} {wb} Φ)]
    exact k₁.topEq.trans (k₂'.trans k₃.topEq)
  | succ j hj ih =>
    intro hjn
    have hj' : j < n := by omega
    set k : Fin n := ⟨j, hj'⟩
    set Z := braidBlock (Finset.univ.filter fun i : Fin n => (i : ℕ) < j) ∪
      returnBlock (Finset.univ.filter fun i : Fin n => (c : ℕ) < i ∧ (i : ℕ) < j)
    set Z' := braidBlock (Finset.univ.filter fun i : Fin n => (i : ℕ) < j + 1) ∪
      returnBlock (Finset.univ.filter fun i : Fin n => (c : ℕ) < i ∧ (i : ℕ) < j + 1)
    have hkb : k ≠ b := fun e => by have := congrArg Fin.val e; simp [k] at this; omega
    have hkc : k ≠ c := fun e => by have := congrArg Fin.val e; simp [k] at this; omega
    have hA : ∀ x ∈ braidBlock (Finset.Iio b) ∪ {vb} ∪ {vc}, x ∈ braidBlock (Finset.Iio k) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton, mem_braidBlock, Finset.mem_Iio,
        Fin.lt_def, vb, vc] at hx ⊢
      rcases hx with (⟨i, hi, rfl⟩ | rfl) | rfl
      · exact ⟨i, by simp [k]; omega, rfl⟩
      · exact ⟨b, by simp [k]; omega, rfl⟩
      · exact ⟨c, by simp [k]; omega, rfl⟩
    have hcomm : Commute (blockCrossing A {vb} {vc} δ Φ) (capAssoc Φ k) := by
      refine commute_assoc_of_mem (S := braidBlock (Finset.Iio b) ∪ {vb} ∪ {vc})
        (mul_mem (mul_mem (assoc_mem_seriesInside ?_ ?_ ?_) (halfBraid_mem_seriesInside ?_ ?_ δ))
          (assoc_mem_seriesInside ?_ ?_ ?_)) (Or.inl hA) ?_ ?_ ?_
      all_goals first
        | (simp [-Fin.natAdd_eq_addNat]; done)
        | exact Finset.subset_union_left.trans Finset.subset_union_left
        | simpa [-Fin.natAdd_eq_addNat] using braidStrand_ne_returnStrand k k
    rw [topPrefix_succ Φ hj', map_mul, mul_assoc, ← hcomm.eq, ← mul_assoc]
    refine ((ih (by omega)).mul_right _).trans ?_
    have hσk : relabel (bothPerm s) (capAssoc Φ k) = capAssoc Φ k := by
      rw [relabel_capAssoc, show s k = k from Equiv.swap_apply_of_ne_of_ne hkb hkc, capAssoc]
      congr 2
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [s, Equiv.swap_apply_def, Fin.lt_def, k] at hi ⊢
        split_ifs <;> simp_all <;> omega
      · intro hi
        refine ⟨s i, ?_, by simp [s]⟩
        simp only [s, Equiv.swap_apply_def, Fin.lt_def, k] at hi ⊢
        split_ifs <;> simp_all <;> omega
    rw [hσk]
    have hpre : relabel (bothPerm s) (topPrefix Φ j) ∈
        seriesInside (R := R) (avoiding (braidStrand k) (returnStrand k)) := by
      intro i
      rw [relabel_component]
      refine strandMap_symm_mem_chordsInside _ (fun x hx => ?_)
        (topPrefix_mem_avoiding (k := k) le_rfl i)
      have e₁ : bothPerm s (braidStrand k) = braidStrand k := by
        simp [show s k = k from Equiv.swap_apply_of_ne_of_ne hkb hkc]
      have e₂ : bothPerm s (returnStrand k) = returnStrand k := by
        rw [bothPerm_returnStrand, show s k = k from Equiv.swap_apply_of_ne_of_ne hkb hkc]
      rw [← e₁, ← e₂]
      exact avoiding_image _ x hx
    have hout : ∀ {p : Fin n}, (p : ℕ) ≠ j → (returnStrand p ≠ braidStrand k ∧
        returnStrand p ≠ returnStrand k) := fun {p} hp =>
      ⟨(braidStrand_ne_returnStrand k p).symm, fun e => hp (by
        rw [Fin.natAdd_injective _ _ e])⟩
    have hZ : CapEq (braidStrand k) (returnStrand k) (blockCrossing Z' {wb} {wc} δ Φ)
        (blockCrossing Z {wb} {wc} δ Φ) := by
      have hmem : ∀ x ∈ avoiding (braidStrand k) (returnStrand k), (x ∈ Z ↔ x ∈ Z') := fun x hx =>
          by
        obtain ⟨h₁, h₂⟩ := (mem_avoiding _ _).1 hx
        simp only [Z, Z', Finset.mem_union, mem_braidBlock, mem_returnBlock, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact Or.inl ⟨i, by omega, rfl⟩
          · exact Or.inr ⟨i, by omega, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · refine Or.inl ⟨i, ?_, rfl⟩
            have : i ≠ k := fun e => h₁ (by rw [e])
            rw [Ne, Fin.ext_iff] at this
            simp only [k] at this
            omega
          · refine Or.inr ⟨i, ⟨hi.1, ?_⟩, rfl⟩
            have : i ≠ k := fun e => h₂ (by rw [e])
            rw [Ne, Fin.ext_iff] at this
            simp only [k] at this
            omega
      have h₁ : (⟨j, hj'⟩ : Fin n) = k := rfl
      refine CapEq.blockCrossing_erase Φ δ (braidStrand_ne_returnStrand k k)
          (fun x hx => (hmem x hx))
        ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      all_goals try simp only [Z, Z', Finset.mem_union, braidStrand_mem_braidBlock,
        returnStrand_mem_returnBlock, returnStrand_notMem_braidBlock,
        braidStrand_notMem_returnBlock, Finset.mem_filter, Finset.mem_univ, true_and, or_false,
        false_or, not_and, not_lt]
      all_goals try (simp only [k]; omega)
      · exact (hout (p := b) (by omega)).1
      · exact (hout (p := b) (by omega)).2
      · exact (hout (p := c) (by omega)).1
      · exact (hout (p := c) (by omega)).2
    have h := (hZ.symm.mul_left hpre).mul_right (capAssoc Φ k)
    refine h.topEq.trans ?_
    convert TopEq.refl (R := R) (relabel (bothPerm s) (topPrefix Φ j) * capAssoc Φ k *
      blockCrossing Z' {wb} {wc} δ Φ) using 1
    rw [mul_assoc, mul_assoc]
    refine congrArg _ (Commute.eq ?_).symm
    have hmemZ : capAssoc Φ k ∈ seriesInside (R := R) Z' :=
      capAssoc_mem (fun i hi => Finset.mem_union_left _ (by
        simp only [braidStrand_mem_braidBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.le_def] at hi; simp only [k] at hi; omega))
        (Finset.mem_union_right _ (by
          simp only [returnStrand_mem_returnBlock, Finset.mem_filter, Finset.mem_univ, true_and, k]
          omega))
    have hwb : wb ∉ Z' := by simp [Z', wb, -Fin.natAdd_eq_addNat]; omega
    have hwc : wc ∉ Z' := by simp [Z', wc, -Fin.natAdd_eq_addNat]
    have hwbwc : wb ≠ wc := fun e => hbc' (Fin.natAdd_injective _ _ e)
    refine ((commute_assoc_of_mem hmemZ (Or.inr (Or.inr le_rfl)) ?_ ?_ ?_).mul_right
      (commute_of_disjoint hmemZ (halfBraid_mem_seriesInside (S := {wb} ∪ {wc})
        Finset.subset_union_left Finset.subset_union_right δ) ?_)).mul_right
      (commute_assoc_of_mem hmemZ (Or.inl le_rfl) ?_ ?_ ?_)
    all_goals simp [hwb, hwc, hwbwc.symm]

/-- A crossing above a braid is carried over the caps to the return strands. -/
theorem topEq_slide :
    TopEq (topSeries Φ * blockCrossing (braidBlock (Finset.Iio b)) {braidStrand b} {braidStrand c} δ
        Φ)
      (relabel (bothPerm (Equiv.swap b c)) (topSeries Φ) *
        blockCrossing (braidBlock Finset.univ ∪ returnBlock (Finset.Ioi c))
          {returnStrand b} {returnStrand c} δ Φ) := by
  have h := topEq_slide_prefix hΦ hbc hδ n c.2 le_rfl
  rw [topPrefix_self] at h
  convert h using 4
  · simp
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
    exact ⟨fun h => ⟨h, i.2⟩, fun h => h.1⟩

omit hbc hδ in
/-- The antipode reverses a crossing. -/
theorem antipodeSeries_blockCrossing {m : ℕ} {Z : Finset (Fin m)} {x y : Fin m} (hxy : x ≠ y)
    (hx : x ∉ Z) (hy : y ∉ Z) (δ : ℤ) :
    antipodeSeries (blockCrossing Z {x} {y} δ Φ) = blockCrossing Z {y} {x} (-δ) Φ := by
  have d₁ : Disjoint ({y} : Finset (Fin m)) {x} := by simp [hxy.symm]
  rw [blockCrossing, blockCrossing, antipodeSeries_mul, antipodeSeries_mul,
      antipodeSeries_halfBraid,
    antipodeSeries_assoc hΦ (by simp [hy]) (by simp [hx]) d₁,
    antipodeSeries_assoc hΦ d₁ (by simp [hy]) (by simp [hx]), halfBraid_comm {x} {y}, mul_assoc]

omit hbc hδ in
/-- The antipode of the regroupings above is the regrouping below. -/
theorem antipodeSeries_topSeries :
    antipodeSeries (topSeries (n := n) Φ) = bottomSeries Φ := by
  rw [topSeries, bottomSeries]
  induction List.finRange n with
  | nil => simp [antipodeSeries_one]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, antipodeSeries_mul, ih, List.reverse_cons, List.map_append,
      List.prod_append, capAssoc, antipodeSeries_assoc hΦ (by simp)
          (by simp [-Fin.natAdd_eq_addNat])
        (by simpa [-Fin.natAdd_eq_addNat] using braidStrand_ne_returnStrand k k)]
    simp [cupAssoc]

omit hbc hδ in
/-- The same after moving both rows. -/
theorem antipodeSeries_relabel_topSeries (s : Equiv.Perm (Fin n)) :
    antipodeSeries (relabel (bothPerm s) (topSeries Φ)) =
      relabel (bothPerm s) (bottomSeries Φ) := by
  rw [topSeries, bottomSeries]
  induction List.finRange n with
  | nil => simp [antipodeSeries_one]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, antipodeSeries_mul, ih, List.reverse_cons,
      List.map_append, List.prod_append, map_mul, relabel_capAssoc,
      antipodeSeries_assoc hΦ (by simp) (by simp [-Fin.natAdd_eq_addNat])
        (by simpa [-Fin.natAdd_eq_addNat] using braidStrand_ne_returnStrand (s k) (s k))]
    congr 1
    rw [List.map_singleton, List.prod_singleton, cupAssoc, relabel_assoc, Finset.map_singleton,
      Finset.map_singleton]
    congr 1
    · exact congrArg _ (bothPerm_returnStrand s k).symm
    · simp
    · simp only [braidBlock, Finset.map_map]
      congr 1
      ext i
      simp

/-- A crossing below a braid is carried round the cups to the return strands. -/
theorem bottomEq_slide :
    BottomEq 1
      (blockCrossing (braidBlock (Finset.Iio b)) {braidStrand b} {braidStrand c} δ Φ *
        relabel (bothPerm (Equiv.swap b c)) (bottomSeries Φ))
      (blockCrossing (braidBlock Finset.univ ∪ returnBlock (Finset.Ioi c))
        {returnStrand b} {returnStrand c} δ Φ * bottomSeries Φ) := by
  set s := Equiv.swap b c with hs
  have hbc' : b ≠ c := fun e => by rw [e] at hbc; omega
  have hv : braidStrand b ≠ braidStrand c := fun e => hbc' (Fin.castAdd_injective _ _ e)
  have hw : returnStrand b ≠ returnStrand c := fun e => hbc' (Fin.natAdd_injective _ _ e)
  have h := (topEq_slide hΦ hbc (δ := -δ) (by omega)).antipodeSeries
  rw [antipodeSeries_mul, antipodeSeries_mul, antipodeSeries_topSeries hΦ,
    antipodeSeries_relabel_topSeries hΦ,
    antipodeSeries_blockCrossing hΦ hv (by simp) (by simp [Fin.lt_def, hbc]),
    antipodeSeries_blockCrossing hΦ hw (by simp [-Fin.natAdd_eq_addNat, Fin.lt_def, hbc])
      (by simp [-Fin.natAdd_eq_addNat]), neg_neg] at h
  have hself : bothPerm s * bothPerm s = 1 := Equiv.ext <| Fin.addCases
    (fun i => by simp [Equiv.Perm.mul_apply, s, -Fin.natAdd_eq_addNat])
    (fun i => by
      rw [Equiv.Perm.mul_apply, bothPerm_returnStrand, bothPerm_returnStrand]
      simp [s, -Fin.natAdd_eq_addNat])
  have hrel := h.relabel (bothPerm s) (π' := 1) fun k =>
    ⟨s k, by simp, bothPerm_returnStrand s k⟩
  have hfix : ∀ {i : Fin n}, i < b → s i = i := fun {i} hi =>
    Equiv.swap_apply_of_ne_of_ne hi.ne fun e => by rw [Fin.lt_def, e] at hi; omega
  have hA : (braidBlock (Finset.Iio b)).map (bothPerm s).toEmbedding =
      braidBlock (Finset.Iio b) := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_braidBlock, Finset.mem_Iio]
    constructor
    · rintro ⟨-, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by rw [bothPerm_braidStrand, hfix hi]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, by rw [bothPerm_braidStrand, hfix hi]⟩
  have hfix' : ∀ {i : Fin n}, c < i → s i = i := fun {i} hi =>
    Equiv.swap_apply_of_ne_of_ne (fun e => by rw [Fin.lt_def, e] at hi; omega) hi.ne'
  have hZ : (braidBlock Finset.univ ∪ returnBlock (Finset.Ioi c)).map (bothPerm s).toEmbedding =
      braidBlock Finset.univ ∪ returnBlock (Finset.Ioi c) := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_union, mem_braidBlock,
      mem_returnBlock, Finset.mem_Ioi, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, ⟨i, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
      · exact Or.inl ⟨s i, (bothPerm_braidStrand s i).symm⟩
      · exact Or.inr ⟨i, hi, by rw [bothPerm_returnStrand, hfix' hi]⟩
    · rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨_, Or.inl ⟨s i, rfl⟩, by rw [bothPerm_braidStrand]; simp [s]⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [bothPerm_returnStrand, hfix' hi]⟩
  have hcr : ∀ (X : Finset (Fin (n + n))) (x y : Fin (n + n)),
      relabel (bothPerm s) (blockCrossing X {x} {y} δ Φ) = blockCrossing
          (X.map (bothPerm s).toEmbedding)
        {bothPerm s x} {bothPerm s y} δ Φ := fun X x y => by
    simp [blockCrossing, relabel_assoc, relabel_halfBraid]
  rw [map_mul, map_mul, hcr, hcr, hA, hZ, relabel_relabel, hself, bothPerm_braidStrand,
    bothPerm_braidStrand, bothPerm_returnStrand, bothPerm_returnStrand] at hrel
  simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] at hrel
  convert hrel using 2
  rw [relabel, HorizontalChordAlgebra.strandMapSeries]
  refine GradedCompletion.ext fun k => ?_
  rw [component_map]
  refine (AlgHom.congr_fun (HorizontalChordAlgebra.algHom_ext (g := AlgHom.id R _) fun i j => ?_)
    (component k (bottomSeries Φ))).symm
  exact strandMap_symm_chord 1 i j

/-- A crossing is carried round a closed braid: above it and below it give the same, up to
renumbering. -/
theorem sideEq_conjugation {x : gradedCompletion (degree R (n + n))}
    (hx : x ∈ seriesInside (R := R) (braidBlock Finset.univ)) (π : Equiv.Perm (Fin n)) :
    SideEq (Equiv.swap b c * π)
      (topSeries Φ *
        blockCrossing (braidBlock (Finset.Iio b)) {braidStrand b} {braidStrand c} δ Φ *
          relabel (besidePerm (Equiv.swap b c)) x *
            relabel (besidePerm (Equiv.swap b c * π)) (bottomSeries Φ))
      (relabel (bothPerm (Equiv.swap b c)) (topSeries Φ *
        (x * relabel (besidePerm π)
          (blockCrossing (braidBlock (Finset.Iio b)) {braidStrand b} {braidStrand c} δ Φ)) *
            relabel (besidePerm (π * Equiv.swap b c)) (bottomSeries Φ))) := by
  set s := Equiv.swap b c with hs
  set g := blockCrossing (braidBlock (Finset.Iio b)) {braidStrand b} {braidStrand c} δ Φ
  set Z := braidBlock Finset.univ ∪ returnBlock (Finset.Ioi c)
  set g' := blockCrossing Z {returnStrand b} {returnStrand c} δ Φ
  set π' := besidePerm (s * π)
  have hbc' : b ≠ c := fun e => by rw [e] at hbc; omega
  have hw : returnStrand b ≠ returnStrand c := fun e => hbc' (Fin.natAdd_injective _ _ e)
  -- series on the braid strands see only what a permutation does to them
  have hcongr : ∀ (σ τ : Equiv.Perm (Fin (n + n))) {y : gradedCompletion (degree R (n + n))},
      y ∈ seriesInside (R := R) (braidBlock Finset.univ) →
      (∀ i, σ (braidStrand i) = τ (braidStrand i)) → relabel σ y = relabel τ y := by
    intro σ τ y hy hστ
    refine GradedCompletion.ext fun k => ?_
    rw [relabel_component, relabel_component]
    have hk := hy k
    generalize component k y = u at hk ⊢
    induction hk using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, hi, j, hj, rfl⟩ := hu
      obtain ⟨i, -, rfl⟩ := mem_braidBlock.1 hi
      obtain ⟨j, -, rfl⟩ := mem_braidBlock.1 hj
      rw [strandMap_symm_chord, strandMap_symm_chord, hστ, hστ]
    | algebraMap r => simp
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | mul u v _ _ hu hv => rw [map_mul, map_mul, hu, hv]
  have hgmem : g ∈ seriesInside (R := R) (braidBlock Finset.univ) := by
    refine mul_mem (mul_mem (assoc_mem_seriesInside ?_ ?_ ?_)
      (halfBraid_mem_seriesInside ?_ ?_ δ)) (assoc_mem_seriesInside ?_ ?_ ?_)
    all_goals first
      | simp
      | exact Finset.map_subset_map.2 (Finset.subset_univ _)
  have hxs : relabel (besidePerm s) x ∈ seriesInside (R := R) Z := fun k => by
    rw [relabel_component]
    refine strandMap_symm_mem_chordsInside _ (fun y hy => ?_) (hx k)
    obtain ⟨i, -, rfl⟩ := mem_braidBlock.1 hy
    simp [Z]
  have hgx : Commute g' (relabel (besidePerm s) x) := by
    refine Commute.symm (((commute_assoc_of_mem hxs (Or.inr (Or.inr le_rfl)) ?_ ?_ ?_).mul_right
      (commute_of_disjoint hxs (halfBraid_mem_seriesInside
        (S := {returnStrand b} ∪ {returnStrand c})
        Finset.subset_union_left Finset.subset_union_right δ) ?_)).mul_right
      (commute_assoc_of_mem hxs (Or.inl le_rfl) ?_ ?_ ?_))
    all_goals simp [Z, hw.symm, -Fin.natAdd_eq_addNat, Fin.lt_def, hbc]
  -- the caps
  have htop := ((topEq_slide hΦ hbc hδ).mul_right (relabel (besidePerm s) x *
    relabel π' (bottomSeries Φ))).sideEq (π := s * π)
  -- the cups, seen through the permutation of the braid
  have hbot := (((bottomEq_slide hΦ hbc hδ).relabel π' (π' := s * π) fun k =>
    ⟨k, by simp [π'], besidePerm_returnStrand _ k⟩).mul_left
      (relabel (bothPerm s) (topSeries Φ) * relabel (besidePerm s) x)).sideEq
  have hg' : relabel π' g' = g' := by
    have hZ : Z.map π'.toEmbedding = Z := by
      ext y
      simp only [Z, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_union, mem_braidBlock,
        mem_returnBlock, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, ⟨i, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
        · exact Or.inl ⟨(s * π) i, (besidePerm_braidStrand _ i).symm⟩
        · exact Or.inr ⟨i, hi, (besidePerm_returnStrand _ i).symm⟩
      · rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨_, Or.inl ⟨(s * π).symm i, rfl⟩, by
            rw [besidePerm_braidStrand, Equiv.apply_symm_apply]⟩
        · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, besidePerm_returnStrand _ i⟩
    simp [g', blockCrossing, relabel_assoc, relabel_halfBraid, hZ, π', besidePerm_returnStrand,
      -Fin.natAdd_eq_addNat]
  rw [map_mul, map_mul, hg'] at hbot
  have e₁ : relabel (bothPerm s) x = relabel (besidePerm s) x :=
    hcongr _ _ hx fun i => by simp
  have e₂ : relabel (bothPerm s) (relabel (besidePerm π) g) = relabel π' g := by
    rw [relabel_relabel]
    exact hcongr _ _ hgmem fun i => by simp [π', Equiv.Perm.mul_apply]
  have e₃ : bothPerm s * besidePerm (π * s) = π' * bothPerm s := Equiv.ext <| Fin.addCases
    (fun i => by simp [π', Equiv.Perm.mul_apply])
    (fun i => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, besidePerm_returnStrand,
        bothPerm_returnStrand, besidePerm_returnStrand])
  rw [map_mul, map_mul, map_mul, e₁, e₂, relabel_relabel, e₃, ← relabel_relabel]
  convert htop.trans (by
    convert hbot.symm using 1
    · rw [mul_assoc, mul_assoc, ← mul_assoc g', hgx.eq, mul_assoc]) using 1
  · simp only [mul_assoc]
    rfl
  · simp only [mul_assoc]
    rfl

end Canon.FiniteType.StrandBlocks

end
