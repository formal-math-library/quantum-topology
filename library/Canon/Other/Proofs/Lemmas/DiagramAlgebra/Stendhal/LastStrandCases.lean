import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CycleDegree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandDimension

/-!
# A last black and a last red strand

The placements that add a black or a red strand at the right end, and the degrees of their cycle
words and relations.

## Main statements

* `Canon.Stendhal.addsLastStrandLeft`, `Canon.Stendhal.addsLastStrandLastRed`: the placements.
* `Canon.Stendhal.AddsLastStrand.exists_split`: the strand that a cycle word takes to the end.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open scoped Classical
open StendhalAlgebra (e x tau)
open IsCrossingFamily (cycleProd)
open QuantumGroup.HighestWeightTensor (strandWeight)

variable {I : Type u}

/-- A black strand added at the right end. -/
def addsLastStrandLeft {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (j : I) :
    AddsLastStrand (Placement.left (m := 0) ν (Finsupp.single j 1) lam) (some j) where
  context := Triple.ofSeq ⟨[j], by simp⟩
  eq_context c := by
    obtain ⟨t, rfl⟩ := Triple.ofSeq_bijective.2 c
    refine congrArg _ (KLR.Seq.ext ?_)
    have := t.2
    simpa using this
  offset := rfl
  post := rfl
  size_eq := by simp [KLR.size, map_add]; omega
  exists_place z l hz := by
    have h2 := z.2
    rw [hz, map_add, Multiset.map_add, ← Multiset.coe_add, Finsupp.toMultiset_single,
      one_nsmul, Multiset.map_singleton] at h2
    refine ⟨⟨l, ?_⟩, Triple.ext hz.symm⟩
    refine add_right_cancel (b := ({some j} : Multiset (Option I))) ?_
    rw [← Multiset.coe_singleton, h2, Multiset.coe_singleton]
    abel_nf

/-- A red strand added at the right end. -/
def addsLastStrandLastRed {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ) :
    AddsLastStrand (Placement.lastRed ν lam) none :=
  { context := ⟨⟩
    eq_context := fun _ => rfl
    offset := rfl
    post := rfl
    size_eq := rfl
    exists_place := fun z l hz => by
      refine ⟨⟨l, ?_⟩, Triple.ext hz.symm⟩
      have h2 := z.2
      rw [hz, ← Multiset.coe_add, Multiset.replicate_succ, ← Multiset.singleton_add,
        ← Multiset.coe_singleton, add_left_comm] at h2
      refine add_right_cancel (b := (([none] : List (Option I)) : Multiset (Option I))) ?_
      rw [h2]
      abel }

namespace AddsLastStrand

variable {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p)

include h

/-- The strand that a cycle word takes to the end, and the strands left over. -/
lemma exists_split (z : Triple N L) (d : h.lengths z) : ∃ A B, z.1 = A ++ p :: B ∧
    A.length + d = KLR.size ν + m ∧ B.length = d ∧ (h.inner z d).1 = A ++ B ∧
      (p = none → none ∉ B) := by
  obtain ⟨A, B, s, hz, hA, hB, hc, hx⟩ :=
    exists_split_cycleTriple h.size_eq (h.le_of_mem_lengths d) z
  have hd := (Finset.mem_filter.1 d.2).2
  have hs : s = p := by
    have := hd.2
    rw [hc, List.getLast?_append] at this
    simpa using this
  subst hs
  refine ⟨A, B, hz, hA, hB, List.append_left_injective [s] ?_, fun hp hB' =>
    hd.1 (hx.2 ⟨hp, hB'⟩)⟩
  show (h.inner z d).1 ++ [s] = A ++ B ++ [s]
  rw [← h.extend_val, h.extend_inner, hc]

/-- The position of the strand, and the strands left over. -/
lemma getElem?_position (z : Triple N L) (d : h.lengths z) :
    z.1[KLR.size ν + m - d]? = some p ∧
      (h.inner z d).1 = z.1.eraseIdx (KLR.size ν + m - d) := by
  obtain ⟨A, B, hz, hA, -, hin, -⟩ := h.exists_split z d
  rw [show KLR.size ν + m - d = A.length by omega, hin, hz,
    List.eraseIdx_append_of_length_le le_rfl]
  simp

/-- Every position of the strand `p` gives a cycle word, if it is black. -/
lemma sub_mem_lengths (hp : p ≠ none) (z : Triple N L) {a : ℕ} (ha : z.1[a]? = some p) :
    a ≤ KLR.size ν + m ∧ KLR.size ν + m - a ∈ h.lengths z := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 ha
  have hle : a ≤ KLR.size ν + m := by
    have := z.length_eq
    have := h.size_eq
    omega
  refine ⟨hle, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
  obtain ⟨A, B, s, hz, hA, hB, hc, hx⟩ :=
    exists_split_cycleTriple h.size_eq (Nat.sub_le (KLR.size ν + m) a) z
  have hs : s = p := by
    rw [hz, show a = A.length by omega] at ha
    simpa using ha
  subst hs
  exact ⟨fun hc' => hp (hx.1 hc').1, by rw [hc, List.getLast?_append]; rfl⟩

variable {k : Type v} [Field k] {D : CartanDatum I} {P : KLRParameters D k}

/-- The degree of a dot on the new black strand. -/
lemma x_mul_e_extend_mem {j : I} (hp : p = some j) (w : Triple ν m) :
    x P Λ N (KLR.size ν + m) * e P Λ (h.extend w) ∈
      StendhalAlgebra.degreePiece P Λ N (2 * D.d j) := by
  have hd : dotDegree D (h.extend w).1 (KLR.size ν + m) = 2 * D.d j := by
    simp [dotDegree, h.extend_val, hp]
  rw [← hd]
  exact Submodule.subset_span (HasDegree.x _ _)

/-- A black last strand has degrees given by weights. -/
def blackDegrees {j : I} (hp : p = some j) (z : Triple N L) : h.Degrees P z where
  dot := 2 * D.d j
  cycle d := D.d j * (strandWeight D Λ (z.1.eraseIdx (KLR.size ν + m - d)) j -
    strandWeight D Λ (z.1.take (KLR.size ν + m - d)) j)
  rel d := D.d j * (strandWeight D Λ (z.1.eraseIdx (KLR.size ν + m - d)) j +
    strandWeight D Λ (z.1.take (KLR.size ν + m - d)) j)
  x_mem := h.x_mul_e_extend_mem hp
  cycle_mem d := by
    obtain ⟨A, B, hz, hA, hB, hin, -⟩ := h.exists_split z d
    rw [show KLR.size ν + m - d = A.length by omega]
    have := cycleProd_mul_e_mem_degreePiece (P := P) (lam := Λ) j B A [] z (by simp [hz, hp])
    rw [show A.length + B.length = KLR.size ν + m by omega, hB] at this
    rw [hz, List.take_left, List.eraseIdx_append_of_length_le le_rfl]
    simpa using this
  rel_mem _ d := by
    obtain ⟨A, B, hz, hA, hB, -, -⟩ := h.exists_split z d
    rw [show KLR.size ν + m - d = A.length by omega, hz, List.take_left,
      List.eraseIdx_append_of_length_le le_rfl, relation,
      show KLR.size ν + m - d = A.length by omega]
    simp only [Nat.sub_self, List.eraseIdx_cons_zero]
    obtain ⟨z', hz', he⟩ := exists_firstCycle_mul_e P Λ (n := KLR.size ν + m)
      (d := A.length) (by omega) z A B p hz rfl
    have h1 := cycleProd_mul_e_mem_degreePiece (P := P) (lam := Λ) j (A ++ B) [] [] z'
      (by simp [hz', hp])
    rw [show ([] : List (Option I)).length + (A ++ B).length = KLR.size ν + m by simp; omega,
      show (A ++ B).length = KLR.size ν + m by simp; omega,
      QuantumGroup.HighestWeightTensor.strandWeight_nil, sub_zero, List.nil_append] at h1
    have h2 := firstCycle_mul_e_mem_degreePiece (P := P) (lam := Λ) j (n := KLR.size ν + m) A B z
      (by simp [hz, hp]) (by omega)
    have h3 := SetLike.GradedMul.mul_mem h1 h2
    rw [← mul_add] at h3
    convert h3 using 1
    rw [mul_assoc, he, mul_assoc _ (e P Λ z'), ← mul_assoc (e P Λ z'), StendhalAlgebra.e_mul_self]

/-- A red last strand has degrees given by its label. -/
def redDegrees (hp : p = none) (z : Triple N L) (c : ℤ)
    (hc : ∀ d : h.lengths z, cycleProd (tau P Λ N) (KLR.size ν + m) d * e P Λ z ∈
      StendhalAlgebra.degreePiece P Λ N c) : h.Degrees P z where
  dot := 0
  cycle _ := c
  rel _ := 0
  x_mem w := by
    rw [StendhalAlgebra.x_red P Λ (l₂ := []) (by rw [h.extend_val, hp]) w.length_eq.symm]
    exact zero_mem _
  cycle_mem := hc
  rel_mem h' := absurd hp h'

end AddsLastStrand

end Canon.Stendhal

end
