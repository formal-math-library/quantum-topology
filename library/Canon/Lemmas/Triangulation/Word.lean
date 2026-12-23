import Canon.Lemmas.Complexity.NatListCode
import Canon.Triangulation.Code
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card

/-!
# The word of a triangulation

The word that writes a triangulation records exactly the number of its vertices and its simplices,
and its length and the number of tetrahedra bound each other.

## Main results

* `TriangulationB.code_eq_iff`;
* `TriangulationB.length_code_le_of_tetrahedra`;
* `TriangulationB.ncard_tetrahedra_le_length_code`.
-/

open Computability

/-- The word of numbers below `2 ^ e` has at most `e + 1` letters for each number. -/
theorem Complexity.length_natListCode_le_of_lt {l : List ℕ} {e : ℕ} (he : 0 < e)
    (h : ∀ a ∈ l, a < 2 ^ e) : (natListCode l).length ≤ l.length * (e + 1) := by
  induction l with
  | nil => simp [natListCode]
  | cons a l ih =>
    have ha : (binaryNat a).length ≤ e := by
      unfold binaryNat
      split_ifs
      · exact he
      · rw [List.length_reverse, List.length_map, Nat.size_eq_bits_len]
        exact Nat.size_le.2 (h a List.mem_cons_self)
    have hl := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have e : natListCode (a :: l) = binaryNat a ++ [Γ'.comma] ++ natListCode l := rfl
    rw [e, List.length_append, List.length_append, List.length_singleton, List.length_cons,
      Nat.succ_mul]
    omega

namespace TriangulationB

/-- The increasing list of the numbers of a set of vertices. -/
theorem sort_map_val {n : ℕ} (s : Finset (Fin n)) :
    s.sort.map Fin.val = (s.map Fin.valEmbedding).sort :=
  Finset.map_sort Fin.valEmbedding s _ _ fun _ _ _ _ => Iff.rfl

/-- The lists of a family of sets of vertices are those of its members. -/
theorem mem_faceLists {n : ℕ} {F : Set (Finset (Fin n))} {l : List ℕ} :
    l ∈ faceLists F ↔ ∃ s ∈ (fun t => t.map Fin.valEmbedding) '' F, s.sort = l := by
  simp [faceLists, sort_map_val]

/-- Lists that are written one after the other, each after its length, can be read back. -/
theorem flatMap_length_cons_inj : ∀ {L L' : List (List ℕ)},
    (L.flatMap fun l => l.length :: l) = L'.flatMap (fun l => l.length :: l) → L = L'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: L, l' :: L', h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.cons_append, List.cons_append,
      List.cons.injEq] at h
    obtain ⟨rfl, e⟩ := List.append_inj h.2 h.1
    rw [flatMap_length_cons_inj e]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The word determines the complex.** Two triangulations are written by the same word if and only
if they have the same number of vertices and the same simplices. -/
theorem code_eq_iff {T : TriangulationB X} {T' : TriangulationB Y} :
    T.code = T'.code ↔ T.numVertices = T'.numVertices ∧
      (fun s => s.map Fin.valEmbedding) '' T.faces =
        (fun s => s.map Fin.valEmbedding) '' T'.faces := by
  rw [code, code, Complexity.natListCode_inj, codeList, codeList, List.cons.injEq]
  refine and_congr_right fun _ => ⟨fun h => Set.ext fun s => ?_, fun h => ?_⟩
  · have key : ∀ {n : ℕ} (F : Set (Finset (Fin n))),
        s ∈ (fun t => t.map Fin.valEmbedding) '' F ↔ s.sort ∈ faceLists F := fun F => by
      refine ⟨fun hs => mem_faceLists.2 ⟨s, hs, rfl⟩, fun hs => ?_⟩
      obtain ⟨t, ht, e⟩ := mem_faceLists.1 hs
      rwa [← Finset.sort_toFinset s (· ≤ ·), ← e, Finset.sort_toFinset]
    rw [key, key, flatMap_length_cons_inj h]
  · suffices faceLists T.faces = faceLists T'.faces by rw [this]
    rw [faceLists, faceLists]
    congr 1
    ext1 l
    rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·)]
    exact mem_faceLists.trans (h ▸ mem_faceLists.symm)

/-- **The length of the word.** If every simplex is a face of one of `t` tetrahedra, the word has at
most `(1 + 80 t) (log₂ (4 t) + 2)` letters. -/
theorem length_code_le_of_tetrahedra {T : TriangulationB X}
    (hT : ∀ s ∈ T.faces, ∃ τ ∈ T.faces, s ⊆ τ ∧ τ.card = 4) :
    T.code.length ≤ (1 + 80 * {τ ∈ T.faces | τ.card = 4}.ncard) *
      (Nat.log 2 (4 * {τ ∈ T.faces | τ.card = 4}.ncard) + 2) := by
  classical
  let A : Finset (Finset (Fin T.numVertices)) := (Set.toFinite {τ ∈ T.faces | τ.card = 4}).toFinset
  have hA : ∀ τ ∈ A, τ.card = 4 := fun τ h => ((Set.Finite.mem_toFinset _).1 h).2
  have hmem : ∀ s ∈ T.faces, ∃ τ ∈ A, s ⊆ τ := fun s hs => by
    obtain ⟨τ, h, hsτ, h4⟩ := hT s hs
    exact ⟨τ, (Set.Finite.mem_toFinset _).2 ⟨h, h4⟩, hsτ⟩
  rw [Set.ncard_eq_toFinset_card {τ ∈ T.faces | τ.card = 4} (Set.toFinite _)]
  change _ ≤ (1 + 80 * A.card) * (Nat.log 2 (4 * A.card) + 2)
  have hn : T.numVertices ≤ 4 * A.card := by
    rw [mul_comm]
    refine le_trans ?_ (Finset.card_biUnion_le_card_mul A id 4 fun τ h => (hA τ h).le)
    refine (Finset.card_univ.trans (Fintype.card_fin _)).symm.le.trans
      (Finset.card_le_card fun v _ => ?_)
    obtain ⟨τ, h, hv⟩ := hmem {v} (T.singleton_mem v)
    exact Finset.mem_biUnion.2 ⟨τ, h, hv (Finset.mem_singleton_self v)⟩
  have hl : (faceLists T.faces).length ≤ A.card * 16 := by
    rw [faceLists, Finset.length_sort]
    refine Finset.card_image_le.trans (le_trans (Finset.card_le_card fun s hs => ?_)
      (Finset.card_biUnion_le_card_mul A Finset.powerset 16 fun τ h => by
        simp [Finset.card_powerset, hA τ h]))
    obtain ⟨τ, h, hsτ⟩ := hmem s ((Set.Finite.mem_toFinset _).1 hs)
    exact Finset.mem_biUnion.2 ⟨τ, h, Finset.mem_powerset.2 hsτ⟩
  have hface : ∀ l ∈ faceLists T.faces, l.length ≤ 4 ∧ l.length ≤ T.numVertices ∧
      ∀ a ∈ l, a < T.numVertices := fun l hl => by
    obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := mem_faceLists.1 hl
    obtain ⟨τ, h, hsτ⟩ := hmem s hs
    rw [Finset.length_sort, Finset.card_map]
    refine ⟨(Finset.card_le_card hsτ).trans (hA τ h).le, ?_, fun a ha => ?_⟩
    · simpa using s.card_le_univ
    · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 ((Finset.mem_sort _).1 ha)
      exact v.2
  have hlen : T.codeList.length ≤ 1 + 80 * A.card := by
    have h := List.sum_le_card_nsmul ((faceLists T.faces).map fun l => l.length + 1) 5
      fun a ha => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
        exact Nat.succ_le_succ (hface l hl).1
    rw [List.length_map, smul_eq_mul] at h
    rw [codeList, List.length_cons, List.length_flatMap]
    simp only [List.length_cons]
    omega
  refine (Complexity.length_natListCode_le_of_lt (Nat.succ_pos (Nat.log 2 (4 * A.card)))
    fun a ha => ?_).trans (Nat.mul_le_mul_right _ hlen)
  refine lt_of_le_of_lt (le_trans ?_ hn) (Nat.lt_pow_succ_log_self one_lt_two _)
  rcases List.mem_cons.1 ha with rfl | ha
  · exact le_rfl
  · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.1 ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (hface l hl).2.1
    · exact ((hface l hl).2.2 a ha).le

/-- **The word is at least as long as the triangulation is large**: it has at least as many letters
as there are tetrahedra. -/
theorem ncard_tetrahedra_le_length_code (T : TriangulationB X) :
    {τ ∈ T.faces | τ.card = 4}.ncard ≤ T.code.length := by
  have hn : ∀ l : List ℕ, l.length ≤ (Complexity.natListCode l).length := fun l => by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      have e : Complexity.natListCode (a :: l) =
        Complexity.binaryNat a ++ [Γ'.comma] ++ Complexity.natListCode l := rfl
      rw [e, List.length_append, List.length_append, List.length_singleton, List.length_cons]
      omega
  have hf : (faceLists T.faces).length = T.faces.ncard := by
    rw [faceLists, Finset.length_sort, Set.ncard_eq_toFinset_card _ (Set.toFinite T.faces)]
    exact Finset.card_image_of_injective _ fun s t h => Finset.map_injective Fin.valEmbedding <| by
      rw [← Finset.sort_toFinset (s.map _) (· ≤ ·), ← sort_map_val, h, sort_map_val,
        Finset.sort_toFinset]
  refine (Set.ncard_le_ncard (fun τ h => h.1) (Set.toFinite T.faces)).trans
    (hf.symm.le.trans (le_trans ?_ (hn T.codeList)))
  rw [codeList, List.length_cons, List.length_flatMap]
  refine Nat.le_succ_of_le ?_
  have h := List.card_nsmul_le_sum ((faceLists T.faces).map fun l => (l.length :: l).length) 1
    fun a ha => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact Nat.succ_pos _
  rwa [List.length_map, smul_eq_mul, mul_one] at h

end TriangulationB
