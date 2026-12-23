import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.VertFrame
import Canon.Lemmas.Subfactor.Chirality.Pairing

/-!
# Frames with equal cells give isomorphic λ-lattices

If two λ-lattices of one modulus have frames of their first two rows along the same graphs, and
the vertical frames have equal cells and the same first step, then the pairs of strands of the
row `1` are pairs of strands of the row `0`, and the pairs of strands are an isomorphism.

## Main results

* `SmallIndexSubfactors.pairSpan_one_le`: the pairs of the row `1` are pairs of the row `0`.
* `SmallIndexSubfactors.isomorphic_of_cell_eq`: the λ-lattices are isomorphic.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {G H : GradedShape} {V : VertShape G H}
  {F : RowFrame L 0 G} {E : RowFrame L 1 H} {F' : RowFrame L' 0 G} {E' : RowFrame L' 1 H}

/-- With equal cells and the same first step, a strand of the row `1` continued by a vertical edge
is a combination of strands of the row `0`. -/
theorem IsStrand.mul_vert_mem (U : VertFrame F E V) (U' : VertFrame F' E' V)
    (hcell : ∀ a b c d, U.cell a b c d = U'.cell a b c d)
    (hbase : ∀ a, V.vadj a H.base → G.adj G.base a ∧ ∃ t : ℂ,
      U.vert a H.base 0 = t • F.hop G.base a 0 ∧ U'.vert a H.base 0 = t • F'.hop G.base a 0)
    {c : H.V} {j : ℕ} {z : 𝔄 × 𝔅} (hz : IsStrand E E' c j z) :
    ∀ a, V.vadj a c →
      z * (U.vert a c j, U'.vert a c j) ∈ strandSpan F F' a (j + 1) := by
  induction hz with
  | base =>
    intro a ha
    obtain ⟨hadj, t, h, h'⟩ := hbase a ha
    rw [one_mul, h, h', ← Prod.smul_mk]
    refine Submodule.smul_mem _ t ?_
    rw [← one_mul (F.hop G.base a 0, F'.hop G.base a 0)]
    exact mul_hop_mem_strandSpan hadj (Submodule.subset_span IsStrand.base)
  | @step c d j z hz hcd ih =>
    intro b hbd
    have hc := hz.at_level
    have hk : z * (E.hop c d j, E'.hop c d j) * (U.vert b d (j + 1), U'.vert b d (j + 1)) =
        ∑ a, (if V.vadj a c ∧ G.adj a b then U.cell a b c d •
          (z * (U.vert a c j, U'.vert a c j) * (F.hop a b (j + 1), F'.hop a b (j + 1)))
        else 0) := by
      rw [mul_assoc z (E.hop c d j, E'.hop c d j),
        show (E.hop c d j, E'.hop c d j) * (U.vert b d (j + 1), U'.vert b d (j + 1)) =
          (E.hop c d j * U.vert b d (j + 1), E'.hop c d j * U'.vert b d (j + 1)) from rfl,
        U.hop_mul_vert_eq_sum hc hcd hbd,
        U'.hop_mul_vert_eq_sum hc hcd hbd, prod_mk_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · have hs : V.IsSquare a b c d := ⟨h.2, hcd, h.1, hbd⟩
        rw [U.cellAt_eq_cell hs hc, U'.cellAt_eq_cell hs hc, ← hcell]
        ext <;> simp [mul_assoc]
      · exact mul_zero z
    rw [hk]
    refine sum_mem fun a _ => ?_
    split_ifs with h
    · exact Submodule.smul_mem _ _ (mul_hop_mem_strandSpan h.2 (ih a h.1))
    · exact zero_mem _

/-- With equal cells and the same first step, the pairs of the row `1` are pairs of the row
`0`. -/
theorem pairSpan_one_le (U : VertFrame F E V) (U' : VertFrame F' E' V)
    (hcell : ∀ a b c d, U.cell a b c d = U'.cell a b c d)
    (hbase : ∀ a, V.vadj a H.base → G.adj G.base a ∧ ∃ t : ℂ,
      U.vert a H.base 0 = t • F.hop G.base a 0 ∧ U'.vert a H.base 0 = t • F'.hop G.base a 0)
    (j : ℕ) : pairSpan E E' j ≤ pairSpan F F' (j + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, s, t, hs, ht, rfl⟩
  have hc := hs.at_level
  have hp : s * star t = ∑ a, (if V.vadj a c then
      s * (U.vert a c j, U'.vert a c j) * star (t * (U.vert a c j, U'.vert a c j)) else 0) := by
    conv_lhs => rw [← hs.mul_proj]
    rw [← U.sum_vert c j hc, ← U'.sum_vert c j hc, prod_mk_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · ext <;> simp [mul_assoc]
    · ext <;> simp
  rw [SetLike.mem_coe, hp]
  refine sum_mem fun a _ => ?_
  split_ifs with ha
  · exact mul_star_mem_pairSpan (hs.mul_vert_mem U U' hcell hbase a ha)
      (ht.mul_vert_mem U U' hcell hbase a ha)
  · exact zero_mem _

/-- The star-algebra of all pairs of strands of two frames of the row `0`. -/
def pairAlgebra (F : RowFrame L 0 G) (F' : RowFrame L' 0 G) : StarSubalgebra ℂ (𝔄 × 𝔅) where
  carrier := {z | ∃ j, z ∈ pairSpan F F' j}
  mul_mem' := fun ⟨j, hj⟩ ⟨k, hk⟩ => ⟨max j k,
    mul_mem_pairSpan (pairSpan_mono (le_max_left j k) hj) (pairSpan_mono (le_max_right j k) hk)⟩
  add_mem' := fun ⟨j, hj⟩ ⟨k, hk⟩ => ⟨max j k,
    add_mem (pairSpan_mono (le_max_left j k) hj) (pairSpan_mono (le_max_right j k) hk)⟩
  algebraMap_mem' := fun c => ⟨0, by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c one_mem_pairSpan_zero⟩
  star_mem' := fun ⟨j, hj⟩ => ⟨j, star_mem_pairSpan hj⟩

/-- **Frames with equal cells give isomorphic λ-lattices.** -/
theorem isomorphic_of_cell_eq (hd : L.modulus = L'.modulus) (U : VertFrame F E V)
    (U' : VertFrame F' E' V) (hcell : ∀ a b c d, U.cell a b c d = U'.cell a b c d)
    (hbase : ∀ a, V.vadj a H.base → G.adj G.base a ∧ ∃ t : ℂ,
      U.vert a H.base 0 = t • F.hop G.base a 0 ∧ U'.vert a H.base 0 = t • F'.hop G.base a 0) :
    L.Isomorphic L' := by
  have htr : ∀ z ∈ pairAlgebra F F', L.tr z.1 = L'.tr z.2 :=
    fun z ⟨_, hz⟩ => tr_eq_of_mem_pairSpan hd hz
  have hrow0 : ∀ m, ∀ z ∈ pairAlgebra F F', z.1 ∈ L.alg 0 m ↔ z.2 ∈ L'.alg 0 m := by
    intro m z hz
    constructor <;> intro h
    · obtain ⟨w, hw, hwz⟩ := exists_fst_pairSpan (F := F) (F' := F') (j := m)
        (by rwa [Nat.zero_add])
      rw [← snd_eq_of_fst_eq htr ⟨m, hw⟩ hz hwz]
      exact Nat.zero_add m ▸ (mem_of_mem_pairSpan hw).2
    · obtain ⟨w, hw, hwz⟩ := exists_snd_pairSpan (F := F) (F' := F') (j := m)
        (by rwa [Nat.zero_add])
      rw [← fst_eq_of_snd_eq htr ⟨m, hw⟩ hz hwz]
      exact Nat.zero_add m ▸ (mem_of_mem_pairSpan hw).1
  have hrow1 : ∀ k, ∀ z ∈ pairAlgebra F F', z.1 ∈ L.alg 1 (1 + k) ↔ z.2 ∈ L'.alg 1 (1 + k) := by
    intro k z hz
    constructor <;> intro h
    · obtain ⟨w, hw, hwz⟩ := exists_fst_pairSpan (F := E) (F' := E') h
      rw [← snd_eq_of_fst_eq htr ⟨k + 1, pairSpan_one_le U U' hcell hbase k hw⟩ hz hwz]
      exact (mem_of_mem_pairSpan hw).2
    · obtain ⟨w, hw, hwz⟩ := exists_snd_pairSpan (F := E) (F' := E') h
      rw [← fst_eq_of_snd_eq htr ⟨k + 1, pairSpan_one_le U U' hcell hbase k hw⟩ hz hwz]
      exact (mem_of_mem_pairSpan hw).1
  refine isomorphic_of_pairing (pairAlgebra F F') htr (fun a => ?_) (fun b => ?_)
    (fun j hj => ⟨j - 1 + 2, ?_⟩) fun i hi m z hz => ?_
  · obtain ⟨n, hn⟩ := L.exists_mem_alg a
    obtain ⟨z, hz, hza⟩ := exists_fst_pairSpan (F := F) (F' := F') (j := n)
      (by rwa [Nat.zero_add])
    exact ⟨z, ⟨n, hz⟩, hza⟩
  · obtain ⟨n, hn⟩ := L'.exists_mem_alg b
    obtain ⟨z, hz, hzb⟩ := exists_snd_pairSpan (F := F) (F' := F') (j := n)
      (by rwa [Nat.zero_add])
    exact ⟨z, ⟨n, hz⟩, hzb⟩
  · have h := e_mem_pairSpan (F := F) (F' := F') hd (j - 1)
    rwa [show 0 + (j - 1) + 1 = j by omega] at h
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · exact hrow0 m z hz
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [L.alg_eq_bot 1 0 (by omega), ← L.alg_eq_bot 0 0 le_rfl, L'.alg_eq_bot 1 0 (by omega),
          ← L'.alg_eq_bot 0 0 le_rfl]
        exact hrow0 0 z hz
      · obtain ⟨k, rfl⟩ : ∃ k, m = 1 + k := ⟨m - 1, by omega⟩
        exact hrow1 k z hz

end SmallIndexSubfactors

end
