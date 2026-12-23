import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RowDeterminant

/-!
# Bases of homology from lists of rows

A complex of length three has the classes of given cycles as bases of its homology as soon as,
in each degree, the boundaries of chosen lifts, the cycles and the lifts below form a list with a
non-zero determinant.

## Main results

* `Canon.BasedChainComplex.exists_homologyBasis_of_rows`
-/

noncomputable section

open Module Matrix Finset

namespace Canon

/-- Rows with a non-zero determinant are independent. -/
theorem linearIndependent_get_of_rowDet_ne_zero {K : Type*} [Field K] {n : ℕ}
    {l : List (Fin n → K)} (h : rowDet l ≠ 0) : LinearIndependent K l.get := by
  have hn : l.length = n := by_contra fun hn => h (rowDet_of_length_ne hn)
  rw [rowDet, dif_pos hn] at h
  exact (Matrix.linearIndependent_rows_of_det_ne_zero h).comp (Fin.cast hn) (Fin.cast_injective hn)

namespace BasedChainComplex

variable {F : Type*} [Field F] {C : BasedChainComplex F}

/-- In one degree the classes of cycles form a basis when, with the boundaries `U` that span all
and with vectors `P` of which no combination is a cycle, they have a non-zero determinant. -/
theorem exists_basis_of_rows {i k : ℕ} {U P : List (C.Chains i)} {c : Fin k → C.cycles i}
    (h : rowDet (U ++ List.ofFn (fun a => (c a : C.Chains i)) ++ P) ≠ 0)
    (hU : ∀ v ∈ U, v ∈ C.boundaries i) (hspan : C.boundaries i ≤ Submodule.span F {v | v ∈ U})
    (hP : ∀ v ∈ Submodule.span F {v | v ∈ P}, v ∈ C.cycles i → v = 0) :
    ∃ (hk : C.betti i = k) (b : Basis (Fin (C.betti i)) F (C.Homology i)),
      ∀ j, C.homologyMk i (c (j.cast hk)) = b j := by
  set W := fun a => (c a : C.Chains i)
  have htop : Submodule.span F {v | v ∈ U} ⊔ Submodule.span F (Set.range W) ⊔
      Submodule.span F {v | v ∈ P} = ⊤ := by
    rw [← span_eq_top_of_rowDet_ne_zero h, ← Submodule.span_union, ← Submodule.span_union]
    congr 1
    ext v
    simp [W, List.mem_ofFn', or_assoc]
  have hUB : Submodule.span F {v | v ∈ U} ≤ C.boundaries i := Submodule.span_le.2 hU
  have hli : LinearIndependent F fun a => C.homologyMk i (c a) := by
    refine Fintype.linearIndependent_iff.2 fun d hd => ?_
    have hb : ∑ a, d a • W a ∈ Submodule.span F {v | v ∈ U} := hspan (by
      have h0 : C.homologyMk i (∑ a, d a • c a) = 0 := by simpa using hd
      simpa [W, Submodule.coe_sum] using
        (Submodule.Quotient.mk_eq_zero ((C.boundaries i).comap (C.cycles i).subtype)).1 h0)
    have hll := linearIndependent_get_of_rowDet_ne_zero h
    have hWU : LinearIndependent F (Sum.elim U.get W) := by
      let e : Fin U.length ⊕ Fin k → Fin (U ++ List.ofFn W ++ P).length :=
        Sum.elim (fun j => ⟨j, by simp; omega⟩) fun a => ⟨U.length + a, by simp; omega⟩
      have he : Function.Injective e := by
        rintro (j | a) (j' | a') hh <;> simp [e, Fin.ext_iff] at hh ⊢ <;> omega
      convert hll.comp e he using 1
      funext s
      rcases s with j | a
      · simp [e, List.getElem_append_left]
      · simp [e, List.getElem_append_left, List.getElem_append_right]
    have hdis := (linearIndependent_sum.1 hWU).2.2
    have hspanU : Submodule.span F {v | v ∈ U} =
        Submodule.span F (Set.range (Sum.elim U.get W ∘ Sum.inl)) := by
      congr 1
      ext v
      simp [List.mem_iff_get]
    have h0 : ∑ a, d a • W a = 0 := (Submodule.disjoint_def.1 hdis) _ (hspanU ▸ hb)
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
    exact Fintype.linearIndependent_iff.1 (linearIndependent_sum.1 hWU).2.1 d h0
  have hsp : ⊤ ≤ Submodule.span F (Set.range fun a => C.homologyMk i (c a)) := by
    rintro y -
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hmem : v ∈ Submodule.span F {v | v ∈ U} ⊔ Submodule.span F (Set.range W) ⊔
        Submodule.span F {v | v ∈ P} := htop ▸ Submodule.mem_top
    obtain ⟨_, hx, p, hp, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hw
    have hcyc : u + ∑ a, d a • W a ∈ C.cycles i :=
      add_mem (C.boundaries_le_cycles i (hUB hu))
        (sum_mem fun a _ => Submodule.smul_mem _ _ (c a).2)
    obtain rfl : p = 0 := hP p hp (by simpa using sub_mem hv hcyc)
    refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨d, ?_⟩
    symm
    simp only [← map_smul, ← map_sum]
    refine (Submodule.Quotient.eq _).2 ?_
    simpa [W, Submodule.coe_sum] using hUB hu
  have hk : C.betti i = k := by
    rw [betti, finrank_eq_card_basis (Basis.mk hli hsp), Fintype.card_fin]
  exact ⟨hk, (Basis.mk hli hsp).reindex (finCongr hk.symm), fun j => by simp⟩

/-- The classes of cycles in a complex of length three form bases of its homology when the lists
of boundaries of lifts, cycles and lifts have non-zero determinants. -/
theorem exists_homologyBasis_of_rows (hL : C.length ≤ 3) (u₀ : List (C.Chains 1))
    (u₁ : List (C.Chains 2)) (u₂ : List (C.Chains 3)) {k₀ k₁ k₂ k₃ : ℕ}
    (c₀ : Fin k₀ → C.cycles 0) (c₁ : Fin k₁ → C.cycles 1) (c₂ : Fin k₂ → C.cycles 2)
    (c₃ : Fin k₃ → C.cycles 3)
    (h₀ : rowDet (u₀.map (C.d 0) ++ List.ofFn (fun a => (c₀ a : C.Chains 0))) ≠ 0)
    (h₁ : rowDet (u₁.map (C.d 1) ++ List.ofFn (fun a => (c₁ a : C.Chains 1)) ++ u₀) ≠ 0)
    (h₂ : rowDet (u₂.map (C.d 2) ++ List.ofFn (fun a => (c₂ a : C.Chains 2)) ++ u₁) ≠ 0)
    (h₃ : rowDet (List.ofFn (fun a => (c₃ a : C.Chains 3)) ++ u₂) ≠ 0) :
    ∃ (hb : C.HomologyBasis) (z : ∀ i, Fin (C.betti i) → C.cycles i),
      (∀ i j, C.homologyMk i (z i j) = hb i j) ∧
      (∃ e : C.betti 0 = k₀, ∀ j, z 0 j = c₀ (j.cast e)) ∧
      (∃ e : C.betti 1 = k₁, ∀ j, z 1 j = c₁ (j.cast e)) ∧
      (∃ e : C.betti 2 = k₂, ∀ j, z 2 j = c₂ (j.cast e)) ∧
      ∃ e : C.betti 3 = k₃, ∀ j, z 3 j = c₃ (j.cast e) := by
  have hdd : ∀ (i : ℕ) (v : C.Chains (i + 2)), C.d i (C.d (i + 1) v) = 0 := fun i v => by
    simp [d, mulVec_mulVec, C.differential_mul i]
  -- boundaries are spanned by those of the lifts
  have hspan : ∀ (i : ℕ) (U : List (C.Chains (i + 1))) (l : List (C.Chains (i + 1))),
      rowDet l ≠ 0 → (∀ v ∈ l, C.d i v = 0 ∨ v ∈ U) →
        C.boundaries i ≤ Submodule.span F {v | v ∈ U.map (C.d i)} := fun i U l hl hv => by
    rw [boundaries, LinearMap.range_eq_map, ← span_eq_top_of_rowDet_ne_zero hl,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hvl, rfl⟩
    rcases hv v hvl with h | h
    · rw [SetLike.mem_coe, h]; exact zero_mem _
    · exact Submodule.subset_span (List.mem_map.2 ⟨v, h, rfl⟩)
  have hUB : ∀ (i : ℕ) (U : List (C.Chains (i + 1))), ∀ v ∈ U.map (C.d i), v ∈ C.boundaries i :=
    fun i U v hv => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
      exact ⟨w, rfl⟩
  -- no combination of the lifts is a cycle
  have hP : ∀ (i : ℕ) (U : List (C.Chains (i + 1))) (suf : List (C.Chains i)),
      rowDet (U.map (C.d i) ++ suf) ≠ 0 →
        ∀ v ∈ Submodule.span F {v | v ∈ U}, v ∈ C.cycles (i + 1) → v = 0 :=
    fun i U suf hU v hv hd => by
    rw [show {v | v ∈ U} = Set.range U.get by ext w; simp [List.mem_iff_get]] at hv
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv
    have hli : LinearIndependent F fun j => C.d i (U.get j) := by
      convert (linearIndependent_get_of_rowDet_ne_zero hU).comp
        (fun j : Fin U.length => (⟨j, by simp; omega⟩ : Fin (U.map (C.d i) ++ suf).length))
        (fun j j' h => Fin.ext (Fin.mk.inj h)) using 1
      funext j
      simp [List.getElem_append_left]
    have h0 : ∑ j, d j • C.d i (U.get j) = 0 := by
      simp only [← map_smul, ← map_sum]
      exact hd
    exact sum_eq_zero fun j _ => by rw [Fintype.linearIndependent_iff.1 hli d h0 j, zero_smul]
  have hz : ∀ {i : ℕ} (w : C.Chains i), w ∈ Submodule.span F {v | v ∈ ([] : List (C.Chains i))} →
      w ∈ C.cycles i → w = 0 := fun w h _ => by simpa using h
  have hr : ∀ i, 3 ≤ i → C.boundaries i = ⊥ := fun i hi => by
    refine eq_bot_iff.2 ?_
    rintro _ ⟨v, rfl⟩
    have : IsEmpty (Fin (C.rank (i + 1))) := by
      rw [C.rank_eq_zero _ (by omega)]; infer_instance
    rw [Subsingleton.elim v 0, map_zero]
    exact zero_mem _
  obtain ⟨e₀, B₀, hB₀⟩ := exists_basis_of_rows (P := []) (by simpa using h₀) (hUB 0 u₀)
    (hspan 0 u₀ _ h₁ fun v hv => by
      simp only [List.mem_append, List.mem_map, List.mem_ofFn', Set.mem_range] at hv
      rcases hv with (⟨w, -, rfl⟩ | ⟨j, rfl⟩) | h
      exacts [.inl (hdd 0 w), .inl (c₁ j).2, .inr h]) hz
  obtain ⟨e₁, B₁, hB₁⟩ := exists_basis_of_rows h₁ (hUB 1 u₁)
    (hspan 1 u₁ _ h₂ fun v hv => by
      simp only [List.mem_append, List.mem_map, List.mem_ofFn', Set.mem_range] at hv
      rcases hv with (⟨w, -, rfl⟩ | ⟨j, rfl⟩) | h
      exacts [.inl (hdd 1 w), .inl (c₂ j).2, .inr h]) (hP 0 u₀ _ h₀)
  obtain ⟨e₂, B₂, hB₂⟩ := exists_basis_of_rows h₂ (hUB 2 u₂)
    (hspan 2 u₂ _ h₃ fun v hv => by
      simp only [List.mem_append, List.mem_ofFn', Set.mem_range] at hv
      rcases hv with ⟨j, rfl⟩ | h
      exacts [.inl (c₃ j).2, .inr h]) (hP 1 u₁ _ (List.append_assoc _ _ _ ▸ h₁))
  obtain ⟨e₃, B₃, hB₃⟩ := exists_basis_of_rows (U := []) (by simpa using h₃) (by simp)
    (by rw [hr 3 le_rfl]; exact bot_le) (hP 2 u₂ _ (List.append_assoc _ _ _ ▸ h₂))
  have hhigh : ∀ i, C.betti (i + 4) = 0 := fun i => by
    have := C.rank_eq (i + 4)
    rw [C.rank_eq_zero _ (by omega)] at this
    omega
  let hb : C.HomologyBasis
    | 0 => B₀
    | 1 => B₁
    | 2 => B₂
    | 3 => B₃
    | i + 4 => Module.finBasis F (C.Homology (i + 4))
  let z : ∀ i, Fin (C.betti i) → C.cycles i
    | 0 => fun j => c₀ (j.cast e₀)
    | 1 => fun j => c₁ (j.cast e₁)
    | 2 => fun j => c₂ (j.cast e₂)
    | 3 => fun j => c₃ (j.cast e₃)
    | i + 4 => fun j => (j.cast (hhigh i)).elim0
  refine ⟨hb, z, fun i j => ?_, ⟨e₀, fun j => rfl⟩, ⟨e₁, fun j => rfl⟩, ⟨e₂, fun j => rfl⟩,
    e₃, fun j => rfl⟩
  match i with
  | 0 => exact hB₀ j
  | 1 => exact hB₁ j
  | 2 => exact hB₂ j
  | 3 => exact hB₃ j
  | i + 4 => exact (j.cast (hhigh i)).elim0

end BasedChainComplex

end Canon

end
