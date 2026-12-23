/-
Collections of arcs and bracelets as multisets.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.BraceletProducts

/-!
# Collections of arcs and bracelets

A compatible collection is given by the multiplicities of its arcs and loops. A loop of multiplicity
`k` stands for its `k`-th bracelet, so the collection is a multiset of arcs and bracelets.

## Main results

* `MarkedSurface.CompatibleCollection.exists_equiv_multiset`
-/

open scoped Manifold Classical

namespace MarkedSurface.CompatibleCollection

section Multiset

variable {α β : Type*}

/-- What a class of multiplicity `k` stands for: `k` copies of an arc, or one bracelet `(ℓ, k)`. -/
private noncomputable def members (c : α ⊕ β) (k : ℕ) : Multiset (α ⊕ β × ℕ+) :=
  c.elim (fun γ => Multiset.replicate k (.inl γ))
    fun ℓ => if h : 0 < k then {.inr (ℓ, ⟨k, h⟩)} else 0

/-- The multiset of arcs and bracelets with given multiplicities. -/
private noncomputable def toMultiset (μ : α ⊕ β →₀ ℕ) : Multiset (α ⊕ β × ℕ+) :=
  μ.sum members

private theorem members_inr {ℓ : β} {k : ℕ} (h : 0 < k) :
    members (.inr ℓ : α ⊕ β) k = {.inr (ℓ, ⟨k, h⟩)} :=
  dif_pos h

private theorem mem_members {c : α ⊕ β} {k : ℕ} {ℓ : β} {m : ℕ+} :
    .inr (ℓ, m) ∈ members c k ↔ c = .inr ℓ ∧ k = m := by
  rcases c with γ | ℓ'
  · simp [members, Multiset.mem_replicate]
  · by_cases h : 0 < k
    · rw [members_inr h, Multiset.mem_singleton]
      exact ⟨by rintro ⟨⟩; exact ⟨rfl, rfl⟩, by rintro ⟨⟨⟩, rfl⟩; rfl⟩
    · simpa [members, h] using fun _ => fun hk : k = m => h (hk ▸ m.pos)

private theorem mem_toMultiset {μ : α ⊕ β →₀ ℕ} {ℓ : β} {m : ℕ+} :
    .inr (ℓ, m) ∈ toMultiset μ ↔ μ (.inr ℓ) = m := by
  rw [toMultiset, Finsupp.sum, Multiset.mem_sum]
  refine ⟨?_, fun h => ⟨_, Finsupp.mem_support_iff.2 (h ▸ m.ne_zero), mem_members.2 ⟨rfl, h⟩⟩⟩
  rintro ⟨c, -, hc⟩
  obtain ⟨rfl, h⟩ := mem_members.1 hc
  exact h

private theorem count_toMultiset (μ : α ⊕ β →₀ ℕ) (γ : α) :
    (toMultiset μ).count (.inl γ) = μ (.inl γ) := by
  rw [toMultiset, Finsupp.sum, Multiset.count_sum', Finset.sum_eq_single (.inl γ)]
  · exact Multiset.count_replicate_self _ _
  · rintro (δ | ℓ) - h
    · exact Multiset.count_eq_zero.2 fun hm =>
        h (by simpa using (Multiset.eq_of_mem_replicate hm).symm)
    · by_cases h : 0 < μ (.inr ℓ) <;> simp [members, h]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]
    rfl

private theorem countP_toMultiset (μ : α ⊕ β →₀ ℕ) (ℓ : β) :
    (toMultiset μ).countP (fun c => ∃ k, c = .inr (ℓ, k)) ≤ 1 := by
  rw [toMultiset, Finsupp.sum, ← Multiset.coe_countPAddMonoidHom, map_sum,
    Finset.sum_eq_single (.inr ℓ)]
  · rw [Multiset.coe_countPAddMonoidHom]
    refine (Multiset.countP_le_card _ _).trans ?_
    by_cases h : 0 < μ (.inr ℓ) <;> simp [members, h]
  · intro c _ h
    rw [Multiset.coe_countPAddMonoidHom, Multiset.countP_eq_zero]
    rintro d hd ⟨k, rfl⟩
    exact h (mem_members.1 hd).1
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]
    rfl

private theorem toMultiset_injective : Function.Injective (toMultiset (α := α) (β := β)) := by
  intro μ ν h
  ext (γ | ℓ)
  · rw [← count_toMultiset, h, count_toMultiset]
  · have key (m : ℕ+) : μ (.inr ℓ) = m ↔ ν (.inr ℓ) = m := by
      rw [← mem_toMultiset, h, mem_toMultiset]
    rcases Nat.eq_zero_or_pos (μ (.inr ℓ)) with h0 | h0
    · rcases Nat.eq_zero_or_pos (ν (.inr ℓ)) with h1 | h1
      · exact h0.trans h1.symm
      · exact (key ⟨_, h1⟩).2 rfl
    · exact ((key ⟨_, h0⟩).1 rfl).symm

private theorem count_inr {D : Multiset (α ⊕ β × ℕ+)}
    (hD : ∀ ℓ, D.countP (fun c => ∃ k, c = .inr (ℓ, k)) ≤ 1) (ℓ : β) (k : ℕ+) :
    D.count (.inr (ℓ, k)) = if .inr (ℓ, k) ∈ D then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm (le_trans ?_ (hD ℓ)) (Multiset.one_le_count_iff_mem.2 h)
    rw [Multiset.count, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun c hc => ⟨k, hc.symm⟩)
  · exact Multiset.count_eq_zero.2 h

private theorem exists_toMultiset_eq (C : Multiset (α ⊕ β × ℕ+))
    (hC : ∀ ℓ, C.countP (fun c => ∃ k, c = .inr (ℓ, k)) ≤ 1) : ∃ μ, toMultiset μ = C := by
  have key : ∀ ℓ k, .inr (ℓ, k) ∈ C → ∀ m, .inr (ℓ, m) ∈ C → k = m := by
    intro ℓ k hk m hm
    obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hk
    have h := hC ℓ
    rw [Multiset.countP_cons_of_pos (p := fun c => ∃ k, c = .inr (ℓ, k)) C' ⟨k, rfl⟩] at h
    rcases Multiset.mem_cons.1 hm with h' | h'
    · simpa using h'.symm
    · exact absurd ⟨m, rfl⟩
        (Multiset.countP_eq_zero.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ h)) _ h')
  let μ : α ⊕ β →₀ ℕ := Finsupp.onFinset (C.toFinset.image (Sum.map id Prod.fst))
    (Sum.elim (fun γ => C.count (.inl γ))
      fun ℓ => if h : ∃ k : ℕ+, .inr (ℓ, k) ∈ C then (h.choose : ℕ) else 0) (by
    rintro (γ | ℓ) h
    · exact Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 h), rfl⟩
    · obtain ⟨k, hk⟩ := (dite_ne_right_iff.1 h).choose
      exact Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 hk, rfl⟩)
  refine ⟨μ, Multiset.ext.2 ?_⟩
  rintro (γ | ⟨ℓ, k⟩)
  · exact count_toMultiset μ γ
  · rw [count_inr (countP_toMultiset μ), count_inr hC]
    refine if_congr (mem_toMultiset.trans ?_) rfl rfl
    show (if h : ∃ k : ℕ+, .inr (ℓ, k) ∈ C then (h.choose : ℕ) else 0) = k ↔ _
    split_ifs with h
    · rw [PNat.coe_inj]
      exact ⟨fun hk => hk ▸ h.choose_spec, fun hk => key _ _ h.choose_spec _ hk⟩
    · exact ⟨fun hk => absurd hk.symm k.ne_zero, fun hk => absurd ⟨k, hk⟩ h⟩

private theorem exists_mem_toMultiset {μ : α ⊕ β →₀ ℕ} {c : α ⊕ β} :
    (∃ d ∈ toMultiset μ, d.map id Prod.fst = c) ↔ μ c ≠ 0 := by
  rcases c with γ | ℓ
  · rw [← count_toMultiset, Multiset.count_ne_zero]
    refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨δ | d, h, h'⟩
    · exact (Sum.inl_injective h' : δ = γ) ▸ h
    · exact (Sum.inr_ne_inl h').elim
  · refine ⟨?_, fun h => ⟨.inr (ℓ, ⟨_, Nat.pos_of_ne_zero h⟩), mem_toMultiset.2 rfl, rfl⟩⟩
    rintro ⟨δ | ⟨ℓ', k⟩, h, h'⟩
    · exact (Sum.inl_ne_inr h').elim
    · obtain rfl : ℓ' = ℓ := Sum.inr_injective h'
      exact (mem_toMultiset.1 h).trans_ne k.ne_zero

end Multiset

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}

/-- **Collections of arcs and bracelets.** The compatible collections are the finite multisets of
arcs and of bracelets `(ℓ, k)` of essential loops, `k ≥ 1`, in which every loop has at most one
bracelet and no two members cross. An arc occurs as often as its multiplicity says, and a loop of
multiplicity `k` stands for its `k`-th bracelet. The product over the collection is the product of
the elements of its members, where the bracelet `(ℓ, k)` has the `k`-th bracelet of the element
of `ℓ`. -/
theorem exists_equiv_multiset :
    ∃ Φ : CompatibleCollection I M ≃ {C : Multiset (Arc I M ⊕ EssentialLoop I M × ℕ+) //
        (∀ ℓ, C.countP (fun c => ∃ k, c = .inr (ℓ, k)) ≤ 1) ∧
          ∀ c ∈ C, ∀ d ∈ C, CurveClass.Noncrossing (c.map id Prod.fst) (d.map id Prod.fst)},
      (∀ μ γ, (Φ μ).1.count (.inl γ) = μ (.inl γ)) ∧
      (∀ μ ℓ (k : ℕ+), .inr (ℓ, k) ∈ (Φ μ).1 ↔ μ (.inr ℓ) = k) ∧
      ∀ {A : Type*} [CommRing A] (a : Arc I M → A) (u : EssentialLoop I M → A) (μ),
        μ.braceletProd a u 1 =
          ((Φ μ).1.map (Sum.elim a fun b => Kauffman.quantumBracelet (u b.1) b.2)).prod := by
  refine ⟨Equiv.ofBijective (fun μ => ⟨toMultiset μ.1, countP_toMultiset μ.1, fun c hc d hd => ?_⟩)
    ⟨fun μ ν h => ?_, fun C => ?_⟩, fun μ => count_toMultiset μ.1, fun μ ℓ k => mem_toMultiset,
    fun a u μ => ?_⟩
  · by_cases h : c.map id Prod.fst = d.map id Prod.fst
    · exact Or.inl h
    · exact μ.2 (Finsupp.mem_support_iff.2 (exists_mem_toMultiset.1 ⟨c, hc, rfl⟩))
        (Finsupp.mem_support_iff.2 (exists_mem_toMultiset.1 ⟨d, hd, rfl⟩)) h
  · exact Subtype.ext (toMultiset_injective (congrArg Subtype.val h))
  · obtain ⟨μ, hμ⟩ := exists_toMultiset_eq C.1 C.2.1
    refine ⟨⟨μ, fun c hc d hd _ => ?_⟩, Subtype.ext hμ⟩
    obtain ⟨c, hc', rfl⟩ := exists_mem_toMultiset.2 (Finsupp.mem_support_iff.1 hc)
    obtain ⟨d, hd', rfl⟩ := exists_mem_toMultiset.2 (Finsupp.mem_support_iff.1 hd)
    exact C.2.2 c (hμ ▸ hc') d (hμ ▸ hd')
  · change _ = ((toMultiset μ.1).map _).prod
    rw [toMultiset, Finsupp.sum, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl ?_
    rintro (γ | ℓ) hc
    · simp [members]
    · rw [members_inr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hc))]
      simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_singleton, Multiset.prod_singleton,
        Sum.elim_inr, PNat.mk_coe]
      rw [Kauffman.quantumBracelet, Polynomial.aeval_def, ← Polynomial.eval_map,
        algebraMap_int_eq, Polynomial.Chebyshev.map_C, ← Polynomial.dickson_one_one_eq_chebyshev_C]
      rfl

end MarkedSurface.CompatibleCollection
