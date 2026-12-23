/-
A product absorbed by the space beside it.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Absorb
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# A product absorbed by the space beside it

Let a product `Ψ` start at the middle of a band, on its positive side.  A compact set that holds
the band up to the level `-1`, joined with the band up to the middle and with the product, is
homeomorphic to the set alone.

## Main results

* `NormalSurfaces.TorusFamily.exists_homeomorph_absorbed_product`.
-/

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.TorusFamily

/-- **A product absorbed**: a compact set `Q` containing the collar levels `[-2, -1]` and a
product `Ψ` on the side of the levels `≥ 0` with the levels between them give a homeomorph of
`Q`. -/
theorem exists_homeomorph_absorbed_product {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {Q : Set X} (hQc : IsCompact Q)
    {d : K × ℝ → X} (hd : IsOpenEmbedding d) {Ψ : K × I → X} (hΨc : Continuous Ψ)
    (hΨi : Injective Ψ) (hΨ0 : ∀ k, Ψ (k, 0) = d (k, 0))
    (hΨd : ∀ p, d p ∈ range Ψ → 0 ≤ p.2) (hQΨ : Disjoint Q (range Ψ))
    (hQd : ∀ p : K × ℝ, p.2 ∈ Ioo (-2 : ℝ) 2 → (d p ∈ Q ↔ p.2 ≤ -1))
    (hQd' : ∀ k, d (k, -2) ∈ Q) :
    Nonempty (↥(Q ∪ d '' {p | p.2 ∈ Icc (-1 : ℝ) 0} ∪ range Ψ) ≃ₜ Q) := by
  let e : K × ℝ → X := fun p =>
    if p.2 ≤ 3 / 2 then d (p.1, max (p.2 - 2) (2 * p.2 - 3))
    else Ψ (p.1, projIcc 0 1 zero_le_one (2 * p.2 - 3))
  have hlow : ∀ p : K × ℝ, p.2 ≤ 3 / 2 →
      e p = d (p.1, max (p.2 - 2) (2 * p.2 - 3)) := fun p hp => if_pos hp
  have hup : ∀ p : K × ℝ, 3 / 2 < p.2 →
      e p = Ψ (p.1, projIcc 0 1 zero_le_one (2 * p.2 - 3)) := fun p hp => if_neg hp.not_ge
  have hup' : ∀ p : K × ℝ, 3 / 2 ≤ p.2 →
      e p = Ψ (p.1, projIcc 0 1 zero_le_one (2 * p.2 - 3)) := fun p hp => by
    rcases hp.lt_or_eq with h' | h'
    · exact hup p h'
    · rw [hlow p h'.ge, ← h']
      norm_num [hΨ0]
  have hec : Continuous e := by
    refine Continuous.if_le (hd.continuous.comp (by fun_prop)) (hΨc.comp (by fun_prop))
      continuous_snd continuous_const fun p hp => ?_
    rw [hp]
    norm_num [hΨ0]
  let F : Set X := Q \ d '' {p | p.2 ∈ Ioo (-2 : ℝ) 2}
  have hF : IsCompact F := hQc.diff (hd.isOpenMap _ (isOpen_Ioo.preimage continuous_snd))
  have hQlow : ∀ p : K × ℝ, p.2 ∈ Icc (-2 : ℝ) (-1) → d p ∈ Q := fun p hp => by
    rcases hp.1.eq_or_lt with h' | h'
    · rw [show p = (p.1, -2) from Prod.ext rfl h'.symm]
      exact hQd' _
    · exact (hQd p ⟨h', by linarith [hp.2]⟩).2 hp.2
  have hFe : ∀ p : K × ℝ, p.2 ∈ Icc (0 : ℝ) 2 → (e p ∈ F ↔ p.2 = 0) := by
    refine fun p hp => ⟨fun hep => by_contra fun hne => ?_, fun h0p => ?_⟩
    · rcases le_or_gt p.2 (3 / 2) with hle | hlt
      · refine hep.2 ⟨_, ?_, (hlow p hle).symm⟩
        have := hp.1.lt_of_ne' hne
        exact ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
      · exact disjoint_left.1 hQΨ hep.1 (by rw [hup p hlt]; exact mem_range_self _)
    · rw [hlow p (by linarith)]
      refine ⟨hQlow _ (by rw [h0p]; norm_num), ?_⟩
      rintro ⟨q, hq, e'⟩
      rw [hd.injective e', h0p] at hq
      norm_num at hq
  have hei : InjOn e {p | p.2 ∈ Icc (0 : ℝ) 2} := by
    have hmix : ∀ p q : K × ℝ, p.2 ≤ 3 / 2 → 3 / 2 < q.2 → q.2 ≤ 2 →
        e p ≠ e q := fun p q hp hq hq2 he => by
      rw [hlow p hp, hup q hq] at he
      have hp0 := hΨd (p.1, max (p.2 - 2) (2 * p.2 - 3)) (by rw [he]; exact mem_range_self _)
      have hm : max (p.2 - 2) (2 * p.2 - 3) = 0 :=
        le_antisymm (max_le (by linarith) (by linarith)) hp0
      rw [hm, ← hΨ0] at he
      have := congrArg (fun x : K × I => (x.2 : ℝ)) (hΨi he)
      simp [projIcc_of_mem zero_le_one (show 2 * q.2 - 3 ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith, by linarith⟩)] at this
      linarith
    intro p hp q hq he
    rcases le_or_gt p.2 (3 / 2) with hp' | hp' <;> rcases le_or_gt q.2 (3 / 2) with hq' | hq'
    · rw [hlow p hp', hlow q hq'] at he
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective he)
      refine Prod.ext h1 ?_
      rcases max_choice (p.2 - 2) (2 * p.2 - 3) with e1 | e1 <;>
        rcases max_choice (q.2 - 2) (2 * q.2 - 3) with e2 | e2 <;>
        linarith [le_max_left (p.2 - 2) (2 * p.2 - 3), le_max_right (p.2 - 2) (2 * p.2 - 3),
          le_max_left (q.2 - 2) (2 * q.2 - 3), le_max_right (q.2 - 2) (2 * q.2 - 3)]
    · exact absurd he (hmix p q hp' hq' hq.2)
    · exact absurd he.symm (hmix q p hq' hp' hp.2)
    · rw [hup p hp', hup q hq'] at he
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hΨi he)
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hp.2]⟩,
        projIcc_of_mem zero_le_one ⟨by linarith, by linarith [hq.2]⟩] at h2
      exact Prod.ext h1 (by linarith [congrArg Subtype.val h2])
  obtain ⟨v, -⟩ := exists_homeomorph_union_image hF hec hei hFe
  have hFQ : F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 1} = Q := by
    refine Subset.antisymm (union_subset sdiff_subset ?_) fun y hy => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [hlow p (by linarith [hp.2])]
      exact hQlow _ ⟨(by linarith [hp.1] : -2 ≤ p.2 - 2).trans (le_max_left _ _),
        max_le (by linarith [hp.2]) (by linarith [hp.2])⟩
    · by_cases hy' : y ∈ d '' {p | p.2 ∈ Ioo (-2 : ℝ) 2}
      · obtain ⟨p, hp, rfl⟩ := hy'
        have h1 : p.2 ≤ -1 := (hQd p hp).1 hy
        refine .inr ⟨(p.1, p.2 + 2), ⟨by linarith [hp.1], by linarith⟩, ?_⟩
        rw [hlow _ (by linarith), max_eq_left (by linarith)]
        simp
      · exact .inl ⟨hy, hy'⟩
  have hFN : F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2} =
      Q ∪ d '' {p | p.2 ∈ Icc (-1 : ℝ) 0} ∪ range Ψ := by
    refine Subset.antisymm (union_subset (sdiff_subset.trans fun y hy => .inl (.inl hy)) ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      rcases le_or_gt p.2 1 with h1 | h1
      · exact .inl (.inl (hFQ.le (.inr ⟨p, ⟨hp.1, h1⟩, rfl⟩)))
      rcases le_or_gt p.2 (3 / 2) with h2 | h2
      · exact .inl (.inr ⟨_, ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩,
          (hlow p h2).symm⟩)
      · exact .inr (by rw [hup p h2]; exact mem_range_self _)
    · rintro y ((hy | ⟨p, hp, rfl⟩) | ⟨⟨k, t⟩, rfl⟩)
      · rcases hFQ.ge hy with hy' | ⟨p, hp, rfl⟩
        · exact .inl hy'
        · exact .inr ⟨p, ⟨hp.1, hp.2.trans one_le_two⟩, rfl⟩
      · refine .inr ⟨(p.1, (p.2 + 3) / 2), ⟨by linarith [hp.1], by linarith [hp.2]⟩, ?_⟩
        rw [hlow _ (by linarith [hp.2]), max_eq_right (by linarith [hp.1])]
        refine congrArg d (Prod.ext rfl ?_)
        ring
      · refine .inr ⟨(k, 3 / 2 + (t : ℝ) / 2), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
        rw [hup' _ (by linarith [t.2.1])]
        refine congrArg Ψ (Prod.ext rfl (Subtype.ext ?_))
        rw [projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
        ring
  exact ⟨((Homeomorph.setCongr hFN.symm).trans v).trans (Homeomorph.setCongr hFQ)⟩

end NormalSurfaces.TorusFamily
