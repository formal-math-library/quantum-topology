/-
The links of the partially ordered set of filling systems are spheres.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.NerveAcyclic
import Canon.Lemmas.StatementNotions.OpenModuli.PosetCells

/-!
# Maximal filling systems

All systems to which no arc can be added have the same number of arcs: one comes from another by
flips, which replace one diagonal of a quadrilateral by the other. So a filling system has a
dimension, the number of arcs that can be added, and its link is a sphere of this dimension.

## Main results

* `StatementNotions.OpenModuli.ncard_arcs_eq_of_maximal`: the number of arcs of maximal systems.
* `StatementNotions.OpenModuli.exists_hasSphericalLinks`: links of filling systems are spheres.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {ι : Type*} {G C : ι → Type*} [∀ i, Group (G i)] [∀ i, CircularOrder (C i)]
  [∀ i, MulAction (G i) (C i)] [∀ i, IsFareyAction (G i) (C i)]

/-- The cell with the third side of a wedge. -/
theorem exists_cell_union {b : FillingCell G C} {i : ι} {p y u v : C i}
    (hw : IsWedge (b.1 i) p y u v) : ∃ c : FillingCell G C,
      c.1 i = b.1 i ∪ translates (G i) u v ∧ ∀ j ≠ i, c.1 j = b.1 j := by
  classical
  refine ⟨⟨Function.update b.1 i (b.1 i ∪ translates (G i) u v), fun j => ?_⟩,
    by simp, fun j hj => by simp [hj]⟩
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hw.isFilling_union (b.2 j)
  · rw [Function.update_of_ne hj]
    exact b.2 j

/-- In a maximal system, points that see each other are joined by an arc. -/
theorem mem_of_sees (hC : ∀ i x, IsFreePart (G i) (x : C i)) {t : FillingCell G C}
    (ht : ∀ x, t ≤ x → x = t) {i : ι} {p q : C i} (hpq : p ≠ q) (h : Sees (t.1 i) p q) :
    s(p, q) ∈ t.1 i := by
  by_contra hpq'
  obtain ⟨u, v, hw⟩ := (t.2 i).exists_isWedge (hC i p) hpq hpq'
  obtain ⟨c, hc, hc'⟩ := exists_cell_union hw
  have hct := ht c fun j => by
    by_cases hj : j = i
    · subst hj
      exact Set.subset_union_left.trans hc.ge
    · exact (hc' j hj).ge
  refine h s(u, v) ?_ hw.crosses
  rw [← hct, hc]
  exact Or.inr (mem_translates_self u v)

/-- Across the third side of a wedge of a maximal system there is one point that sees `p` once this
side is removed. -/
theorem eq_of_sees_of_sbtw (hC : ∀ i x, IsFreePart (G i) (x : C i)) {b c : FillingCell G C}
    (hc : ∀ x, c ≤ x → x = c) {i : ι} {p y u v : C i} (hw : IsWedge (b.1 i) p y u v)
    (huv : s(u, v) ∉ b.1 i) (hbc : c.1 i = b.1 i ∪ translates (G i) u v) {z w : C i}
    (hz : sbtw u z v) (hpz : Sees (b.1 i) p z) (hw' : sbtw u w v) (hpw : Sees (b.1 i) p w) :
    w = z := by
  have h₁ := hw.union (b.2 i)
  rw [← hbc] at h₁
  have h₂ : ∀ q r, s(q, r) ∈ b.1 i → s(q, r) ∉ translates (G i) u v := by
    rintro q r hqr ⟨g, hg⟩
    rw [hg] at hqr
    exact huv (by simpa using (b.2 i).smul_mem g⁻¹ _ _ hqr)
  have hdiff : c.1 i \ translates (G i) u v = b.1 i := by
    rw [hbc, Set.union_sdiff_right]
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun s hs hs' => ?_)
    induction s using Sym2.ind with
    | _ q r => exact h₂ q r hs hs'
  have key {t : C i} (ht : sbtw u t v) (hpt : Sees (b.1 i) p t) :
      s(u, t) ∈ c.1 i ∧ s(v, t) ∈ c.1 i := by
    have h₃ := h₁.sees_of_sees_diff (c.2 i) (h₂ _ _ hw.left_mem) (h₂ _ _ hw.right_mem)
      (hbc ▸ Or.inr (mem_translates_self u v)) (hdiff.symm ▸ hpt) (Sees.refl _ t) ht (by
        rintro rfl
        exact sbtw_asymm hw.cyclic (sbtw_cyclic_left (sbtw_cyclic_left ht)))
    refine ⟨mem_of_sees hC hc ?_ h₃.1, mem_of_sees hC hc ?_ h₃.2⟩
    · rintro rfl
      exact sbtw_irrefl_left ht
    · rintro rfl
      exact sbtw_irrefl_right ht
  have k₁ := (c.2 i).not_crosses _ (key hz hpz).1 _ (key hw' hpw).2
  have k₂ := (c.2 i).not_crosses _ (key hz hpz).2 _ (key hw' hpw).1
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw u
  simp only [crosses_iff, hL] at *
  grind

/-- **Flips.** Let `c` be a maximal system with the third side of a wedge of `b`, and no further
arcs. A system above `b` with an arc that crosses this side has one more arc than `b`. -/
theorem isFace_of_flip (hC : ∀ i x, IsFreePart (G i) (x : C i)) {b c d : FillingCell G C}
    (hc : ∀ x, c ≤ x → x = c) {i : ι} {p y u v : C i} (hw : IsWedge (b.1 i) p y u v)
    (huv : s(u, v) ∉ b.1 i) (hbc : c.1 i = b.1 i ∪ translates (G i) u v)
    (hbc' : ∀ j ≠ i, c.1 j = b.1 j) (hbd : b ≤ d) {z : C i} (hz : sbtw u z v)
    (hpz : s(p, z) ∈ d.1 i) : IsFace b d := by
  have hsee {j : ι} {q r : C j} (h : s(q, r) ∈ d.1 j) : Sees (b.1 j) q r := fun s hs =>
    (d.2 j).not_crosses s (hbd j hs) _ h
  refine ⟨i, p, z, fun h => hw.not_mem z h hz, Set.Subset.antisymm (fun s hs => ?_)
    (Set.union_subset (hbd i) ?_), fun j hj => Set.Subset.antisymm (fun s hs => ?_) (hbd j)⟩
  · induction s using Sym2.ind with
    | _ q r =>
      by_cases hqr : Sees (c.1 i) q r
      · have h₁ := mem_of_sees hC hc ((d.2 i).ne _ _ hs) hqr
        rw [hbc] at h₁
        refine h₁.imp_right fun ⟨g, hg⟩ => ?_
        refine ((d.2 i).not_crosses _ hs _ ((d.2 i).smul_mem g _ _ hpz) ?_).elim
        rw [hg]
        exact (crosses_map_smul_iff g).2 (hw.of_sbtw hz).crosses
      · rw [Sees] at hqr
        push Not at hqr
        obtain ⟨s, hs', hcr⟩ := hqr
        rw [hbc] at hs'
        obtain ⟨g, rfl⟩ := hs'.resolve_left fun h => hsee hs s h hcr
        obtain ⟨q, rfl⟩ := MulAction.surjective g q
        obtain ⟨r, rfl⟩ := MulAction.surjective g r
        replace hcr : Crosses s(u, v) s(q, r) := (crosses_map_smul_iff g).1 hcr
        replace hs : s(q, r) ∈ d.1 i := by simpa using (d.2 i).smul_mem g⁻¹ _ _ hs
        refine Or.inr ((smul_mem_translates g).2 ?_)
        have h₁ := hsee hs _ hw.left_mem
        have h₂ := hsee hs _ hw.right_mem
        have h₃ := hw.cyclic
        have key : (q = p ∧ sbtw u r v) ∨ (r = p ∧ sbtw u q v) := by
          obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw p
          simp only [crosses_iff, hL] at *
          grind
        rcases key with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · rw [eq_of_sees_of_sbtw hC hc hw huv hbc hz (hsee hpz) h (hsee hs)]
          exact mem_translates_self _ _
        · rw [Sym2.eq_swap] at hs ⊢
          rw [eq_of_sees_of_sbtw hC hc hw huv hbc hz (hsee hpz) h (hsee hs)]
          exact mem_translates_self _ _
  · rintro _ ⟨g, rfl⟩
    exact (d.2 i).smul_mem g _ _ hpz
  · induction s using Sym2.ind with
    | _ q r =>
      rw [← hbc' j hj]
      exact mem_of_sees hC hc ((d.2 j).ne _ _ hs) ((hbc' j hj).symm ▸ hsee hs)

variable {M : ℕ} (hM : ∀ b : FillingCell G C, (arcs b).encard ≤ M)

include hM

/-- All maximal systems have the same number of arcs. -/
theorem ncard_arcs_eq_of_maximal (hC : ∀ i x, IsFreePart (G i) (x : C i)) {t t' : FillingCell G C}
    (ht : ∀ x, t ≤ x → x = t) (ht' : ∀ x, t' ≤ x → x = t') : (arcs t').ncard = (arcs t).ncard := by
  obtain ⟨_, N, e, h, -, he, het⟩ := exists_top hM t
  rw [ht _ h] at he het
  have hlow {x : FillingCell G C} (hx : ∀ y, x ≤ y → y = x) (hxt : x ≠ t) :
      ∃ a : GradientPair (G := G) e, a.lower = x := by
    refine (exists_gradientPair hC ht he het hxt).resolve_right ?_
    rintro ⟨a, rfl⟩
    exact a.upper_lt_lower.ne' (hx _ a.upper_lt_lower.le)
  have key (r : ℕ ×ₗ ℕ) : ∀ a : GradientPair (G := G) e, a.rank = r →
      (∀ x, a.lower ≤ x → x = a.lower) → (arcs a.lower).ncard = (arcs t).ncard := by
    induction r using WellFoundedLT.induction with
    | _ r ih =>
      rintro a rfl ha
      obtain ⟨b', z, hb', hz, hpz⟩ := exists_ge_mem hC a.isStage.wedge a.notMem
      obtain ⟨d, -, -, hbd, hd, -⟩ := exists_top hM b'
      have hf := isFace_of_flip hC ha a.isStage.wedge a.notMem a.lower_self
        (fun _ => a.lower_of_ne) (hb'.trans hbd) hz (hbd _ hpz)
      rw [ncard_arcs_of_isFace hM a.isFace, ← ncard_arcs_of_isFace hM hf]
      by_cases hdt : d = t
      · rw [hdt]
      · obtain ⟨a', rfl⟩ := hlow hd hdt
        refine ih _ (GradientPair.rank_lt he ?_ hf) a' rfl hd
        rintro rfl
        exact (a'.lower.2 _).not_crosses _ a'.mem_lower _ (hbd _ hpz)
          (a'.isStage.wedge.of_sbtw hz).crosses
  by_cases h : t' = t
  · rw [h]
  · obtain ⟨a, rfl⟩ := hlow ht' h
    exact key _ a rfl ht'

/-- **The link of a filling system is a sphere**, of the dimension given by the number of arcs that
can be added. -/
theorem exists_hasSphericalLinks (K : Type*) [CommRing K]
    (hC : ∀ i x, IsFreePart (G i) (x : C i)) :
    ∃ dim : FillingCell G C → ℕ, HasSphericalLinks K dim := by
  by_cases hne : Nonempty (FillingCell G C)
  · obtain ⟨b₀⟩ := hne
    obtain ⟨t, -, -, -, ht, -⟩ := exists_top hM b₀
    have hle (b : FillingCell G C) : ∃ t', b ≤ t' ∧ (arcs t').ncard = (arcs t).ncard := by
      obtain ⟨t', -, -, hbt, ht', -⟩ := exists_top hM b
      exact ⟨t', hbt, ncard_arcs_eq_of_maximal hM hC ht ht'⟩
    have hlt {b x : FillingCell G C} (h : b < x) :
        (arcs b).ncard < (arcs x).ncard ∧ (arcs x).ncard ≤ (arcs t).ncard := by
      obtain ⟨t', hx, ht'⟩ := hle x
      exact ⟨ncard_arcs_lt hM h, ht' ▸ Set.ncard_le_ncard (arcs_subset_iff.2 hx)
        (Set.finite_of_encard_le_coe (hM t'))⟩
    refine ⟨fun b => (arcs t).ncard - (arcs b).ncard, fun {b x} h => ?_, fun b hb => ?_⟩
    · have := hlt h
      omega
    · obtain ⟨t', hbt, ht'⟩ := hle b
      have hne : b ≠ t' := by
        rintro rfl
        exact hb (by rw [ht', Nat.sub_self])
      obtain ⟨i, p, q, hpq, hpq'⟩ : ∃ (i : ι) (p q : C i), s(p, q) ∈ t'.1 i ∧ s(p, q) ∉ b.1 i := by
        by_contra h
        push Not at h
        refine hne (le_antisymm hbt fun i s hs => ?_)
        induction s using Sym2.ind with
        | _ p q => exact h i p q hs
      obtain ⟨u, v, hw⟩ := (b.2 i).exists_isWedge (hC i p) ((t'.2 i).ne _ _ hpq) hpq'
      have huv : s(u, v) ∉ b.1 i := fun h =>
        (t'.2 i).not_crosses _ (hbt i h) _ hpq hw.crosses
      obtain ⟨c, hc, hc'⟩ := exists_cell_union hw
      have hf : IsFace b c := ⟨i, u, v, huv, hc, hc'⟩
      have hbc : b < c := by
        obtain ⟨o, ho, h⟩ := isFace_iff.1 hf
        rw [← arcs_ssubset_iff, h]
        exact Set.ssubset_insert ho
      refine ⟨c, hbc, ?_, isAcyclicSet_star hM hC hw huv hc hc'⟩
      have := hlt hbc
      have := ncard_arcs_of_isFace hM hf
      omega
  · exact ⟨fun _ => 0, fun {b} => (hne ⟨b⟩).elim, fun b => (hne ⟨b⟩).elim⟩

end StatementNotions.OpenModuli
