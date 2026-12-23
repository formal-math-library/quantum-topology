/-
No disc of a good stage crosses the pattern once.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Discs crossing the pattern once

In a good stage one side of such a disc would hold marked edges without a circle, of which exactly
one leaves the side. Round every vertex the colour is constant and the pattern has no loose end,
so the marked edges in the side are at least as many as their vertices, and some of them make a
circle.

## Main results

* `NormalSurfaces.Knottedness.exists_even_subgraph`: enough edges make a circle.
* `NormalSurfaces.Knottedness.card_eq_two_mul_filter_lt`: halving a set of paired darts.
* `PatternedComplex.IsGoodStage.crossings_ne_one`.
-/

namespace NormalSurfaces.Knottedness

open Equiv

/-- **Enough edges make a circle**: if edges are as many as the vertices at their ends, then some
of them have evenly many ends at every vertex. -/
theorem exists_even_subgraph {ι V : Type*} [DecidableEq V] (R : Finset ι) (K : Finset V)
    (s t : ι → V) (hs : ∀ r ∈ R, s r ∈ K) (ht : ∀ r ∈ R, t r ∈ K) (hle : K.card ≤ R.card)
    (hR : R.Nonempty) :
    ∃ T ⊆ R, T.Nonempty ∧ ∀ v, Even ((T.filter (s · = v)).card + (T.filter (t · = v)).card) := by
  classical
  obtain ⟨r₀, hr₀⟩ := hR
  let f : (R → ZMod 2) → (K.erase (s r₀) → ZMod 2) := fun z v =>
    ∑ r, z r * ((if s r.1 = v.1 then 1 else 0) + if t r.1 = v.1 then 1 else 0)
  have hninj : ¬ Function.Injective f := fun hinj => by
    have h := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_coe,
      Nat.pow_le_pow_iff_right one_lt_two, Finset.card_erase_of_mem (hs r₀ hr₀)] at h
    have := Finset.card_pos.2 ⟨_, hs r₀ hr₀⟩
    omega
  simp only [Function.Injective, not_forall] at hninj
  obtain ⟨z, w, hzw, hne⟩ := hninj
  obtain ⟨r₁, hr₁⟩ := Function.ne_iff.1 hne
  let T := R.filter fun r => ∃ h : r ∈ R, z ⟨r, h⟩ ≠ w ⟨r, h⟩
  have hTR : T ⊆ R := Finset.filter_subset _ _
  have hcast : ∀ (e : ι → V) (v : V), ((T.filter (e · = v)).card : ZMod 2) =
      ∑ r : R, (z r - w r) * if e r.1 = v then 1 else 0 := by
    intro e v
    have hb : ∀ a b : ZMod 2, a - b = if a ≠ b then 1 else 0 := by decide
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hb, exists_prop_of_true r.2, Subtype.coe_eta]
    split_ifs <;> simp_all
  have hoff : ∀ v ∈ K.erase (s r₀),
      (((T.filter (s · = v)).card + (T.filter (t · = v)).card : ℕ) : ZMod 2) = 0 := fun v hv => by
    rw [Nat.cast_add, hcast, hcast, ← Finset.sum_add_distrib]
    have := congrFun hzw ⟨v, hv⟩
    simp only [f] at this
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    exact Eq.trans (Finset.sum_congr rfl fun r _ => by ring) this
  refine ⟨T, hTR, ⟨r₁.1, Finset.mem_filter.2 ⟨r₁.2, r₁.2, hr₁⟩⟩, fun v => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff_even]
  by_cases hv : v ∈ K.erase (s r₀)
  · exact hoff v hv
  by_cases hvK : v ∈ K
  · have htot : ∑ u ∈ K, (((T.filter (s · = u)).card + (T.filter (t · = u)).card : ℕ) : ZMod 2)
        = 0 := by
      rw [← Nat.cast_sum, Finset.sum_add_distrib,
        ← Finset.card_eq_sum_card_fiberwise fun r hr => hs r (hTR hr),
        ← Finset.card_eq_sum_card_fiberwise fun r hr => ht r (hTR hr),
        ZMod.natCast_eq_zero_iff_even]
      exact ⟨T.card, rfl⟩
    rwa [Finset.sum_eq_single_of_mem v hvK fun u hu hne' => hoff u (Finset.mem_erase.2 ⟨?_, hu⟩)]
      at htot
    have hv' : v = s r₀ := by_contra fun h => hv (Finset.mem_erase.2 ⟨h, hvK⟩)
    exact hv' ▸ hne'
  · rw [Finset.filter_eq_empty_iff.2 fun r hr (e : s r = v) => hvK (e ▸ hs r (hTR hr)),
      Finset.filter_eq_empty_iff.2 fun r hr (e : t r = v) => hvK (e ▸ ht r (hTR hr))]
    simp

/-- A finite set closed under a fixed-point-free involution is twice the half of it below the
involution. -/
theorem card_eq_two_mul_filter_lt {n : ℕ} (f : Perm (Fin n)) (hf : ∀ d, f (f d) = d)
    (E : Finset (Fin n)) (hE : ∀ d ∈ E, f d ∈ E) (hne : ∀ d ∈ E, f d ≠ d) :
    E.card = 2 * (E.filter fun d => d < f d).card := by
  have he : E = (E.filter fun d => d < f d) ∪ (E.filter fun d => d < f d).image f :=
    Finset.ext fun d => by
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · rcases lt_trichotomy d (f d) with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, h⟩)
        · exact absurd h.symm (hne d hd)
        · exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨f d, Finset.mem_filter.2 ⟨hE d hd, by rwa [hf]⟩, hf d⟩)
      · rcases Finset.mem_union.1 hd with h | h
        · exact (Finset.mem_filter.1 h).1
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
          exact hE e (Finset.mem_filter.1 he).1
  refine Eq.trans (congrArg Finset.card he) ?_
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ f.injective, two_mul]
  refine Finset.disjoint_left.2 fun d hd hd' => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd'
  have h1 := (Finset.mem_filter.1 hd).2
  rw [hf] at h1
  exact lt_asymm h1 (Finset.mem_filter.1 he).2

namespace PatternedComplex

variable {C : PatternedComplex} {P : C.Pattern}

/-- The colour is constant round a vertex of the boundary in the lakes. -/
theorem Pattern.IsColouring.colour_eq_of_sameCycle {col : Place P.count → Bool}
    (hc : P.IsColouring col) (hS : C.HasSeparateCaps) {d e : Fin C.size} (hd : C.kind d = .lake)
    (h : C.turn.SameCycle d e) :
    C.kind e = .lake ∧ col ⟨e, 0⟩ = col ⟨d, 0⟩ ∧ C.vertexSetoid d e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨hd, rfl, Setoid.refl' _ _⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    generalize (C.turn ^ n) d = y at ih ⊢
    obtain ⟨hy, hcol, hv⟩ := ih
    have hg : C.kind y ≠ .glued := by simp [hy]
    refine ⟨(C.kind_next _).trans (hS y hy), ?_,
      Setoid.trans' _ hv (vertexSetoid_next_boundaryMate hg)⟩
    rw [turn_apply, hc.corner _ (hS y hy), ← hcol,
      hc.segment _ _ (P.gapSetoid_boundaryMate hg 0)]
    exact congrArg col (Place.ext_val rfl (by simp [P.count_boundaryMate]))

/-- With one crossing, exactly one marked end in a side is crossed, and it is crossed once. -/
private theorem IsGoodStage.exists_tail_crossed (hG : C.IsGoodStage)
    {col : Place P.count → Bool} (hc : P.IsColouring col) (h1 : P.crossings = 1) :
    ∃ a, P.IsMarkedTail col a ∧ P.count a = 1 ∧
      ∀ d, P.IsMarkedTail col d → d ≠ a → P.count d = 0 := by
  classical
  let M : Finset (Fin C.size) := {d | C.mark d ∧ C.kind d = .lake}
  have hM : ∀ d ∈ M, C.flip d ∈ M := fun d hd => by
    obtain ⟨-, hd, -⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, by rw [C.mark_flip, hd], (hG.marksOnSeams d hd).2⟩
  replace h1 : (∑ d ∈ M, P.count d) / 2 = 1 := h1
  obtain ⟨a₀, ha₀, hpos⟩ : ∃ d ∈ M, 0 < P.count d := by
    by_contra! hno
    rw [Finset.sum_eq_zero fun d hd => Nat.le_zero.1 (hno d hd)] at h1
    omega
  have hpair : ∀ {S : Finset (Fin C.size)} {d}, d ∈ S → C.flip d ∈ S →
      ∑ e ∈ S, P.count e = 2 * P.count d + ∑ e ∈ (S.erase d).erase (C.flip d), P.count e :=
    fun {S d} hd hd' => by
      rw [← Finset.add_sum_erase S _ hd,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨C.flip_ne d, hd'⟩), P.count_flip]
      omega
  have hs := hpair ha₀ (hM a₀ ha₀)
  have hcount : P.count a₀ = 1 ∧ ∀ d ∈ M, d ≠ a₀ → d ≠ C.flip a₀ → P.count d = 0 := by
    refine ⟨by omega, fun d hd h0 h0' => ?_⟩
    have hin : ∀ {e}, e ∈ M → e ≠ a₀ → e ≠ C.flip a₀ → e ∈ (M.erase a₀).erase (C.flip a₀) :=
      fun he h h' => Finset.mem_erase.2 ⟨h', Finset.mem_erase.2 ⟨h, he⟩⟩
    have hd' := hin (hM d hd) (fun e => h0' (by rw [← e, C.flip_flip]))
      fun e => h0 (C.flip.injective e)
    have := hpair (hin hd h0 h0') hd'
    omega
  obtain ⟨ha₀m, ha₀k⟩ := (Finset.mem_filter.1 ha₀).2
  have hopp : col ⟨C.flip a₀, 0⟩ = !col ⟨a₀, 0⟩ := by
    have hcf : P.count (C.flip a₀) = 1 := (P.count_flip _).trans hcount.1
    have hp := hc.point ⟨C.flip a₀, ⟨0, by omega⟩⟩ (hG.marksOnSeams _ ha₀m).2
    rw [hc.segment ⟨a₀, 0⟩ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))]
    rw [show P.reverseGap C.flip P.count_flip ⟨a₀, 0⟩ =
        Point.place (count := P.count) ⟨C.flip a₀, ⟨0, by omega⟩⟩ from
      Place.ext_val rfl (by simp [Pattern.reverseGap, Point.place, hcount.1]), hp, Bool.not_not]
    exact congrArg col (Place.ext_val rfl rfl)
  obtain ⟨a, hSa, ha⟩ : ∃ a, P.IsMarkedTail col a ∧
      ∀ d, P.IsMarkedTail col d → d ≠ a → P.count d = 0 := by
    have hzero : ∀ d, P.IsMarkedTail col d → d ≠ a₀ → d ≠ C.flip a₀ → P.count d = 0 :=
      fun d hd => hcount.2 d (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd.1, hd.2.1⟩)
    cases hcol : col ⟨a₀, 0⟩
    · refine ⟨C.flip a₀, ⟨by rw [C.mark_flip, ha₀m], (hG.marksOnSeams _ ha₀m).2,
        by rw [hopp, hcol]; rfl⟩, fun d hd hne => hzero d hd (fun e => ?_) hne⟩
      have h := hd.2.2
      rw [e, hcol] at h
      cases h
    · refine ⟨a₀, ⟨ha₀m, ha₀k, hcol⟩, fun d hd hne => hzero d hd hne fun e => ?_⟩
      have h := hd.2.2
      rw [e, hopp, hcol] at h
      cases h
  have ha1 : P.count a = 1 := by
    by_cases e : a = a₀
    · rw [e, hcount.1]
    by_cases e' : a = C.flip a₀
    · rw [e', P.count_flip, hcount.1]
    rcases hcol : col ⟨a₀, 0⟩ with _ | _
    · have := ha (C.flip a₀) ⟨by rw [C.mark_flip, ha₀m], (hG.marksOnSeams _ ha₀m).2,
        by rw [hopp, hcol]; rfl⟩ (Ne.symm e')
      rw [P.count_flip, hcount.1] at this
      omega
    · have := ha a₀ ⟨ha₀m, ha₀k, hcol⟩ (Ne.symm e)
      omega
  exact ⟨a, hSa, ha1, ha⟩

/-- **No disc of a good stage crosses the pattern once.** -/
theorem IsGoodStage.crossings_ne_one (hG : C.IsGoodStage) (hP : P.IsDisc) :
    P.crossings ≠ 1 := by
  classical
  intro h1
  obtain ⟨col, ht⟩ := hG.useful P hP (by omega)
  have hc := ht.isColouring
  obtain ⟨a, hSa, ha1, ha⟩ := hG.exists_tail_crossed hc h1
  have hflip : ∀ d, P.count d = 0 → col ⟨C.flip d, 0⟩ = col ⟨d, 0⟩ := fun d h0 => by
    rw [hc.segment ⟨d, 0⟩ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))]
    exact congrArg col (Place.ext_val rfl (by simp [Pattern.reverseGap, h0]))
  let S : Finset (Fin C.size) := {d | P.IsMarkedTail col d}
  let A₀ : Finset (Fin C.size) := {d | P.IsMarkedTail col d ∧ P.count d = 0}
  let R := A₀.filter fun d => d < C.flip d
  let q : Fin C.size → Quotient C.vertexSetoid := Quotient.mk _
  have hA₀ : ∀ d ∈ A₀, C.flip d ∈ A₀ := fun d hd => by
    obtain ⟨-, ⟨hm, hk, hcol⟩, h0⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by rw [C.mark_flip, hm],
      (hG.marksOnSeams d hm).2, by rw [hflip d h0, hcol]⟩, by rw [P.count_flip, h0]⟩
  have hpairs : ∀ T ⊆ R, Disjoint T (T.image C.flip) := fun T hT => by
    refine Finset.disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd'
    have h1 := (Finset.mem_filter.1 (hT hd)).2
    rw [C.flip_flip] at h1
    exact lt_asymm h1 (Finset.mem_filter.1 (hT he)).2
  have hsplit : A₀.card = 2 * R.card :=
    card_eq_two_mul_filter_lt C.flip C.flip_flip A₀ hA₀ fun d _ => C.flip_ne d
  have hS : S.card = A₀.card + 1 := by
    rw [show A₀ = S.erase a from Finset.ext fun d => ?_]
    · exact (Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSa⟩)).symm
    · simp only [A₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun hd => ⟨fun e => by rw [e] at hd; omega, hd.1⟩,
        fun hd => ⟨hd.2, ha d hd.2 hd.1⟩⟩
  have hfib : ∀ v ∈ S.image q, 2 ≤ (S.filter (q · = v)).card := fun v hv => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨hm, hk, hcol⟩ := (Finset.mem_filter.1 hd).2
    obtain ⟨e, hne, he, hde⟩ := hG.closedMarks d ⟨hm, hk⟩
    obtain ⟨-, hce, hv⟩ := hc.colour_eq_of_sameCycle hG.separateCaps hk hde
    exact Finset.one_lt_card.2 ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩, e, Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, he.1, he.2, hce.trans hcol⟩,
        Quotient.sound (Setoid.symm' _ hv)⟩, hne.symm⟩
  have hKS := Finset.mul_card_image_le_card S 2 hfib
  have hKpos : 0 < (S.image q).card :=
    Finset.card_pos.2 ⟨q a, Finset.mem_image_of_mem q (by simp [S, hSa])⟩
  have hend : ∀ d ∈ A₀, q d ∈ S.image q := fun d hd =>
    Finset.mem_image_of_mem q (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hd).2.1⟩)
  obtain ⟨T, hT, hTne, hev⟩ := exists_even_subgraph R (S.image q) q (fun d => q (C.flip d))
    (fun d hd => hend d (Finset.mem_filter.1 hd).1)
    (fun d hd => hend _ (hA₀ d (Finset.mem_filter.1 hd).1)) (by omega)
    (Finset.card_pos.1 (by omega))
  let A := T ∪ T.image C.flip
  have hAA : ∀ d ∈ A, d ∈ A₀ ∧ C.flip d ∈ A := fun d hd => by
    rcases Finset.mem_union.1 hd with h | h
    · exact ⟨(Finset.mem_filter.1 (hT h)).1,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hA₀ e (Finset.mem_filter.1 (hT he)).1,
        Finset.mem_union_left _ (by rwa [C.flip_flip])⟩
  have hempty := ht.no_circle (A : Set (Fin C.size)) (fun d hd => ?_) fun d _ => ?_
  · obtain ⟨d, hd⟩ := hTne
    have : d ∈ (A : Set (Fin C.size)) := Finset.mem_union_left _ hd
    rw [hempty] at this
    exact this
  · obtain ⟨hd₀, hd'⟩ := hAA d hd
    obtain ⟨-, hmt, h0⟩ := Finset.mem_filter.1 hd₀
    refine ⟨hmt, h0, C.flip d, hd', C.flip_ne d, ?_⟩
    have := (Relation.EqvGen.rel _ _ (Or.inl rfl) :
      P.gapSetoid ⟨d, 0⟩ (P.reverseGap C.flip P.count_flip ⟨d, 0⟩))
    rwa [show P.reverseGap C.flip P.count_flip ⟨d, 0⟩ = ⟨C.flip d, 0⟩ from
      Place.ext_val rfl (by simp [Pattern.reverseGap, h0])] at this
  · have hcard : Nat.card {e // e ∈ (A : Set (Fin C.size)) ∧ C.vertexSetoid d e} =
        (T.filter (q · = q d)).card + (T.filter (fun e => q (C.flip e) = q d)).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun e => e ∈ A.filter (q · = q d))
        fun e => by
          rw [Finset.mem_filter, Finset.mem_coe]
          exact and_congr_right' ⟨fun h => (Quotient.sound h).symm,
            fun h => Quotient.exact h.symm⟩), Nat.card_eq_finsetCard, Finset.filter_union,
        Finset.card_union_of_disjoint ((hpairs T hT).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)), Finset.filter_image,
        Finset.card_image_of_injective _ C.flip.injective]
    rw [hcard]
    exact hev (q d)

end PatternedComplex

end NormalSurfaces.Knottedness
