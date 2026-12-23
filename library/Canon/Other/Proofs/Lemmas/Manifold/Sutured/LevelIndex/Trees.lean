import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# The index of the kept faces of a cut level

When a level face is cut along a sheet, the pieces whose curves are all trivial are omitted and the
trivial curves of the others are capped. A piece is planar, so its index, crossings minus twice the
Euler characteristic, is the sum over its curves of crossings plus two, minus four. The trivial
circles of the sheet join the pieces of one face in a tree, so capping pays for all omissions but
at most one in each face, and that one costs two only at a crossing-free curve of its own. Such a
curve has two chords of the sheet at leaves of its disc, each chord serves at most one curve on
each copy of the sheet, and pushing the sutures past a chord saves two.

Original argument: the step lemma in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.keptIndex_le`
* `Canon.Sutured.keptIndex_le_of_chords`
* `Canon.Sutured.card_filter_quot_le`
-/

namespace Canon.Sutured

open Finset

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F]

/-- The index of a planar piece `f` with the curves in `s`: crossings minus twice the Euler
characteristic. -/
def pieceIndex (face : C → F) (x : C → ℕ) (s : Finset C) (f : F) : ℤ :=
  (∑ c ∈ s with face c = f, ((x c : ℤ) + 2)) - 4

/-- The pieces with a curve outside `T`. -/
def keptPieces (face : C → F) (T : Finset C) [DecidableEq C] : Finset F :=
  image face Tᶜ

variable [DecidableEq C]

/-- The index of the kept pieces, with the curves in `T` capped. -/
def keptIndex (face : C → F) (x : C → ℕ) (T : Finset C) : ℤ :=
  ∑ f ∈ keptPieces face T, pieceIndex face x Tᶜ f

omit [DecidableEq C] in
/-- The index of all pieces is the crossings, plus two for each curve, less four for each piece. -/
theorem sum_pieceIndex (face : C → F) (x : C → ℕ) :
    ∑ f, pieceIndex face x univ f = (∑ c, ((x c : ℤ) + 2)) - 4 * (Fintype.card F : ℤ) := by
  simp only [pieceIndex, sum_sub_distrib, sum_fiberwise]
  simp [mul_comm]

omit [Fintype F] in
/-- Fewer crossings on the curves that stay give no greater index of the kept pieces. -/
theorem keptIndex_mono (face : C → F) {x y : C → ℕ} (T : Finset C) (h : ∀ c ∉ T, x c ≤ y c) :
    keptIndex face x T ≤ keptIndex face y T :=
  sum_le_sum fun f _ => sub_le_sub_right (sum_le_sum fun c hc => by
    have := h c (mem_compl.1 (mem_filter.1 hc).1)
    exact_mod_cast Nat.add_le_add_right this 2) 4

/-- Omission and capping cost two at most for each crossing-free trivial curve that is no end of a
circle `l` of the sheet and four for each component in `O`, when such circles join the pieces of
each component in a tree and each component off `O` without a kept piece has a further trivial
curve. The components in `O` stand for the faces that were omitted before the cut. -/
theorem keptIndex_le {K L : Type*} [Fintype L] [DecidableEq K] (face : C → F) (comp : F → K)
    (x : C → ℕ) (T : Finset C) (e : L × Bool → C) (he : Function.Injective e)
    (heT : ∀ p, e p ∈ T)
    (htree : ∀ k, #{f | comp f = k} ≤ #{l | comp (face (e (l, true))) = k} + 1)
    (O : Finset K)
    (hfree : ∀ f, comp f ∉ O → (∀ c, comp (face c) = comp f → c ∈ T) →
      ∃ c ∈ T \ univ.image e, comp (face c) = comp f)
    (hne : ∀ c ∈ T, x c ≠ 1) :
    keptIndex face x T ≤ (∑ f, pieceIndex face x univ f) +
      2 * (#{c ∈ T \ univ.image e | x c = 0} : ℤ) + 4 * (O.card : ℤ) := by
  have hkept : keptIndex face x T =
      (∑ c ∈ Tᶜ, ((x c : ℤ) + 2)) - 4 * (#(keptPieces face T) : ℤ) := by
    have hmaps : ∀ c ∈ Tᶜ, face c ∈ keptPieces face T := fun c hc => mem_image_of_mem _ hc
    rw [keptIndex]
    simp only [pieceIndex, sum_sub_distrib]
    rw [sum_fiberwise_of_maps_to hmaps]
    simp [mul_comm]
  -- the components without a kept piece
  set lost : Finset K := (univ.image comp).filter fun k => ∀ c, comp (face c) = k → c ∈ T
  have hcount : #(keptPieces face T)ᶜ ≤ Fintype.card L + lost.card := by
    have h1 : ∀ k ∈ univ.image comp, #{f ∈ (keptPieces face T)ᶜ | comp f = k} ≤
        #{l | comp (face (e (l, true))) = k} + if k ∈ lost then 1 else 0 := by
      intro k hk
      by_cases hl : k ∈ lost
      · rw [if_pos hl]
        exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (htree k)
      · rw [if_neg hl, add_zero]
        obtain ⟨f, -, hf⟩ := mem_image.1 hk
        obtain ⟨c, hc, hcT⟩ : ∃ c, comp (face c) = k ∧ c ∉ T := by
          simp [lost] at hl
          exact hl f hf
        have hss : ({f ∈ (keptPieces face T)ᶜ | comp f = k} : Finset F) ⊂
            ({f | comp f = k} : Finset F) := by
          refine (ssubset_iff_of_subset (filter_subset_filter _ (subset_univ _))).2
            ⟨face c, by simp [hc], fun h => ?_⟩
          exact mem_compl.1 (mem_filter.1 h).1 (mem_image_of_mem _ (mem_compl.2 hcT))
        have := card_lt_card hss
        have := htree k
        omega
    calc #(keptPieces face T)ᶜ
        = ∑ k ∈ univ.image comp, #{f ∈ (keptPieces face T)ᶜ | comp f = k} :=
          card_eq_sum_card_fiberwise fun f _ => mem_image_of_mem _ (mem_univ f)
      _ ≤ ∑ k ∈ univ.image comp,
            (#{l | comp (face (e (l, true))) = k} + if k ∈ lost then 1 else 0) := sum_le_sum h1
      _ = Fintype.card L + lost.card := by
        rw [sum_add_distrib]
        congr 1
        · exact (card_eq_sum_card_fiberwise fun l _ => mem_image_of_mem comp (mem_univ _)).symm
        · rw [← sum_filter, card_eq_sum_ones]
          refine sum_congr ?_ fun _ _ => rfl
          ext k
          simp [lost]
  -- the free trivial curves pay four at each lost component
  set T₀ : Finset C := T \ univ.image e
  have hpay : 4 * (lost.card : ℤ) ≤
      (∑ c ∈ T₀, ((x c : ℤ) + 2)) + 2 * (#{c ∈ T₀ | x c = 0} : ℤ) + 4 * (O.card : ℤ) := by
    have hsub : lost ⊆ (T₀.image fun c => comp (face c)) ∪ O := fun k hk => by
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      obtain ⟨f, -, rfl⟩ := mem_image.1 hk1
      by_cases hO : comp f ∈ O
      · exact mem_union_right _ hO
      obtain ⟨c, hc, hcf⟩ := hfree f hO hk2
      exact mem_union_left _ (mem_image.2 ⟨c, hc, hcf⟩)
    have h4 : ∀ c ∈ T₀, (4 : ℤ) ≤ ((x c : ℤ) + 2) + if x c = 0 then 2 else 0 := fun c hc => by
      have := hne c (mem_sdiff.1 hc).1
      split_ifs with h0
      · simp [h0]
      · have h2 : 2 ≤ x c := by omega
        linarith [(Int.ofNat_le.2 h2 : ((2 : ℕ) : ℤ) ≤ x c)]
    calc 4 * (lost.card : ℤ) ≤ 4 * (T₀.card : ℤ) + 4 * (O.card : ℤ) := by
          have h := (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_right card_image_le _))
          omega
      _ = (∑ c ∈ T₀, (4 : ℤ)) + 4 * (O.card : ℤ) := by simp [mul_comm]
      _ ≤ (∑ c ∈ T₀, (((x c : ℤ) + 2) + if x c = 0 then 2 else 0)) + 4 * (O.card : ℤ) :=
        add_le_add_left (sum_le_sum h4) _
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [mul_comm]
  -- the two ends of each circle pay four
  have hends : 4 * (Fintype.card L : ℤ) ≤ ∑ c ∈ univ.image e, ((x c : ℤ) + 2) := by
    rw [sum_image he.injOn]
    calc 4 * (Fintype.card L : ℤ) = ∑ _p : L × Bool, (2 : ℤ) := by
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast
          linarith
      _ ≤ _ := sum_le_sum fun p _ => by simp
  have hsplit : (∑ c ∈ T, ((x c : ℤ) + 2)) =
      (∑ c ∈ T₀, ((x c : ℤ) + 2)) + ∑ c ∈ univ.image e, ((x c : ℤ) + 2) :=
    (sum_sdiff fun c hc => by obtain ⟨p, -, rfl⟩ := mem_image.1 hc; exact heT p).symm
  rw [hkept, sum_pieceIndex, ← sum_compl_add_sum T (fun c => (x c : ℤ) + 2), hsplit]
  have hcard : (Fintype.card F : ℤ) = #(keptPieces face T) + #(keptPieces face T)ᶜ := by
    exact_mod_cast (card_add_card_compl _).symm
  have hcount' :
    (#(keptPieces face T)ᶜ : ℤ) ≤ Fintype.card L + lost.card := by exact_mod_cast hcount
  linarith

/-- If each crossing-free curve that costs two has two chords at leaves, none of them shared on one
copy of the sheet, the saving of two for each chord pays for all costs. -/
theorem keptIndex_le_of_chords {K L H : Type*} [Fintype L] [Fintype H] [DecidableEq K]
    (face : C → F) (comp : F → K) (raw x y : C → ℕ) (T : Finset C) (e : L × Bool → C)
    (he : Function.Injective e) (heT : ∀ p, e p ∈ T)
    (htree : ∀ k, #{f | comp f = k} ≤ #{l | comp (face (e (l, true))) = k} + 1)
    (O : Finset K)
    (hfree : ∀ f, comp f ∉ O → (∀ c, comp (face c) = comp f → c ∈ T) →
      ∃ c ∈ T \ univ.image e, comp (face c) = comp f)
    (hne : ∀ c ∈ T, x c ≠ 1) (side : H × Bool → C)
    (hleaf : ∀ c ∈ T \ univ.image e, x c = 0 → 2 ≤ #{p | side p = c})
    (hsave : (∑ c, x c) + 2 * Fintype.card H ≤ ∑ c, raw c) (hmin : ∀ c ∉ T, y c ≤ x c) :
    keptIndex face y T ≤ (∑ f, pieceIndex face raw univ f) + 4 * (O.card : ℤ) := by
  refine (keptIndex_mono face T hmin).trans <|
    (keptIndex_le face comp x T e he heT htree O hfree hne).trans ?_
  set D : Finset C := {c ∈ T \ univ.image e | x c = 0}
  have hD : 2 * D.card ≤ Fintype.card (H × Bool) := by
    calc 2 * D.card = ∑ _c ∈ D, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ D, #{p | side p = c} :=
        sum_le_sum fun c hc => hleaf c (mem_filter.1 hc).1 (mem_filter.1 hc).2
      _ = #{p | side p ∈ D} := by
        rw [card_eq_sum_card_fiberwise (s := ({p | side p ∈ D} : Finset (H × Bool))) (f := side)
          (t := D) fun p hp => (mem_filter.1 hp).2]
        refine sum_congr rfl fun c hc => congrArg _ ?_
        ext p
        simp +contextual [hc]
      _ ≤ _ := card_le_univ _
  have hD' : D.card ≤ Fintype.card H := by
    simp [Fintype.card_prod] at hD
    omega
  rw [sum_pieceIndex, sum_pieceIndex, sum_add_distrib, sum_add_distrib]
  have h1 : (∑ c, (x c : ℤ)) + 2 * (Fintype.card H : ℤ) ≤ ∑ c, (raw c : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hsave
    push_cast at h
    exact h
  have h2 : (D.card : ℤ) ≤ Fintype.card H := by exact_mod_cast hD'
  linarith

omit [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C] in
/-- A graph with the edges `E` has in each component at most one vertex more than edges. -/
theorem card_filter_quot_le {V E : Type*} [Fintype V] [Fintype E] (a b : E → V)
    [DecidableEq (Quot fun x y => ∃ e, a e = x ∧ b e = y)]
    (k : Quot fun x y => ∃ e, a e = x ∧ b e = y) :
    #{v | Quot.mk _ v = k} ≤
      #{e | Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) (b e) = k} + 1 := by
  obtain ⟨v₀, rfl⟩ := Quot.exists_rep k
  let G : SimpleGraph V := SimpleGraph.fromRel (fun x y => ∃ e, a e = x ∧ b e = y)
  have hR : ∀ x y, Relation.EqvGen (fun x y => ∃ e, a e = x ∧ b e = y) x y → G.Reachable x y := by
    intro x y h
    induction h with
    | rel x y h =>
      by_cases hxy : x = y
      · exact hxy ▸ SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hxy, Or.inl h⟩
    | refl x => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hG : ∀ x y, G.Reachable x y → Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) x =
    Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih =>
      rcases h.2 with h | h
      exacts [(Quot.sound h).trans ih, (Quot.sound h).symm.trans ih]
  set K := G.connectedComponentMk v₀
  have hK : ∀ v, v ∈ K.supp ↔ Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) v =
    Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) v₀ := fun v => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨hG _ _, fun h => hR _ _ (Quot.eq.1 h)⟩
  have hsurj : Nat.card K.toSimpleGraph.edgeSet ≤
    #{e | Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) (b e) =
      Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) v₀} := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard_of_injOn (s := K.toSimpleGraph.edgeSet)
      (t := (fun e => s(a e, b e)) ''
        (↑({e | Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) (b e)
          = Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) v₀} : Finset E) : Set E))
      (Sym2.map Subtype.val) ?_ (Sym2.map.injective Subtype.val_injective).injOn
      ((Finset.finite_toSet _).image _)).trans (Set.ncard_image_le (Finset.finite_toSet _))
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      rcases hz.2 with ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩
      · exact ⟨e, by simpa [hb] using (hK _).1 y.2, by simp [ha, hb]⟩
      · exact ⟨e, by simpa [hb] using (hK _).1 x.2, by simp [ha, hb, Sym2.eq_swap]⟩
  have hcard := K.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hv : Nat.card K = #{v | Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) v =
    Quot.mk (fun x y => ∃ e, a e = x ∧ b e = y) v₀} := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => (hK v).trans (by simp))
  rw [hv] at hcard
  omega

end Canon.Sutured
