import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Data
import Mathlib.Topology.Separation.Lemmas

/-!
# Box moves have finite data

There are finitely many data of each weight, and every box move of weight at least `w` is a move
with data of weight at least `w`.

## Main statements

* `Canon.SlabTangle.finite_moveData`: the data on `N + 2` slots are finitely many;
* `Canon.SlabTangle.MoveData.le_weight`: `N` is below the weight of data on `N + 2` slots;
* `Canon.SlabTangle.IsBoxMove.exists_isDataMove`: every box move has data.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The tree words on a given number of slots are finitely many. -/
theorem BraidWord.finite_isTreeWord (N : ℕ) :
    {w : BraidWord (N + 2) | BraidWord.IsTreeWord N w}.Finite := by
  induction N with
  | zero =>
    refine (Set.finite_singleton (brunnianWord 0)).subset fun w hw => ?_
    cases hw
    rfl
  | succ N ih =>
    refine (Set.finite_iUnion fun i : Fin (N + 2) => ih.image fun x : BraidWord (N + 2) =>
      x.map (fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++ lastClasp i ++
        invWord (x.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
          invWord (lastClasp i)).subset fun w hw => ?_
    cases hw with
    | grow hx i => exact mem_iUnion.2 ⟨i, _, hx, rfl⟩

namespace SlabTangle

variable {n h : ℕ}

/-- The data on a given number of slots are finitely many. -/
theorem finite_moveData (N : ℕ) : Finite (MoveData n h N) := by
  have hwords : {w : BraidWord (N + 2) |
      BraidWord.IsTreeWord N w ∨ BraidWord.IsTreeWord N (BraidWord.invWord w)}.Finite :=
    (BraidWord.finite_isTreeWord N).union <|
      ((BraidWord.finite_isTreeWord N).image BraidWord.invWord).subset fun w hw =>
        ⟨_, hw, by simp [BraidWord.invWord, List.map_reverse, Function.comp_def]⟩
  have := hwords.to_subtype
  refine Finite.of_injective (fun d : MoveData n h N =>
    ((⟨d.word, d.isTreeWord⟩ : {w : BraidWord (N + 2) |
        BraidWord.IsTreeWord N w ∨ BraidWord.IsTreeWord N (BraidWord.invWord w)}),
      d.colour, d.le)) fun d d' hd => ?_
  cases d
  cases d'
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hd
  simp [hd.1, hd.2.1, hd.2.2]

/-- The number of nodes is below the weight. -/
theorem MoveData.le_weight {N : ℕ} (d : MoveData n h N) : N + 1 ≤ d.weight := by
  have h1 : d.obstacles.card < N + 2 := by
    simpa using Finset.card_lt_card (d.obstacles.ssubset_univ_iff.2 d.obstacles_ne_univ)
  simp only [weight]
  omega

private lemma mem_component {γ : SlabTangle n h} {k : Fin n ⊕ Fin h} {y : V}
    (hy : y 2 ∈ Icc (0 : ℝ) 1)
    (hk : Sum.elim (fun i => y ∈ γ.toFun i '' Icc 0 1)
      (fun j : Fin h => y 0 = ((n + j : ℕ) : ℝ) + 1 ∧ y 1 = 0) k) :
    ∃ s ∈ Icc (0 : ℝ) 1, γ.component k s = y := by
  rcases k with i | j
  · exact hk
  · refine ⟨y 2, hy, ?_⟩
    ext a
    fin_cases a <;> simp [component, hk.1, hk.2]

/-- Every box move is a move with data of at least its weight. -/
theorem IsBoxMove.exists_isDataMove {w : ℕ} {γ γ' : SlabTangle n h} (hm : IsBoxMove w γ γ') :
    ∃ (N : ℕ) (d : MoveData n h N), w ≤ d.weight ∧ IsDataMove d γ γ' := by
  classical
  obtain ⟨N, t, obst, X, e, ht, ho, hw, hX, he⟩ := hm
  obtain ⟨hemb, hslab, hfix, himg, himg', hag⟩ := he
  have hsub : ∀ p : Fin (N + 2), slot p ⊆ slotBox (N + 2) := by
    rintro p _ ⟨z, hz, rfl⟩
    have hp : (p : ℝ) + 1 ≤ (N : ℝ) + 2 := by
      exact_mod_cast (p.isLt : (p : ℕ) + 1 ≤ N + 2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      simp [BraidWord.strand, BraidWord.strandX, BraidWord.strandY] <;>
      first | positivity | exact hp | exact hz | linarith
  have hinj : Function.Injective e := hemb.1.injective
  -- Each slot lies in one component, a fixed line exactly at the obstacles.
  have hcomp : ∀ p, ∃ k : Fin n ⊕ Fin h, (k.isRight = true ↔ p ∈ obst) ∧
      ∀ q ∈ e '' slot p, Sum.elim (fun i => q ∈ γ.toFun i '' Icc 0 1)
        (fun j : Fin h => q 0 = ((n + j : ℕ) : ℝ) + 1 ∧ q 1 = 0) k := by
    intro p
    have hcon : IsPreconnected (e '' slot p) :=
      (isPreconnected_Icc.image _ (BraidWord.contDiff_strand _ _).continuous.continuousOn).image _
        hemb.1.continuous.continuousOn
    have hne : (e '' slot p).Nonempty :=
      ((nonempty_Icc.2 (by norm_num)).image _).image _
    obtain ⟨q₀, hq₀⟩ := hne
    by_cases hp : p ∈ obst
    · have hmem : ∀ q ∈ e '' slot p, q ∈ fixedLines n h := by
        rintro q ⟨x, hx, rfl⟩
        exact (hfix.symm.subset (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, hx⟩))).1
      obtain ⟨j, hj0, hj1⟩ := hmem q₀ hq₀
      refine ⟨.inr j, by simp [hp], fun q hq => ⟨?_, ?_⟩⟩
      · have hf : ContinuousOn (fun q : V => q 0) (e '' slot p) := by fun_prop
        have hfin : ((fun q : V => q 0) '' (e '' slot p)).Finite :=
          (finite_range fun j : Fin h => ((n + j : ℕ) : ℝ) + 1).subset <| by
            rintro _ ⟨q, hq, rfl⟩
            obtain ⟨j, hj, -⟩ := hmem q hq
            exact ⟨j, hj.symm⟩
        exact ((Set.Countable.isTotallyDisconnected hfin.countable) _ subset_rfl (hcon.image _ hf)
          ⟨q, hq, rfl⟩ ⟨q₀, hq₀, rfl⟩).trans hj0
      · obtain ⟨-, -, hq1⟩ := hmem q hq
        exact hq1
    · have hmem : e '' slot p ⊆ γ.image := by
        rintro q ⟨x, hx, rfl⟩
        exact (himg.symm.subset (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, hx⟩))).1
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem hq₀)
      refine ⟨.inl i, by simp [hp], fun q hq => ?_⟩
      by_contra hqi
      have hclosed : ∀ j, IsClosed (γ.toFun j '' Icc 0 1) := fun j =>
        (isCompact_Icc.image (γ.smooth j).continuous).isClosed
      obtain ⟨z, -, hzi, hz⟩ := isPreconnected_closed_iff.1 hcon _ _ (hclosed i)
        ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hclosed j)
        (fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hmem hz)
          rcases eq_or_ne j i with rfl | hji
          · exact .inl hj
          · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
        ⟨q₀, hq₀, hi⟩ (by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hmem hq)
          exact ⟨q, hq, mem_iUnion₂.2 ⟨j, fun hji => hqi (hji ▸ hj), hj⟩⟩)
      obtain ⟨j, hji, s, hs, hsz⟩ := mem_iUnion₂.1 hz
      obtain ⟨r, hr, hrz⟩ := hzi
      exact hji (γ.injective j i s hs r hr (hsz.trans hrz.symm)).1
  choose k hk hkc using hcomp
  have hends : ∀ a : Fin (N + 2) × Bool, ∃ s ∈ Icc (0 : ℝ) 1, γ.component (k a.1) s =
      e (BraidWord.strand ([] : BraidWord (N + 2)) a.1 (if a.2 then 2 else -1)) := fun a => by
    have hm : BraidWord.strand ([] : BraidWord (N + 2)) a.1 (if a.2 then 2 else -1) ∈
        slot a.1 := mem_image_of_mem _ (by cases a.2 <;> norm_num)
    exact mem_component (Ioo_subset_Icc_self (hslab _ (hsub _ hm)))
      (hkc _ _ (mem_image_of_mem e hm))
  choose s hs hse using hends
  have hinl : ∃ p i, k p = Sum.inl i := by
    obtain ⟨p, hp⟩ : ∃ p, p ∉ obst := by simpa [Finset.eq_univ_iff_forall] using ho
    cases hkp : k p with
    | inl i => exact ⟨p, i, hkp⟩
    | inr j => exact absurd ((hk p).1 (by simp [hkp])) hp
  let d : MoveData n h N :=
    ⟨t, ht, k, hinl, fun a b => decide (k a.1 = k b.1 ∧ s a ≤ s b)⟩
  have hobst : d.obstacles = obst := by
    ext p
    simp [MoveData.obstacles, d, hk]
  refine ⟨N, d, by rw [MoveData.weight, hobst]; exact hw, X, e, s, by rw [hobst]; exact hX, ?_,
    fun a => ⟨hs a, hse a⟩, fun a b => decide_eq_true_iff⟩
  rw [hobst]
  exact ⟨hemb, hslab, hfix, himg, himg', hag⟩

end SlabTangle

end Canon
