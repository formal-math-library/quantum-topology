/-
Two non-separating gluings with one value.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Cut
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels

/-!
# The fibre product of non-separating gluing with itself

Two curves with two marked points which glue to one curve are equal or differ by the exchange of
the two points, or each has the node made by the other: then both come from one curve with four
points or from two curves with two each.

## Main results

* `StableMappingClass.Recon.IsGluingHomeomorph.exists_of_glueNonsep_eq_glueNonsep`.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon.IsGluingHomeomorph

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) {g' n : ℕ}
include he

/-- A curve whose node and new pair separate each other is glued of two curves with two points
each, and so is the curve with the node as its pair. -/
theorem exists_split_of_separated {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {x y : M.space g' (n + 2)} {P : Set (Sym2 X)} {m : Fin n → X}
    {U V : Set X} {a b p q : X}
    (hx : IsPresentedIn M e x P (Fin.snoc (Fin.snoc m a : Fin (n + 1) → X) b) U)
    (hpq : s(p, q) ∈ P)
    (hy : IsPresentedIn M e y ((P \ {s(p, q)}) ∪ {s(a, b)})
      (Fin.snoc (Fin.snoc m p : Fin (n + 1) → X) q) U)
    (hVU : V ⊆ U) (hV : IsOpen V) (hV' : IsOpen (U \ V))
    (hP : ∀ u v, s(u, v) ∈ P \ {s(p, q)} → (u ∈ V ↔ v ∈ V))
    (ha : a ∈ V) (hb : b ∉ V) (hp : p ∈ V) (hq : q ∉ V) :
    ∃ (t : LegSplit g' n 1 1) (w : M.space t.genusFst (t.legs.card + 1 + 1) ×
        M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
      labelGlue M t.genus_eq (splitPair t.label) w = x ∧
      labelGlue M t.genus_eq (splitPair t.label)
        (M.relabel (g := t.genusFst)
            (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1))) w.1,
          M.relabel (g := t.genusSnd)
            (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1))) w.2) =
        y := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun j => m j ∈ V
  let l : Fin s.card ⊕ Fin sᶜ.card ≃ Fin n := finSumEquivOfFinset rfl rfl
  have hl₁ : ∀ i, m (l (Sum.inl i)) ∈ V := fun i =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem s rfl i)).2
  have hl₂ : ∀ i, m (l (Sum.inr i)) ∉ V := fun i hi =>
    Finset.mem_compl.1 (Finset.orderEmbOfFin_mem sᶜ rfl i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨g₁, g₂, hg, w₁, w₂, hw, hwx⟩ := hx.exists_isSplitAt he hpq hVU hV hV' hp hq hP
    (splitPair l) (fun i => by
      induction i using Fin.lastCases with
      | last => simpa [splitPair_inl_last] using ha
      | cast i => simpa [splitPair_inl_castSucc] using hl₁ i)
    (fun i => by
      induction i using Fin.lastCases with
      | last => simpa [splitPair_inr_last] using hb
      | cast i => simpa [splitPair_inr_castSucc] using hl₂ i)
  have s₁ := hw.fst.two_lt
  have s₂ := hw.snd.two_lt
  let t : LegSplit g' n 1 1 := ⟨g₁, g₂, s, hg, by omega, by omega⟩
  refine ⟨t, (w₁, w₂), hwx, ?_⟩
  dsimp only [t]
  refine ((he.presentedIn_labelGlue (he.presentedIn_relabel hw.fst _)
    (he.presentedIn_relabel hw.snd _) disjoint_sdiff_right hg (splitPair l)).congr ?_ (fun j => ?_)
    (union_sdiff_cancel hVU)).eq hy
  · rw [← inter_union_distrib_left, inter_eq_left.2 hw.cover]
    simp [splitPair_inl_last, splitPair_inr_last]
  · obtain ⟨i, rfl⟩ := (splitPair l).surjective j
    rw [Equiv.symm_apply_apply]
    rcases i with i | i <;> induction i using Fin.lastCases with
      | last => simp [splitPair_inl_last, splitPair_inr_last]
      | cast i => simp [splitPair_inl_castSucc, splitPair_inr_castSucc, swap_last_castSucc]

/-- **Two non-separating gluings with one value.** -/
theorem exists_of_glueNonsep_eq_glueNonsep {g : ℕ} (h : g' + 1 = g) {x y : M.space g' (n + 2)}
    (hxy : M.glueNonsep (n := n) h x = M.glueNonsep (n := n) h y) :
    y = x ∨ y = M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) x ∨
      (∃ (z : {z : Fin g' // (z : ℕ) + 1 = g'}) (w : M.space (z.1 : ℕ) (n + 2 + 2)),
        M.glueNonsep (n := n + 2) z.2 w = x ∧
          M.glueNonsep (n := n + 2) z.2 (M.relabel (g := (z.1 : ℕ)) (pairExchange n) w) = y) ∨
      ∃ (t : LegSplit g' n 1 1) (w : M.space t.genusFst (t.legs.card + 1 + 1) ×
          M.space t.genusSnd (t.legsᶜ.card + 1 + 1)),
        labelGlue M t.genus_eq (splitPair t.label) w = x ∧
        (labelGlue M t.genus_eq (splitPair t.label)
            (M.relabel (g := t.genusFst)
                (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1))) w.1,
              M.relabel (g := t.genusSnd)
                (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
                  (Fin.last (t.legsᶜ.card + 1))) w.2) = y ∨
          labelGlue M t.genus_eq (splitPair t.label)
            (M.relabel (g := t.genusFst)
                (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1))) w.1,
              M.relabel (g := t.genusSnd)
                (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
                  (Fin.last (t.legsᶜ.card + 1))) w.2) =
            M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) y) := by
  classical
  obtain ⟨C, hx⟩ := exists_isPresentedIn (M := M) (e := e) x
  obtain ⟨a, ha⟩ : ∃ a, C.mark (Fin.last n).castSucc = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, C.mark (Fin.last (n + 1)) = b := ⟨_, rfl⟩
  let m : Fin n → C.carrier := fun j => C.mark j.castSucc.castSucc
  have hx' : IsPresentedIn M e x C.nodePairs
      (Fin.snoc (Fin.snoc m a : Fin (n + 1) → C.carrier) b) univ := hx.congr rfl (fun j => by
    induction j using Fin.lastCases with
    | last => simp [hb]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [ha]
      | cast j => simp [m]) rfl
  have hglue : IsPresentedIn M e (M.glueNonsep (n := n) h y) (C.nodePairs ∪ {s(a, b)}) m univ :=
    hxy ▸ (he.presentedIn_glueNonsep hx' h).congr (by simp) (fun j => by simp) rfl
  obtain ⟨p, q, hpq, hy⟩ := he.exists_presentedIn_of_glueNonsep hglue
  have hab : s(a, b) ∉ C.nodePairs := fun hz => by
    simpa using hx'.mark_notMem hz (Fin.last (n + 1))
  rcases eq_or_ne s(p, q) s(a, b) with heq | hne
  · -- the same node
    rw [heq, union_sdiff_right, sdiff_singleton_eq_self hab] at hy
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (hy.eq hx')
    · refine .inr (.inl (hy.eq ((he.presentedIn_relabel hx' _).congr rfl (fun j => ?_) rfl)))
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simp [swap_last_castSucc]
  have hpq' : s(p, q) ∈ C.nodePairs := hpq.resolve_right hne
  have hP' : (C.nodePairs ∪ {s(a, b)}) \ {s(p, q)} = C.nodePairs \ {s(p, q)} ∪ {s(a, b)} := by
    rw [union_sdiff_distrib, sdiff_singleton_eq_self (s := {s(a, b)}) (by simpa using hne)]
  rw [hP'] at hy
  by_cases hconn : ∀ V, IsOpen V → IsOpen (univ \ V) →
      (∀ u v, s(u, v) ∈ C.nodePairs \ {s(p, q)} → (u ∈ V ↔ v ∈ V)) → p ∈ V → q ∈ V
  · -- the node does not separate
    obtain ⟨g'', h', w, hw, hwx⟩ := hx'.exists_glueNonsep_eq he hpq' hconn
    refine .inr (.inr (.inl ⟨⟨⟨g'', by omega⟩, h'⟩, w, hwx, ?_⟩))
    refine ((he.presentedIn_glueNonsep (he.presentedIn_relabel hw (pairExchange n)) h').congr
      ?_ (fun j => ?_) rfl).eq hy
    · simp [pairExchange_symm_two, pairExchange_symm_three]
    · induction j using Fin.lastCases with
      | last => simp [pairExchange_symm_one]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [pairExchange_symm_zero]
        | cast j => simp [pairExchange_symm_apply]
  -- the node separates
  push Not at hconn
  obtain ⟨V, hV, hV', hP, hpV, hqV⟩ := hconn
  have habV : ¬(a ∈ V ↔ b ∈ V) := fun hiff => hqV (hy.mem_of_mem hV hV' (fun u v huv => by
    rcases huv with huv | huv
    · exact hP u v huv
    · rcases Sym2.eq_iff.1 (mem_singleton_iff.1 huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hiff, hiff.symm]) (mem_univ p) hpV (mem_univ q))
  refine .inr (.inr (.inr ?_))
  by_cases haV : a ∈ V
  · have hbV : b ∉ V := fun hbV => habV (iff_of_true haV hbV)
    obtain ⟨t, w, h₁, h₂⟩ :=
      he.exists_split_of_separated hx' hpq' hy (subset_univ V) hV hV' hP haV hbV hpV hqV
    exact ⟨t, w, h₁, .inl h₂⟩
  · have hbV : b ∈ V := by_contra fun hbV => habV (iff_of_false haV hbV)
    have hy' := (he.presentedIn_relabel hy
      (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).congr
        (P' := C.nodePairs \ {s(q, p)} ∪ {s(a, b)}) (by rw [Sym2.eq_swap (a := q)])
        (m' := Fin.snoc (Fin.snoc m q : Fin (n + 1) → C.carrier) p) (fun j => by
          induction j using Fin.lastCases with
          | last => simp
          | cast j =>
            induction j using Fin.lastCases with
            | last => simp
            | cast j => simp [swap_last_castSucc]) rfl
    obtain ⟨t, w, h₁, h₂⟩ := he.exists_split_of_separated hx' (Sym2.eq_swap ▸ hpq') hy'
      (subset_univ Vᶜ) (compl_eq_univ_sdiff V ▸ hV') (by
        rw [sdiff_compl, univ_inter]
        exact hV)
      (fun u v huv => not_congr (hP u v (Sym2.eq_swap (a := q) ▸ huv))) haV (not_not.2 hbV) hqV
      (not_not.2 hpV)
    exact ⟨t, w, h₁, .inr h₂⟩

end StableMappingClass.Recon.IsGluingHomeomorph
