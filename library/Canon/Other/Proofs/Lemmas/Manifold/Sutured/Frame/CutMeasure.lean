import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Bookkeeping
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChildFrame
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Leading

/-!
# The counts of the frames of children

Let a frame be in position for a sheet. At small width a child that lacks a core has a lower
family of labels. Otherwise the bottom of each square is in one piece of it, so the crossings of
the squares of the child are not more; if they are as many the other pieces of the squares have
index zero and the total index is not more; if that is as much each positive disc has a positive
piece in the child, so the positive discs are not fewer.

## Main results

* `Canon.Sutured.Frame.IsPositioned.eventually_lower_or_balanced`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

/-- The pieces of a disc in a part of the manifold are those of all the discs that lie in it. -/
private theorem image_components_inter {D : Set N} (hD : D ∈ F.discs) (B : Set N) :
    connectedComponentIn (D ∩ B) '' (D ∩ B) =
      {E ∈ connectedComponentIn (discSet P F.core F.disc ∩ B) '' (discSet P F.core F.disc ∩ B) |
        E ⊆ D} := by
  have hDs := F.subset_discSet hD
  have key : ∀ x ∈ D ∩ B, connectedComponentIn (discSet P F.core F.disc ∩ B) x ⊆ D ∧
      connectedComponentIn (D ∩ B) x = connectedComponentIn (discSet P F.core F.disc ∩ B) x := by
    intro x hx
    have hsub : connectedComponentIn (discSet P F.core F.disc ∩ B) x ⊆ D :=
      F.eq_of_mem_discs hD hx.1 ▸ connectedComponentIn_mono x inter_subset_left
    refine ⟨hsub, (connectedComponentIn_mono x (inter_subset_inter_left _ hDs)).antisymm ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hDs hx.1, hx.2⟩)
      fun y hy => ⟨hsub hy, (connectedComponentIn_subset _ _ hy).2⟩
  ext E
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ⟨hDs hx.1, hx.2⟩, (key x hx).2.symm⟩, (key x hx).2 ▸ (key x hx).1⟩
  · rintro ⟨⟨x, hx, rfl⟩, hsub⟩
    have hxD : x ∈ D := hsub (mem_connectedComponentIn hx)
    exact ⟨x, ⟨hxD, hx.2⟩, (key x ⟨hxD, hx.2⟩).2⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- In position the pieces of the discs are finitely many and their indices add up disc by disc. -/
private theorem eventually_pieces (hφ : P.IsSheet φ) (hpos : F.IsPositioned φ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
        (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y})).Finite ∧
      ∀ D ∈ F.discs, ∑ᶠ E ∈ {E ∈ connectedComponentIn
          (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
          (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) | E ⊆ D},
        (((E ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard : ℤ) - 2) =
        ((D ∩ P.sutures).ncard : ℤ) - 2 := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D ∈ F.discs,
      (connectedComponentIn (D ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
        (D ∩ {y | 0 ≤ P.cutHeight φ δ y})).Finite ∧
      ∑ᶠ E ∈ connectedComponentIn (D ∩ {y | 0 ≤ P.cutHeight φ δ y}) ''
          (D ∩ {y | 0 ≤ P.cutHeight φ δ y}),
        (((E ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard : ℤ) - 2) =
      ((D ∩ P.sutures).ncard : ℤ) - 2 :=
    (eventually_all_finite F.finite_discs).2 fun D hD => by
      have hDs := F.subset_discSet hD
      filter_upwards [F.eventually_ncard_pieces hφ hD hpos.off_cores
        (fun x hx => hpos.transverse x (hDs hx)) fun x hx => hpos.transverse_edge x (hDs hx),
        hpos.sum_pieces_index hφ hD] with δ h₁ h₂ using ⟨h₁.1, h₂⟩
  filter_upwards [h] with δ hδ
  refine ⟨(F.finite_discs.biUnion fun D hD => (hδ D hD).1).subset ?_, fun D hD => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hD : connectedComponentIn (discSet P F.core F.disc) x ∈ F.discs :=
      mem_image_of_mem _ hx.1
    refine mem_biUnion hD ?_
    rw [image_components_inter hD]
    exact ⟨mem_image_of_mem _ hx, connectedComponentIn_mono x inter_subset_left⟩
  · have h := (hδ D hD).2
    rw [image_components_inter hD] at h
    exact h

namespace IsPositioned

variable [SigmaCompactSpace N] (hφ : P.IsSheet φ) (hpos : F.IsPositioned φ)
include hφ hpos

/-- At small width each child has a frame with the pieces of the discs which is lower in the
leading entries, or has all cores, all the index and a positive part of each positive disc. -/
theorem eventually_lower_or_balanced
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∃ F' : Frame O P',
      F'.disc = F.disc ∧
      discSet P' F'.core F'.disc = P'.side ∩ discSet P F.core F.disc ∧
      (∃ e : Fin F'.card → Fin F.card, Injective e ∧
        (∀ j, F'.core j = F.core (e j) ∧ F'.label j = F.label (e j)) ∧
        range e = {i | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}) ∧
      (LeadingLT O F'.leading F.leading ∨
        (∀ i, ∃ j, F'.core j = F.core i) ∧
        Finset.univ.val.map F'.label = Finset.univ.val.map F.label ∧
        F'.collarIndex = F.collarIndex ∧ F'.total = F.total ∧
        F'.posDiscs.ncard = F.posDiscs.ncard ∧ F.posDiscs.ncard ≤ F.total ∧
        (∀ D ∈ F.posDiscs, ∃ E ∈ F'.posDiscs, E ⊆ D) ∧
        ∀ E ∈ F'.posDiscs, ∃ D ∈ F.posDiscs, E ⊆ D) := by
  classical
  filter_upwards [hpos.eventually_exists_childFrame hφ hinc, eventually_pieces hφ hpos,
    hpos.eventually_cut_cores hφ, hpos.two_le_crossings]
    with ε hchild ⟨hfin, hsum⟩ ⟨hconn, _, _, _, hbottom⟩ htwo P' hc
  obtain ⟨F', hdisc, ⟨e, heinj, he, herange⟩, hdiscSet⟩ := hchild P' hc
  refine ⟨F', hdisc, hdiscSet, ⟨e, heinj, he, herange⟩, ?_⟩
  by_cases hall : ∀ i, i ∈ range e
  swap
  · -- a core is missing
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine .inl (Prod.Lex.left _ _ ?_)
    refine ⟨Finset.univ.val.map F'.label, 0,
      (Finset.univ \ Finset.univ.map ⟨e, heinj⟩).val.map F.label, ?_, (add_zero _).symm, ?_,
      fun y hy => absurd hy (Multiset.notMem_zero y)⟩
    · intro h0
      rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 (h0 (Finset.mem_univ i₀))
      exact hi₀ ⟨j, hj⟩
    · have hsplit : (Finset.univ : Finset (Fin F.card)).val =
          (Finset.univ.map ⟨e, heinj⟩).val + (Finset.univ \ Finset.univ.map ⟨e, heinj⟩).val := by
        rw [← Finset.disjUnion_val _ _ Finset.disjoint_sdiff, Finset.disjUnion_eq_union,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hsplit, Multiset.map_add, Finset.map_val, Multiset.map_map]
      exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun j _ => ((he j).2).symm) rfl
  have hlabel : Finset.univ.val.map F'.label = Finset.univ.val.map F.label := by
    have hbij : Bijective e := ⟨heinj, hall⟩
    rw [← (Finset.map_univ_equiv (Equiv.ofBijective e hbij)), Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ => (he j).2
  -- the pieces
  set S := {y | P.cutHeight φ ε y = 0 ∧ P.cutSign φ y = 0}
  set A := discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ ε y}
  set Z := {y | ∃ i, F.core i y = 0}
  let β := ↥hfin.toFinset
  have hβ : ∀ b : β, (b : Set N) ∈ connectedComponentIn A '' A := fun b =>
    hfin.mem_toFinset.1 b.2
  have hEne : ∀ E ∈ connectedComponentIn A '' A, E.Nonempty ∧ E ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, connectedComponentIn_subset _ _⟩
  -- the discs of the child are the pieces in it
  have hAside : P'.side ∩ discSet P F.core F.disc = P'.side ∩ A :=
    Set.ext fun y => ⟨fun h => ⟨h.1, h.2, hc.cutHeight_nonneg h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have hdiscs' : ∀ E, E ∈ F'.discs ↔ E ∈ connectedComponentIn A '' A ∧ E ⊆ P'.side := by
    intro E
    have hcomp : ∀ x ∈ P'.side ∩ A, connectedComponentIn (P'.side ∩ A) x =
        connectedComponentIn A x := fun x hx =>
      hc.connectedComponentIn_inter_side inter_subset_right hx.2 hx.1
    rw [discs, hdiscSet, hAside]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.2, (hcomp x hx).symm⟩,
        (connectedComponentIn_subset _ _).trans inter_subset_left⟩
    · rintro ⟨⟨x, hx, rfl⟩, hsub⟩
      have hxs : x ∈ P'.side ∩ A := ⟨hsub (mem_connectedComponentIn hx), hx⟩
      exact ⟨x, hxs, hcomp x hxs⟩
  have hsut : ∀ E ⊆ P'.side, E ∩ P'.sutures = E ∩ S := fun E hE => by
    rw [hc.sutures_eq, hc.edge_eq]
    ext y
    exact ⟨fun h => ⟨h.1, h.2.1.2, h.2.2⟩, fun h => ⟨h.1, ⟨hE h.1, h.2.1⟩, h.2.2⟩⟩
  -- what reaches a core lies in the child
  have hbot : ∀ E ∈ connectedComponentIn A '' A, (E ∩ Z).Nonempty → E ⊆ P'.side := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hyE, i, hi⟩
    obtain ⟨hyD, hyc⟩ := connectedComponentIn_subset _ _ hyE
    obtain ⟨w, hw, hw'⟩ : ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty := herange.le (hall i)
    have hys : y ∈ P'.side := hc.subset_side_of_isPreconnected (hconn i).2 (fun v hv => hv.2.2)
      ⟨w, ⟨(hc.side_subset hw').1.le, hw, hc.cutHeight_nonneg hw'⟩, hw'⟩
      ⟨hyD.1.1, hi.ge, hyc⟩
    exact hc.subset_side_of_isPreconnected isPreconnected_connectedComponentIn
      (fun v hv => (connectedComponentIn_subset _ _ hv).2) ⟨y, hyE, hys⟩
  have hsq' : ∀ E, E ∈ F'.squares ↔ E ∈ connectedComponentIn A '' A ∧ (E ∩ Z).Nonempty := by
    refine fun E => ⟨?_, fun ⟨hE, y, hyE, i, hi⟩ =>
      ⟨(hdiscs' E).2 ⟨hE, hbot E hE ⟨y, hyE, i, hi⟩⟩, ?_⟩⟩
    · rintro ⟨hE, j, y, hyE, hy⟩
      exact ⟨((hdiscs' E).1 hE).1, y, hyE, e j, (congrFun (he j).1 y).symm.trans hy⟩
    · obtain ⟨j, rfl⟩ := hall i
      exact ⟨j, y, hyE, (congrFun (he j).1 y).trans hi⟩
  -- which disc a piece is in, and the weights
  let p : β → Set N := fun b =>
    connectedComponentIn (discSet P F.core F.disc) (hEne _ (hβ b)).1.some
  have hp : ∀ b : β, p b ∈ F.discs ∧ (b : Set N) ⊆ p b := fun b => by
    obtain ⟨x, hx, hb⟩ := hβ b
    have key : ∀ y ∈ (b : Set N),
        (b : Set N) ⊆ connectedComponentIn (discSet P F.core F.disc) y := by
      rw [← hb]
      intro y hy
      rw [← connectedComponentIn_eq (connectedComponentIn_mono x inter_subset_left hy)]
      exact connectedComponentIn_mono x inter_subset_left
    exact ⟨mem_image_of_mem _ ((hEne _ (hβ b)).2 (hEne _ (hβ b)).1.some_mem).1,
      key _ (hEne _ (hβ b)).1.some_mem⟩
  have hpeq : ∀ (b : β) {D}, D ∈ F.discs → ((b : Set N) ⊆ D ↔ p b = D) := fun b D hD =>
    ⟨fun h => F.eq_of_mem_discs hD (h (hEne _ (hβ b)).1.some_mem), fun h => h ▸ (hp b).2⟩
  let isBot : β → Prop := fun b => ((b : Set N) ∩ Z).Nonempty
  let g : β → ℕ := fun b =>
    if isBot b then ((b : Set N) ∩ S).ncard else ((b : Set N) ∩ S).ncard - 2
  let f : Set N → ℕ := fun D =>
    if D ∈ F.squares then (D ∩ P.sutures).ncard else (D ∩ P.sutures).ncard - 2
  have htwo' : ∀ b : β, ¬ isBot b → 2 ≤ ((b : Set N) ∩ S).ncard := fun b hb => by
    obtain ⟨x, hx, hxb⟩ := hβ b
    have h := htwo x hx fun i => disjoint_left.2 fun y hy hy' => hb ⟨y, hxb ▸ hy, i, hy'⟩
    rwa [hxb] at h
  -- one piece of each square reaches the cores, and none of a free disc
  have huniq : ∀ D ∈ F.squares, ∃ q : β, ∀ b : β, p b = D ∧ isBot b ↔ b = q := by
    rintro D ⟨hD, i, y, hyD, hy⟩
    obtain ⟨x, hx, rfl⟩ := id hD
    obtain ⟨hpre, hne⟩ := hbottom x hx
    obtain ⟨w, ⟨hwD, hwc⟩, hwZ⟩ := hne ⟨y, hyD, i, hy⟩
    have hwA : w ∈ A := ⟨connectedComponentIn_subset _ _ hwD, hwc⟩
    let q : β := ⟨connectedComponentIn A w, hfin.mem_toFinset.2 (mem_image_of_mem _ hwA)⟩
    refine ⟨q, fun b => ⟨fun ⟨hbD, v, hvb, hvZ⟩ => Subtype.ext ?_, ?_⟩⟩
    · obtain ⟨z, hz, hzb⟩ := hβ b
      have hvA : v ∈ A := (hEne _ (hβ b)).2 hvb
      show (b : Set N) = connectedComponentIn A w
      rw [← hzb] at hvb ⊢
      rw [connectedComponentIn_eq hvb]
      refine (connectedComponentIn_eq (hpre.subset_connectedComponentIn ⟨⟨hwD, hwc⟩, hwZ⟩
        (show _ ⊆ A from fun u hu => ⟨connectedComponentIn_subset _ _ hu.1.1, hu.1.2⟩)
        ⟨⟨?_, hvA.2⟩, hvZ⟩)).symm
      exact hbD ▸ (hp b).2 (hzb ▸ hvb)
    · intro hbq
      subst hbq
      refine ⟨?_,
        (⟨w, mem_connectedComponentIn hwA, hwZ⟩ : (connectedComponentIn A w ∩ Z).Nonempty)⟩
      refine F.eq_of_mem_discs hD ?_
      rw [connectedComponentIn_eq hwD]
      exact connectedComponentIn_mono w inter_subset_left (hEne _ (hβ q)).1.some_mem
  have hfree : ∀ b : β, p b ∉ F.squares → ¬ isBot b := fun b hb ⟨y, hy, i, hi⟩ =>
    hb ⟨(hp b).1, i, y, (hp b).2 hy, hi⟩
  have hconserved : ∀ D ∈ F.discs, ∑ b with p b = D, g b = f D := by
    intro D hD
    have hz : ∑ b with p b = D, ((((b : Set N) ∩ S).ncard : ℤ) - 2) =
        ((D ∩ P.sutures).ncard : ℤ) - 2 := by
      have hfinD : {E ∈ connectedComponentIn A '' A | E ⊆ D}.Finite :=
        hfin.subset fun E hE => hE.1
      refine (Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum
        (fun E : Set N => ((E ∩ S).ncard : ℤ) - 2) hfinD).symm).trans (hsum D hD)
      refine Finset.sum_bij (fun b _ => (b : Set N)) (fun b hb => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun E hE => ?_) fun _ _ => rfl
      · exact (Set.Finite.mem_toFinset _).2 ⟨hβ b, (hpeq b hD).2 (Finset.mem_filter.1 hb).2⟩
      · obtain ⟨hE, hED⟩ := (Set.Finite.mem_toFinset _).1 hE
        let b : β := ⟨E, hfin.mem_toFinset.2 hE⟩
        exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpeq b hD).1 hED⟩, rfl⟩
    have hg : ∀ b : β, (g b : ℤ) = (((b : Set N) ∩ S).ncard : ℤ) - 2 +
        if isBot b then 2 else 0 := fun b => by
      by_cases hb : isBot b
      · simp [g, hb]
      · simp [g, hb, Nat.cast_sub (htwo' b hb)]
    have hgsum : ((∑ b with p b = D, g b : ℕ) : ℤ) =
        ((D ∩ P.sutures).ncard : ℤ) - 2 + ∑ b with p b = D, if isBot b then 2 else 0 := by
      rw [← hz, ← Finset.sum_add_distrib, Nat.cast_sum]
      exact Finset.sum_congr rfl fun b _ => hg b
    by_cases hDs : D ∈ F.squares
    · obtain ⟨q, hq⟩ := huniq D hDs
      have h2 : (∑ b with p b = D, if isBot b then (2 : ℤ) else 0) = 2 := by
        rw [← Finset.sum_filter, Finset.filter_filter, show ({b | p b = D ∧ isBot b} : Finset β) =
          {q} from Finset.ext fun b => by simp [hq b]]
        simp
      simp only [f, if_pos hDs]
      exact_mod_cast show ((∑ b with p b = D, g b : ℕ) : ℤ) = (D ∩ P.sutures).ncard by
        rw [hgsum, h2]; ring
    · obtain ⟨x, hx, rfl⟩ := id hD
      have h0 : (∑ b with p b = connectedComponentIn (discSet P F.core F.disc) x,
          if isBot b then (2 : ℤ) else 0) = 0 := Finset.sum_eq_zero fun b hb =>
        if_neg (hfree b ((Finset.mem_filter.1 hb).2 ▸ hDs))
      have hc2 := F.two_le_crossings x hx fun i => disjoint_left.2 fun y hy hy' =>
        hDs ⟨hD, i, y, hy, hy'⟩
      simp only [f, if_neg hDs]
      zify [hc2]
      rw [← Nat.cast_sum, hgsum, h0, add_zero]
  -- the squares
  let Asq : Finset (Set N) := (F.finite_discs.subset fun D hD => (hD : D ∈ F.squares).1).toFinset
  let Afree : Finset (Set N) :=
    (F.finite_discs.subset fun D hD => (hD : D ∈ F.freeDiscs).1).toFinset
  let Bsq : Finset β := {b | isBot b}
  let B : Finset β := {b | ¬ isBot b ∧ (b : Set N) ⊆ P'.side}
  have hAsq : ∀ D ∈ Asq, D ∈ F.squares ∧ f D = (D ∩ P.sutures).ncard := fun D hD => by
    simp only [Asq, Set.Finite.mem_toFinset] at hD
    exact ⟨hD, if_pos hD⟩
  have hAfree : ∀ D ∈ Afree, D ∈ F.freeDiscs ∧ f D = (D ∩ P.sutures).ncard - 2 := fun D hD => by
    simp only [Afree, Set.Finite.mem_toFinset] at hD
    exact ⟨hD, if_neg hD.2⟩
  have hsumsq : ∀ D ∈ Asq, ∑ b with p b = D, g b = f D := fun D hD =>
    hconserved D (hAsq D hD).1.1
  have hsumfree : ∀ D ∈ Afree, ∑ b with p b = D, g b = f D := fun D hD =>
    hconserved D (hAfree D hD).1.1
  have hBsq : ∀ b ∈ Bsq, p b ∈ Asq := fun b hb => by
    simp only [Asq, Set.Finite.mem_toFinset]
    exact not_not.1 fun h => hfree b h (Finset.mem_filter.1 hb).2
  have hcollar : F.collarIndex = ∑ D ∈ Asq, f D := by
    rw [collarIndex, finsum_mem_eq_finite_toFinset_sum _ (F.finite_discs.subset fun D hD => hD.1)]
    exact Finset.sum_congr rfl fun D hD => (hAsq D hD).2.symm
  have hcollar' : F'.collarIndex = ∑ b ∈ Bsq, g b := by
    have hset : F'.squares = Subtype.val '' (Bsq : Set β) := by
      ext E
      rw [hsq']
      exact ⟨fun h => ⟨⟨E, hfin.mem_toFinset.2 h.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩, rfl⟩, by
        rintro ⟨b, hb, rfl⟩
        exact ⟨hβ b, (Finset.mem_filter.1 hb).2⟩⟩
    rw [collarIndex, hset, finsum_mem_image Subtype.val_injective.injOn, finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : isBot b := (Finset.mem_filter.1 hb).2
    rw [hsut _ (hbot _ (hβ b) hb')]
    simp [g, hb']
  have hfree' : F'.freeDiscs = Subtype.val '' (B : Set β) := by
    ext E
    constructor
    · rintro ⟨hE, hns⟩
      obtain ⟨hE₁, hE₂⟩ := (hdiscs' E).1 hE
      exact ⟨⟨E, hfin.mem_toFinset.2 hE₁⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun h => hns ((hsq' E).2 ⟨hE₁, h⟩), hE₂⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨-, hb₁, hb₂⟩ := Finset.mem_filter.1 hb
      exact ⟨(hdiscs' _).2 ⟨hβ b, hb₂⟩, fun h => hb₁ ((hsq' _).1 h).2⟩
  have hgB : ∀ b ∈ B, g b = ((b : Set N) ∩ P'.sutures).ncard - 2 := fun b hb => by
    obtain ⟨-, hb₁, hb₂⟩ := Finset.mem_filter.1 hb
    rw [hsut _ hb₂]
    simp [g, hb₁]
  have hle := sum_le_of_conserved hsumsq hBsq
  rw [← hcollar, ← hcollar'] at hle
  rcases hle.lt_or_eq with hlt | heq
  · exact .inl (Prod.lex_def.2 (.inr ⟨hlabel, .left _ _ hlt⟩))
  -- the free discs
  have hzero : ∀ b, p b ∈ Asq → ¬ isBot b → g b = 0 := fun b hb hn =>
    eq_zero_of_sum_eq hsumsq hBsq (by rw [← hcollar, ← hcollar', heq]) hb
      fun h => hn (Finset.mem_filter.1 h).2
  have hpf : ∀ b, p b ∉ Asq → p b ∈ Afree := fun b hb => by
    simp only [Asq, Afree, Set.Finite.mem_toFinset] at hb ⊢
    exact ⟨(hp b).1, hb⟩
  let B' : Finset β := {b ∈ B | p b ∈ Afree}
  have hB' : ∀ b ∈ B', p b ∈ Afree := fun b hb => (Finset.mem_filter.1 hb).2
  have hsumB : ∑ b ∈ B', g b = ∑ b ∈ B, g b := by
    refine Finset.sum_filter_of_ne fun b hb hne => hpf b fun h => hne ?_
    exact hzero b h (Finset.mem_filter.1 hb).2.1
  have htotal : F.total = ∑ D ∈ Afree, f D := by
    rw [total, finsum_mem_eq_finite_toFinset_sum _ (F.finite_discs.subset fun D hD => hD.1)]
    exact Finset.sum_congr rfl fun D hD => (hAfree D hD).2.symm
  have htotal' : F'.total = ∑ b ∈ B, g b := by
    rw [total, hfree', finsum_mem_image Subtype.val_injective.injOn, finsum_mem_coe_finset]
    exact Finset.sum_congr rfl fun b hb => (hgB b hb).symm
  have hle' : F'.total ≤ F.total := by
    rw [htotal, htotal', ← hsumB]
    exact sum_le_of_conserved hsumfree hB'
  rcases hle'.lt_or_eq with hlt | heq'
  · exact .inl (Prod.lex_def.2 (.inr ⟨hlabel, Prod.lex_def.2 (.inr ⟨heq, .left _ _ hlt⟩)⟩))
  have heqB : ∑ b ∈ B', g b = ∑ D ∈ Afree, f D := by rw [hsumB, ← htotal', heq', htotal]
  have hposA : F.posDiscs = (({D ∈ Afree | 0 < f D} : Finset (Set N)) : Set (Set N)) := by
    ext D
    simp only [Finset.coe_filter, Afree, Set.Finite.mem_toFinset, mem_ofPred_eq, posDiscs]
    refine and_congr_right fun hD => ?_
    simp only [f, if_neg hD.2]
    omega
  have hposB : F'.posDiscs =
      Subtype.val '' (({b ∈ B' | 0 < g b} : Finset β) : Set β) := by
    ext E
    simp only [posDiscs, hfree', mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.coe_filter]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h2⟩
      have hgp : 0 < g b := by rw [hgB b hb]; omega
      refine ⟨b, ⟨Finset.mem_filter.2 ⟨hb, hpf b fun h => hgp.ne' ?_⟩, hgp⟩, rfl⟩
      exact hzero b h (Finset.mem_filter.1 hb).2.1
    · rintro ⟨b, ⟨hb, hgp⟩, rfl⟩
      have hbB := (Finset.mem_filter.1 hb).1
      rw [hgB b hbB] at hgp
      exact ⟨⟨b, hbB, rfl⟩, by omega⟩
  have hcardle : F.posDiscs.ncard ≤ F'.posDiscs.ncard := by
    rw [hposA, hposB, ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset,
      ncard_coe_finset]
    exact card_pos_le_of_sum_eq hsumfree hB' heqB
  have hmax : F'.posDiscs.ncard ≤ F'.total := by
    rw [hposB, ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset, htotal',
      ← hsumB, Finset.card_eq_sum_ones]
    calc ∑ _b ∈ B' with 0 < g _b, 1 ≤ ∑ b ∈ B' with 0 < g b, g b :=
          Finset.sum_le_sum fun b hb => (Finset.mem_filter.1 hb).2
      _ ≤ ∑ b ∈ B', g b := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases hcard : F'.total - F'.posDiscs.ncard < F.total - F.posDiscs.ncard
  · exact .inl (Prod.lex_def.2 (.inr ⟨hlabel, Prod.lex_def.2 (.inr ⟨heq,
      Prod.lex_def.2 (.inr ⟨heq', .left _ _ hcard⟩)⟩)⟩))
  have hcardeq : F'.posDiscs.ncard = F.posDiscs.ncard := by omega
  refine .inr ⟨fun i => ?_, hlabel, heq, heq', hcardeq, by omega, fun D hD => ?_, fun E hE => ?_⟩
  · obtain ⟨j, rfl⟩ := hall i
    exact ⟨j, (he j).1⟩
  · rw [hposA, Finset.coe_filter] at hD
    obtain ⟨hDA, hDpos⟩ := hD
    obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ b with p b = D, g b ≠ 0 by rw [hsumfree D hDA]; omega)
    have hbD : p b = D := (Finset.mem_filter.1 hb).2
    have hbB : b ∈ B' := by_contra fun h =>
      hne (eq_zero_of_sum_eq hsumfree hB' heqB (hbD.symm ▸ hDA) h)
    refine ⟨b, ?_, hbD ▸ (hp b).2⟩
    rw [hposB]
    exact ⟨b, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hbB, Nat.pos_of_ne_zero hne⟩), rfl⟩
  · rw [hposB] at hE
    obtain ⟨b, hb, rfl⟩ := hE
    obtain ⟨hb', hgp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    refine ⟨p b, ?_, (hp b).2⟩
    rw [hposA]
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hB' b hb', ?_⟩)
    rw [← hsumfree _ (hB' b hb')]
    exact lt_of_lt_of_le hgp (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ b, rfl⟩))

end IsPositioned

end Canon.Sutured.Frame

end
