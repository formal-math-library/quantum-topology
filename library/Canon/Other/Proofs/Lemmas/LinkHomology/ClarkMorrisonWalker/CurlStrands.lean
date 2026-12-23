import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints

/-!
# The strands of a diagram with a curl

In the oriented resolution of a curl, of either sign, the loop is a strand of its own and the
strand beside it goes straight on. So when the crossing of the curl is not cut the strands are
those of the diagram without the curl and the loop.

## Main results

* `ClarkMorrisonWalker.KinkPoints.cutSetoid_oldPoint_iff`;
* `ClarkMorrisonWalker.KinkPoints.not_cutSetoid_loop`;
* `ClarkMorrisonWalker.KinkPoints.point_cases`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.KinkPoints

open Function LinkHomology Sum

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

/-- The point of the strand beside the loop. -/
abbrev besidePoint : MarkedPoint D'.toUnorientedDiagram :=
  .inl (M.crossing, M.s + 2)

theorem old_injective : Injective M.old := M.old_strictMono.injective

theorem old_ne (c : Fin D.numCrossings) : M.old c ≠ M.crossing := (M.old_lt_crossing c).ne

theorem exists_old_eq {c : Fin D'.numCrossings} (h : c ≠ M.crossing) : ∃ d, M.old d = c :=
  (M.isErasure.mem_range c).2 fun hc => h (Finset.mem_singleton.1 hc)

/-- The crossing of a curl is positive exactly if the loop starts at an even slot. -/
theorem isPositive_crossing : D'.isPositive M.crossing = decide ((M.s : ℕ) % 2 = 0) :=
  LinkDiagram.isPositive_of_isKink M.isKink

theorem edge_loop : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) :=
  M.isKink

theorem edge_loop' : D'.edge (M.crossing, M.s + 1) = (M.crossing, M.s) := by
  rw [← edge_loop M, D'.edge_edge]

/-- At the crossing of the curl the oriented resolution closes the loop. -/
theorem orientedPartner_loop :
    orientedPartner D' (M.crossing, M.s) = (M.crossing, M.s + 1) := by
  unfold orientedPartner UnorientedDiagram.smoothPartner
  have key : ∀ (u : Fin 4) (b : Bool), b = decide ((u : ℕ) % 2 = 0) →
      (if b = false then ![3, 2, 1, 0] u else (![1, 0, 3, 2] u : Fin 4)) = u + 1 := by decide
  have := key M.s _ (isPositive_crossing M)
  simpa [Prod.ext_iff] using this

/-- At the crossing of the curl the oriented resolution joins the two outer ends. -/
theorem orientedPartner_side :
    orientedPartner D' (M.crossing, M.s + 2) = (M.crossing, M.s + 3) := by
  unfold orientedPartner UnorientedDiagram.smoothPartner
  have key : ∀ (u : Fin 4) (b : Bool), b = decide ((u : ℕ) % 2 = 0) →
      (if b = false then ![3, 2, 1, 0] (u + 2) else (![1, 0, 3, 2] (u + 2) : Fin 4)) = u + 3 := by
    decide
  have := key M.s _ (isPositive_crossing M)
  simpa [Prod.ext_iff] using this

/-- At the old crossings the oriented resolutions are the old ones. -/
theorem orientedPartner_old (x : Fin D.numCrossings × Fin 4) :
    orientedPartner D' (Prod.map M.old id x) = Prod.map M.old id (orientedPartner D x) := by
  have h : D'.isPositive (M.old x.1) = D.isPositive x.1 := (M.isPositive_eq x.1).symm
  simp [orientedPartner, UnorientedDiagram.smoothPartner, h]

/-- The ends at the outer slots of the curl are at old crossings, unless they are joined. -/
theorem edge_side :
    D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3) ∨
      (D'.edge (M.crossing, M.s + 2)).1 ≠ M.crossing ∧
        (D'.edge (M.crossing, M.s + 3)).1 ≠ M.crossing := by
  by_cases h23 : D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3)
  · exact .inl h23
  have h32 : D'.edge (M.crossing, M.s + 3) ≠ (M.crossing, M.s + 2) := fun h =>
    h23 (by rw [← h, D'.edge_edge])
  have key : ∀ u : Fin 4, u = M.s + 2 ∨ u = M.s + 3 →
      D'.edge (M.crossing, u) ≠ (M.crossing, M.s) ∧
        D'.edge (M.crossing, u) ≠ (M.crossing, M.s + 1) := by
    intro u hu
    constructor <;> intro h <;> have := congrArg D'.edge h <;> rw [D'.edge_edge] at this
    · rw [edge_loop] at this
      rcases hu with rfl | rfl <;>
        simp [UnorientedDiagram.IsSplitKink.slot_ne M.s] at this
    · rw [edge_loop'] at this
      rcases hu with rfl | rfl <;>
        simp [UnorientedDiagram.IsSplitKink.slot_ne M.s] at this
  refine .inr ⟨?_, ?_⟩ <;> intro hc
  · obtain ⟨v, hv⟩ : ∃ v, D'.edge (M.crossing, M.s + 2) = (M.crossing, v) := ⟨_, Prod.ext hc rfl⟩
    rcases UnorientedDiagram.IsSplitKink.slot_cases M.s v with rfl | rfl | rfl | rfl
    exacts [(key _ (.inl rfl)).1 hv, (key _ (.inl rfl)).2 hv, D'.edge_ne _ hv, h23 hv]
  · obtain ⟨v, hv⟩ : ∃ v, D'.edge (M.crossing, M.s + 3) = (M.crossing, v) := ⟨_, Prod.ext hc rfl⟩
    rcases UnorientedDiagram.IsSplitKink.slot_cases M.s v with rfl | rfl | rfl | rfl
    exacts [(key _ (.inr rfl)).1 hv, (key _ (.inr rfl)).2 hv, h32 hv, D'.edge_ne _ hv]

/-- An edge of the old diagram is an edge of the new one or is spliced at the curl. -/
theorem edge_old (x : Fin D.numCrossings × Fin 4) :
    D'.edge (Prod.map M.old id x) = Prod.map M.old id (D.edge x) ∨
      (D'.edge (M.crossing, M.s + 2) = Prod.map M.old id x ∧
          D'.edge (M.crossing, M.s + 3) = Prod.map M.old id (D.edge x)) ∨
        (D'.edge (M.crossing, M.s + 3) = Prod.map M.old id x ∧
          D'.edge (M.crossing, M.s + 2) = Prod.map M.old id (D.edge x)) := by
  by_cases hz : (D'.edge (Prod.map M.old id x)).1 = M.crossing
  · obtain ⟨u, hu⟩ : ∃ u, D'.edge (Prod.map M.old id x) = (M.crossing, u) := ⟨_, Prod.ext hz rfl⟩
    have hback : D'.edge (M.crossing, u) = Prod.map M.old id x := by rw [← hu, D'.edge_edge]
    have hne : ∀ v, D'.edge (M.crossing, u) ≠ (M.crossing, v) := fun v h =>
      old_ne M x.1 (congrArg Prod.fst (hback.symm.trans h))
    rcases UnorientedDiagram.IsSplitKink.slot_cases M.s u with rfl | rfl | rfl | rfl
    · exact absurd (edge_loop M) (hne _)
    · exact absurd (edge_loop' M) (hne _)
    · obtain ⟨-, hQ⟩ := (edge_side M).resolve_left fun h => hne _ h
      obtain ⟨d, hd⟩ := exists_old_eq M hQ
      have hy : D'.edge (M.crossing, M.s + 3) =
          Prod.map M.old id (d, (D'.edge (M.crossing, M.s + 3)).2) := Prod.ext hd.symm rfl
      exact .inr (.inl ⟨hback, by rw [M.isKink.edge_eq M.isErasure hback hy]; exact hy⟩)
    · obtain ⟨hP, -⟩ := (edge_side M).resolve_left fun h =>
        hne (M.s + 2) (by rw [← h, D'.edge_edge])
      obtain ⟨d, hd⟩ := exists_old_eq M hP
      have hy : D'.edge (M.crossing, M.s + 2) =
          Prod.map M.old id (d, (D'.edge (M.crossing, M.s + 2)).2) := Prod.ext hd.symm rfl
      refine .inr (.inr ⟨hback, ?_⟩)
      rw [← M.isKink.edge_eq M.isErasure hy hback, D.edge_edge]
      exact hy
  · obtain ⟨d, hd⟩ := exists_old_eq M hz
    have hy : D'.edge (Prod.map M.old id x) =
        Prod.map M.old id (d, (D'.edge (Prod.map M.old id x)).2) := Prod.ext hd.symm rfl
    exact .inl (by rw [M.isErasure.edge_eq_of_edge hy]; exact hy)

theorem numFreeCircles_eq :
    D.numFreeCircles = D'.numFreeCircles +
      if D'.edge (M.crossing, M.s + 2) = (M.crossing, M.s + 3) then 1 else 0 := by
  split_ifs with h
  · exact M.isKink.numFreeCircles_of_loop M.isErasure h
  · exact M.isKink.numFreeCircles_eq M.isErasure h

theorem curlPoint_injective : Injective (M.curlPoint) := by
  have hn := numFreeCircles_eq M
  rintro (x | i) (y | k) h <;> simp only [ReidemeisterOneData.curlPoint, mapPoint, kinkPoint,
      elim_inl, elim_inr] at h
  · exact congrArg inl (old_injective M |>.prodMap (injective_id (α := Fin 4)) (inl_injective h))
  · split_ifs at h
    exact absurd (congrArg Prod.fst (inl_injective h)) (old_ne M x.1)
  · split_ifs at h
    exact absurd (congrArg Prod.fst (inl_injective h)).symm (old_ne M y.1)
  · refine congrArg inr (Fin.ext ?_)
    have := i.isLt
    have := k.isLt
    split_ifs at h <;> (try simp only [inr.injEq, Fin.mk.injEq] at h) <;>
      split_ifs at hn <;> omega

/-- The strand beside the loop is an old one. -/
theorem exists_oldPoint_beside {P' : Fin D'.numCrossings → Prop} :
    ∃ p, cutSetoid D' P' (M.curlPoint p) (besidePoint M) := by
  rcases edge_side M with h | ⟨h, -⟩
  · have hn := numFreeCircles_eq M
    rw [if_pos h] at hn
    refine ⟨.inr ⟨D'.numFreeCircles, by omega⟩, ?_⟩
    simp only [ReidemeisterOneData.curlPoint, mapPoint, kinkPoint, elim_inr, lt_irrefl, dite_false]
    exact Setoid.refl' _ _
  · obtain ⟨d, hd⟩ := exists_old_eq M h
    refine ⟨.inl (d, (D'.edge (M.crossing, M.s + 2)).2), Setoid.symm' _ ?_⟩
    show cutSetoid D' P' (besidePoint M) (.inl (M.old d, (D'.edge (M.crossing, M.s + 2)).2))
    rw [hd]
    exact cutSetoid_edge _

section strands

variable {P : Fin D.numCrossings → Prop} {P' : Fin D'.numCrossings → Prop}
  (hP : ∀ c, P' (M.old c) ↔ P c) (ha : ¬P' M.crossing)

include ha in
/-- The loop closes on itself. -/
theorem cutSetoid_loop :
    cutSetoid D' P' (M.loopPoint) (.inl (M.crossing, M.s + 1)) := by
  have h : cutSetoid D' P' (.inl (M.crossing, M.s))
      (.inl (orientedPartner D' (M.crossing, M.s))) := cutSetoid_orientedPartner ha
  rwa [orientedPartner_loop] at h

include ha in
/-- The strand beside the loop goes straight on. -/
theorem cutSetoid_beside :
    cutSetoid D' P' (besidePoint M) (.inl (M.crossing, M.s + 3)) := by
  have h : cutSetoid D' P' (.inl (M.crossing, M.s + 2))
      (.inl (orientedPartner D' (M.crossing, M.s + 2))) := cutSetoid_orientedPartner ha
  rwa [orientedPartner_side] at h

include hP ha in
/-- Joined old points stay joined. -/
theorem cutSetoid_oldPoint {p q : MarkedPoint D.toUnorientedDiagram} (h : cutSetoid D P p q) :
    cutSetoid D' P' (M.curlPoint p) (M.curlPoint q) := by
  have hle : cutSetoid D P ≤ (cutSetoid D' P').comap (M.curlPoint) := by
    refine cutSetoid_le_iff.2 ⟨fun x => ?_, fun x hx => ?_⟩
    · show cutSetoid D' P' (.inl (Prod.map M.old id x)) (.inl (Prod.map M.old id (D.edge x)))
      have e : ∀ z, cutSetoid D' P' (.inl z) (.inl (D'.edge z)) := fun z => cutSetoid_edge z
      rcases edge_old M x with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact h ▸ e _
      · rw [← h, ← h']
        exact Setoid.trans' _ (Setoid.symm' _ (e _))
          (Setoid.trans' _ (cutSetoid_beside M ha) (e _))
      · rw [← h, ← h']
        exact Setoid.trans' _ (Setoid.symm' _ (e _))
          (Setoid.trans' _ (Setoid.symm' _ (cutSetoid_beside M ha)) (e _))
    · show cutSetoid D' P' (.inl (Prod.map M.old id x))
        (.inl (Prod.map M.old id (orientedPartner D x)))
      rw [← orientedPartner_old]
      exact cutSetoid_orientedPartner fun h => hx ((hP _).1 h)
  exact hle h

include hP ha in
/-- Every strand is an old one or the loop, and these differ. -/
theorem exists_strandMap :
    ∃ F : MarkedPoint D'.toUnorientedDiagram → Option (Quotient (cutSetoid D P)),
      (∀ q q', cutSetoid D' P' q q' → F q = F q') ∧
        (∀ p, F (M.curlPoint p) = some (Quotient.mk _ p)) ∧ F (M.loopPoint) = none ∧
        ∀ q, (∃ p, cutSetoid D' P' (M.curlPoint p) q) ∨ cutSetoid D' P' (M.loopPoint) q := by
  classical
  -- a point of the diagram without the curl on the strand beside the loop
  obtain ⟨ps, hps, hps', hfree⟩ : ∃ ps, cutSetoid D' P' (M.curlPoint ps) (besidePoint M) ∧
      (∀ x, (D'.edge (M.crossing, M.s + 2) = Prod.map M.old id x ∨
        D'.edge (M.crossing, M.s + 3) = Prod.map M.old id x) → cutSetoid D P ps (.inl x)) ∧
      ∀ i : Fin D.numFreeCircles, ¬(i : ℕ) < D'.numFreeCircles → ps = .inr i := by
    rcases edge_side M with h | ⟨h, -⟩
    · have hn := numFreeCircles_eq M
      rw [if_pos h] at hn
      refine ⟨.inr ⟨D'.numFreeCircles, by omega⟩, ?_, fun x hx => ?_, fun i hi =>
        congrArg inr (Fin.ext (show D'.numFreeCircles = (i : ℕ) by omega))⟩
      · simp only [ReidemeisterOneData.curlPoint, mapPoint, kinkPoint, elim_inr,
            lt_irrefl, dite_false]
        exact Setoid.refl' _ _
      · rcases hx with hx | hx
        · exact absurd (congrArg Prod.fst (hx.symm.trans h)) (old_ne M x.1)
        · rw [show D'.edge (M.crossing, M.s + 3) = (M.crossing, M.s + 2) by
            rw [← h, D'.edge_edge]] at hx
          exact absurd (congrArg Prod.fst hx).symm (old_ne M x.1)
    · obtain ⟨d, hd⟩ := exists_old_eq M h
      refine ⟨.inl (d, (D'.edge (M.crossing, M.s + 2)).2), ?_, fun x hx => ?_, fun i hi => ?_⟩
      · have he := cutSetoid_edge (D := D') (P := P') (M.crossing, M.s + 2)
        rw [show D'.edge (M.crossing, M.s + 2) =
          (M.old d, (D'.edge (M.crossing, M.s + 2)).2) from Prod.ext hd.symm rfl] at he
        exact Setoid.symm' _ he
      · have he : D'.edge (M.crossing, M.s + 2) =
            Prod.map M.old id (d, (D'.edge (M.crossing, M.s + 2)).2) := Prod.ext hd.symm rfl
        rcases hx with hx | hx
        · rw [(old_injective M).prodMap injective_id (hx.symm.trans he)]
        · rw [← M.isKink.edge_eq M.isErasure he hx]
          exact cutSetoid_edge _
      · have hn := numFreeCircles_eq M
        rw [if_neg fun hl => h (congrArg Prod.fst hl)] at hn
        have := i.isLt
        omega
  let F : MarkedPoint D'.toUnorientedDiagram → Option (Quotient (cutSetoid D P)) := Sum.elim
    (fun z => if h : z.1 = M.crossing then
        if z.2 = M.s ∨ z.2 = M.s + 1 then none else some (Quotient.mk _ ps)
      else some (Quotient.mk _ (.inl ((exists_old_eq M h).choose, z.2))))
    fun i => some (Quotient.mk _ (.inr ⟨i, by have := numFreeCircles_eq M; omega⟩))
  have hold : ∀ x, F (.inl (Prod.map M.old id x)) = some (Quotient.mk _ (.inl x)) := fun x => by
    simp only [F, elim_inl, Prod.map_fst, old_ne M x.1, dite_false, Prod.map_snd, id_eq,
      Option.some.injEq]
    exact congrArg (Quotient.mk _) (congrArg inl (Prod.ext
      (old_injective M (exists_old_eq M (old_ne M x.1)).choose_spec) rfl))
  have hloop : ∀ u, u = M.s ∨ u = M.s + 1 → F (.inl (M.crossing, u)) = none := fun u hu => by
    simp [F, hu]
  have hside : ∀ u, u = M.s + 2 ∨ u = M.s + 3 →
      F (.inl (M.crossing, u)) = some (Quotient.mk _ ps) := fun u hu => by
    have : ¬(u = M.s ∨ u = M.s + 1) := by
      rcases hu with rfl | rfl <;> simp [UnorientedDiagram.IsSplitKink.slot_ne M.s]
    simp [F, this]
  have cases : ∀ z : Fin D'.numCrossings × Fin 4, (∃ x, z = Prod.map M.old id x) ∨
      (∃ u, (u = M.s ∨ u = M.s + 1) ∧ z = (M.crossing, u)) ∨
      ∃ u, (u = M.s + 2 ∨ u = M.s + 3) ∧ z = (M.crossing, u) := fun ⟨c, u⟩ => by
    by_cases hc : c = M.crossing
    · subst hc
      rcases UnorientedDiagram.IsSplitKink.slot_cases M.s u with hu | hu | hu | hu
      exacts [.inr (.inl ⟨u, .inl hu, rfl⟩), .inr (.inl ⟨u, .inr hu, rfl⟩),
        .inr (.inr ⟨u, .inl hu, rfl⟩), .inr (.inr ⟨u, .inr hu, rfl⟩)]
    · obtain ⟨d, hd⟩ := exists_old_eq M hc
      exact .inl ⟨(d, u), Prod.ext hd.symm rfl⟩
  have hFp : ∀ p, F (M.curlPoint p) = some (Quotient.mk _ p) := by
    rintro (x | i)
    · exact hold x
    · simp only [ReidemeisterOneData.curlPoint, mapPoint, kinkPoint, elim_inr]
      split_ifs with hi
      · rfl
      · exact (hside (M.s + 2) (.inl rfl)).trans
          (congrArg some (congrArg (Quotient.mk _) (hfree i hi)))
  refine ⟨F, fun q q' h => ?_, hFp, hloop _ (.inl rfl), fun q => ?_⟩
  · induction h with
    | rel q q' h =>
      obtain ⟨z, rfl, rfl | ⟨hz, rfl⟩⟩ := h
      · rcases cases z with ⟨x, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rcases edge_old M x with h | ⟨h, -⟩ | ⟨h, -⟩
          · rw [h, hold, hold]
            exact congrArg some (Quotient.sound (cutSetoid_edge x))
          · rw [hold, ← h, D'.edge_edge, hside _ (.inl rfl)]
            exact congrArg some (Quotient.sound (Setoid.symm' _ (hps' x (.inl h))))
          · rw [hold, ← h, D'.edge_edge, hside _ (.inr rfl)]
            exact congrArg some (Quotient.sound (Setoid.symm' _ (hps' x (.inr h))))
        · rw [hloop u hu]
          rcases hu with rfl | rfl
          · rw [edge_loop, hloop _ (.inr rfl)]
          · rw [edge_loop', hloop _ (.inl rfl)]
        · rw [hside u hu]
          rcases cases (D'.edge (M.crossing, u)) with ⟨x, hx⟩ | ⟨v, hv, hx⟩ | ⟨v, hv, hx⟩
          · rw [hx, hold]
            refine congrArg some (Quotient.sound (hps' x ?_))
            rcases hu with rfl | rfl
            exacts [.inl hx, .inr hx]
          · have := congrArg D'.edge hx
            rw [D'.edge_edge] at this
            rcases hv with rfl | rfl <;> rw [(by first | exact edge_loop M | exact edge_loop' M :
              D'.edge (M.crossing, _) = _)] at this <;>
              rcases hu with rfl | rfl <;>
              simp [UnorientedDiagram.IsSplitKink.slot_ne M.s] at this
          · rw [hx, hside v hv]
      · rcases cases z with ⟨x, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [orientedPartner_old, hold, hold]
          exact congrArg some (Quotient.sound
            (cutSetoid_orientedPartner fun h => hz ((hP _).2 h)))
        · rcases hu with rfl | rfl
          · rw [orientedPartner_loop, hloop _ (.inl rfl), hloop _ (.inr rfl)]
          · rw [← orientedPartner_loop, orientedPartner_involutive, hloop _ (.inl rfl),
              orientedPartner_loop, hloop _ (.inr rfl)]
        · rcases hu with rfl | rfl
          · rw [orientedPartner_side, hside _ (.inl rfl), hside _ (.inr rfl)]
          · rw [← orientedPartner_side, orientedPartner_involutive, hside _ (.inl rfl),
              orientedPartner_side, hside _ (.inr rfl)]
    | refl q => rfl
    | symm q q' _ ih => exact ih.symm
    | trans q q' q'' _ _ ih ih' => exact ih.trans ih'
  · rcases q with z | i
    · rcases cases z with ⟨x, rfl⟩ | ⟨u, hu | hu, rfl⟩ | ⟨u, hu | hu, rfl⟩
      · exact .inl ⟨.inl x, Setoid.refl' _ _⟩
      · exact .inr (hu ▸ Setoid.refl' _ _)
      · exact .inr (hu ▸ cutSetoid_loop M ha)
      · exact .inl ⟨ps, hu ▸ hps⟩
      · exact .inl ⟨ps, hu ▸ Setoid.trans' _ hps (cutSetoid_beside M ha)⟩
    · refine .inl ⟨.inr ⟨i, by have := numFreeCircles_eq M; omega⟩, ?_⟩
      simp only [ReidemeisterOneData.curlPoint, mapPoint, kinkPoint, elim_inr, i.isLt,
          dite_true, Fin.eta]
      exact Setoid.refl' _ _

include hP ha in
/-- The strands of the old points are those of the diagram without the curl. -/
theorem cutSetoid_oldPoint_iff {p q : MarkedPoint D.toUnorientedDiagram} :
    cutSetoid D' P' (M.curlPoint p) (M.curlPoint q) ↔ cutSetoid D P p q := by
  obtain ⟨F, hF, hold, -⟩ := exists_strandMap M hP ha
  exact ⟨fun h =>
      Quotient.exact (Option.some.inj ((hold p).symm.trans ((hF _ _ h).trans (hold q)))),
    cutSetoid_oldPoint M hP ha⟩

include hP ha in
/-- The loop meets no old point. -/
theorem not_cutSetoid_loop (p : MarkedPoint D.toUnorientedDiagram) :
    ¬cutSetoid D' P' (M.curlPoint p) (M.loopPoint) := fun h => by
  obtain ⟨F, hF, hold, hloop, -⟩ := exists_strandMap M hP ha
  exact Option.some_ne_none _ ((hold p).symm.trans ((hF _ _ h).trans hloop))

include hP ha in
/-- Every point is on an old strand or on the loop. -/
theorem point_cases (q : MarkedPoint D'.toUnorientedDiagram) :
    (∃ p, cutSetoid D' P' (M.curlPoint p) q) ∨ cutSetoid D' P' (M.loopPoint) q := by
  obtain ⟨F, -, -, -, h⟩ := exists_strandMap M hP ha
  exact h q

end strands

end Canon.ClarkMorrisonWalker.KinkPoints
