/-
The marks at the feet of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.FootMarks

/-!
# The marks at the feet of an end ball

The lowest segments of the ends joined to quads make one edge for each class, from the last end,
whose region is unglued or a lake, back to the first, across whose edge it is the same. At the
foot the edges towards the lakes at the bottom are marked at the two outer regions alone, and the
rising edge is marked when one of these is a lake of the complex: two marks or three. Off these
feet the marks are those inside the node.

## Main results

* `IsEndBall.markDegree_exitVertical`: two marks, or three beside a lake.
* `IsEndBall.markDegree_foot_mem`: at every foot no, two or three marks end.
* `IsEndBall.eq_of_innerMark_foot`: one mark inside at most at a foot of the band.
* `IsEndBall.ncard_foot_branches`, `IsEndBall.card_innerMark_foot`: three branching darts and one
  mark inside at each open side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} (h : P.IsEndBall s K b U)
  (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
include h hG hs

open Classical in
/-- **At the foot of an end joined to a quad two marks end, or three beside a lake.** -/
theorem markDegree_exitVertical {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    h.opened.markDegree (cutEquiv P (.seg ⟨v, 0⟩)) =
      if C.kind v = .lake ∨ C.kind (C.flip v) = .lake then 3 else 2 := by
  have hcls : ∀ {t}, P.exitSetoid K U v t → P.IsExitVertical K U t :=
    fun ht => (isExitVertical_iff_of_exitSetoid ht).1 hv
  obtain ⟨l, f, hl, hf, -, -, -, hset⟩ := h.exists_foot_marks hG hs hv
  show Set.ncard _ = _
  refine (congrArg Set.ncard hset).trans ((Set.ncard_coe_finset _).trans ?_)
  have hinj : ∀ {x y : Fin C.size}, cutEquiv P (.seg ⟨x, 0⟩) = cutEquiv P (.seg ⟨y, 0⟩) →
      x = y := fun e => congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective e))
  have hnv : ∀ {x y}, P.exitSetoid K U v x → P.exitSetoid K U v y → C.rot x ≠ y := fun hx hy e =>
    h.isEndLakes.not_isEndVertical_rot hG.steady hG.separateCaps hs
      (h.isEndVertical_of_exitVertical (hcls hx))
      (e.symm ▸ h.isEndVertical_of_exitVertical (hcls hy))
  have e₁ : cutEquiv P (.seg ⟨C.rot (C.rot l), 0⟩) ≠ cutEquiv P (.seg ⟨C.rot f, 0⟩) := fun e =>
    hnv hl hf (C.rot.injective (hinj e))
  have e₂ : cutEquiv P (.seg ⟨l, 0⟩) ≠ cutEquiv P (.seg ⟨C.rot (C.rot l), 0⟩) := fun e =>
    hnv hl hl ((congrArg C.rot (hinj e)).trans (C.rot_rot_rot l))
  have e₃ : cutEquiv P (.seg ⟨l, 0⟩) ≠ cutEquiv P (.seg ⟨C.rot f, 0⟩) := fun e =>
    hnv hf hl (hinj e).symm
  split_ifs with hlv
  · rw [Finset.union_comm, Finset.card_union_of_disjoint (by simp [e₂, e₃]),
      Finset.card_singleton, Finset.card_pair e₁]
  · rw [Finset.union_empty, Finset.card_pair e₁]

/-- Beside a lake the marks at the foot are the darts of one corner. -/
private theorem mem_corner_of_mark {v : Fin C.size} (hv : P.IsExitVertical K U v)
    (hlv : C.kind v = .lake ∨ C.kind (C.flip v) = .lake) (u : Fin (C.cut P).size) :
    (h.opened.kind u = .lake ∧ h.opened.mark u = true ∧
      h.opened.vertexSetoid (cutEquiv P (.seg ⟨v, 0⟩)) u) ↔
      ∃ x, (x = v ∨ x = C.rot v ∨ x = C.rot (C.rot v)) ∧ u = cutEquiv P (.seg ⟨x, 0⟩) := by
  classical
  obtain ⟨l, f, -, -, -, -, honly, hset⟩ := h.exists_foot_marks hG hs hv
  obtain ⟨-, rfl, rfl⟩ := honly (Setoid.refl' _ v) hlv
  refine (Set.ext_iff.1 hset u).trans ?_
  simp only [hlv, if_true, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [or_and_right, exists_or, or_comm]

omit hG hs in
/-- An exit foot is at the vertex of an end joined to a quad. -/
private theorem exists_exitVertical_of_foot {d : Fin C.size} (hd : IsExitFoot K U d) :
    ∃ v, P.IsExitVertical K U v ∧
      h.opened.vertexSetoid (cutEquiv P (.seg ⟨v, 0⟩)) (cutEquiv P (.seg ⟨d, 0⟩)) := by
  have hvert : ∀ x : Fin C.size, h.opened.vertexSetoid (cutEquiv P (.seg ⟨C.rot x, 0⟩))
      (cutEquiv P (.seg ⟨x, 0⟩)) := fun x =>
    Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl (rot_seg_zero x).symm))
  rcases hd with hv | hv | hv
  exacts [⟨_, hv, Setoid.refl' _ _⟩, ⟨_, hv, hvert d⟩,
    ⟨_, hv, Setoid.trans' _ (hvert _) (hvert d)⟩]

variable {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)
include hN

open Classical in
/-- **At a foot of the node no, two or three marks end.** -/
theorem markDegree_foot_mem {d : Fin C.size} (hd : cutEquiv P (.seg ⟨d, 0⟩) ∈ N) :
    h.opened.markDegree (cutEquiv P (.seg ⟨d, 0⟩)) ∈ ({0, 2, 3} : Finset ℕ) := by
  by_cases hf : IsExitFoot K U d
  · obtain ⟨v, hv, he⟩ := h.exists_exitVertical_of_foot hf
    rw [markDegree_eq_of_vertexSetoid (Setoid.symm' _ he), h.markDegree_exitVertical hG hs hv]
    split_ifs <;> simp
  by_cases hex : ∃ e, h.opened.kind e = .lake ∧ h.opened.mark e = true ∧
      h.opened.vertexSetoid (cutEquiv P (.seg ⟨d, 0⟩)) e
  swap
  · have : h.opened.markDegree (cutEquiv P (.seg ⟨d, 0⟩)) = 0 :=
      (Set.ncard_eq_zero).2 (Set.eq_empty_iff_forall_notMem.2 fun e he => hex ⟨e, he⟩)
    simp [this]
  obtain ⟨e, hk, hm, hv⟩ := hex
  obtain ⟨d', rfl, hd'⟩ := h.isExitFoot_of_vertexSetoid hG.steady hG.separateCaps hs hv
  obtain ⟨hi, hnt⟩ := (h.mem_innerLakeDarts_foot_iff hs hN d').1
    ⟨(h.mem_iff_of_vertexSetoid hN hv).1 hd, hk, mt hd'.1 hf⟩
  rw [markDegree_eq_of_vertexSetoid hv]
  rcases (h.innerMarks_branches hG hs hN).1 _ hi hm hnt with e | e <;> simp [e]

omit hG hs in
/-- Quads are the only unglued regions of the node at the feet. -/
private theorem eq_rot_exit {v : Fin C.size} (hm : cutEquiv P (.seg ⟨v, 0⟩) ∈ N)
    (hW : cutEquiv P (.seg ⟨v, 0⟩) ∈ P.frontierRegions K U) (hpos : 0 < P.count v) :
    ∃ e, P.IsExit K U e ∧ v = C.rot e := by
  obtain ⟨e, he, rfl | rfl⟩ := exists_exit_of_seg_zero ((hN.quad_mem _ hW).1 hm)
  · rw [P.count_flip, h.count_eq_zero he.1] at hpos
    omega
  · exact ⟨e, he, rfl⟩

open Classical in
/-- The marks inside at the foot of an end joined to a quad: one, at an open side. -/
private theorem innerMark_foot {v : Fin C.size} (hv : P.IsExitVertical K U v)
    {x : Fin (C.cut P).size} (hx : x ∈ P.innerLakeDarts s b K U N)
    (hm : h.opened.mark x = true)
    (hxv : h.opened.vertexSetoid (cutEquiv P (.seg ⟨v, 0⟩)) x) :
    (C.kind v = .lake ∧ x = cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩)) ∨
      (C.kind v ≠ .lake ∧ x = cutEquiv P (.seg ⟨C.rot v, 0⟩)) := by
  obtain ⟨hxN, hold, hnb⟩ := mem_innerLakeDarts.1 hx
  obtain ⟨l, f, hl, hf, hle, hfe, honly, hset⟩ := h.exists_foot_marks hG hs hv
  have hband : ∀ d, P.IsExitEnd K U d → x ≠ cutEquiv P (.seg ⟨d, 0⟩) := fun d hd e =>
    hnb (e ▸ (capBand_cutEquiv _).2 ((h.isEndBand_seg_zero_iff hs d).2 hd))
  have hnW : x ∉ P.frontierRegions K U := fun hW => by
    have := h.isUngluable_frontierRegions.kind _ hW
    rw [hold.1] at this
    cases this
  by_cases hlv : C.kind v = .lake ∨ C.kind (C.flip v) = .lake
  · obtain ⟨w, hw, rfl⟩ :=
      (h.mem_corner_of_mark hG hs hv hlv x).1 ⟨h.kind_of_mem_innerLakeDarts hx, hm, hxv⟩
    rcases h.exists_end_of_exitVertical hG.steady hv hlv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · have hk : C.kind (C.rot e) ≠ .lake := by
        rw [kind_rot, he.1.2.1]
        decide
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl (hband _ (Or.inl hv))
      · exact Or.inr ⟨hk, rfl⟩
      · exact absurd (by rw [C.rot_rot_rot]) (hband _ (Or.inr (Or.inl he.1)))
    · rcases hw with rfl | rfl | rfl
      · exact absurd rfl (hband _ (Or.inl hv))
      · refine absurd (by rw [C.next_apply, C.rot_rot_rot]) (hband (C.flip e) (Or.inr (Or.inr ?_)))
        rw [C.flip_flip]
        exact he.1
      · exact Or.inl ⟨he.2, rfl⟩
  exfalso
  have hin := (Set.ext_iff.1 hset x).1 ⟨h.kind_of_mem_innerLakeDarts hx, hm, hxv⟩
  simp only [hlv, if_false, Finset.union_empty, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hin
  rw [← kind_rot] at hlv
  rcases hin with rfl | rfl
  · rcases hle with hlW | hk
    · have hlN : cutEquiv P (.seg ⟨l, 0⟩) ∈ N :=
        (h.mem_iff_of_vertexSetoid hN
          (Setoid.trans' _ (Setoid.symm' _ hxv) (h.joined_of_exitSetoid hl).2)).1 hxN
      obtain ⟨e, he, rfl⟩ := h.eq_rot_exit hN hlN hlW
        (h.count_pos_of_exitVertical hs ((isExitVertical_iff_of_exitSetoid hl).1 hv))
      exact hband _ (Or.inr (Or.inl he)) (by rw [C.rot_rot_rot])
    · obtain ⟨rfl, -, -⟩ := honly hl (Or.inl hk)
      exact hlv (Or.inl hk)
  · rcases hfe with hfW | hk
    · exact hnW hfW
    · obtain ⟨rfl, -, -⟩ := honly hf (Or.inr (by rw [← kind_rot]; exact hk))
      exact hlv (Or.inr hk)

/-- **A foot at the band has one mark inside at most.** -/
theorem eq_of_innerMark_foot {d : Fin C.size} (hd : IsExitFoot K U d) {x y : Fin (C.cut P).size}
    (hx : x ∈ P.innerLakeDarts s b K U N) (hy : y ∈ P.innerLakeDarts s b K U N)
    (hmx : h.opened.mark x = true) (hmy : h.opened.mark y = true)
    (hdx : h.opened.vertexSetoid (cutEquiv P (.seg ⟨d, 0⟩)) x)
    (hdy : h.opened.vertexSetoid (cutEquiv P (.seg ⟨d, 0⟩)) y) : x = y := by
  obtain ⟨v, hv, he⟩ := h.exists_exitVertical_of_foot hd
  rcases h.innerMark_foot hG hs hN hv hx hmx (Setoid.trans' _ he hdx) with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases h.innerMark_foot hG hs hN hv hy hmy (Setoid.trans' _ he hdy) with ⟨k', rfl⟩ | ⟨k', rfl⟩
  exacts [rfl, absurd k k', absurd k' k, rfl]

open Classical in
/-- **Three darts branch at each open side**, at the feet of the band. -/
theorem ncard_foot_branches :
    {u | u ∈ N ∧ h.opened.kind u = .lake ∧ h.opened.mark u = true ∧ h.opened.markDegree u = 3 ∧
      ∃ d, IsExitFoot K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩)}.ncard =
      3 * (Nat.card {e // P.IsTailEnd K U e} + Nat.card {e // P.IsHeadEnd K U e}) := by
  let v : {e // P.IsTailEnd K U e} ⊕ {e // P.IsHeadEnd K U e} → Fin C.size :=
    Sum.elim (fun e => C.rot e.1) fun e => C.rot (C.next e.1)
  let c : Fin C.size → Fin 3 → Fin C.size := fun x i => ![x, C.rot x, C.rot (C.rot x)] i
  have hv : ∀ z, P.IsExitVertical K U (v z) := fun z => by
    rcases z with e | e
    exacts [(isExitVertical_rot e.2.1).1, (isExitVertical_rot e.2.1).2]
  have hlv : ∀ z, C.kind (v z) = .lake ∨ C.kind (C.flip (v z)) = .lake := fun z => by
    rcases z with e | e
    exacts [Or.inr e.2.2, Or.inl e.2.2]
  have hvN : ∀ z, cutEquiv P (.seg ⟨v z, 0⟩) ∈ N := fun z => by
    have key : ∀ {u}, P.IsEndQuadDart K U u → cutEquiv P u ∈ N := fun hu =>
      (hN.quad_mem _ (mem_frontierRegions.2 (Or.inl hu))).2 hu
    rcases z with e | e
    · exact key ⟨e, e.2.1, h.count_rot_pos e.2.1.1, Or.inr (Or.inl rfl)⟩
    · rw [← hN.rot_mem, rot_seg_zero]
      show cutEquiv P (.seg ⟨C.rot (C.rot (C.next e.1)), 0⟩) ∈ N
      rw [C.next_apply, C.rot_rot_rot]
      exact key ⟨e, e.2.1, h.count_rot_pos e.2.1.1, Or.inl rfl⟩
  have hmem : ∀ z i, h.opened.kind (cutEquiv P (.seg ⟨c (v z) i, 0⟩)) = .lake ∧
      h.opened.mark (cutEquiv P (.seg ⟨c (v z) i, 0⟩)) = true ∧
      h.opened.vertexSetoid (cutEquiv P (.seg ⟨v z, 0⟩))
        (cutEquiv P (.seg ⟨c (v z) i, 0⟩)) := fun z i =>
    (h.mem_corner_of_mark hG hs (hv z) (hlv z) _).2 ⟨c (v z) i, by fin_cases i <;> simp [c], rfl⟩
  let S := {u | u ∈ N ∧ h.opened.kind u = .lake ∧ h.opened.mark u = true ∧
    h.opened.markDegree u = 3 ∧ ∃ d, IsExitFoot K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩)}
  have hfoot : ∀ z i, IsExitFoot K U (c (v z) i) := fun z i => by
    fin_cases i <;> simp [c, IsExitFoot, C.rot_rot_rot, hv z]
  let φ : ({e // P.IsTailEnd K U e} ⊕ {e // P.IsHeadEnd K U e}) × Fin 3 → S := fun z =>
    ⟨cutEquiv P (.seg ⟨c (v z.1) z.2, 0⟩),
      (h.mem_iff_of_vertexSetoid hN (hmem z.1 z.2).2.2).1 (hvN z.1),
      (hmem z.1 z.2).1, (hmem z.1 z.2).2.1,
      by rw [← markDegree_eq_of_vertexSetoid (hmem z.1 z.2).2.2,
        h.markDegree_exitVertical hG hs (hv z.1), if_pos (hlv z.1)],
      _, hfoot z.1 z.2, rfl⟩
  have hcorner : ∀ {x y : Fin C.size}, P.IsExitVertical K U x → P.IsExitVertical K U y →
      ∀ {i j}, c x i = c y j → x = y ∧ i = j := fun {x y} hx hy {i j} e => by
    have hn : ∀ {w}, P.IsExitVertical K U w → ¬ P.IsExitVertical K U (C.rot w) ∧
        ¬ P.IsExitVertical K U (C.rot (C.rot w)) := fun hw =>
      (h.of_exitVertical hG.steady hG.separateCaps hs hw).2
    fin_cases i <;> fin_cases j <;> simp only [c] at e <;> simp at e
    · exact ⟨e, rfl⟩
    · exact absurd (e ▸ hx) (hn hy).1
    · exact absurd (e ▸ hx) (hn hy).2
    · exact absurd (e.symm ▸ hy) (hn hx).1
    · exact ⟨e, rfl⟩
    · exact absurd (e ▸ hx) (hn hy).1
    · exact absurd (e.symm ▸ hy) (hn hx).2
    · exact absurd (e.symm ▸ hy) (hn hx).1
    · exact ⟨e, rfl⟩
  have hinj : Function.Injective φ := by
    intro z z' e
    obtain ⟨h₁, h₂⟩ := hcorner (hv z.1) (hv z'.1) (congrArg Sigma.fst
      (CutDart.seg.inj ((cutEquiv P).injective (congrArg Subtype.val e :))))
    refine Prod.ext ?_ h₂
    clear e h₂
    revert h₁
    rcases z.1 with ⟨e₁, he₁⟩ | ⟨e₁, he₁⟩ <;> rcases z'.1 with ⟨e₂, he₂⟩ | ⟨e₂, he₂⟩ <;>
      simp only [v, Sum.elim_inl, Sum.elim_inr] <;> intro h₁
    · exact congrArg Sum.inl (Subtype.ext (C.rot.injective h₁))
    · have := he₂.2
      rw [← h₁, kind_rot, he₁.1.2.1] at this
      cases this
    · have := he₁.2
      rw [h₁, kind_rot, he₂.1.2.1] at this
      cases this
    · exact congrArg Sum.inr (Subtype.ext (C.next.injective (C.rot.injective h₁)))
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, -, hk, hm, h3, d, hd, rfl⟩
    obtain ⟨w, hw, he⟩ := h.exists_exitVertical_of_foot hd
    rw [← markDegree_eq_of_vertexSetoid he, h.markDegree_exitVertical hG hs hw] at h3
    have hlw : C.kind w = .lake ∨ C.kind (C.flip w) = .lake := by
      by_contra hn
      rw [if_neg hn] at h3
      omega
    obtain ⟨x, hx, hdx⟩ := (h.mem_corner_of_mark hG hs hw hlw _).1 ⟨hk, hm, he⟩
    obtain ⟨z, rfl⟩ : ∃ z, w = v z := by
      rcases h.exists_end_of_exitVertical hG.steady hw hlw with ⟨e, hend, rfl⟩ | ⟨e, hend, rfl⟩
      exacts [⟨Sum.inl ⟨e, hend⟩, rfl⟩, ⟨Sum.inr ⟨e, hend⟩, rfl⟩]
    obtain ⟨i, rfl⟩ : ∃ i, x = c (v z) i := by
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    exact ⟨(z, i), Subtype.ext hdx.symm⟩
  show S.ncard = _
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective φ ⟨hinj, hsurj⟩, Nat.card_prod,
    Nat.card_sum, Nat.card_fin]
  ring

open Classical in
/-- **One mark inside at each open side**, at the feet of the band. -/
theorem card_innerMark_foot :
    Nat.card {u // u ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark u = true ∧
      ∃ d, IsExitFoot K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩)} =
      Nat.card {e // P.IsTailEnd K U e} + Nat.card {e // P.IsHeadEnd K U e} := by
  let x : {e // P.IsTailEnd K U e} ⊕ {e // P.IsHeadEnd K U e} → Fin C.size :=
    Sum.elim (fun e => C.rot (C.rot e.1)) fun e => C.next e.1
  have hkey : ∀ z, ∃ v, P.IsExitVertical K U v ∧ (C.kind v = .lake ∨ C.kind (C.flip v) = .lake) ∧
      (x z = C.rot v ∨ x z = C.rot (C.rot v)) ∧ IsExitFoot K U (x z) ∧
      C.kind (x z) = .lake ∧ C.kind (C.flip (x z)) = .lake := by
    rintro (⟨e, he⟩ | ⟨e, he⟩) <;> simp only [x, Sum.elim_inl, Sum.elim_inr]
    · have hv := (isExitVertical_rot he.1).1
      refine ⟨C.rot e, hv, Or.inr he.2, Or.inl rfl, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inr (by rwa [C.rot_rot_rot]))
      · rw [kind_rot]
        exact he.2
      · rw [kind_flip_rot_rot]
        exact (h.isEndLakes.isEndLake e he.1.1).kind_eq
    · have hv := (isExitVertical_rot he.1).2
      refine ⟨C.rot (C.next e), hv, Or.inl he.2, Or.inr (C.rot_rot_rot _).symm,
        Or.inr (Or.inl hv), (h.isEndLakes.isEndLake _ (h.isEndLakes.next_mem e he.1.1)).kind_eq,
        ?_⟩
      rw [← kind_rot]
      exact he.2
  have hvN : ∀ {v}, P.IsExitVertical K U v → (C.kind v = .lake ∨ C.kind (C.flip v) = .lake) →
      cutEquiv P (.seg ⟨v, 0⟩) ∈ N := fun {v} hv hl => by
    have key : ∀ {u}, P.IsEndQuadDart K U u → cutEquiv P u ∈ N := fun hu =>
      (hN.quad_mem _ (mem_frontierRegions.2 (Or.inl hu))).2 hu
    rcases h.exists_end_of_exitVertical hG.steady hv hl with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact key ⟨e, he.1, h.count_rot_pos he.1.1, Or.inr (Or.inl rfl)⟩
    · rw [← hN.rot_mem, rot_seg_zero, C.next_apply, C.rot_rot_rot]
      exact key ⟨e, he.1, h.count_rot_pos he.1.1, Or.inl rfl⟩
  let S := {u // u ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark u = true ∧
    ∃ d, IsExitFoot K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩)}
  have hmem : ∀ z, cutEquiv P (.seg ⟨x z, 0⟩) ∈ P.innerLakeDarts s b K U N ∧
      h.opened.mark (cutEquiv P (.seg ⟨x z, 0⟩)) = true := fun z => by
    obtain ⟨v, hv, hl, hx, -, hk, hk'⟩ := hkey z
    obtain ⟨-, hm, hxv⟩ := (h.mem_corner_of_mark hG hs hv hl (cutEquiv P (.seg ⟨x z, 0⟩))).2
      ⟨x z, Or.inr hx, rfl⟩
    refine ⟨mem_innerLakeDarts.2 ⟨(h.mem_iff_of_vertexSetoid hN hxv).1 (hvN hv hl),
      ⟨by rw [cut_kind]; exact hk, fun p hp => nomatch (cutEquiv P).injective hp⟩, fun hb => ?_⟩,
      hm⟩
    rcases (h.isEndBand_seg_zero_iff hs _).1 ((capBand_cutEquiv _).1 hb) with hd | hd | hd
    · have hn := (h.of_exitVertical hG.steady hG.separateCaps hs hv).2
      rcases hx with e | e <;> rw [e] at hd
      exacts [hn.1 hd, hn.2 hd]
    · rw [hd.2.1] at hk'
      cases hk'
    · have := hd.2.1
      rw [C.flip_flip, hk] at this
      cases this
  let φ : {e // P.IsTailEnd K U e} ⊕ {e // P.IsHeadEnd K U e} → S := fun z =>
    ⟨_, (hmem z).1, (hmem z).2, x z, (hkey z).choose_spec.2.2.2.1, rfl⟩
  refine ((Nat.card_eq_of_bijective φ ⟨fun z z' e => ?_, ?_⟩).symm.trans (Nat.card_sum ..))
  · have e' : x z = x z' := congrArg Sigma.fst
      (CutDart.seg.inj ((cutEquiv P).injective (congrArg Subtype.val e :)))
    rcases z with ⟨e₁, he₁⟩ | ⟨e₁, he₁⟩ <;> rcases z' with ⟨e₂, he₂⟩ | ⟨e₂, he₂⟩ <;>
      simp only [x, Sum.elim_inl, Sum.elim_inr] at e'
    · exact congrArg Sum.inl (Subtype.ext (C.rot.injective (C.rot.injective e')))
    · have hn := (h.of_exitVertical hG.steady hG.separateCaps hs (isExitVertical_rot he₁.1).1).2.2
      rw [e'] at hn
      exact absurd (isExitVertical_rot he₂.1).2 hn
    · have hn := (h.of_exitVertical hG.steady hG.separateCaps hs (isExitVertical_rot he₂.1).1).2.2
      rw [← e'] at hn
      exact absurd (isExitVertical_rot he₁.1).2 hn
    · exact congrArg Sum.inr (Subtype.ext (C.next.injective e'))
  · rintro ⟨u, hu, hm, d, hd, rfl⟩
    obtain ⟨v, hv, he⟩ := h.exists_exitVertical_of_foot hd
    obtain ⟨y, hy, hdy⟩ : ∃ y, (C.kind v = .lake ∧ y = C.rot (C.rot v) ∨
        C.kind v ≠ .lake ∧ y = C.rot v) ∧
        cutEquiv P (.seg ⟨d, 0⟩) = cutEquiv P (.seg ⟨y, 0⟩) := by
      rcases h.innerMark_foot hG hs hN hv hu hm he with ⟨k, e⟩ | ⟨k, e⟩
      exacts [⟨_, Or.inl ⟨k, rfl⟩, e⟩, ⟨_, Or.inr ⟨k, rfl⟩, e⟩]
    have hlv : C.kind v = .lake ∨ C.kind (C.flip v) = .lake := by
      rcases hy with ⟨k, rfl⟩ | ⟨-, rfl⟩
      · exact Or.inl k
      · have hold := (mem_innerLakeDarts.1 hu).2.1.1
        rw [hdy, cut_kind] at hold
        exact Or.inr (by rw [← kind_rot]; exact hold)
    rcases h.exists_end_of_exitVertical hG.steady hv hlv with ⟨e, hend, rfl⟩ | ⟨e, hend, rfl⟩
    · refine ⟨Sum.inl ⟨e, hend⟩, Subtype.ext (Eq.trans ?_ hdy.symm)⟩
      rcases hy with ⟨k, -⟩ | ⟨-, rfl⟩
      · rw [kind_rot, hend.1.2.1] at k
        cases k
      · rfl
    · refine ⟨Sum.inr ⟨e, hend⟩, Subtype.ext (Eq.trans ?_ hdy.symm)⟩
      rcases hy with ⟨-, rfl⟩ | ⟨k, -⟩
      · exact congrArg (fun d => cutEquiv P (.seg ⟨d, 0⟩)) (C.rot_rot_rot (C.next e)).symm
      · exact absurd hend.2 k

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
