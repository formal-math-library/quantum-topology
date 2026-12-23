/-
The split map of the kept components over the retracted map.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.KeptPoints
import Canon.Lemmas.LowDimensionalTopology.Tower.TrackedNormal

/-!
# The split map of the kept components

The kept components lie over the retracted map: a kept point keeps its marked edge, its track is
continued to the new value of its tail, steps along the surface are unchanged up to few moves, and
a segment runs through the old segments and the jumps between its ends.

## Main definitions

* `PatternedComplex.Pattern.dropTrack`.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.retract_part`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} (P : C.Pattern) {V : Type*} (f : C.Vertex → V)
  (π : C.Vertex → C.Vertex → List V) (s : Point P.count → Bool) (r : Point P.count → V × V)
  (τ : Point P.count → List V) (In : P.SplitNode → Prop)

/-- The track of a kept point to the new value of its vertex. -/
noncomputable def dropTrack (p : Point P.count) : List V :=
  τ p ++ ((walkImage f π (tailPath P s In p)).reverse ++
    (baseTrack P f s r τ In (pointVertex p)).reverse)

variable {P f π s r τ In} {F : V → V → V → Prop} {X : V → V → Prop} {pos : V → V → Prop}
  {L A B K : ℕ} (h : IsSplitMap F X pos f π B s r τ) (hIn : P.IsInside s In)
  (hπ : IsWalkMap C.CellFill F L A f π) (hrev : ∀ a b, π b a = (π a b).reverse)
  (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hrefl : ∀ a, F a a a)

include h hIn hπ hrev hX hedge

omit hIn in
/-- Tracks out, the new walk and tracks back. -/
theorem IsSplitMap.moves_conjugate (u v : List V) {a c : C.Vertex} {l l' : List C.Vertex}
    (hl : l.head? = some (retract P s In (.inr a)))
    (hl' : l'.head? = some (retract P s In (.inr c))) :
    MovesWithin F (6 * B + 14)
      (u ++ ((walkImage f π l).reverse ++ (baseTrack P f s r τ In a).reverse) ++
        (retractWalk P f π s r τ In a c ++
          (v ++ ((walkImage f π l').reverse ++ (baseTrack P f s r τ In c).reverse)).reverse))
      (u ++ (walkImage f π (l.reverse ++ (edgePath P s In a c ++ l')) ++ v.reverse)) := by
  obtain ⟨e₀, e₁⟩ := ends_edgePath (P := P) (s := s) (In := In) a c
  have hTa := h.isTrack_baseTrack (In := In) hX hedge a
  have hTc := h.isTrack_baseTrack (In := In) hX hedge c
  set Ta := baseTrack P f s r τ In a
  set Tc := baseTrack P f s r τ In c
  set I := walkImage f π l
  set J := walkImage f π l'
  set E := walkImage f π (edgePath P s In a c) with hE
  set za := retract P s In (.inr a)
  set zc := retract P s In (.inr c)
  have m₁ := ((h.moves_retractWalk (In := In) hπ hX hedge a c).append_right
    (v ++ (J.reverse ++ Tc.reverse)).reverse).append_left (u ++ (I.reverse ++ Ta.reverse))
  have m₂ : MovesWithin F (2 * (B + 1))
      (u ++ (I.reverse ++ Ta.reverse) ++
        (Ta ++ (E ++ Tc.reverse) ++ (v ++ (J.reverse ++ Tc.reverse)).reverse))
      (u ++ I.reverse ++ ([f za] ++ E ++ Tc.reverse ++ Tc ++ J ++ v.reverse)) := by
    simpa [List.append_assoc] using hTa.moves_reverse_append.congr (u ++ I.reverse)
      (E ++ Tc.reverse ++ Tc ++ J ++ v.reverse)
  have m₃ : MovesWithin F (2 * (B + 1))
      (u ++ I.reverse ++ ([f za] ++ E ++ Tc.reverse ++ Tc ++ J ++ v.reverse))
      (u ++ (I.reverse ++ ([f za] ++ (E ++ ([f zc] ++ J))) ++ v.reverse)) := by
    simpa [List.append_assoc] using hTc.moves_reverse_append.congr
      (u ++ I.reverse ++ [f za] ++ E) (J ++ v.reverse)
  have hjoin : MovesWithin F 4 (walkImage f π (l.reverse ++ (edgePath P s In a c ++ l')))
      (I.reverse ++ ([f za] ++ (E ++ ([f zc] ++ J)))) := by
    have k₁ := IsSplitMap.moves_join hπ (u := l.reverse) (a := za)
      (v := edgePath P s In a c ++ l') (b := za) (by rw [List.getLast?_reverse, hl])
      (by rw [List.head?_append, e₀]; rfl)
    have k₂ := IsSplitMap.moves_join hπ (u := edgePath P s In a c) (a := zc) (v := l') (b := zc)
      e₁ hl'
    rw [hπ.self, hπ.walkImage_reverse hrev] at k₁
    rw [hπ.self] at k₂
    exact (k₁.trans ((k₂.append_left [f za]).append_left I.reverse)).mono (by omega)
  have m₄ : MovesWithin F 4 (u ++ (I.reverse ++ ([f za] ++ (E ++ ([f zc] ++ J))) ++ v.reverse))
      (u ++ (walkImage f π (l.reverse ++ (edgePath P s In a c ++ l')) ++ v.reverse)) :=
    (hjoin.symm.append_right v.reverse).append_left u
  exact (((m₁.trans m₂).trans m₃).trans m₄).mono (by omega)

omit hIn hrev in
/-- A path of the retracted nodes is a short walk off the marked surface. -/
theorem IsSplitMap.exists_flat (hrefl : ∀ a, F a a a) (hrev : ∀ a b, π b a = (π a b).reverse)
    {l : List P.SplitNode} {u v : P.SplitNode} (h₀ : l.head? = some u)
    (h₁ : l.getLast? = some v) (hl : l.IsChain fun x y => P.SplitStep s x y ∨ x = y) :
    IsShortcut F (FlatStep F X) id ((5 * (3 * B + 3) + 5) * l.length + 1)
      (sideTrack f r τ u ++
        (walkImage f π (l.map P.nodeVertex) ++ (sideTrack f r τ v).reverse))
      (sideValue f r u) (sideValue f r v) := by
  have hstep : ∀ x y, P.SplitStep s x y ∨ x = y → IsShortcut F (FlatStep F X) id (3 * B + 3)
      (sideTrack f r τ x ++ (π (P.nodeVertex x) (P.nodeVertex y) ++ (sideTrack f r τ y).reverse))
      (sideValue f r x) (sideValue f r y) := by
    intro x y e
    rcases e with e | rfl
    · exact (h.split hX hedge hrefl hrev e).mono (by omega)
    · refine ⟨[sideValue f r x], rfl, rfl, List.isChain_singleton _, by simp, ?_⟩
      have ht := h.isTrack_node hX hedge x
      rw [hπ.self]
      exact (ht.moves_append_reverse.symm.trans
        (MovesWithin.repeat_join ht.last _)).mono (by omega)
  obtain ⟨m, m₀, m₁, m₂, m₃, m₄⟩ := IsShortcut.exists_walk_map (p := id) hπ
    (fun u => (h.isTrack_node hX hedge u).mono (show B + 1 ≤ 3 * B + 3 by omega)) hstep h₀ h₁ hl
  exact ⟨m, m₀, m₁, m₂, m₃.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))),
    m₄.mono (Nat.le_succ _)⟩

include hrefl

/-- **The kept components lie over the retracted map.** -/
theorem IsSplitMap.retract_part (hC : C.IsTriangular) (hs : P.IsCoorientation s)
    (hne : ∀ p, (P.arc p).1 ≠ p.1)
    (hsq : ∀ p q b, P.SurfaceStep p q →
      IsNear F f π K ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
        ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex)) :
    (part hIn.isPartition).IsSplitMap F X pos (retractValue P f s r In)
      (retractWalk P f π s r τ In)
      (L * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) +
        (5 * (3 * B + 3) + 5) * ((Fintype.card (Point P.count) + 2) ^ 2 + 3) + 15 * B + 40 +
        2 * ((2 * C.size + 2) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) +
          4 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A + 9 * A))
      (s ∘ oldPoint fun p => ¬ P.IsDropped In p) (r ∘ oldPoint fun p => ¬ P.IsDropped In p)
      (fun q => dropTrack P f π s r τ In (oldPoint (fun p => ¬ P.IsDropped In p) q)) := by
  classical
  set hk := hIn.isPartition
  set old := oldPoint fun p => ¬ P.IsDropped In p with hold
  set R := (2 * C.size + 2) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) +
    4 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A + 9 * A with hR
  have hkept : ∀ q, ¬ P.IsDropped In (old q) := keep_oldPoint _
  have hF := hX.face_rev
  refine ⟨fun q => h.cross (old q), fun q => ?_, fun q q' e => ?_, fun x => ?_⟩
  · -- the track
    obtain ⟨t₀, t₁⟩ := ends_tailPath (P := P) (s := s) (In := In) (old q)
    obtain ⟨hchain, hlen⟩ := hIn.isChain_tailPath (hkept q)
    have himg := (hπ.isTrack_walkImage hX.isFaceRel t₀ t₁ hchain hlen).reverse
    have hT := (h.isTrack_baseTrack (In := In) hX hedge (pointVertex (old q))).reverse
    exact ((h.track (old q)).append (himg.append hT (hrefl _)) (hrefl _)).mono (by omega)
  · -- along the surface
    have hstep : P.SurfaceStep (old q) (old q') := by
      rcases e with rfl | rfl | rfl
      · exact Or.inl (oldPoint_partArc hk q)
      · exact Or.inr (Or.inl (oldPoint_flipPoint hk q))
      · exact Or.inr (Or.inr (oldPoint_gluePoint hk q))
    have hnear := hIn.near_kept hπ hrev hF hsq hs hC hne (hkept q) hstep
    have m₁ := h.moves_conjugate (In := In) hπ hrev hX hedge (τ (old q)) (τ (old q'))
      (a := pointVertex (old q)) (c := pointVertex (old q'))
      (ends_tailPath (P := P) (s := s) (In := In) (old q)).1
      (ends_tailPath (P := P) (s := s) (In := In) (old q')).1
    have m₂ := (hnear.moves.append_right (τ (old q')).reverse).append_left (τ (old q))
    have himg : walkImage f π [pointVertex (old q), pointVertex (old q')] =
        π (pointVertex (old q)) (pointVertex (old q')) := by
      simp [walkImage]
    rw [himg] at m₂
    refine ((h.surface _ _ hstep).moves (B' := 6 * B + 14 + R) ?_).mono (by omega)
    exact ((m₁.trans m₂).symm).mono le_rfl
  · -- a segment
    obtain ⟨a, b, hab, ha, hb, htail, hhead, hmid, hend⟩ := exists_gap_part (s := s) hk x
    obtain ⟨u, hu⟩ : ∃ u, segTail (P := part hk) (s ∘ old) x = u := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, segHead (P := part hk) (s ∘ old) x = v := ⟨_, rfl⟩
    rw [hu] at htail ⊢
    rw [hv] at hhead ⊢
    obtain ⟨d, k₀⟩ := x
    dsimp only at ha hb htail hhead hmid hend
    set T := segTail s (⟨d, ⟨a, ha⟩⟩ : Place P.count) with hT
    set H := segHead s (⟨d, ⟨b, hb⟩⟩ : Place P.count) with hH
    have ha' : a ≤ P.count d := Nat.le_of_lt_succ ha
    have hb' : b ≤ P.count d := Nat.le_of_lt_succ hb
    set ST := sideTrack f r τ (base P s In T)
    set SH := sideTrack f r τ (base P s In H)
    set f' := retractValue P f s r In
    set τ' := fun q => dropTrack P f π s r τ In (old q) with hτ'
    set Aa := (along P s In d a).map P.nodeVertex with hAa
    -- the tail
    have htail' : (part hk).nodeVertex u = C.vertexOf d ∧
        sideValue f' (r ∘ old) u = sideValue f r (base P s In T) ∧
        MovesWithin F (2 * B + 3) (sideTrack f' (r ∘ old) τ' u)
          (ST ++ ((walkImage f π Aa).reverse ++
            (baseTrack P f s r τ In (C.vertexOf d)).reverse)) := by
      change mapNode old u = T at htail
      have hnv : P.nodeVertex (mapNode old u) = (part hk).nodeVertex u := by
        rcases u with ⟨q, c⟩ | w <;> rfl
      rw [htail, hT, nodeVertex_segTail] at hnv
      refine ⟨hnv.symm, ?_⟩
      rcases a with _ | k
      · have hT0 : T = .inr (C.vertexOf d) := segTail_zero d
        rw [hT0] at htail
        obtain rfl : u = .inr (C.vertexOf d) := by
          rcases u with ⟨q, c⟩ | w
          · simp [mapNode] at htail
          · exact congrArg Sum.inr (Sum.inr.inj htail)
        simp only [ST, hT0]
        refine ⟨rfl, ?_⟩
        have ht := h.isTrack_baseTrack (In := In) hX hedge (C.vertexOf d)
        have hA0 : (walkImage f π Aa).reverse = [f (retract P s In (.inr (C.vertexOf d)))] := by
          simp [hAa, along, walkImage, retract]
        rw [hA0]
        show MovesWithin F _ [f' (C.vertexOf d)] _
        exact (ht.moves_append_reverse.symm.trans (MovesWithin.repeat_join ht.last _)).mono
          (by omega)
      · have hT1 : T = .inl (⟨d, ⟨k, ha'⟩⟩, s ⟨d, ⟨k, ha'⟩⟩) := segTail_succ ha'
        have hkk := hend ⟨k, ha'⟩ (Or.inl rfl)
        rw [hT1] at htail
        obtain ⟨q, c⟩ | w := u
        swap
        · simp [mapNode] at htail
        obtain ⟨hq, rfl⟩ := Prod.mk.inj (Sum.inl.inj htail)
        have hqr : (r ∘ old) q = r ⟨d, ⟨k, ha'⟩⟩ := congrArg r hq
        have hout : base P s In T = T := by
          rw [hT1]
          exact base_of_not (not_in_of_kept hkk _)
        rw [hT1] at hout
        simp only [ST, hT1, hout]
        refine ⟨?_, ?_⟩
        · show (if _ then _ else _) = if _ then _ else _
          split
          exacts [congrArg Prod.snd hqr, congrArg Prod.fst hqr]
        have hnear := (near_along_succ (s := s) (F := F) hπ ha' hkk).moves
        have e : sideTrack f' (r ∘ old) τ' (.inl (q, s ⟨d, ⟨k, ha'⟩⟩)) =
            sideTrack f r τ (.inl (⟨d, ⟨k, ha'⟩⟩, s ⟨d, ⟨k, ha'⟩⟩)) ++
              ((walkImage f π (tailPath P s In ⟨d, ⟨k, ha'⟩⟩)).reverse ++
                (baseTrack P f s r τ In (C.vertexOf d)).reverse) := by
          simp only [sideTrack, Sum.elim_inl, hτ', dropTrack, hq]
          split
          · exact congrArg₂ List.cons (congrArg Prod.snd hqr) rfl
          · rfl
        rw [e]
        exact (((hnear.symm.reverse hF).append_right _).append_left _).mono (by omega)
    -- the head
    have hhead' : ∃ Q : List C.Vertex,
        Q.head? = some (retract P s In (.inr ((part hk).nodeVertex v))) ∧
        IsNear F f π R (edgePath P s In (C.vertexOf d) ((part hk).nodeVertex v) ++ Q)
          ((along P s In d b).map P.nodeVertex ++ [retract P s In H]) ∧
        sideValue f' (r ∘ old) v = sideValue f r (base P s In H) ∧
        MovesWithin F (2 * B + 3) (sideTrack f' (r ∘ old) τ' v)
          (SH ++ ((walkImage f π Q).reverse ++
            (baseTrack P f s r τ In ((part hk).nodeVertex v)).reverse)) := by
      change mapNode old v = H at hhead
      by_cases hbd : b < P.count d
      · have hH1 : H = .inl (⟨d, ⟨b, hbd⟩⟩, !s ⟨d, ⟨b, hbd⟩⟩) := segHead_lt hbd
        have hkk := hend ⟨b, hbd⟩ (Or.inr rfl)
        rw [hH1] at hhead
        obtain ⟨q, c⟩ | w := v
        swap
        · simp [mapNode] at hhead
        obtain ⟨hq, rfl⟩ := Prod.mk.inj (Sum.inl.inj hhead)
        have hqr : (r ∘ old) q = r ⟨d, ⟨b, hbd⟩⟩ := congrArg r hq
        have hout : base P s In H = H := by
          rw [hH1]
          exact base_of_not (not_in_of_kept hkk _)
        have hvert : (part hk).nodeVertex (.inl (q, !s ⟨d, ⟨b, hbd⟩⟩)) = C.vertexOf d := by
          show pointVertex (old q) = _
          rw [hq]
          rfl
        rw [hvert]
        obtain ⟨q₀, q₁⟩ := ends_tailPath (P := P) (s := s) (In := In)
          (⟨d, ⟨b, hbd⟩⟩ : Point P.count)
        refine ⟨tailPath P s In ⟨d, ⟨b, hbd⟩⟩, q₀, ?_, ?_, ?_⟩
        · have hz : retract P s In H = pointVertex (⟨d, ⟨b, hbd⟩⟩ : Point P.count) := by
            rw [retract, hout, hH1]
            rfl
          obtain ⟨t, ht⟩ := exists_eq_cons q₀
          rw [hz, edgePath, if_pos rfl]
          have := IsNear.join (F := F) hπ (l := [retract P s In (.inr (C.vertexOf d))]) rfl
            (l' := tailPath P s In ⟨d, ⟨b, hbd⟩⟩) q₀ rfl
          rw [ht] at this
          show IsNear F f π R _ (tailPath P s In ⟨d, ⟨b, hbd⟩⟩)
          rw [ht]
          exact this.mono (Nat.zero_le _)
        · rw [hH1] at hout
          rw [hH1, hout]
          show (if _ then _ else _) = if _ then _ else _
          split
          exacts [congrArg Prod.snd hqr, congrArg Prod.fst hqr]
        · have e : sideTrack f' (r ∘ old) τ' (.inl (q, !s ⟨d, ⟨b, hbd⟩⟩)) =
              sideTrack f r τ (.inl (⟨d, ⟨b, hbd⟩⟩, !s ⟨d, ⟨b, hbd⟩⟩)) ++
                ((walkImage f π (tailPath P s In ⟨d, ⟨b, hbd⟩⟩)).reverse ++
                  (baseTrack P f s r τ In (C.vertexOf d)).reverse) := by
            simp only [sideTrack, Sum.elim_inl, hτ', dropTrack, hq]
            split
            · exact congrArg₂ List.cons (congrArg Prod.snd hqr) rfl
            · rfl
          rw [hH1] at hout
          simp only [SH, hH1, hout]
          rw [e]
          exact .refl _ _
      · obtain rfl : b = P.count d := by omega
        have hH0 : H = .inr (C.vertexOf (C.flip d)) := segHead_count d
        rw [hH0] at hhead
        obtain rfl : v = .inr (C.vertexOf (C.flip d)) := by
          rcases v with ⟨q, c⟩ | w
          · simp [mapNode] at hhead
          · exact congrArg Sum.inr (Sum.inr.inj hhead)
        obtain ⟨e₀, e₁⟩ := ends_edgePath (P := P) (s := s) (In := In) (C.vertexOf d)
          (C.vertexOf (C.flip d))
        refine ⟨[retract P s In (.inr (C.vertexOf (C.flip d)))], rfl, ?_, ?_, ?_⟩
        · have hj := IsNear.join (F := F) hπ e₁
            (l' := [retract P s In (.inr (C.vertexOf (C.flip d)))]) rfl e₀
          rw [List.tail_cons, List.append_nil] at hj
          have := hj.trans (hIn.near_edgePath hπ hrev hF hsq hs hC (d := d) rfl rfl)
          rw [rimPath, List.map_append] at this
          rw [hH0]
          refine (this.mono ?_ : IsNear F f π R _ _)
          rw [Nat.zero_add, hR, show 2 * C.size + 2 = (2 * C.size + 1) + 1 from rfl,
            Nat.add_mul (2 * C.size + 1) 1]
          omega
        · rw [hH0]
          rfl
        · simp only [SH, hH0]
          have ht := h.isTrack_baseTrack (In := In) hX hedge (C.vertexOf (C.flip d))
          show MovesWithin F _ [f' (C.vertexOf (C.flip d))] _
          simp only [walkImage, List.reverse_singleton]
          exact (ht.moves_append_reverse.symm.trans (MovesWithin.repeat_join ht.last _)).mono
            (by omega)
    obtain ⟨hvt, hval, hmt⟩ := htail'
    obtain ⟨Q, hQ₀, hQ, hval', hmh⟩ := hhead'
    -- the retracted stretch
    obtain ⟨G, hG, hchain⟩ := hIn.exists_gap hab hb' fun i hi h₁ h₂ =>
      not_not.1 (hmid ⟨i, hi⟩ h₁ h₂)
    have hlastA : (along P s In d a).getLast? = some (base P s In T) := hIn.getLast?_along d ha'
    have hlastG : (base P s In T :: G).getLast? =
        some (base P s In (segTail s ⟨d, ⟨b, hb⟩⟩)) := by
      rw [← hIn.getLast?_along d hb', hG, List.getLast?_append, hlastA, List.getLast?_cons]
      cases G.getLast? <;> rfl
    have hflat := h.exists_flat hπ hX hedge hrefl hrev
      (l := base P s In T :: G ++ [base P s In H]) rfl List.getLast?_concat
      ((hchain _ hlastA).append (List.isChain_singleton _) fun y hy z hz => by
        rw [hlastG, Option.mem_def, Option.some.injEq] at hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        subst hy hz
        exact hIn.base_step (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩))
    -- the images agree
    obtain ⟨z, hz⟩ : ∃ z, Aa.head? = some z := ⟨_, rfl⟩
    have hAa₁ : Aa.getLast? = some (retract P s In T) := by
      rw [hAa, List.getLast?_map, hlastA]
      rfl
    have hback : IsNear F f π
        (2 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A) (Aa.reverse ++ Aa)
        [retract P s In T] := by
      have hall := hIn.isChain_along d
      rw [← along_append_ahead d a, List.map_append] at hall
      have := IsNear.backtrack (F := F) hπ isFaceRel_cellFill (l := Aa.reverse)
        (a := retract P s In T) (List.isChain_reverse.2 ((List.isChain_append.1 hall).1.imp
          fun x y e => isFaceRel_cellFill.rot (IsWalkMap.track_step isFaceRel_cellFill e).2))
        (by rw [List.head?_reverse, hAa₁])
      rw [List.reverse_reverse, List.length_reverse] at this
      refine this.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
      have := (hIn.length_along d a).1
      have := count_le_card (P := P) d
      simp only [hAa, List.length_map]
      nlinarith
    obtain ⟨w, hw⟩ : ∃ w, ((G.map P.nodeVertex) ++ [retract P s In H]).head? = some w := by
      cases G <;> exact ⟨_, rfl⟩
    have n₁ := (IsNear.refl (F := F) (f := f) (π := π) (l := Aa.reverse)
      (by rw [List.head?_reverse, hAa₁]) (by rw [List.getLast?_reverse, hz])).append hπ hQ
    have n₂ := hback.append hπ (IsNear.refl (F := F) (f := f) (π := π)
      (l := G.map P.nodeVertex ++ [retract P s In H]) hw List.getLast?_concat)
    rw [hG, List.map_append, ← hAa, List.append_assoc, ← List.append_assoc Aa.reverse Aa] at n₁
    have n₃ := n₁.trans n₂
    have m₁ := (hmt.append_right (retractWalk P f π s r τ In ((part hk).nodeVertex u)
      ((part hk).nodeVertex v) ++ (sideTrack f' (r ∘ old) τ' v).reverse)).trans
      (((hmh.reverse hF).append_left _).append_left _)
    rw [hvt] at m₁ ⊢
    have m₂ := h.moves_conjugate (In := In) hπ hrev hX hedge ST SH (a := C.vertexOf d)
      (c := (part hk).nodeVertex v) (l := Aa) (l' := Q) rfl hQ₀
    have m₃ := (n₃.moves.append_right SH.reverse).append_left ST
    rw [hval, hval']
    have hM : (base P s In T :: G ++ [base P s In H]).map P.nodeVertex =
        [retract P s In T] ++ (G.map P.nodeVertex ++ [retract P s In H]) := by
      simp [retract]
    rw [hM] at hflat
    refine (hflat.moves ((m₁.trans m₂).trans m₃).symm).mono ?_
    have hlenG : (base P s In T :: G ++ [base P s In H]).length ≤
        (Fintype.card (Point P.count) + 2) ^ 2 + 3 := by
      have := (hIn.length_along d b).1
      have := count_le_card (P := P) d
      rw [hG] at *
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      nlinarith
    have k₁ := Nat.mul_le_mul_left (5 * (3 * B + 3) + 5) hlenG
    have k₂ : 2 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A ≤ R := by
      rw [hR]
      have := Nat.mul_le_mul_right A (Nat.mul_le_mul_right
        ((Fintype.card (Point P.count) + 2) ^ 2 + 2) (show 2 ≤ 4 by omega))
      omega
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
