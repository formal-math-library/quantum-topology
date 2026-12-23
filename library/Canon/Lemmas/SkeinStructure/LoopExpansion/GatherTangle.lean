/-
The diagram in which the windings about an unknotted component form one ring.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Redraw
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherWord
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Combinatorial.WordMarks

/-!
# One ring round a bundle, in a diagram

Let a closed tangle read as a minimum and a maximum joined by a branch at the far left and by a
branch that only moves sideways among the other strands.  Then a closed tangle with the same
framed link reads as a word of the other components, one ring round a block of strands at the far
left, and a further word of the other components.

The renumbering of the components is forced to carry the component with the minimum to the ring:
both are given a great number of curls at the left leg of the minimum.

## Main statements

* `SkeinStructure.LoopExpansion.exists_gathered_tangle`.
-/

open Set Autonomous.WordCat TangleB TangleB.RibbonCat Kontsevich Kontsevich.Plat

namespace SkeinStructure.LoopExpansion

variable {k : ℕ} {o : Bool}

/-- The word of a gathered tangle has, with curls on the left leg of the minimum of the ring, the
morphism of the word with the branch that moves sideways. -/
theorem wordEq_ring {W H G : List (Slab RibbonCat.sig)} {P R : List Bool}
    (hH : IsPath [] H (P ++ R)) (hG : IsPath (P ++ R) G [])
    (e : WordEq [o] [o] W
      (H.map (Slab.addLeft [o]) ++ (windingWord o P R ++ G.map (Slab.addLeft [o])))) (n : ℤ) :
    WordEq [] []
      (([⟨[], .cup (!o), []⟩] ++ twistSlabs n (!o) [] [o]) ++
        (W.map (Slab.addLeft [!o]) ++ [⟨[], .cap o, []⟩]))
      ((H ++ [⟨[], .cup (!o), P ++ R⟩] ++ twistSlabs n (!o) [] (o :: (P ++ R))) ++
        ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G)) := by
  have hcup : IsPath (S := sig) [] ([⟨[], .cup (!o), []⟩] ++ twistSlabs n (!o) [] [o]) [!o, o] :=
    IsPath.append (Y := ([] : List Bool) ++ (!o) :: [o]) ⟨rfl, by cases o <;> rfl⟩
      (isPath_twistSlabs n (!o) [] [o])
  have hcap : IsPath (S := sig) [!o, o] [⟨[], .cap o, []⟩] [] := ⟨rfl, rfl⟩
  have hwin : IsPath (S := sig) ((!o) :: o :: (P ++ R))
      ((windingWord o P R).map (Slab.addLeft [!o])) ((!o) :: o :: (P ++ R)) :=
    IsPath.addLeft (S := sig) ([!o] : List Bool) (isPath_windingWord o P R)
  have e1 := (WordEq.append_left hcup ((e.addLeft [!o]).append_right hcap))
  have e2 := WordEq.exchange hcup hH
  have e3 := (WordEq.exchange hcap hG).symm
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.append_nil,
    List.nil_append, List.singleton_append, List.append_assoc, twistSlabs_map_addRight,
    Slab.addRight] at e1 e2 e3 ⊢
  rw [show Slab.addLeft (S := sig) [] = id from funext fun _ => rfl, List.map_id] at e2 e3
  have hlr : ∀ X : List (Slab RibbonCat.sig), X.map (Slab.addLeft [!o] ∘ Slab.addLeft [o]) =
      X.map (Slab.addLeft [!o, o]) := fun X => List.map_congr_left fun s _ => by simp [Slab.addLeft]
  simp only [hlr] at e1
  refine e1.trans ?_
  have s1 : WordEq [] ((!o) :: o :: (P ++ R))
      (⟨[], .cup (!o), []⟩ :: (twistSlabs n (!o) [] [o] ++ H.map (Slab.addLeft [!o, o])))
      (H ++ ⟨[], .cup (!o), P ++ R⟩ :: twistSlabs n (!o) [] (o :: (P ++ R))) := by
    simpa using e2
  have s2 : WordEq ((!o) :: o :: (P ++ R)) []
      (G.map (Slab.addLeft [!o, o]) ++ [⟨[], .cap o, []⟩])
      (⟨[], .cap o, P ++ R⟩ :: G) := by
    simpa using e3
  have s3 := s1.append (WordEq.append_left hwin s2)
  simp only [List.cons_append, List.append_assoc] at s3 ⊢
  exact s3

/-- A window that reads two words is cut between them. -/
theorem exists_cut_of_isWordIn_append {a c : ℕ} {T : TangleB a c} {x₀ x₁ lo hi : ℝ}
    (hlt : lo < hi) {w v : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ lo hi [] (w ++ v)) :
    ∃ ζ, lo < ζ ∧ ζ < hi ∧ T.IsWordIn x₀ x₁ lo ζ [] w ∧ T.IsWordIn x₀ x₁ ζ hi [] v := by
  induction v using List.reverseRecOn generalizing hi with
  | nil => exact (List.append_nil w ▸ h).exists_cut_top hlt
  | append_singleton v s ih =>
    rw [← List.append_assoc] at h
    obtain ⟨η, h1, h2, hlow, hupp⟩ := h.exists_cut_snoc
    obtain ⟨ζ, h3, h4, hw, hv⟩ := ih h1 hlow
    exact ⟨ζ, h3, h4.trans h2, hw, hv.append h4.le h2.le hupp⟩

/-- A regular level that is not empty has a leftmost point. -/
theorem exists_isPointAt_zero {T : TangleB 0 k} {z : ℝ} {s : Bool} {l : List Bool}
    (hl : T.IsLevelWord 0 T.width z (s :: l)) : ∃ c, IsPointAt T z c 0 := by
  obtain ⟨js, hjs, hpw, -, hsigns⟩ := hl.2
  cases js with
  | nil => simp [jetSigns] at hsigns
  | cons j js =>
    obtain ⟨hj, hjz, -, -⟩ := (hjs j).1 List.mem_cons_self
    rcases id hj with ⟨i, -⟩ | ⟨c, t, rfl⟩
    · exact i.elim0
    refine ⟨c, _, mem_range_self t, hjz, ?_⟩
    suffices h : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < (T.circle c t).1} = ∅ by rw [h, Set.ncard_empty]
    refine Set.eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨hq, hqz, hlt⟩ := hq
    rw [carrier_eq_image_jets] at hq
    obtain ⟨j', hj', rfl⟩ := hq
    have hmem := (hjs j').2 ⟨hj', hqz, (T.fst_mem_Ioo_of_mem_jets hj').1,
      (T.fst_mem_Ioo_of_mem_jets hj').2⟩
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact lt_irrefl _ hlt
    · exact hlt.not_gt ((List.pairwise_cons.1 hpw).1 j' hmem)

/-- A regular level between two windows carries curls on its leftmost strand. -/
theorem exists_mark_leftmost {T : TangleB 0 k} {ζ : ℝ} {u : Fin k}
    {w v : List (Slab RibbonCat.sig)} {s : Bool} {l : List Bool} (h0 : 0 < ζ) (h1 : ζ < T.height)
    (hl : T.IsLevelWord 0 T.width ζ (s :: l)) (hlo : T.IsWordIn 0 T.width 0 ζ [] w)
    (hhi : T.IsWordIn 0 T.width ζ T.height [] v) (hu : IsPointAt T ζ u 0) (n : ℤ) :
    ∃ m : Mark 0 k, m.comp = Sum.inr u ∧ m.mult = n ∧
      T.IsWordIn 0 T.width 0 T.height [m] (w ++ (twistSlabs n s [] l ++ v)) := by
  obtain ⟨t, ht⟩ := hu.exists_isMarkAt hl
  obtain ⟨L, R, s', hsplit, hlen, hmark⟩ := ht n
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  obtain ⟨rfl, rfl⟩ := List.cons.inj hsplit
  have hz := hmark.2.2.1
  refine ⟨⟨Sum.inr u, t, n⟩, rfl, rfl, IsWordIn.insert_mark ?_ ?_ ?_ ?_ ?_⟩
  all_goals rw [hz]
  exacts [h0, h1, hlo, hhi, hmark]

/-- **One ring round a bundle.** A closed tangle whose component `u` consists of a minimum, a
maximum, a branch at the far left and a branch that only moves sideways has the framed link of a
closed tangle in which this component is one ring round a block of strands at the far left,
between words of the other components; the block is empty only if these words are empty. -/
theorem exists_gathered_tangle {S : TangleB 0 k} {W : List (Slab RibbonCat.sig)}
    (hW : IsLineWord o ([], []) W ([], []))
    (hS : S.IsMorseWord
      (⟨[], .cup (!o), []⟩ :: (W.map (Slab.addLeft [!o]) ++ [⟨[], .cap o, []⟩])))
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < S.height)
    (hlo : S.IsWordIn 0 S.width 0 ζ [] [⟨[], .cup (!o), []⟩])
    (hhi : S.IsWordIn 0 S.width ζ S.height [] (W.map (Slab.addLeft [!o]) ++ [⟨[], .cap o, []⟩]))
    {u : Fin k} (hu : IsPointAt S ζ u 0) :
    ∃ (P R : List Bool) (H G : List (Slab RibbonCat.sig)) (T : TangleB 0 k) (η : ℝ),
      IsPath [] H (P ++ R) ∧ IsPath (P ++ R) G [] ∧ (P ≠ [] ∨ (H = [] ∧ G = [])) ∧
      0 < η ∧ η < T.height ∧
      T.IsMorseWord ((H ++ [⟨[], .cup (!o), P ++ R⟩]) ++
        ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G)) ∧
      T.IsWordIn 0 T.width 0 η [] (H ++ [⟨[], .cup (!o), P ++ R⟩]) ∧
      T.IsWordIn 0 T.width η T.height []
        ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G) ∧
      IsPointAt T η u 0 ∧
      (∀ j, boardNumber T (Sum.inr j) = boardNumber S (Sum.inr j)) ∧
      S.circleLink.IsotopicB T.circleLink := by
  obtain ⟨P, R, H, G, hH, hG, e, hP⟩ := hW.exists_wordEq_windingWord
  have hE := wordEq_ring hH hG e
  have h00 : twistSlabs 0 (!o) [] [o] = [] ∧ twistSlabs 0 (!o) [] (o :: (P ++ R)) = [] :=
    ⟨rfl, rfl⟩
  obtain ⟨T, hT, -, -⟩ := exists_isMorseWord_of_wordEq hS (by simpa [h00] using hE 0)
    (W' := (H ++ [⟨[], .cup (!o), P ++ R⟩]) ++
      ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G))
  obtain ⟨η, hη0, hη1, hTlo, hThi⟩ := exists_cut_of_isWordIn_append T.height_pos hT
  -- the two levels begin with the left leg of the minimum
  obtain ⟨lS, hlS⟩ := hhi.exists_isLevelWord_left hζ1.le
  obtain ⟨lT, hlT⟩ := hThi.exists_isLevelWord_left hη1.le
  have hnil : ∀ U : TangleB 0 k, U.IsLevelWord 0 U.width 0 U.botWord → U.botWord = [] :=
    fun U _ => TangleB.faceWord_of_no_arcs _ false
  have hbotS := hS.isLevelWord_botWord
  have hbotT := hT.isLevelWord_botWord
  rw [hnil S hbotS] at hbotS
  rw [hnil T hbotT] at hbotT
  have hpS := hlo.isPath hζ0.le le_rfl hζ1.le hbotS hlS
  have hpT := hTlo.isPath hη0.le le_rfl hη1.le hbotT hlT
  obtain rfl : lS = [!o, o] :=
    isPath_tgt_unique hpS ⟨rfl, by cases o <;> rfl⟩
  obtain rfl : lT = (!o) :: o :: (P ++ R) :=
    isPath_tgt_unique hpT (hH.append ⟨by simp [Slab.src, Gen.dom], by
      cases o <;> simp [IsPath, Slab.tgt, Gen.cod, sig]⟩)
  obtain ⟨u', hu'⟩ := exists_isPointAt_zero hlT
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∑ j, |boardNumber S (Sum.inr j)| +
      ∑ j, |boardNumber T (Sum.inr j)| < N := exists_int_gt _
  obtain ⟨m, hmc, hmn, hmS⟩ := exists_mark_leftmost hζ0 hζ1 hlS hlo hhi hu N
  obtain ⟨m', hmc', hmn', hmT⟩ := exists_mark_leftmost hη0 hη1 hlT hTlo hThi hu' N
  obtain ⟨hpath, hpath', heq⟩ := hE N
  obtain ⟨τ, hτ, hiso⟩ := exists_perm_of_ofWord_eq (List.nodup_singleton m)
    (List.nodup_singleton m') hmS hmT (by simpa using hpath) (by simpa using hpath')
    ((ofWord_congr (by simp) _ _).trans (heq.trans (ofWord_congr (by simp) _ _)))
  have hsum : ∀ (a b : Fin k) {q : Mark 0 k}, q.comp = Sum.inr a → q.mult = N →
      (markSum [q] (Sum.inr b) : ℝ) = if b = a then (N : ℝ) else 0 := by
    intro a b q hq hqn
    rw [markSum_cons]
    by_cases hab : b = a <;> simp [hq, hqn, hab, markSum, eq_comm (a := a)]
  have hτu : τ u = u' := by
    by_contra hne
    have h := hτ u
    rw [hsum u u hmc hmn, hsum u' (τ u) hmc' hmn', if_pos rfl, if_neg hne] at h
    have b1 := Finset.single_le_sum (f := fun j => |boardNumber S (Sum.inr j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ u)
    have b2 := Finset.single_le_sum (f := fun j => |boardNumber T (Sum.inr j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ (τ u))
    linarith [neg_abs_le (boardNumber S (Sum.inr u)), le_abs_self (boardNumber T (Sum.inr (τ u)))]
  -- the components are numbered as those of `S`
  obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 fun j hj => hT.proj_ne_zero hj
  set T' := ((FramedTangleB.blackboard T harc hcircle).renumberCircles τ).toTangleB with hT'
  have horiented : T.orientedCarrier = T'.orientedCarrier := by
    ext q
    simp only [TangleB.orientedCarrier, hT', FramedTangleB.renumberCircles, mem_union,
      mem_ofPred_eq]
    exact or_congr Iff.rfl
      ⟨fun ⟨j, r⟩ => ⟨τ.symm j, r.imp fun t e => by simpa using e⟩, fun ⟨j, r⟩ => ⟨τ j, r⟩⟩
  have hcarrier : T'.carrier = T.carrier := by
    rw [carrier_eq_image_jets, carrier_eq_image_jets]
    ext p
    simp only [TangleB.jets, hT', FramedTangleB.renumberCircles, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx | ⟨j, r⟩, rfl⟩
      exacts [⟨x, Or.inl hx, rfl⟩, ⟨x, Or.inr ⟨τ j, r⟩, rfl⟩]
    · rintro ⟨x, hx | ⟨j, r⟩, rfl⟩
      exacts [⟨x, Or.inl hx, rfl⟩, ⟨x, Or.inr ⟨τ.symm j, r.imp fun t e => by simpa using e⟩, rfl⟩]
  have hwin : ∀ {lo hi : ℝ} {w : List (Slab RibbonCat.sig)}, 0 ≤ lo → hi ≤ T.height →
      T.IsWordIn 0 T.width lo hi [] w → T'.IsWordIn 0 T'.width lo hi [] w := by
    intro lo hi w h0 h1 h
    have hr := h.of_orientedCarrier (S := T') (d := 0) h0 h1 fun p v _ _ => by
      rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p, horiented]
    rw [add_zero, add_zero] at hr
    exact hr
  have himm' : T'.IsProjImmersed := fun j hj =>
    (hT.of_orientedCarrier_eq (T' := T') rfl rfl horiented).proj_ne_zero hj
  refine ⟨P, R, H, G, T', η, hH, hG, hP, hη0, hη1, ?_, hwin le_rfl hη1.le hTlo,
    hwin hη0.le le_rfl hThi, ?_, fun j => ?_, ?_⟩
  · have h := hwin le_rfl le_rfl hT
    rw [show T.height = T'.height from rfl] at h
    exact h
  · obtain ⟨p, hp, hpz, hcard⟩ := hu'
    refine ⟨p, ?_, hpz, by rw [hcarrier]; exact hcard⟩
    rw [← hτu] at hp
    exact hp
  · rw [hT', boardNumber_renumberCircles _ τ (fun j hj => hT.proj_ne_zero hj) himm']
    have h := hτ j
    rw [hsum u j hmc hmn, hsum u' (τ j) hmc' hmn', ← hτu] at h
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    show boardNumber T (Sum.inr (τ j)) = _
    linarith
  · have := hiso.reindex τ
    rw [Knot.Link.reindex_reindex,
      show τ.symm * τ = 1 from Equiv.ext fun j => τ.symm_apply_apply j,
      Knot.Link.reindex_one] at this
    exact this.trans (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => rfl))

end SkeinStructure.LoopExpansion
