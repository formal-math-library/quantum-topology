import Canon.Other.Proofs.FiniteType.Symbol
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.BraidWord
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.ClosureOrder
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Marking
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Word

/-!
# A singular knot as a closed singular braid with the same chord diagram

The resolutions of a singular knot are the closures of the switchings of one singular braid word
whose permutation is one cycle, and the chords of the word close up to the chord diagram of the
knot.
-/

noncomputable section

namespace Canon

open FiniteType SingularBraiding

namespace SingularWord

open BraidGroup

variable {m : ℕ}

/-- Braid words and singular braid words with the same positions have the same permutation. -/
theorem permutation_eq_toPerm : ∀ (u : SingularWord m) (w : BraidWord m),
    u.map Prod.fst = w.map Prod.fst → u.permutation = toPerm (ofWord w)
  | [], w, h => by simp [List.map_eq_nil_iff.1 h.symm, permutation]
  | (i, s) :: u, [], h => by simp at h
  | (i, s) :: u, (j, b) :: w, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : i = j := h₁
    rw [permutation, permutation_eq_toPerm u w h₂]
    show _ = toPerm (ofWord ((i, b) :: w))
    rw [ofWord_cons, map_mul]
    cases b <;> simp

/-- The letters that are double points, from the top. -/
def doublePointPlaces (u : SingularWord m) : List (Fin u.length) :=
  (List.finRange u.length).filter fun c => (u.get c).2.isNone

/-- Switching puts a crossing at each double point and keeps the other letters. -/
theorem switched_eq_ofFn : ∀ (u : SingularWord m) (s : ℕ → Bool) (f : Fin u.length → Bool),
    (∀ k, ∀ c ∈ u.doublePointPlaces[k]?, s k = f c) →
      u.switched s = List.ofFn fun c => ((u.get c).1, (u.get c).2.getD (f c))
  | [], _, _, _ => rfl
  | (i, none) :: u, s, f, h => by
    have hp : doublePointPlaces ((i, none) :: u) = 0 :: (doublePointPlaces u).map Fin.succ := by
      show List.filter _ (List.finRange (u.length + 1)) = _
      rw [List.finRange_succ, List.filter_cons_of_pos (by rfl), List.filter_map]
      rfl
    rw [switched, switched_eq_ofFn u (fun k => s (k + 1)) (fun c => f c.succ) fun k c hc =>
      h (k + 1) c.succ (by
        rw [hp, List.getElem?_cons_succ, List.getElem?_map]
        simp_all), h 0 0 (by simp [hp])]
    conv_rhs => erw [List.ofFn_succ]
    rfl
  | (i, some b) :: u, s, f, h => by
    have hp : doublePointPlaces ((i, some b) :: u) = (doublePointPlaces u).map Fin.succ := by
      show List.filter _ (List.finRange (u.length + 1)) = _
      rw [List.finRange_succ, List.filter_cons_of_neg (by simp), List.filter_map]
      rfl
    rw [switched, switched_eq_ofFn u s (fun c => f c.succ) fun k c hc =>
      h k c.succ (by rw [hp, List.getElem?_map]; simp_all)]
    conv_rhs => erw [List.ofFn_succ]
    rfl

/-- The chords are those of the double points, read just below them. -/
theorem chordList_eq_map : ∀ u : SingularWord m, u.chordList =
    u.doublePointPlaces.map fun c : Fin u.length =>
      ((permutation (u.drop ((c : ℕ) + 1))).symm (left (u.get c).1),
        (permutation (u.drop ((c : ℕ) + 1))).symm (right (u.get c).1))
  | [] => rfl
  | (i, none) :: u => by
    show _ = List.map _ (List.filter _ (List.finRange (u.length + 1)))
    rw [List.finRange_succ, List.filter_cons_of_pos (by rfl), List.filter_map, List.map_cons,
      List.map_map, chordList, chordList_eq_map u]
    rfl
  | (i, some b) :: u => by
    show _ = List.map _ (List.filter _ (List.finRange (u.length + 1)))
    rw [List.finRange_succ, List.filter_cons_of_neg (by simp), List.filter_map, List.map_map,
      chordList, chordList_eq_map u]
    rfl

end SingularWord

namespace SingularKnot

/-- A list ordered as seen from one origin is, after a rotation, ordered as seen from any other. -/
theorem exists_isRotated_fract_lt {α : Type*} (x : α → ℝ) {l : List α} {r : ℝ}
    (h : l.Pairwise fun u u' => Int.fract (x u - r) < Int.fract (x u' - r)) (r' : ℝ) :
    ∃ l' : List α, l'.IsRotated l ∧
      l'.Pairwise fun u u' => Int.fract (x u - r') < Int.fract (x u' - r') := by
  set e := Int.fract (r' - r) with he
  have key : ∀ u, Int.fract (x u - r') =
      Int.fract (x u - r) - e + if Int.fract (x u - r) < e then 1 else 0 := fun u => by
    have h₁ := Int.fract_nonneg (x u - r)
    have h₂ := Int.fract_lt_one (x u - r)
    have h₃ := Int.fract_nonneg (r' - r)
    have h₄ := Int.fract_lt_one (r' - r)
    rw [← he] at h₃ h₄
    by_cases hc : Int.fract (x u - r) < e
    · rw [if_pos hc]
      refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊x u - r⌋ - ⌊r' - r⌋ - 1, ?_⟩
      simp only [Int.fract] at he ⊢
      push_cast
      linarith
    · rw [if_neg hc]
      refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊x u - r⌋ - ⌊r' - r⌋, ?_⟩
      simp only [Int.fract] at he ⊢
      push_cast
      linarith
  obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ : ∃ l₁ l₂, l = l₁ ++ l₂ ∧
      (∀ u ∈ l₁, Int.fract (x u - r) < e) ∧ ∀ u ∈ l₂, ¬ Int.fract (x u - r) < e := by
    induction l with
    | nil => exact ⟨[], [], rfl, by simp, by simp⟩
    | cons u l ih =>
      rw [List.pairwise_cons] at h
      by_cases hu : Int.fract (x u - r) < e
      · obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih h.2
        exact ⟨u :: l₁, l₂, rfl, List.forall_mem_cons.2 ⟨hu, h₁⟩, h₂⟩
      · exact ⟨[], u :: l, rfl, by simp,
          List.forall_mem_cons.2 ⟨hu, fun u' hu' => by linarith [h.1 u' hu', not_lt.1 hu]⟩⟩
  obtain ⟨p₁, p₂, -⟩ := List.pairwise_append.1 h
  refine ⟨l₂ ++ l₁, List.isRotated_append, List.pairwise_append.2 ⟨?_, ?_, fun u hu u' hu' => ?_⟩⟩
  · refine p₂.imp_of_mem fun {u u'} hu hu' hlt => ?_
    rw [key, key, if_neg (hl₂ u hu), if_neg (hl₂ u' hu')]
    linarith
  · refine p₁.imp_of_mem fun {u u'} hu hu' hlt => ?_
    rw [key, key, if_pos (hl₁ u hu), if_pos (hl₁ u' hu')]
    linarith
  · rw [key, key, if_neg (hl₂ u hu), if_pos (hl₁ u' hu')]
    linarith [Int.fract_lt_one (x u - r), Int.fract_nonneg (x u' - r)]

/-- A singular knot with chord diagram `D` has a singular braid word, of one cycle, whose chords
close up to `D` and whose switchings close up to the resolutions. -/
theorem exists_markedBraidWord (S : SingularKnot) {n : ℕ} {D : ChordDiagram Skeleton.circle n}
    (hD : S.HasChordDiagram D) :
    ∃ (m : ℕ) (u : SingularWord m) (l : Fin n → Fin m × Fin m) (e : Fin n ≃ S.doublePoints),
      u.chordList = List.ofFn l ∧ (∀ i j, u.permutation.SameCycle i j) ∧
      IsClosedUpDiagram u.permutation l D ∧
      ∀ ε k, S.IsResolution ε k → ∃ K : Knot, K.type = k ∧
        (BraidGroup.ofWord (u.switched fun j =>
          if h : j < n then decide (ε (e ⟨j, h⟩) = 1) else true)).IsClosure K.1 := by
  classical
  obtain ⟨t, lab, w₀, ht, hr, ha, hw₀, rfl⟩ := hD
  obtain ⟨L, hL, hc, z, a, b, hz, hS, hab, hpos, hinj, hres⟩ := S.exists_marking
  let ab : S.doublePoints × Bool → ℝ := fun q => if q.2 then a q.1 else b q.1
  have habS : ∀ q, S.toFun (ab q) = q.1 := fun ⟨p, β⟩ => by
    cases β <;> simp [ab, (hS p).1, (hS p).2]
  have habinj : ∀ q q', Int.fract (ab q) = Int.fract (ab q') → q = q' := by
    rintro ⟨p, β⟩ ⟨p', β'⟩ h
    obtain rfl : p = p' := Subtype.ext (by
      have h' : S.toFun (ab (p, β)) = S.toFun (ab (p', β')) := by
        rw [← S.toFun_eq_of_coe_eq (CircleParam.coe_fract (ab (p, β))), h,
          S.toFun_eq_of_coe_eq (CircleParam.coe_fract (ab (p', β')))]
      rwa [habS, habS] at h')
    have hne : Int.fract (a p) ≠ Int.fract (b p) := fun e => (hab p).2.2.2.ne'
      (CircleParam.eq_of_coe_eq (g := fun x => L.curve z x 2) (fun x => by simp [L.periodic z x])
        (by rw [← CircleParam.coe_fract (a p), ← CircleParam.coe_fract (b p), e]))
    cases β <;> cases β'
    exacts [rfl, absurd h hne.symm, absurd h hne, rfl]
  -- the parameters listed for the diagram are those of the marked crossings
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin n ≃ S.doublePoints, ∀ i, S.toFun (t i) = e₀ (lab i) := by
    have hsurj : ∀ k, ∃ i, lab i = k := fun k => by
      have h := w₀.count_eq_two k
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero, hw₀] at h
      exact List.mem_ofFn.1 (List.count_pos_iff.1 (by omega))
    choose i hi using hsurj
    let g : Fin n → S.doublePoints := fun k => ⟨S.toFun (t (i k)), ((hr _).1 ⟨_, rfl⟩).2⟩
    refine ⟨Equiv.ofBijective g ⟨fun k k' h => ?_, fun p => ?_⟩, fun j => ?_⟩
    · rw [← hi k, ← hi k']; exact (ha _ _).2 (congrArg Subtype.val h)
    · have hSp : S.toFun (Int.fract (a p)) = p := by
        rw [S.toFun_eq_of_coe_eq (CircleParam.coe_fract (a p)), (hS p).1]
      obtain ⟨j, hj⟩ := (hr (Int.fract (a p))).2
        ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by rw [hSp]; exact p.2⟩
      exact ⟨lab j, Subtype.ext (((ha _ _).1 (hi (lab j))).trans (by rw [hj, hSp]))⟩
    · exact (ha _ _).1 (hi (lab j)).symm
  have hmem : ∀ q, ∃ i, t i = Int.fract (ab q) := fun q => (hr _).2
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by
      rw [S.toFun_eq_of_coe_eq (CircleParam.coe_fract (ab q)), habS]; exact q.1.2⟩
  choose idx hidx using hmem
  have hlab : ∀ q, e₀ (lab (idx q)) = q.1 := fun q => Subtype.ext (by
    rw [← he₀, hidx, S.toFun_eq_of_coe_eq (CircleParam.coe_fract (ab q)), habS])
  have hidx' : Function.Bijective idx := (Fintype.bijective_iff_injective_and_card idx).2
    ⟨fun q q' h => habinj q q' (by rw [← hidx, ← hidx, h]), by
      simp [Fintype.card_congr e₀.symm, mul_comm]⟩
  -- an origin away from the marked parameters and windows about them
  obtain ⟨r₀, hr₀, hr₀ab⟩ : ∃ r₀ ∈ Set.Ico (0 : ℝ) 1, ∀ q, Int.fract (ab q) ≠ r₀ := by
    obtain ⟨r₀, hr₀, hne⟩ := ((Set.Ico_infinite (zero_lt_one (α := ℝ))).sdiff
      (Set.finite_range fun q => Int.fract (ab q))).nonempty
    exact ⟨r₀, hr₀, fun q e => hne ⟨q, e⟩⟩
  set key : S.doublePoints × Bool → ℝ := fun q => Int.fract (ab q - r₀) with hkeydef
  have hkey : ∀ q, 0 < key q := fun q => (Int.fract_nonneg _).lt_of_ne fun e => hr₀ab q (by
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 e.symm
    refine Int.fract_eq_iff.2 ⟨hr₀.1, hr₀.2, k, by linarith⟩)
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ q q', δ < key q ∧ key q + δ < 1 ∧
      (key q < key q' → key q + 2 * δ < key q') := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun q' => ?_)).exists
    have h₁ := Int.fract_lt_one (ab q - r₀)
    filter_upwards [Ioo_mem_nhdsGT (hkey q), Ioo_mem_nhdsGT (sub_pos.2 h₁),
      (show ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), key q < key q' → key q + 2 * δ < key q' from
        if h : key q < key q' then Filter.eventually_of_mem
            (Ioo_mem_nhdsGT (half_pos (sub_pos.2 h)))
          fun δ hδ _ => by linarith [hδ.2]
        else Filter.Eventually.of_forall fun _ h' => absurd h' h)] with δ d₁ d₂ d₃
    exact ⟨d₁.2, by simp only [hkeydef]; linarith [d₂.2], d₃⟩
  obtain ⟨m, w, v, cr, hv, hm, hcyc, hcr, hplus, hvab, hU⟩ :=
    exists_markedWord_of_marking L hL hc z hz a b hab hpos hinj hδ
  -- the singular word
  set T := Finset.univ.image cr with hT
  have hTcard : T.card = n := by
    rw [hT, Finset.card_image_of_injective _ hcr, Finset.card_univ, ← Fintype.card_congr e₀,
      Fintype.card_fin]
  set ord := T.orderEmbOfFin hTcard with hord
  choose g hg using fun j => Finset.mem_image.1 (Finset.orderEmbOfFin_mem T hTcard j)
  have hg : ∀ j, cr (g j) = ord j := fun j => (hg j).2
  have hgbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨fun j j' h => ord.injective (by rw [← hg, ← hg, h]), Fintype.card_congr e₀⟩
  set u : SingularWord m := List.ofFn fun c : Fin w.length =>
    ((w.get c).1, if c ∈ T then none else some (w.get c).2) with hu
  have hlen : w.length = u.length := by simp [hu]
  have huget : ∀ c : Fin w.length, u.get (Fin.cast hlen c) =
      ((w.get c).1, if c ∈ T then none else some (w.get c).2) := fun c => by
    simp [hu, Fin.cast]
  have hplaces : u.doublePointPlaces = List.ofFn fun j => Fin.cast hlen (ord j) := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h h' => absurd h h'.asymm)
      ((List.pairwise_lt_finRange _).filter _) (List.pairwise_ofFn.2 fun i j h => ord.strictMono h)
      ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_ofFn.2
        fun i j h => ord.injective ((Fin.cast_injective hlen) h))).2 fun c => ?_)
    obtain ⟨c, rfl⟩ : ∃ c', c = Fin.cast hlen c' := ⟨Fin.cast hlen.symm c, by simp⟩
    show Fin.cast hlen c ∈ List.filter _ _ ↔ _
    rw [List.mem_filter, huget, List.mem_ofFn]
    refine ⟨fun h => ?_, fun ⟨j, hj⟩ => ?_⟩
    · have hcT : c ∈ T := by_contra fun hc => by simp [hc] at h
      obtain ⟨j, hj⟩ : c ∈ Set.range ord := by
        rw [hord, Finset.range_orderEmbOfFin]; exact hcT
      exact ⟨j, by rw [hj]⟩
    · have hcT : c ∈ T := Fin.cast_injective hlen hj ▸ Finset.orderEmbOfFin_mem T hTcard j
      simp [hcT]
  set π := BraidGroup.toPerm (BraidGroup.ofWord w) with hπ
  have hfst : u.map Prod.fst = w.map Prod.fst := by
    rw [hu, List.map_ofFn, ← List.ofFn_getElem_eq_map]
    rfl
  have hperm : u.permutation = π := SingularWord.permutation_eq_toPerm u w hfst
  set l : Fin n → Fin m × Fin m := fun j =>
    (w.visitStrand (ord j, true), w.visitStrand (ord j, false)) with hl
  have hexit : ∀ c ∈ T, w.visitExit (c, true) = BraidGroup.left (w.get c).1 ∧
      w.visitExit (c, false) = BraidGroup.right (w.get c).1 := fun c hc => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    constructor <;> unfold BraidWord.visitExit
    · rw [if_pos (hplus p).symm]
    · rw [if_neg (fun e => Bool.noConfusion (e.trans (hplus p)))]
  have hchord : u.chordList = List.ofFn l := by
    rw [SingularWord.chordList_eq_map, hplaces, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    obtain ⟨hT₁, hT₂⟩ := hexit (ord j) (Finset.orderEmbOfFin_mem T hTcard j)
    have hdrop : ∀ k p, (SingularWord.permutation (u.drop k)).symm p =
        π.symm (BraidWord.topOf w k p) := fun k p => by
      have hsplit := SingularWord.permutation_append (u.take k) (u.drop k)
      rw [List.take_append_drop, hperm, SingularWord.permutation_eq_toPerm (u.take k)
        (w.take k) (by rw [List.map_take, List.map_take, hfst])] at hsplit
      refine (Equiv.eq_symm_apply _).2 ?_
      rw [hsplit, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
      rfl
    simp only [Function.comp_apply, huget, hdrop, Fin.val_cast, hl, BraidWord.visitStrand, ← hπ]
    exact congrArg₂ Prod.mk (congrArg (fun q => π.symm (w.topOf (ord j + 1) q)) hT₁.symm)
      (congrArg (fun q => π.symm (w.topOf (ord j + 1) q)) hT₂.symm)
  have hlne : ∀ j, (l j).1 ≠ (l j).2 := fun j =>
    u.ne_of_mem_chordList _ (hchord ▸ List.mem_ofFn.2 ⟨j, rfl⟩)
  refine ⟨m, u, l, Equiv.ofBijective g hgbij, hchord, hperm ▸ hcyc, ?_, fun ε k hk => ?_⟩
  swap
  · obtain ⟨f, hf, hp, hsep, K, hmk, hrest, hiso, hcl⟩ :=
      hU (Finset.univ.filter fun p => ε p = -1)
    refine ⟨K, hres ε k hk f hf hp hsep (fun p => (hmk p).trans ?_) hrest K hiso, ?_⟩
    · rcases Int.units_eq_one_or (ε p) with e | e <;> simp [e]
    suffices h : (u.switched fun j => if h : j < n then decide (ε (g ⟨j, h⟩) = 1) else true) =
        w.flipAt ((Finset.univ.filter fun p => ε p = -1).image cr) by
      exact h.symm ▸ hcl
    rw [u.switched_eq_ofFn _ (fun c => decide (Fin.cast hlen.symm c ∉
      (Finset.univ.filter fun p => ε p = -1).image cr)) fun j c hj => ?_]
    · refine List.ext_getElem (by simp [BraidWord.length_flipAt, hlen]) fun i h₁ h₂ => ?_
      have hi : i < w.length := by simpa [BraidWord.length_flipAt] using h₂
      have := huget ⟨i, hi⟩
      simp only [Fin.cast, List.get_eq_getElem] at this
      simp only [List.getElem_ofFn, BraidWord.flipAt, List.get_eq_getElem, this]
      by_cases hiT : (⟨i, hi⟩ : Fin w.length) ∈ T
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hiT
        have hsign := hplus p
        rw [hp, List.get_eq_getElem] at hsign
        have hpT : cr p ∈ T := Finset.mem_image_of_mem cr (Finset.mem_univ p)
        simp [hpT, hsign, ← hp, hcr.eq_iff, Fin.cast]
      · have : (⟨i, hi⟩ : Fin w.length) ∉ (Finset.univ.filter fun p => ε p = -1).image cr :=
          fun h => hiT (Finset.image_mono _ (Finset.subset_univ _) h)
        simp only [hiT, if_false, this, decide_false, Bool.false_xor, Option.getD_some]
    · rw [hplaces, List.getElem?_ofFn] at hj
      split_ifs at hj with hjn
      · obtain rfl : Fin.cast hlen (ord ⟨j, hjn⟩) = c := by simpa using hj
        rw [dif_pos hjn, Fin.cast_cast, Fin.cast_eq_self, ← hg]
        rcases Int.units_eq_one_or (ε (g ⟨j, hjn⟩)) with e | e <;> simp [e, hcr.eq_iff]
      · simp at hj
  -- the order along the closure
  rw [hperm]
  obtain ⟨i₀⟩ := hm
  have : Subsingleton (Fin L.numComponents) := ⟨fun i j => (hz i).trans (hz j).symm⟩
  obtain ⟨r, hrank⟩ := BraidWord.exists_fract_sub_lt_visitRank hv hcyc i₀
  set V : List (Fin n × Bool) := (closureStrands π i₀).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i = (l j).1 ∨ i = (l j).2)).map
      fun j => (j, decide (i = (l j).1)) with hVdef
  have hVfst : V.map Prod.fst = closureEnds π i₀ l := by
    simp [V, closureEnds, List.map_flatMap, Function.comp_def]
  have hVstrand : ∀ i x, x ∈ ((List.finRange n).filter fun j =>
      decide (i = (l j).1 ∨ i = (l j).2)).map (fun j => (j, decide (i = (l j).1))) →
        w.visitStrand (ord x.1, x.2) = i := fun i x hx => by
    simp only [List.mem_map, List.mem_filter, decide_eq_true_iff] at hx
    obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hx
    rcases hj with rfl | rfl
    · simp [hl]
    · have := (hlne j).symm
      simp only [hl] at this
      simp [hl, this]
  have hVrank : V.Pairwise fun x x' =>
      w.visitRank i₀ (ord x.1, x.2) < w.visitRank i₀ (ord x'.1, x'.2) := by
    refine List.pairwise_flatMap.2 ⟨fun i hi => ?_, ?_⟩
    · refine (List.pairwise_map).2 (((List.pairwise_lt_finRange n).filter _).imp_of_mem
        fun {j j'} hj hj' hlt => ?_)
      have h₁ := hVstrand i _ (List.mem_map_of_mem hj)
      have h₂ := hVstrand i _ (List.mem_map_of_mem hj')
      dsimp only at h₁ h₂ ⊢
      simp only [BraidWord.visitRank, h₁, h₂]
      exact Nat.add_lt_add_left (ord.strictMono hlt) _
    · refine List.pairwise_iff_getElem.2 fun k k' hk hk' hlt x hx x' hx' => ?_
      have hnd : (closureStrands π i₀).Nodup :=
        (perm_closureStrands hcyc i₀).nodup_iff.2 (List.nodup_finRange _)
      simp only [BraidWord.visitRank, hVstrand _ x hx, hVstrand _ x' hx', ← hπ,
        hnd.idxOf_getElem]
      have := (ord x.1).isLt
      nlinarith [(ord x'.1).val.zero_le]
  -- compare with the parameters of the double points
  set x : Fin n × Bool → ℝ := fun y => (v (ord y.1, y.2)).2 with hx
  set q : Fin n × Bool → S.doublePoints × Bool := fun y => (g y.1, y.2) with hq
  obtain ⟨L₁, hL₁, hL₁r⟩ := exists_isRotated_fract_lt x
    (hVrank.imp fun h => hrank _ _ h) r₀
  have hxy : ∀ y, |Int.fract (x y - r₀) - key (q y)| < δ := fun y => by
    obtain ⟨k, hk⟩ := hvab (g y.1) y.2
    have hq' : x y = (v (cr (g y.1), y.2)).2 := by simp only [hx, hg]
    have hab' : (if y.2 then a (g y.1) else b (g y.1)) = ab (q y) := rfl
    rw [hab', ← hq'] at hk
    obtain ⟨h₁, h₂, -⟩ := hsmall (q y) (q y)
    have hk' := abs_lt.1 hk
    have : Int.fract (x y - r₀) = key (q y) + (x y - ab (q y) - k) := by
      refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, k + ⌊ab (q y) - r₀⌋, ?_⟩
      simp only [hkeydef, Int.fract]
      push_cast
      ring
    rw [this, add_sub_cancel_left]
    exact hk
  have hkeyinj : ∀ y y', key (q y) = key (q y') → y = y' := fun y y' h => by
    have h' := habinj (q y) (q y') (by
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
      exact Int.fract_eq_fract.2 ⟨k, by linarith⟩)
    simp only [hq, Prod.mk.injEq] at h'
    exact Prod.ext (hgbij.1 h'.1) h'.2
  have hL₁key : L₁.Pairwise fun y y' => key (q y) < key (q y') := hL₁r.imp fun {y y'} h => by
    rcases lt_trichotomy (key (q y)) (key (q y')) with h' | h' | h'
    · exact h'
    · exact absurd h (by rw [hkeyinj y y' h']; exact lt_irrefl _)
    · exfalso
      linarith [(hsmall (q y') (q y)).2.2 h', abs_lt.1 (hxy y), abs_lt.1 (hxy y')]
  let E : Fin n × Bool ≃ Fin (2 * n) := Equiv.ofBijective (idx ∘ q) (hidx'.comp
    ((Equiv.ofBijective g hgbij).prodCongr (Equiv.refl Bool)).bijective)
  have hkeyt : ∀ y, Int.fract (t (E y) - r₀) = key (q y) := fun y => by
    show Int.fract (t (idx (q y)) - r₀) = _
    rw [hidx, hkeydef]
    exact Int.fract_eq_fract.2 ⟨-⌊ab (q y)⌋, by rw [Int.fract]; push_cast; ring⟩
  have hbase : (List.ofFn E.symm).Pairwise fun y y' =>
      Int.fract (t (E y) - 0) < Int.fract (t (E y') - 0) := by
    refine List.pairwise_ofFn.2 fun i i' h => ?_
    simp only [sub_zero, Equiv.apply_symm_apply]
    rw [Int.fract_eq_self.2 ((hr _).1 ⟨i, rfl⟩).1, Int.fract_eq_self.2 ((hr _).1 ⟨i', rfl⟩).1]
    exact ht h
  obtain ⟨L₂, hL₂, hL₂r⟩ := exists_isRotated_fract_lt (fun y => t (E y)) hbase r₀
  simp only [hkeyt] at hL₂r
  have hVall : ∀ y, y ∈ V := fun ⟨j, β⟩ => by
    refine List.mem_flatMap.2 ⟨if β then (l j).1 else (l j).2, mem_closureStrands hcyc _ _, ?_⟩
    refine List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, by cases β <;> simp⟩, ?_⟩
    cases β
    · simp [(hlne j).symm]
    · simp
  have hnodup : ∀ {L : List (Fin n × Bool)},
      (L.Pairwise fun y y' => key (q y) < key (q y')) → L.Nodup := fun h =>
    h.imp fun h e => h.ne (congrArg (fun y => key (q y)) e)
  have hLL : L₁ = L₂ :=
    List.Perm.eq_of_pairwise (le := fun y y' => key (q y) < key (q y'))
      (fun _ _ _ _ h h' => absurd h h'.asymm) hL₁key hL₂r
      ((List.perm_ext_iff_of_nodup (hnodup hL₁key) (hnodup hL₂r)).2 fun y =>
        iff_of_true (hL₁.mem_iff.2 (hVall y)) (hL₂.mem_iff.2
            (List.mem_ofFn.2 ⟨E y, E.symm_apply_apply y⟩)))
  have hrot : V.IsRotated (List.ofFn E.symm) := hL₁.symm.trans (hLL ▸ hL₂)
  have hwl := fun j => count_closureEnds hcyc i₀ (hlne j)
  refine ⟨i₀, ⟨fun _ => closureEnds π i₀ l, fun j => by simp [hwl j]⟩, rfl, ?_⟩
  refine ChordDiagram.mk_eq_mk.2 ⟨(Equiv.ofBijective g hgbij).trans e₀.symm, fun cc => ?_⟩
  rcases cc with cc | cc
  swap
  · exact cc.elim0
  obtain rfl : cc = 0 := Subsingleton.elim _ _
  have hfinal : (closureEnds π i₀ l).map ((Equiv.ofBijective g hgbij).trans e₀.symm) ~r
      List.ofFn lab := by
    rw [← hVfst, List.map_map]
    refine (hrot.map _).trans ?_
    rw [List.map_ofFn]
    refine (congrArg List.ofFn (funext fun i => ?_)) ▸ List.IsRotated.refl (List.ofFn lab)
    obtain ⟨y, rfl⟩ := E.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
    exact ((Equiv.symm_apply_eq e₀).2 (hlab (q y)).symm).symm
  simpa [hw₀, Skeleton.SameOrder] using hfinal

end SingularKnot

end Canon

end
