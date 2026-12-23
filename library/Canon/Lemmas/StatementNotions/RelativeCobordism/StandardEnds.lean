/-
Framed tangles whose arcs join the ends of each pair have standard ends up to isotopy.
-/
import Canon.Lemmas.FurtherTheory.Kirby.ArcLabels
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedWrithe
import Canon.Lemmas.Tangle.Coloured.Classes

/-!
# Tangles with one arc on each pair of ends

Let the ends of a framed tangle stand in pairs on the two lines, each with the signs `+-`, and let
every pair be the two ends of one arc.  Then the arcs can be numbered as those of a bottom-top
tangle, and the ends can be moved along the lines to the standard points.

## Main results

* `StatementNotions.exists_hasStandardEnds_of_lt`: ends in the right order can be moved to the
  standard points.
* `StatementNotions.exists_isClassOf_hasStandardEnds`: one arc on each pair of ends.
-/

open Set TangleB FiniteTypeFoundations
open FurtherTheory.KirbyArcs (Paired)

noncomputable section

namespace StatementNotions

variable {a c g f k n : ℕ}

/-- Ends which stand on the two lines in the order of the standard points can be moved there. -/
theorem exists_hasStandardEnds_of_lt (T : FramedTangleB (g + f) k)
    (htop : ∀ (i : ArcIndex g f) (d : Bool), T.IsTopEnd (finSumFinEquiv i, d) ↔ i.isTop = true)
    (hlt : ∀ (i i' : ArcIndex g f) (d d' : Bool), i.isTop = i'.isTop →
      (T.endPoint (finSumFinEquiv i, d)).1 < (T.endPoint (finSumFinEquiv i', d')).1 →
        ArcIndex.endX i d < ArcIndex.endX i' d') :
    ∃ S : FramedTangleB (g + f) k, HasStandardEnds S ∧ T.FreeEndIsotopic S := by
  let w := T.width
  have hw : 0 < w := T.width_pos
  let p : ArcIndex g f × Bool → ℝ := fun e => (T.endPoint (finSumFinEquiv e.1, e.2)).1
  let q : ArcIndex g f × Bool → ℝ := fun e => w * (ArcIndex.endX e.1 e.2 + 1) / 2
  have hline : ∀ top : Bool, ∃ χ : ℝ → ℝ, IsIncrDiffeo χ ∧ χ 0 = 0 ∧ χ w = w ∧
      ∀ e : ArcIndex g f × Bool, e.1.isTop = top → χ (p e) = q e := fun top => by
    let ι := {e : ArcIndex g f × Bool // e.1.isTop = top}
    have hinj : Function.Injective fun e : ι => p e.1 := by
      rintro ⟨e, he⟩ ⟨e', he'⟩ heq
      have hz : (T.IsTopEnd (finSumFinEquiv e.1, e.2) ↔ top = true) ∧
          (T.IsTopEnd (finSumFinEquiv e'.1, e'.2) ↔ top = true) :=
        ⟨by rw [htop, he], by rw [htop, he']⟩
      have := T.endPoint_injective ((T.endPoint_eq_of_face hz.1).trans
        ((congrArg (fun x => (x, 0, if top = true then T.height else 0)) heq).trans
          (T.endPoint_eq_of_face hz.2).symm))
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact Subtype.ext (Prod.ext this.1 this.2)
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_isIncrDiffeo_apply hw (fun e : ι => p e.1)
      (fun e => q e.1) (fun e => ⟨(T.endPoint_mem_endLines _).1, (T.endPoint_mem_endLines _).2.1⟩)
      (fun e => by
        obtain ⟨hl, hr⟩ := endX_mem_Ioo e.1.1 e.1.2
        constructor <;> simp only [q] <;> nlinarith) hinj
      (fun e e' h => by
        have := hlt e.1.1 e'.1.1 e.1.2 e'.1.2 (e.2.trans e'.2.symm) h
        simp only [q]
        gcongr)
    exact ⟨χ, h1, h2, h3, fun e he => h4 ⟨e, he⟩⟩
  obtain ⟨χt, ht1, ht2, ht3, ht4⟩ := hline true
  obtain ⟨χb, hb1, hb2, hb3, hb4⟩ := hline false
  let ρ : ℝ → ℝ := fun z => Real.smoothTransition (z / T.height)
  have hχ : TangleB.IsXShear (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1) w :=
    TangleB.isXShear_lerp hb1 ht1 hb2 hb3 ht2 ht3
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))
      fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨T.xShear _ hχ, fun i d => ?_, T.freeEndIsotopic_xShear hχ⟩
  have hpt : (T.xShear _ hχ).endPoint (finSumFinEquiv i, d) =
      xShearMap (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1)
        (T.endPoint (finSumFinEquiv i, d)) := by
    cases d <;> rfl
  obtain ⟨-, -, hy, -⟩ := T.endPoint_mem_endLines (finSumFinEquiv i, d)
  have hh := T.height_pos
  have hz : (T.endPoint (finSumFinEquiv i, d)).2.2 = if i.isTop then T.height else 0 := by
    cases htop' : i.isTop
    · exact (T.toTangleB.not_isTopEnd_iff _).1 fun h => by
        rw [htop, htop'] at h
        simp at h
    · exact (htop i d).2 htop'
  have hx : (xShearMap (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1)
      (T.endPoint (finSumFinEquiv i, d))).1 = q (i, d) := by
    show (1 - ρ _) * χb (p (i, d)) + ρ _ * χt (p (i, d)) = _
    rw [hz]
    cases htop' : i.isTop
    · simp [ρ, hb4 (i, d) htop']
    · simp [ρ, hh.ne', ht4 (i, d) htop']
  rw [hpt]
  ext m
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [(coe_endPoint_zero i d).1]
    simp [boxToCube, hx, q, w, FramedTangleB.xShear, TangleB.xShear]
    have := T.width_pos
    field_simp
    ring
  · simp [boxToCube, xShearMap, hy, FiniteTypeFoundations.endPoint, facePoint, squarePoint]
    cases i.isTop <;>
      simp [coe_modelTop, coe_modelBottom,
        Set.projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)]
  · simp [boxToCube, xShearMap, hz, (coe_endPoint_zero i d).2, FramedTangleB.xShear,
      TangleB.xShear]
    cases i.isTop <;> simp
    all_goals field_simp; ring

theorem pairSigns_succ (n : ℕ) : pairSigns (n + 1) = pairSigns n ++ [true, false] := by
  simp [pairSigns, List.replicate_succ']

/-- The ends of a line on which every pair belongs to one arc. -/
theorem exists_pairEnds_of_paired (T : TangleB a c) (top : Bool) :
    ∀ {n : ℕ} {L : List (Fin a × Bool)}, (∀ e ∈ L, e ∈ T.faceEnds top) →
      L.map T.endSign = pairSigns n → Paired n (L.map fun e => (e.1 : ℕ)) →
      ∃ A : List (Fin a), A.length = n ∧ L = (pairEnds A).map fun e => (e.1, e.2 ^^ top)
  | 0, L, _, h, _ => ⟨[], rfl, List.map_eq_nil_iff.1 h⟩
  | n + 1, L, hL, h, ⟨x, i, hx, hp⟩ => by
    obtain ⟨L', l, rfl, rfl, hl⟩ := List.map_eq_append_iff.1 hx
    obtain ⟨e, l₁, rfl, he, hl₁⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨e', l₂, rfl, he', hl₂⟩ := List.map_eq_cons_iff.1 hl₁
    obtain rfl := List.map_eq_nil_iff.1 hl₂
    rw [List.map_append, pairSigns_succ] at h
    obtain ⟨h, h'⟩ := List.append_inj' h rfl
    obtain ⟨A, hA, rfl⟩ := exists_pairEnds_of_paired T top (fun e he => hL e (by simp [he])) h hp
    have hs : ∀ d ∈ [e, e'], d.2 = (T.endSign d ^^ top) := fun d hd => by
      have := (T.mem_faceEnds top d).1 (hL d (List.mem_append_right _ hd))
      cases top <;> simp_all [TangleB.endSign]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h'
    refine ⟨A ++ [e.1], by simp [hA], ?_⟩
    rw [show pairEnds (A ++ [e.1]) = pairEnds A ++ [(e.1, true), (e.1, false)] by simp [pairEnds],
      List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨Prod.ext rfl (by rw [hs e (by simp), h'.1]),
      Prod.ext (Fin.ext (he'.trans he.symm)) (by rw [hs e' (by simp), h'.2])⟩

/-- **A class with one arc on each pair of ends has a member with standard ends.** -/
theorem exists_isClassOf_hasStandardEnds {F : FramedHom (pairSigns f) (pairSigns g)}
    (hF : ∀ x y : List ℕ, F.Admits x y → Paired f x ∧ Paired g y) :
    ∃ (k : ℕ) (S : FramedTangleB (g + f) k), F.IsClassOf S ∧ HasStandardEnds S := by
  obtain ⟨a, k, T, hT⟩ := F.exists_isClassOf
  have hw : ∀ top, (T.faceEnds top).map T.endSign = T.faceWord top := fun top =>
    (T.faceWord_eq_map top (T.mem_faceEnds top) (T.pairwise_faceEnds top)).symm
  obtain ⟨hb, ht⟩ := hF _ _ (hT.admits_iff.2 (T.toTangleB.admits_colWord fun i : Fin a => (i : ℕ)))
  rw [colWord, List.map_map] at hb ht
  obtain ⟨B, hB, eB⟩ := exists_pairEnds_of_paired T.toTangleB false (fun e h => h)
    ((hw false).trans hT.1.1) hb
  obtain ⟨A, hA, eA⟩ := exists_pairEnds_of_paired T.toTangleB true (fun e h => h)
    ((hw true).trans hT.1.2) ht
  let ν : ArcIndex g f → Fin a :=
    Sum.elim (fun j => A.get (j.cast hA.symm)) fun j => B.get (j.cast hB.symm)
  have hplace : ∀ (i : ArcIndex g f) (d : Bool),
      (T.faceEnds i.isTop)[(endPlace i d).2]? = some (ν i, d) := by
    rintro (j | j) d
    · simp [ArcIndex.isTop, eA, endPlace, pairRank_eq, getElem?_pairEnds, ν, hA]
    · simp [ArcIndex.isTop, eB, endPlace, pairRank_eq, getElem?_pairEnds, ν, hB]
  have hmem : ∀ (i : ArcIndex g f) (d : Bool), T.IsTopEnd (ν i, d) ↔ i.isTop = true := fun i d =>
    (T.mem_faceEnds _ _).1 (List.mem_of_getElem? (hplace i d))
  -- the places of two ends of one line determine their order
  have hlt : ∀ (i i' : ArcIndex g f) (d d' : Bool), i.isTop = i'.isTop →
      (endPlace i d).2 < (endPlace i' d').2 →
        (T.endPoint (ν i, d)).1 < (T.endPoint (ν i', d')).1 := fun i i' d d' hi h => by
    have h' := hplace i' d'
    rw [← hi] at h'
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 (hplace i d)
    obtain ⟨hl', e'⟩ := List.getElem?_eq_some_iff.1 h'
    rw [← e, ← e']
    exact List.pairwise_iff_getElem.1 (T.pairwise_faceEnds i.isTop) _ _ hl hl' h
  have hν : Function.Bijective ν := by
    constructor
    · intro i i' h
      have hi : i.isTop = i'.isTop := by
        rw [Bool.eq_iff_iff, ← hmem i true, ← hmem i' true, h]
      have he : (endPlace i true).2 = (endPlace i' true).2 :=
        le_antisymm (not_lt.1 fun hl => (hlt i' i true true hi.symm hl).ne (by rw [h]))
          (not_lt.1 fun hl => (hlt i i' true true hi hl).ne (by rw [h]))
      rcases i with j | j <;> rcases i' with j' | j' <;> simp [ArcIndex.isTop] at hi <;>
        simp [endPlace, pairRank_eq, Fin.ext_iff] at he ⊢ <;> omega
    · intro i
      by_cases ht : T.IsTopEnd (i, false)
      · have h := (T.mem_faceEnds true (i, false)).2 (by simp [ht])
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 (show i ∈ A by simpa [eA, pairEnds] using h)
        exact ⟨.inl (j.cast hA), hj⟩
      · have h := (T.mem_faceEnds false (i, false)).2 (by simp [ht])
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 (show i ∈ B by simpa [eB, pairEnds] using h)
        exact ⟨.inr (j.cast hB), hj⟩
  obtain rfl : a = g + f := by
    simpa using (Fintype.card_congr (Equiv.ofBijective ν hν)).symm
  let σ : Equiv.Perm (Fin (g + f)) := finSumFinEquiv.symm.trans (Equiv.ofBijective ν hν)
  have hσ : ∀ i, σ (finSumFinEquiv i) = ν i := fun i => by simp [σ]
  have hend : ∀ i d, (renumbered T σ (Equiv.refl _)).endPoint (finSumFinEquiv i, d) =
      T.endPoint (ν i, d) := fun i d => by rw [← hσ]; rfl
  obtain ⟨S, hS, hiso⟩ := exists_hasStandardEnds_of_lt (renumbered T σ (Equiv.refl _))
    (fun i d => by rw [← hmem i d, TangleB.IsTopEnd, hend]; rfl) (fun i i' d d' hi h => by
      rw [hend, hend] at h
      refine endX_lt_of_endPlace_lt hi (not_le.1 fun hle => ?_)
      rcases hle.lt_or_eq with hl | he
      · exact (hlt i' i d' d hi.symm hl).not_gt h
      · have h' := hplace i' d'
        rw [he, ← hi, hplace i d] at h'
        rw [Option.some.inj h'] at h
        exact lt_irrefl _ h)
  exact ⟨k, S, hT.of_freeEndIsotopic ((freeEndIsotopic_renumbered T _ _).trans hiso), hS⟩

end StatementNotions
