/-
The knot of a diagram with rings above its changed crossings.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.WordIsotopy
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Redraw
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedComponents

/-!
# The knot among the rings

Without its rings the tangle of a diagram with rings above the changed crossings reads as the
diagram with the kinds of the crossings changed.  So its component `0` is isotopic to the knot
of that diagram.

* `SkeinStructure.LoopExpansion.keptPoint`: the points outside the rings.
* `SkeinStructure.LoopExpansion.isMorseWord_selectCircles_ringed`: the word of the knot.
* `SkeinStructure.LoopExpansion.isotopicB_component_zero_ringed`: its isotopy class.
-/

open Autonomous.WordCat TangleB
open Kontsevich (Level ParenthesizedDiagram)

namespace SkeinStructure.LoopExpansion

open Classical in
/-- Whether a point of a cut of the diagram with rings lies outside all rings. -/
noncomputable def keptPoint (D : ParenthesizedDiagram 1) (b : ℕ → Bool) (c p : ℕ) : Bool :=
  decide (∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
    ¬ IsRingPoint (ringOffset D b j) i (c, p))

variable {D : ParenthesizedDiagram 1} {b : ℕ → Bool}

/-- The points of the old cuts are kept. -/
theorem keptPoint_ringOffset {j : ℕ} (hj : j ≤ D.levels.length) (p : ℕ) :
    keptPoint D b (ringOffset D b j) p = true := by
  simp only [keptPoint, decide_eq_true_eq]
  exact fun j' hj' i hi => not_isRingPoint_ringOffset hj' hj hi

/-- The points of the cut below the minimum of a ring are kept. -/
theorem keptPoint_ringOffset_add {j : ℕ} (hj : j < D.levels.length) {i₀ : ℕ}
    (hi₀ : switchedPlace D b j = some i₀) (p : ℕ) :
    keptPoint D b (ringOffset D b j + 14) p = true := by
  simp only [keptPoint, decide_eq_true_eq]
  rintro j' hj' i hi ⟨h1, h2, -⟩
  simp only at h1 h2
  have key : ∀ {a e : ℕ}, a < D.levels.length → switchedPlace D b a = some e →
      ringOffset D b (a + 1) = ringOffset D b a + 15 := by
    intro a e ha hsw
    obtain ⟨t, u, hu, pos, -, -, he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b ha
    · rw [ringOffset_succ D b ha, he, List.length_append]
      rfl
    · simp [hnone] at hsw
  have e := key hj hi₀
  have e' := key hj' hi
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · have := ringOffset_mono D b (i := j + 1) hlt hj'.le
    omega
  · omega
  · have := ringOffset_mono D b (i := j' + 1) hgt hj.le
    omega

/-- The two sides of a ring are not kept. -/
theorem keptPoint_ring {j i m : ℕ} (hj : j < D.levels.length)
    (hi : switchedPlace D b j = some i) (h0 : 0 < m) (hm : m ≤ 13) :
    keptPoint D b (ringOffset D b j + m) (i + ringPairLeft m) = false := by
  simp only [keptPoint, decide_eq_false_iff_not]
  exact fun h => h j hj i hi
    ⟨by simp; omega, by simp; omega, Or.inl (by simp)⟩

section knot

variable {k' : ℕ} {D' : ParenthesizedDiagram k'} (hl : D'.levels = ringedLevels D b)
  (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)

include hl hsigns

/-- The signs on the cuts that old cuts become, and on the cut below the last level. -/
theorem signs_ringOffset {j : ℕ} (hj : j ≤ D.levels.length) :
    D'.signs (ringOffset D b j) = D.signs j := by
  rcases hj.lt_or_eq with hj | rfl
  · exact hsigns j hj
  by_cases hne : D.levels = []
  · have h1 : (D.levels.mapIdx fun j l => ringedShapes (b j) l).flatten = [] := by simp [hne]
    have e : D'.levels = [] := hl.trans h1
    have hs : ∀ {k} (E : ParenthesizedDiagram k), E.levels = [] → E.signs 0 = [] := fun E hE => by
      have hsl : E.slices = [] := by simpa [ParenthesizedDiagram.levels, Level.shapes] using hE
      simp [ParenthesizedDiagram.signs, ParenthesizedDiagram.dirs, Level.dirsOf, hsl]
    rw [show D.levels.length = 0 by simp [hne], ringOffset_zero, hs D' e, hs D hne]
  · rw [ringOffset_length, ← hl, D.signs_length hne, D'.signs_length]
    intro e
    have := ringOffset_lt D b (j := 0) (List.length_pos_of_ne_nil hne)
    have h1 := ringOffset_mono D b (i := 1) (List.length_pos_of_ne_nil hne) le_rfl
    rw [ringOffset_length, ← hl, e] at h1
    simp at this h1
    omega

/-- The cut below the minimum of a ring has the old signs. -/
theorem signs_ringOffset_add {j i : ℕ} (hj : j < D.levels.length)
    (hi : switchedPlace D b j = some i) :
    D'.signs (ringOffset D b j + 14) = D.signs j := by
  obtain ⟨t, i', hi', pos, hlev, hsw, he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b hj
  swap
  · simp [hnone] at hi
  obtain rfl : i' = i := Option.some.inj (hsw.symm.trans hi)
  have h14 : (ringPairShapes t i' hi').length = 14 := rfl
  obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := 14)
    (by rw [he, List.length_append, h14]; simp)
  rw [← hl] at hlt
  have hw : (D'.signs (ringOffset D b j + 14)).length = (D.signs j).length := by
    rw [ParenthesizedDiagram.signs, ParenthesizedDiagram.signs, List.length_map, List.length_map,
      D'.length_dirs hlt, D.length_dirs hj, Level.Shape.cutWidth_eq hlt, Level.Shape.cutWidth_eq hj]
    simp only [hl, hget, he]
    rw [List.getElem_append_right (by omega)]
    simp only [h14, Nat.sub_self, List.getElem_cons_zero, hlev]
    rw [(Level.Shape.width_crossing (b j) t i' hi').1, (Level.Shape.width_crossing pos t i' hi').1]
  rw [← hsigns j hj] at hw ⊢
  refine List.ext_getElem hw fun p hp hp' => ?_
  obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (j, p) := by
    refine ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hj, ?_⟩⟩, rfl⟩
    rw [hsigns j hj, ParenthesizedDiagram.signs, List.length_map, D.length_dirs hj] at hp'
    exact hp'
  obtain ⟨u, hu⟩ := exists_image hl hsigns s
  obtain ⟨v, hv, -, hd⟩ := (exists_componentOf_eq_keptPlace hl s u hu).1 i'
    (by rw [hs]; exact hsw) 14 le_rfl
  rw [hv, hu, hs] at hd
  simp [keptPlace, ParenthesizedDiagram.isUp] at hd
  simp only [ParenthesizedDiagram.signs, List.length_map] at hp hp'
  simp only [List.getD_eq_getElem?_getD] at hp hp'
  rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp'] at hd
  simpa [ParenthesizedDiagram.signs] using hd

/-- The levels in place of an old level read, without the rings, as the changed level. -/
theorem keptWindow_ringedShapes {j : ℕ} (hj : j < D.levels.length) :
    ((List.range (ringedShapes (b j) D.levels[j]).length).map fun m =>
      (D'.window (ringOffset D b j + m)).flatMap
        (keptSlab (keptPoint D b (ringOffset D b j + m + 1))
          (keptPoint D b (ringOffset D b j + m)))).reverse.flatten =
      (withPos D b).window j := by
  have hj' : j < (withPos D b).levels.length := by simpa [levels_withPos D b] using hj
  have hlev' : (withPos D b).levels[j] = shapeWithPos (b j) D.levels[j] := by
    simp [levels_withPos D b]
  have hb : (withPos D b).window j =
      ((withPos D b).slab j (shapeWithPos (b j) D.levels[j])).toList := by
    simp [ParenthesizedDiagram.window, List.getElem?_eq_getElem hj', hlev']
  -- the last level
  have last : ∀ c, c + 1 = ringOffset D b (j + 1) → D'.signs c = D.signs j →
      (∀ p, keptPoint D b c p = true) →
      ∀ hc : c < D'.levels.length, D'.levels[c] = shapeWithPos (b j) D.levels[j] →
      (D'.window c).flatMap (keptSlab (keptPoint D b (c + 1)) (keptPoint D b c)) =
        (withPos D b).window j := by
    intro c hc hsig hkept hclt hget
    have h2 : D'.signs (c + 1) = D.signs (j + 1) := by rw [hc, signs_ringOffset hl hsigns hj]
    have hdraw := draws₁_level (withPos D b) hj'
    rw [hlev'] at hdraw
    have hslab : D'.slab c (shapeWithPos (b j) D.levels[j]) =
        (withPos D b).slab j (shapeWithPos (b j) D.levels[j]) :=
      hdraw.slab_eq D' c (by rw [signs_withPos D b, hsig]) (by rw [signs_withPos D b, h2])
    rw [hb, ParenthesizedDiagram.window, List.getElem?_eq_getElem hclt, Option.bind_some, hget,
      hslab]
    cases hs : (withPos D b).slab j (shapeWithPos (b j) D.levels[j]) with
    | none => rfl
    | some s =>
      rw [Option.toList_some, List.flatMap_singleton,
        keptSlab_eq_self (fun i _ => by rw [hc]; exact keptPoint_ringOffset hj i)
          fun i _ => hkept i]
  obtain ⟨t, i, hi, pos, hlev, hsw, he⟩ | ⟨-, he⟩ := ringedShapes_cases D b hj
  · have h14 : (ringPairShapes t i hi).length = 14 := rfl
    have h15 := ringOffset_succ D b hj
    rw [he, List.length_append, h14, List.length_singleton] at h15
    have hlvl : ∀ m (hm : m < 15), ∃ h : ringOffset D b j + m < D'.levels.length,
        D'.levels[ringOffset D b j + m] =
          (ringPairShapes t i hi ++ [.crossing (b j) t i (hi := hi)])[m]'(by
            rw [List.length_append, h14]; simpa using hm) := fun m hm => by
      obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := m)
        (by rw [he, List.length_append, h14]; simpa using hm)
      exact ⟨by rw [hl]; exact hlt, by simp only [hl, hget, he]⟩
    have nil : ∀ m < 14, (D'.window (ringOffset D b j + m)).flatMap
        (keptSlab (keptPoint D b (ringOffset D b j + m + 1))
          (keptPoint D b (ringOffset D b j + m))) = [] := by
      intro m hm
      obtain ⟨hlt, hget⟩ := hlvl m (by omega)
      rw [List.getElem_append_left (by omega)] at hget
      have hd := draws₁_level D' hlt
      rw [ParenthesizedDiagram.window, List.getElem?_eq_getElem hlt, Option.bind_some]
      have hwid : ∀ c, (hc : c < D'.levels.length) →
          (D'.signs c).length = D'.levels[c].above.length := fun c hc => by
        rw [ParenthesizedDiagram.signs, List.length_map, D'.length_dirs hc,
          Level.Shape.cutWidth_eq hc]
      obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, hT', hS₁, hS₂, hM, e⟩ := ringPairShapes_eq t i hi
      have mv : ∀ n, D'.slab (ringOffset D b j + m) (M n) = none := fun n => by
        obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
        rw [em]
        rfl
      have hring : ∀ n, 0 < n → n ≤ 13 →
          keptPoint D b (ringOffset D b j + n) (i + ringPairLeft n) = false :=
        fun n => keptPoint_ring hj hsw
      have hwm := hwid _ hlt
      rw [hget] at hwm ⊢
      simp only [e] at hwm ⊢
      interval_cases m
      all_goals first
        | (simp [mv]; done)
        | skip
      · -- the maximum
        have h := hring 1 Nat.one_pos (by omega)
        have hw0 : i + 2 ≤ (D'.signs (ringOffset D b j)).length := by
          rw [hsigns j hj, ParenthesizedDiagram.signs, List.length_map,
            D.length_dirs hj, Level.Shape.cutWidth_eq hj, hlev,
            (Level.Shape.width_crossing pos t i hi).1]
          omega
        simp only [List.getElem_cons_zero, ParenthesizedDiagram.slab, Option.toList_some,
          List.flatMap_singleton]
        refine keptSlab_eq_nil_of_bot (i := 0) (by simp [Gen.dom]) ?_
        simp only [List.length_take, Nat.add_zero]
        rw [min_eq_left hw0]
        simpa [ringPairLeft] using h
      · have h := hring 4 (by omega) (by omega)
        simp [Level.Shape.width_crossing] at hwm
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, ParenthesizedDiagram.slab,
          Option.toList_some, List.flatMap_singleton]
        refine keptSlab_eq_nil_of_bot (i := 0) (by simp [Gen.dom, RibbonCat.sig]) ?_
        have := (Level.Shape.width_crossing true S₁ (i + 1) h₁).1
        simpa [ringPairLeft, show min (i + 1) (D'.signs (ringOffset D b j + 3)).length = i + 1
          by omega] using h
      · have h := hring 6 (by omega) (by omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, ParenthesizedDiagram.slab,
          Option.toList_some, List.flatMap_singleton] at hwm ⊢
        refine keptSlab_eq_nil_of_bot (i := 0) (by simp [Gen.dom, RibbonCat.sig]) ?_
        have := (Level.Shape.width_crossing true S₂ i h₂).1
        simpa [ringPairLeft, show min i (D'.signs (ringOffset D b j + 5)).length = i
          by omega] using h
      · have h := hring 9 (by omega) (by omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, ParenthesizedDiagram.slab,
          Option.toList_some, List.flatMap_singleton] at hwm ⊢
        refine keptSlab_eq_nil_of_bot (i := 1) (by simp [Gen.dom, RibbonCat.sig]) ?_
        have := (Level.Shape.width_crossing true S₂ i h₂).1
        simpa [ringPairLeft, show min i (D'.signs (ringOffset D b j + 8)).length = i
          by omega] using h
      · have h := hring 11 (by omega) (by omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, ParenthesizedDiagram.slab,
          Option.toList_some, List.flatMap_singleton] at hwm ⊢
        refine keptSlab_eq_nil_of_bot (i := 1) (by simp [Gen.dom, RibbonCat.sig]) ?_
        have := (Level.Shape.width_crossing true S₁ (i + 1) h₁).1
        simpa [ringPairLeft, show min (i + 1) (D'.signs (ringOffset D b j + 10)).length = i + 1
          by omega] using h
      · -- the minimum
        have h := hring 13 (by omega) le_rfl
        have hw0 : i + 2 ≤ (D'.signs (ringOffset D b j + 13 + 1)).length := by
          rw [signs_ringOffset_add hl hsigns hj hsw, ParenthesizedDiagram.signs, List.length_map,
            D.length_dirs hj, Level.Shape.cutWidth_eq hj, hlev,
            (Level.Shape.width_crossing pos t i hi).1]
          omega
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, ParenthesizedDiagram.slab,
          Option.toList_some, List.flatMap_singleton]
        refine keptSlab_eq_nil_of_top (i := 0) (by simp [Gen.cod]) ?_
        simpa [ringPairLeft, hw0] using h
    rw [he, List.length_append, h14, List.length_singleton, List.range_succ, List.map_append,
      List.reverse_append, List.flatten_append]
    obtain ⟨hlt, hget⟩ := hlvl 14 (by omega)
    rw [List.getElem_append_right (by omega)] at hget
    simp only [h14, Nat.sub_self, List.getElem_cons_zero] at hget
    rw [show ((List.range 14).map _).reverse.flatten = ([] : List (Slab RibbonCat.sig)) from
      List.flatten_eq_nil_iff.2 fun l hl => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
        exact nil m (List.mem_range.1 hm), List.append_nil]
    simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.flatten_singleton]
    exact last _ (by omega) (signs_ringOffset_add hl hsigns hj hsw)
      (keptPoint_ringOffset_add hj hsw) hlt (by rw [hget, hlev]; rfl)
  · have h1 := ringOffset_succ D b hj
    rw [he, List.length_singleton] at h1
    obtain ⟨hlt, hget⟩ := getElem_ringedLevels D b hj (m := 0) (by simp [he])
    rw [he]
    simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil,
      List.reverse_singleton, List.flatten_singleton, Nat.add_zero]
    rw [Nat.add_zero] at hlt
    refine last _ h1.symm (hsigns j hj) (keptPoint_ringOffset hj.le) (by rw [hl]; exact hlt) ?_
    simp only [hl]
    simpa [he] using hget

/-- Without the rings the diagram reads as the changed diagram. -/
theorem keptWord_eq_slabWord :
    ((List.range D'.levels.length).map fun c =>
      (D'.window c).flatMap (keptSlab (keptPoint D b (c + 1)) (keptPoint D b c))).reverse.flatten =
      (withPos D b).slabWord := by
  suffices ∀ J ≤ D.levels.length, ((List.range (ringOffset D b J)).map fun c =>
      (D'.window c).flatMap (keptSlab (keptPoint D b (c + 1)) (keptPoint D b c))).reverse.flatten =
      ((List.range J).map (withPos D b).window).reverse.flatten by
    have h := this _ le_rfl
    rw [ringOffset_length, ← hl] at h
    rw [h, ParenthesizedDiagram.slabWord, levels_withPos D b, List.length_mapIdx]
  intro J hJ
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [ringOffset_succ D b hJ, List.range_add, List.map_append, List.map_map,
      List.reverse_append, List.flatten_append, ih (by omega), List.range_succ, List.map_append,
      List.reverse_append, List.flatten_append]
    congr 1
    simpa [Function.comp_def] using keptWindow_ringedShapes hl hsigns hJ

end knot

open Classical in
/-- **The word of the knot among the rings.** -/
theorem isMorseWord_selectCircles_ringed {m : ℕ} {D' : ParenthesizedDiagram (m + 1)}
    (hl : D'.levels = ringedLevels D b)
    (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)
    (hzero : ∀ z : D'.Strand, D'.componentOf z = 0 ↔
      ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
        ¬ IsRingPoint (ringOffset D b j) i z.1)
    {T : TangleB 0 (m + 1)} (hT : D'.Draws T) (e : Fin 1 ↪ Fin (m + 1)) (he : e 0 = 0) :
    (selectCircles T e).IsMorseWord (withPos D b).slabWord := by
  rw [← keptWord_eq_slabWord hl hsigns]
  refine isMorseWord_selectCircles hT e (S := keptPoint D b) fun j i c hc => ?_
  set z : D'.Strand := ⟨(j, i), D'.mem_cutPoints_of_mem_walk hc⟩
  have hz : D'.componentOf z = c := (D'.componentOf_eq_iff z c).2 hc
  rw [keptPoint, decide_eq_true_eq]
  refine (hzero z).symm.trans ⟨fun h => ⟨0, by rw [he, ← h, hz]⟩, ?_⟩
  rintro ⟨a, ha⟩
  rw [hz, ← ha, Subsingleton.elim a 0, he]

open Kontsevich in
/-- **The knot among the rings** is isotopic to the knot of the changed diagram. -/
theorem isotopicB_component_zero_ringed {m : ℕ} {D' : ParenthesizedDiagram (m + 1)}
    (hl : D'.levels = ringedLevels D b)
    (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)
    (hzero : ∀ z : D'.Strand, D'.componentOf z = 0 ↔
      ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
        ¬ IsRingPoint (ringOffset D b j) i z.1)
    {T : TangleB 0 (m + 1)} (hT : D'.Draws T) {T₁ : TangleB 0 1}
    (hT₁ : (withPos D b).Draws T₁) :
    ((Kontsevich.circleLink3 T).component 0).IsotopicB
      ((Kontsevich.circleLink3 T₁).component 0) := by
  set e : Fin 1 ↪ Fin (m + 1) := ⟨fun _ => 0, fun a c _ => Subsingleton.elim a c⟩
  have hW := isMorseWord_selectCircles_ringed hl hsigns hzero hT e rfl
  have hW₁ := isMorseWord_slabWord hT₁
  obtain ⟨τ, -, hiso⟩ := Kontsevich.Plat.exists_perm_of_ofWord_eq List.nodup_nil List.nodup_nil
    hW hW₁ (withPos D b).isPath_slabWord (withPos D b).isPath_slabWord rfl
  rw [Subsingleton.elim τ.symm 1] at hiso
  have h3 := (hiso.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective fun x => by
      rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]; exact ofBoxSpace_injective).component 0
  exact h3

end SkeinStructure.LoopExpansion
