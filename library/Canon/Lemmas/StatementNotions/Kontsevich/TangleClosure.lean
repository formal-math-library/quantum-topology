/-
The combinatorial integral of a link diagram as the closed case of the integral of tangles.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.Kontsevich.Combinatorial.Stack
import Canon.Lemmas.StandardForms.AssociatorIndependence.Walk
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Link diagrams among parenthesised tangles

A decomposed parenthesised diagram of a link is a parenthesised tangle diagram with empty outer
words, with the same levels and walks.  The series of chord diagrams on the skeleton of such a
tangle live on lines, one for each circle, modulo moving the cut of a circle past an end point.
Closing the lines gives chord diagrams on circles, and takes the integral of the tangle to the
combinatorial integral of the link diagram.

## Main results

* `StatementNotions.CombinatorialKontsevich.exists_tangleDiagram`: the tangle of a link diagram.
* `StatementNotions.CombinatorialKontsevich.toCircles`: the closure of lines to circles.
* `StatementNotions.CombinatorialKontsevich.toCircles_integral`: the two integrals agree.
-/

noncomputable section

namespace StatementNotions.CombinatorialKontsevich

open StrandChord ChordDiagram Kontsevich StandardForms.AssociatorIndependence
open StrandChord.CompletedChordAlgebra (pull glue)

variable {R : Type*} [CommRing R] {c : ℕ}

/-! ### Lines closed to circles -/

/-- The circle of a line, when there is no interval. -/
def circleOf : Fin 0 ⊕ Fin c → Fin c := Sum.elim Fin.elim0 id

/-- The line of a circle is the only one. -/
theorem mem_singleton_iff (s : Fin 0 ⊕ Fin c) (i : Fin c) :
    s ∈ [(Sum.inr i : Fin 0 ⊕ Fin c)] ↔ circleOf s = i := by
  rcases s with s | s
  · exact s.elim0
  · simp [circleOf]

/-- The end point `z` moved one step round when it lies on the line of the circle `j`, which has
`n` end points. -/
def step (j : Fin c) (n : ℕ) (z : (Fin 0 ⊕ Fin c) × ℕ) : (Fin 0 ⊕ Fin c) × ℕ :=
  if z.1 = .inr j then (z.1, (z.2 + 1) % n) else z

/-- Lines that run upwards, read along their direction and closed, do not show the point at which
a circle was cut. -/
theorem closuresClass_rotate (D : Diagram (Fin 0 ⊕ Fin c)) (j : Fin c) :
    ((ParenthesizedTangle.rotate D j).glue (fun s => (s, 0)) fun _ => true).closuresClass R
        circleOf (fun i => [Sum.inr i]) =
      (D.glue (fun s => (s, 0)) fun _ => true).closuresClass R circleOf (fun i => [Sum.inr i]) := by
  classical
  set n := D.count (Sum.inr j : Fin 0 ⊕ Fin c) with hn
  have hlt : ∀ z ∈ Raw.points D.chords, z.1 = .inr j → z.2 < n := fun z hz hz1 => by
    have h := (D.mem_points_iff z.1 z.2).1 hz
    rwa [hz1] at h
  have hinj : Set.InjOn (step j n) (Raw.points D.chords : Set _) := by
    intro x hx y hy h
    by_cases hx1 : x.1 = .inr j <;> by_cases hy1 : y.1 = .inr j
    · simp only [step, if_pos hx1, if_pos hy1, Prod.mk.injEq] at h
      have a := hlt x hx hx1
      have b := hlt y hy hy1
      refine Prod.ext h.1 ?_
      have h2 := h.2
      rcases Nat.lt_or_ge (x.2 + 1) n with a' | a' <;> rcases Nat.lt_or_ge (y.2 + 1) n with b' | b'
      · rw [Nat.mod_eq_of_lt a', Nat.mod_eq_of_lt b'] at h2; omega
      · rw [Nat.mod_eq_of_lt a', show y.2 + 1 = n by omega, Nat.mod_self] at h2; omega
      · rw [Nat.mod_eq_of_lt b', show x.2 + 1 = n by omega, Nat.mod_self] at h2; omega
      · omega
    · simp only [step, if_pos hx1, if_neg hy1] at h
      exact absurd ((congrArg Prod.fst h).symm.trans hx1) hy1
    · simp only [step, if_neg hx1, if_pos hy1] at h
      exact absurd ((congrArg Prod.fst h).trans hy1) hx1
    · simpa only [step, if_neg hx1, if_neg hy1] using h
  have hU : Raw.IsValid (D.chords.image (Sym2.map (step j n))) := D.isValid_chords.image hinj
  have hlow : Raw.IsLower (Raw.points (D.chords.image (Sym2.map (step j n)))) := by
    intro x hx h hh
    rw [Raw.points_image, Finset.mem_image] at hx ⊢
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases h0 : z.1 = .inr j
    · simp only [step, if_pos h0] at hh ⊢
      have hc := hlt z hz h0
      have hmod := Nat.mod_lt (z.2 + 1) (show 0 < n by omega)
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · refine ⟨(.inr j, n - 1), (D.mem_points_iff _ _).2 (by omega), ?_⟩
        simp [h0, show n - 1 + 1 = n by omega]
      · refine ⟨(.inr j, h - 1), (D.mem_points_iff _ _).2 (by omega), ?_⟩
        simp [h0, show h - 1 + 1 = h by omega, Nat.mod_eq_of_lt (show h < n by omega)]
    · simp only [step, if_neg h0] at hh ⊢
      exact ⟨(z.1, h), D.isLower_points z hz h hh, by simp [h0]⟩
  have hch : (ParenthesizedTangle.rotate D j).chords = D.chords.image (Sym2.map (step j n)) :=
    Diagram.chords_ofRaw hU hlow
  have hst : ∀ z, (step j n z).1 = z.1 := fun z => by unfold step; split <;> rfl
  have hcount : ∀ a, (ParenthesizedTangle.rotate D j).count a = D.count a := fun a => by
    show (Finset.filter _ (Raw.points (ParenthesizedTangle.rotate D j).chords)).card = _
    rw [hch, Raw.points_image, Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    exact congrArg Finset.card (Finset.filter_congr fun z _ => by rw [hst])
  set E := ParenthesizedTangle.rotate D j with hE
  set S : List (Finset (Sym2 ((Fin 0 ⊕ Fin c) × ℕ))) :=
    ((chordPoints E.chords).image (chordsAt E.chords)).toList with hS
  have hmemS : ∀ x ∈ chordPoints E.chords, chordsAt E.chords x ∈ S := fun x hx => by
    rw [hS, Finset.mem_toList]
    exact Finset.mem_image_of_mem _ hx
  have himage : ∀ z ∈ chordPoints D.chords,
      step j n z ∈ chordPoints E.chords ∧
        chordsAt E.chords (step j n z) = (chordsAt D.chords z).image (Sym2.map (step j n)) := by
    intro z hz
    rw [hch, chordPoints_image]
    exact ⟨Finset.mem_image_of_mem _ hz, chordsAt_image hinj hz⟩
  rw [Diagram.closuresClass_glue_turn R mem_singleton_iff (fun i => List.nodup_singleton _)
      (fun _ => true) E S.idxOf (fun x hx y _ h => (List.idxOf_inj (hmemS x hx)).1 h),
    Diagram.closuresClass_glue_turn R mem_singleton_iff (fun i => List.nodup_singleton _)
      (fun _ => true) D (fun L => S.idxOf (L.image (Sym2.map (step j n)))) ?_]
  · refine Space.ofWords_of_isRotated R fun i => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true,
      Diagram.strandLetters, ← List.map_reverse, List.reverse_reverse, hcount, List.map_map,
      Function.comp_def]
    have hrange : ∀ h, h < D.count (Sum.inr i : Fin 0 ⊕ Fin c) →
        S.idxOf ((chordsAt D.chords (Sum.inr i, h)).image (Sym2.map (step j n))) =
          S.idxOf (chordsAt E.chords (step j n (Sum.inr i, h))) := fun h hh => by
      rw [(himage (Sum.inr i, h) ((D.mem_points_iff _ _).2 hh)).2]
    rw [List.map_congr_left (fun h hh => hrange h (List.mem_range.1 hh))]
    by_cases hi : i = j
    · subst hi
      refine List.IsRotated.symm ⟨1, List.ext_getElem (by simp) fun p _ _ => ?_⟩
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_range,
        List.length_map, step, if_pos, hn]
    · refine ⟨0, (List.rotate_zero _).trans (List.map_congr_left fun h _ => ?_)⟩
      simp [step, hi]
  · intro x hx y hy h
    obtain ⟨hx', ex⟩ := himage x hx
    obtain ⟨-, ey⟩ := himage y hy
    have h' : (chordsAt D.chords x).image (Sym2.map (step j n)) =
        (chordsAt D.chords y).image (Sym2.map (step j n)) := by
      refine (List.idxOf_inj ?_).1 h
      rw [← ex]
      exact hmemS _ hx'
    have hsub : ∀ z, (chordsAt D.chords z : Set (Sym2 ((Fin 0 ⊕ Fin c) × ℕ))) ⊆
        (D.chords : Set (Sym2 ((Fin 0 ⊕ Fin c) × ℕ))) := fun z w hw =>
      Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).1
    refine Finset.coe_injective
      (((map_injOn_of_injOn hinj).image_eq_image_iff (hsub x) (hsub y)).1 ?_)
    rw [← Finset.coe_image, ← Finset.coe_image, h']

/-- The closure of lines that run upwards to circles. -/
def closeLines : ChordAlgebra R (Fin 0 ⊕ Fin c) →ₗ[R] Space R c :=
  (ChordAlgebra.closures R circleOf fun i => [Sum.inr i]).comp
    (ChordAlgebra.glue R (fun s => (s, 0)) fun _ => true)

/-- Moves of the cuts of circles close to nothing. -/
theorem closeLines_eq_zero {d : ℕ} {x : ChordAlgebra R (Fin 0 ⊕ Fin c)}
    (hx : x ∈ rotationRel R 0 c d) : closeLines x = 0 := by
  refine Submodule.span_le (p := LinearMap.ker closeLines).2 ?_ hx
  rintro _ ⟨D, j, -, rfl⟩
  have hp : Function.Injective fun s : Fin 0 ⊕ Fin c => (s, 0) := fun a b h => (Prod.mk.inj h).1
  have hsign : ∀ U : Diagram (Fin 0 ⊕ Fin c), U.glueSign (fun _ => true) = 1 := fun U => by
    rw [Diagram.glueSign, Finset.filter_true_of_mem fun _ _ => rfl,
      Diagram.card_points_eq_two_mul_degree, pow_mul, neg_one_sq, one_pow]
  have hof : ∀ U : Diagram (Fin 0 ⊕ Fin c), closeLines (ChordAlgebra.of R _ U) =
      (U.glue (fun s => (s, 0)) fun _ => true).closuresClass R circleOf fun i => [Sum.inr i] :=
    fun U => by
      rw [closeLines, LinearMap.comp_apply, ChordAlgebra.glue_of R hp, hsign, one_smul]
      exact ChordAlgebra.closures_of R (fun s => (mem_singleton_iff s _).2 rfl) _
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hof, hof, closuresClass_rotate, sub_self]

/-- Series of chord diagrams on lines closed to series of chord diagrams on circles. -/
def closeSeries : CompletedChordAlgebra R (Fin 0 ⊕ Fin c) →ₗ[R] Space.Completed R c where
  toFun x d := ⟨closeLines (GradedCompletion.component (ChordAlgebra.degreePart R _) d x),
    Submodule.span_le (p := (Space.degree R c d).comap
        (ChordAlgebra.closures R circleOf fun i => [Sum.inr i])).2
      (by
        rintro _ ⟨E, hE, rfl⟩
        exact hE ▸ ChordAlgebra.closures_of_mem_degree R circleOf (fun i => [Sum.inr i]) E)
      (ChordAlgebra.glue_mem_degreePart R (fun s => (s, 0)) (fun _ => true) d _
        (GradedCompletion.component_mem d x))⟩
  map_add' x y := funext fun d => Subtype.ext (by simp only [map_add]; rfl)
  map_smul' r x := funext fun d => Subtype.ext (by simp only [map_smul]; rfl)

/-- Series of chord diagrams on circles that are cut open, closed to circles. -/
def toCircles : TangleSeries R 0 c →ₗ[R] Space.Completed R c :=
  Submodule.liftQ _ closeSeries fun x hx => funext fun d => Subtype.ext <| by
    simp only [seriesRotationRel, Submodule.mem_iInf, Submodule.mem_comap] at hx
    exact closeLines_eq_zero (hx d)

/-! ### Link diagrams as tangle diagrams -/

section Link

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The directions on the cuts of a link diagram, read as a tangle diagram. -/
theorem cutDirs_slices : cutDirs 1 D.slices = D.dirs := by
  have h := congrArg (List.map Level.signList) D.joins
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map] at h
  show List.map Level.signList (1 :: D.slices.map Level.bottom) = Level.dirsOf D.slices
  rw [List.map_cons, List.map_map, ← h]
  rfl

/-- The levels of a link diagram are as many as its slices. -/
theorem length_levels : D.levels.length = D.slices.length := List.length_map _

/-- The points of the cuts of a link diagram, read as a tangle diagram. -/
theorem allPoints_slices : allPoints 1 D.slices = Level.cutPoints D.dirs D.levels.length := by
  have hlast : D.dirs.getD D.slices.length [] = [] := by
    rw [show D.dirs = D.slices.map (fun l => Level.signList l.top) ++ [[]] from rfl,
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [allPoints, cutDirs_slices, length_levels, Level.cutPoints, Level.cutPoints, List.range_succ,
    List.flatMap_append, List.flatMap_singleton, hlast]
  simp

/-- No point of a link diagram lies on an outer cut. -/
theorem fst_ne_of_mem_allPoints {x : ℕ × ℕ} (hx : x ∈ allPoints 1 D.slices) :
    x.1 ≠ 0 ∧ x.1 ≠ D.slices.length := by
  rw [allPoints_slices, D.mem_cutPoints_iff, length_levels] at hx
  refine ⟨fun h => ?_, hx.1.ne⟩
  have h2 := hx.2
  rw [h, D.chained.cutWidth_zero] at h2
  exact Nat.not_lt_zero _ h2

/-- Along a component of a link diagram every point is followed by the next one, in the sense of
tangle diagrams. -/
theorem nextPoint_walk (c : Fin k) {x : ℕ × ℕ} (hx : x ∈ D.walk c) :
    nextPoint 1 D.slices x = some ((D.walk c).formPerm x) := by
  obtain ⟨g, hg, hga, hgw⟩ := D.exists_start c
  obtain ⟨-, hend, -, hlastg, hgmem⟩ := hg.orbit_closed D.isSliced
  obtain ⟨m, -, -, horb, -, -⟩ := Diagram.Sliced.exists_orbitAux_eq_iterate D.rows g
    (Diagram.Sliced.numEnds D.rows) g
  change Diagram.Sliced.orbit D.rows g = List.iterate (Diagram.Sliced.next D.rows) g m at horb
  have halong : ∀ i, Diagram.Sliced.along D.dirs ((Diagram.Sliced.next D.rows)^[i] g) = true := by
    intro i
    induction i with
    | zero => exact hga
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (D.follows_next (hg.iterate_next D.isSliced i) ih).1
  have hwl : (D.walk c).length = m := by rw [← hgw, List.length_map, horb, List.length_iterate]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hget : ∀ j (hj : j < (D.walk c).length),
      (D.walk c)[j] = Level.cutPoint ((Diagram.Sliced.next D.rows)^[j] g) := fun j hj => by
    simp [← hgw, horb, List.getElem_iterate]
  have hclose : (Diagram.Sliced.next D.rows)^[m] g = g := by
    rw [horb, List.getLast?_eq_getElem?, List.length_iterate,
      List.getElem?_eq_getElem (by rw [List.length_iterate]; omega), Option.map_some,
      List.getElem_iterate, Option.some.injEq] at hlastg
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact hlastg
  rw [List.formPerm_apply_getElem _ (D.nodup_walk c) i hi, hget i hi,
    hget ((i + 1) % (D.walk c).length) (Nat.mod_lt _ (by omega))]
  set z := (Diagram.Sliced.next D.rows)^[i] g with hz
  have hzE : Diagram.Sliced.IsEnd D.rows z := hg.iterate_next D.isSliced i
  have hzx : Level.cutPoint z ∈ allPoints 1 D.slices := by
    rw [allPoints_slices]
    exact D.isEnd_iff.1 hzE
  have hback : (if isUpAt 1 D.slices (Level.cutPoint z) then
      ((Level.cutPoint z).1 - 1, false, (Level.cutPoint z).2)
      else ((Level.cutPoint z).1, true, (Level.cutPoint z).2)) = z := by
    have hd : Diagram.Sliced.along D.dirs z = true := halong i
    obtain ⟨j, b, p⟩ := z
    rw [isUpAt, cutDirs_slices]
    cases b <;> simp only [Diagram.Sliced.along, Bool.false_eq_true, if_false, if_true,
      Bool.not_eq_true'] at hd <;> simp [Level.cutPoint, hd, -List.getD_eq_getElem?_getD]
  have hcross : ∀ w, Diagram.Sliced.IsEnd D.rows w →
      Level.cutPoint (Diagram.Sliced.cross w) = Level.cutPoint w := by
    intro w hw
    have ho := hw.isOuter D.isSliced
    obtain ⟨j, b, p⟩ := w
    cases b
    · simp [Diagram.Sliced.cross, Level.cutPoint]
    · simp only [Diagram.Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
      simp [Diagram.Sliced.cross, Level.cutPoint, show j - 1 + 1 = j by omega]
  rw [nextPoint, if_neg (by simp [isLeaving, fst_ne_of_mem_allPoints D hzx]), hback, hwl]
  refine congrArg some ((hcross _ hzE.exit).symm.trans (congrArg Level.cutPoint ?_))
  show Diagram.Sliced.next D.rows z = _
  rw [hz, ← Function.iterate_succ_apply' (Diagram.Sliced.next D.rows) i g]
  rcases Nat.lt_or_ge (i + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.succ_eq_add_one, show i + 1 = m by omega, Nat.mod_self, hclose]
    rfl

/-- **A link diagram is a tangle diagram** with empty outer words, the same levels and the same
walks. -/
theorem exists_tangleDiagram :
    ∃ T : TangleDiagram 1 1 0 k, T.slices = D.slices ∧ ∀ j, T.walk (.inr j) = D.walk j := by
  refine ⟨⟨D.slices, D.joins, Sum.elim Fin.elim0 D.walk, ?_, fun i => i.elim0, ?_, ?_,
    fun c => ⟨D.walk_ne_nil c, fun _ => nextPoint_walk D c⟩,
    fun c => cutDirs_slices D ▸ D.walk_start c⟩, rfl, fun _ => rfl⟩
  · rw [allPoints_slices, List.ofFn_zero, List.flatten_nil, List.nil_append]
    exact D.covers
  · rw [List.filter_eq_nil_iff.2 fun x hx => by simp [isEntering, fst_ne_of_mem_allPoints D hx]]
    simp
  · rw [List.filter_eq_nil_iff.2 fun x hx => by simp [isLeaving, fst_ne_of_mem_allPoints D hx]]
    simp

/-- The place of a short strand along a component is the place of its point on the walk. -/
theorem idxOf_strandsAlong [BEq D.Strand] [LawfulBEq D.Strand] (s : D.Strand) (c : Fin k) :
    (D.strandsAlong c).idxOf s = (D.walk c).idxOf s.1 := by
  have h : (D.strandsAlong c).map Subtype.val = D.walk c := by
    rw [ParenthesizedDiagram.strandsAlong, List.map_pmap, List.pmap_eq_map, List.map_id']
  rw [← h, List.idxOf, List.idxOf, List.findIdx_map]
  refine congrArg (fun p => List.findIdx p _) (funext fun t => ?_)
  rw [Function.comp_apply, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Subtype.ext_iff]

variable [Algebra ℚ R]

/-- **For a link diagram the integral of tangles is the combinatorial integral**, once the lines
of the circles are closed. -/
theorem toCircles_integral (T : TangleDiagram 1 1 0 k) (hs : T.slices = D.slices)
    (hw : ∀ j, T.walk (.inr j) = D.walk j) (Φ : CompletedChordAlgebra R (Fin 3)) :
    toCircles (T.integral Φ) = D.combinatorialIntegral Φ := by
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  subst hs
  set T : TangleDiagram 1 1 0 k := ⟨D.slices, joins, walk, ex, ac, as, ast, cc, cs⟩ with hT
  -- the short strands of the two diagrams
  have hpts : ∀ x, x ∈ allPoints 1 D.slices ↔ x ∈ Level.cutPoints D.dirs D.levels.length :=
    fun x => by rw [allPoints_slices]
  let e : D.Strand → T.Strand := fun s => ⟨s.1, (hpts _).2 s.2⟩
  let f : T.Strand → Option D.Strand := fun s => some ⟨s.1, (hpts _).1 s.2⟩
  have hf : ∀ t s, f t = some s ↔ e s = t := fun t s => by
    simp only [f, Option.some.injEq, e, Subtype.ext_iff, eq_comm]
  -- the elements of the levels
  have hlev : ∀ j : Fin D.slices.length,
      T.levelValue Φ j = pull R f (D.levelValue Φ (j.cast (length_levels D).symm)) := by
    intro j
    unfold TangleDiagram.levelValue ParenthesizedDiagram.levelValue
    rw [CompletedChordAlgebra.pull_pull]
    let G : (l : Level.Shape) → T.Strand → Option (Fin l.width) := fun l s =>
      if h : s.1.1 = (j : ℕ) ∧ s.1.2 < l.width then some ⟨s.1.2, h.2⟩ else none
    have hl : ∀ l l' : Level.Shape, l = l' →
        pull R (G l) (Level.Shape.value Φ l) = pull R (G l') (Level.Shape.value Φ l') := by
      rintro l _ rfl
      rfl
    exact hl _ _ (List.getElem_map Level.shape).symm
  have hprod : (List.ofFn (T.levelValue Φ)).prod =
      pull R f (List.ofFn (D.levelValue Φ)).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 1
    rw [List.ofFn_congr (length_levels D) (Function.comp _ _)]
    exact congrArg List.ofFn (funext hlev)
  -- the components
  have hmem : ∀ s : D.Strand, s.1 ∈ D.walk (D.componentOf s) := fun s =>
    (D.componentOf_eq_iff s _).1 rfl
  have hpiece : ∀ s : D.Strand, T.piece T.walk (e s) =
      (.inr (D.componentOf s), (D.walk (D.componentOf s)).idxOf s.1) := fun s => by
    rw [TangleDiagram.piece, T.componentAt_eq (e s) (k := .inr (D.componentOf s))
      (by rw [hw]; exact hmem s), hw]
  have hidx := @idxOf_strandsAlong k D instBEqOfDecidableEq inferInstance
  have hlt : ∀ s : D.Strand, (D.walk (D.componentOf s)).idxOf s.1 <
      (D.walk (D.componentOf s)).length := fun s => List.idxOf_lt_length_of_mem (hmem s)
  -- the pieces of the lines, from the bottom
  let q : D.Strand → (Fin 0 ⊕ Fin k) × ℕ := fun s => (.inr (D.componentOf s),
    (D.walk (D.componentOf s)).length - (D.walk (D.componentOf s)).idxOf s.1)
  have hp : Function.Injective fun s : D.Strand => T.piece T.walk (e s) :=
    T.isReading_walk.piece_injective.comp
      fun s t h => Subtype.ext (congrArg (fun x : T.Strand => x.1) h)
  have hq : Function.Injective q := fun s t h => hp (by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have a := hlt s
    have b := hlt t
    simp only [hpiece, ← Sum.inr.inj h1] at h2 a b ⊢
    exact Prod.ext rfl (by simp only; omega))
  funext d
  apply Subtype.ext
  show closeLines (GradedCompletion.component (ChordAlgebra.degreePart R _) d
      (glue R (T.piece T.walk) T.turnAt (List.ofFn (T.levelValue Φ)).prod)) =
    ChordAlgebra.closures R D.componentOf D.strandsAlong
      (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d (D.composite Φ))
  rw [hprod, CompletedChordAlgebra.glue_pull_of_injective hf T.isReading_walk.piece_injective,
    CompletedChordAlgebra.component_glue, ParenthesizedDiagram.composite,
    CompletedChordAlgebra.component_glue, closeLines, LinearMap.comp_apply,
    ChordAlgebra.glue_glue R hp (fun s t h => (Prod.mk.inj h).1) _ _ hq (t := fun s => D.isUp s.1)]
  · refine ChordAlgebra.closures_glue R (fun s => (D.mem_strandsAlong_iff s _).2 rfl)
      (fun s => (mem_singleton_iff s _).2 rfl) hq _ (fun s => rfl) (fun s t hst h => ?_) _
    refine Or.inr ⟨congrArg Sum.inr hst, ?_⟩
    have a := hlt s
    have b := hlt t
    rw [hidx, hidx] at h
    simp only [q, ← hst] at a b h ⊢
    omega
  · exact fun s => (congrArg Prod.fst (hpiece s)).symm
  · intro s t h1 h2
    have h1' := Sum.inr.inj h1
    refine Or.inr ⟨by rw [hpiece, hpiece, h1'], ?_⟩
    simp only [hpiece, q, ← h1', if_true] at h2 ⊢
    omega
  · intro s
    show D.isUp s.1 = xor (!isUpAt 1 D.slices s.1) true
    rw [Bool.xor_true, Bool.not_not, isUpAt, cutDirs_slices]
    rfl

end Link

end StatementNotions.CombinatorialKontsevich

end
