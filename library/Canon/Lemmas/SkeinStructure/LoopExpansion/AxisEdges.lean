/-
The chords on edges of a diagram with one component a ring round a bundle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingComponent
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Value
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Walk

/-!
# The two edges of a ring

Let one component of a diagram consist of a ring at the left of a bundle.  This component then has
two edges, and on the edges of the diagram the chords of the levels, whose closure is the integral,
are a product of a series without ends on the ring, the element of a ring round one strand cabled
onto the two edges and the bundle, and another series without ends on the ring.  For a group-like
associator both series are group-like.

* `SkeinStructure.LoopExpansion.supportedOn_list_prod`: products of supported sums.
* `SkeinStructure.LoopExpansion.prefixPerm_append`, `prefixPerm_append_add`, `deadAt_append`,
  `deadAt_append_add`: the first levels of two runs.
* `SkeinStructure.LoopExpansion.levelChords_awayFrom`, `stretch_awayFrom`: the chords of levels
  that avoid a component.
* `SkeinStructure.LoopExpansion.exists_left_steps_ringBundleLeft`: the chords on edges split at
  the ring.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct GradedCompletion

namespace SkeinStructure.LoopExpansion

section Products

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A product of formal sums supported on a set of strands is supported on it. -/
theorem supportedOn_list_prod {S : Set ι} {l : List (CompletedChordAlgebra R ι)}
    (h : ∀ X ∈ l, SupportedOn R S X) : SupportedOn R S l.prod := by
  induction l with
  | nil =>
    have h1 := supportedOn_pull (R := R) (fun _ : ι => (none : Option (Fin 1))) 1
    rw [map_one] at h1
    exact h1.mono fun s hs => absurd rfl hs
  | cons X l ih =>
    rw [List.prod_cons]
    exact (h X List.mem_cons_self).mul (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

end Products

section Levels

open Kontsevich

section Shapes

open Kontsevich.Level.Shape

/-- The permutation after the first levels of a list does not see the levels below them. -/
theorem prefixPerm_append (N : ℕ) (a b : List Level.Shape) (o : List (List Bool)) (d : ℕ) {j : ℕ}
    (hj : j ≤ a.length) : prefixPerm N (a ++ b) o d j = prefixPerm N a o d j := by
  induction a generalizing o d j with
  | nil =>
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp [prefixPerm_zero]
  | cons l a ih =>
    cases j with
    | zero => simp [prefixPerm_zero]
    | succ j =>
      exact congrArg (l.stepPerm N o.headI o.tail.headI d * ·)
        (ih o.tail (l.deadBelow d) (Nat.le_of_succ_le_succ hj))

/-- The pairs ended after the first levels of a list do not depend on the levels below them. -/
theorem deadAt_append (a b : List Level.Shape) (d : ℕ) {j : ℕ} (hj : j ≤ a.length) :
    deadAt (a ++ b) d j = deadAt a d j := by
  induction a generalizing d j with
  | nil =>
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp [deadAt_zero]
  | cons l a ih =>
    cases j with
    | zero => simp [deadAt_zero]
    | succ j => exact ih (l.deadBelow d) (Nat.le_of_succ_le_succ hj)

/-- The pairs ended after levels in the second of two runs. -/
theorem deadAt_append_add (a b : List Level.Shape) (d j : ℕ) :
    deadAt (a ++ b) d (a.length + j) = deadAt b (deadAt a d a.length) j := by
  induction a generalizing d with
  | nil => simp [deadAt_zero]
  | cons l a ih =>
    rw [List.length_cons, Nat.add_right_comm]
    exact ih (l.deadBelow d)

/-- The permutation of levels in two runs. -/
theorem prefixPerm_append_add (N : ℕ) (a b : List Level.Shape) (o : List (List Bool)) (d j : ℕ) :
    prefixPerm N (a ++ b) o d (a.length + j) =
      prefixPerm N a o d a.length *
        prefixPerm N b (o.drop a.length) (deadAt a d a.length) j := by
  induction a generalizing o d with
  | nil => simp [prefixPerm_zero, deadAt_zero]
  | cons l a ih =>
    rw [List.length_cons, Nat.add_right_comm]
    show l.stepPerm N _ _ d * prefixPerm N (a ++ b) o.tail _ (a.length + j) =
      l.stepPerm N _ _ d * prefixPerm N a o.tail _ a.length * _
    rw [ih, mul_assoc, List.drop_tail]
    rfl

end Shapes

section ParenthesizedDiagram

open Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k) {R : Type*} [CommRing R] [Algebra ℚ R]
  {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The state of a diagram below the first of two runs of its levels. -/
theorem toTop_dead_of_eq_append {a b : List Level.Shape} (hl : D.levels = a ++ b) :
    D.toTop a.length = Level.Shape.prefixPerm (2 * D.maxima) a D.dirs 0 a.length ∧
      D.dead a.length = Level.Shape.deadAt a 0 a.length := by
  simp only [toTop, dead, hl]
  exact ⟨prefixPerm_append _ a b _ _ le_rfl, deadAt_append a b _ le_rfl⟩

/-- The chords of a level with no point on the component `c`, moved to the top. -/
theorem levelChords_awayFrom (h : IsAssociator R Φ) (p : Fin k → D.Strand)
    (hp : ∀ c, D.componentOf (p c) = c) {c : Fin k} {j : ℕ} (hj : j < D.levels.length)
    (hc : ∀ q, (j, q) ∉ D.walk c) :
    let X := (permAut R (Fin (2 * D.maxima)) (D.toTop j)
      (D.levels[j].chordsEl h (2 * D.maxima) (D.dead j))).val
    SupportedOn R {e | (D.isBase_pairBelow p hp).comp e ≠ c} X ∧
      component (ChordAlgebra.degreePart R (Fin (2 * D.maxima))) 0 X = 1 ∧
        (IsComulSquare R Φ → IsComulSquare R X) := by
  intro X
  have hw : Level.Shape.cutWidth D.levels j = D.levels[j].width := Level.Shape.cutWidth_eq hj
  have hf := D.chained.fits (j := j) hj.le
  change 2 * D.dead j + _ ≤ 2 * D.maxima at hf
  rw [hw] at hf
  have h0 := h.component_zero
  simp only [X]
  rw [permAut_apply, val_pullU, Level.Shape.val_chordsEl h hf, pull_pull]
  refine ⟨(supportedOn_pull _ _).mono fun e he => ?_,
    component_zero_pull_eq_one R _ (component_zero_value h0 _),
    fun hΦ => (isComulSquare_value h0 hΦ _).pull _⟩
  simp only [Set.mem_ofPred_eq, Option.bind_some] at he
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 he
  rw [Level.Shape.block_eq_some_iff] at hi
  have he' : e = D.edge (D.strandAt ⟨j, hj⟩ i) :=
    (Equiv.symm_apply_eq _).1 (Fin.ext hi)
  show (D.isBase_pairBelow p hp).comp e ≠ c
  rw [he', D.comp_edge p hp]
  exact fun hcomp => hc _ ((D.componentOf_eq_iff _ c).1 hcomp)

/-- The chords of a run of levels among those of a diagram, none with a point on the component
`c`, carried to the places on top. -/
theorem stretch_awayFrom (h : IsAssociator R Φ) (p : Fin k → D.Strand)
    (hp : ∀ c, D.componentOf (p c) = c) {c : Fin k} {pre run post : List Level.Shape}
    (hl : D.levels = pre ++ (run ++ post))
    (hc : ∀ j q, pre.length ≤ j → j < pre.length + run.length → (j, q) ∉ D.walk c) :
    let X := (permAut R (Fin (2 * D.maxima)) (D.toTop pre.length)
      (Level.Shape.steps h (2 * D.maxima) run (D.dirs.drop pre.length)
        (D.dead pre.length)).left).val
    SupportedOn R {e | (D.isBase_pairBelow p hp).comp e ≠ c} X ∧
      component (ChordAlgebra.degreePart R (Fin (2 * D.maxima))) 0 X = 1 ∧
        (IsComulSquare R Φ → IsComulSquare R X) := by
  intro X
  simp only [X]
  rw [Level.Shape.left_steps, map_list_prod, ← Units.coeHom_apply, map_list_prod]
  suffices key : ∀ Y ∈ _, SupportedOn R {e | (D.isBase_pairBelow p hp).comp e ≠ c} Y ∧
      component (ChordAlgebra.degreePart R (Fin (2 * D.maxima))) 0 Y = 1 ∧
        (IsComulSquare R Φ → IsComulSquare R Y) from
    ⟨supportedOn_list_prod fun Y hY => (key Y hY).1,
      component_zero_list_prod fun Y hY => (key Y hY).2.1,
      fun hΦ => IsComulSquare.list_prod fun Y hY => (key Y hY).2.2 hΦ⟩
  intro Y hX
  simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, Units.coeHom_apply] at hX
  obtain ⟨j, rfl⟩ := hX
  have hj := j.isLt
  have hlt : pre.length + j < D.levels.length := by
    rw [hl]
    simp only [List.length_append]
    omega
  have hlev : D.levels[pre.length + j] = run[(j : ℕ)] := by
    simp only [hl]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp
  obtain ⟨hpre, hdpre⟩ := toTop_dead_of_eq_append D hl
  have hdead : D.dead (pre.length + j) = Level.Shape.deadAt run (D.dead pre.length) j := by
    rw [hdpre]
    simp only [dead, hl, deadAt_append_add]
    exact deadAt_append run post _ hj.le
  have htop : D.toTop (pre.length + j) = D.toTop pre.length *
      Level.Shape.prefixPerm (2 * D.maxima) run (D.dirs.drop pre.length) (D.dead pre.length) j := by
    rw [hpre, hdpre]
    simp only [toTop, hl, prefixPerm_append_add]
    rw [prefixPerm_append _ run post _ _ hj.le]
  have := levelChords_awayFrom D h p hp hlt fun q => hc _ q (Nat.le_add_right _ _) (by omega)
  rw [htop, map_mul, hlev, hdead] at this
  exact this

end ParenthesizedDiagram

end Levels

end SkeinStructure.LoopExpansion

open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

variable {n : ℕ} {D : ParenthesizedDiagram n} {up down : List Level.Shape} {pos : Bool}
  {P t : FreeMagma Unit} {hi : 0 < t.length}

/-- The two edges born at the maximum of a ring carry all its points. -/
theorem edge_eq_of_isRingPlace
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down)) {za zb z : D.Strand}
    (hza : za.1 = (up.length + 1, 0)) (hzb : zb.1 = (up.length + 1, 1))
    (hz : IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) z.1) :
    D.edge z = D.edge za ∨ D.edge z = D.edge zb := by
  set ls := ringBundleLeftMiddle pos P t 0 hi with hls
  obtain ⟨d, hd, h1, h2⟩ := hz
  have hfix := fixesFirst_of_mem_ringBundleLeftMiddle pos P t hi
  have hlen : up.length + 1 + ls.length < D.levels.length := by
    rw [hl, ringBundleLeftShapes, ← hls]
    simp only [List.length_append, List.length_cons]
    omega
  have hlev : ∀ e (he : e < ls.length), D.levels[up.length + 1 + e] = ls[e] := fun e he => by
    simp only [hl, ringBundleLeftShapes, ← hls]
    rw [List.getElem_append_right (by omega)]
    simp only [show up.length + 1 + e - up.length = e + 1 by omega, List.cons_append,
      List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left he]
  have key : ∀ (x : ℕ) (s : D.Strand), s.1 = (up.length + 1, x) →
      z.1.2 = trackPlace (ls.take d) x → D.edge z = D.edge s := fun x s hs hx => by
    have hpath : ∀ c (hc : c < up.length + 1 + d), up.length + 1 ≤ c →
        ¬ (D.levels[c]'(by omega)).IsCupEnd
            (trackPlace (ls.take (c - (up.length + 1))) x) ∧
          (D.levels[c]'(by omega)).thru (trackPlace (ls.take (c - (up.length + 1))) x) =
            trackPlace (ls.take (c + 1 - (up.length + 1))) x := by
      intro c hc hac
      obtain ⟨e, rfl⟩ : ∃ e, c = up.length + 1 + e := ⟨c - (up.length + 1), by omega⟩
      have he : e < ls.length := by omega
      simp only [hlev e he, Nat.add_sub_cancel_left, Nat.add_assoc _ e 1]
      refine ⟨((hfix _ (List.getElem_mem he)).2.2 _).1, ?_⟩
      rw [List.take_succ_eq_append_getElem he, trackPlace_append]
      rfl
    obtain ⟨u, hu, he⟩ := exists_edge_eq_of_thru D
      (fun c => trackPlace (ls.take (c - (up.length + 1))) x)
      (a := up.length + 1) (b := up.length + 1 + d) (by omega) (by omega) hpath
      (s := s) (by simp [hs, trackPlace])
    rw [← he]
    exact congrArg D.edge (Subtype.ext (Prod.ext (by simp [hu, h1]) (by simp [hu, hx])))
  rcases h2 with h2 | h2
  · exact Or.inl (key 0 za hza
      (by rw [h2, trackPlace_first fun l hl' => hfix l (List.mem_of_mem_take hl')]))
  · exact Or.inr (key 1 zb hzb h2)

variable {k : Type*} [CommRing k] [Algebra ℚ k] {Φ : CompletedChordAlgebra k (Fin 3)}

/-- **The chords on edges split at a ring.**  If the component `c` is a ring at the left of a
bundle, it has two edges `a` and `b`, and the chords of the levels on the edges are a product of
a series without ends on `c`, the element of a ring round one strand with its last place on `a`,
the middle one on `b` and the first on the edges through the bundle, and another series without
ends on `c`. -/
theorem exists_left_steps_ringBundleLeft
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down)) {c : Fin n}
    (hwalk : ∀ y, y ∈ D.walk c ↔
      IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) y)
    (h : IsAssociator k Φ) (p : Fin n → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) :
    ∃ (a b : Fin (2 * D.maxima)) (cab : Fin (2 * D.maxima) → Option (Fin 3))
      (A B : CompletedChordAlgebra k (Fin (2 * D.maxima))),
      a ≠ b ∧ StrandChord.Plat.isUp b = !StrandChord.Plat.isUp a ∧
      StrandChord.Plat.isUp a = D.isUp (up.length + 1, 0) ∧
      (∀ e, (D.isBase_pairBelow p hp).comp e = c ↔ e = a ∨ e = b) ∧
      cab a = some 2 ∧ cab b = some 1 ∧
      (∀ e, e ≠ a → e ≠ b → cab e = some 0 ∨ cab e = none) ∧
      (∀ e, cab e = some 0 ↔
        ∃ z : D.Strand, ∃ q < P.length, z.1 = (up.length + 1, 2 + q) ∧ D.edge z = e) ∧
      SupportedOn k {e | (D.isBase_pairBelow p hp).comp e ≠ c} A ∧
      SupportedOn k {e | (D.isBase_pairBelow p hp).comp e ≠ c} B ∧
      component (ChordAlgebra.degreePart k (Fin (2 * D.maxima))) 0 A = 1 ∧
      component (ChordAlgebra.degreePart k (Fin (2 * D.maxima))) 0 B = 1 ∧
      (IsComulSquare k Φ → IsComulSquare k A ∧ IsComulSquare k B) ∧
      (steps h (2 * D.maxima) D.levels D.dirs 0).left.val =
        A * (pullU k cab (ringElement h pos)).val * B := by
  set ring := ringBundleLeftShapes pos P t 0 hi with hring
  have hrlen : ring.length = (ringBundleLeftMiddle pos P t 0 hi).length + 2 := by
    simp [hring, ringBundleLeftShapes]
  have hu : up.length < D.levels.length := by
    rw [hl]
    simp only [List.length_append, hrlen]
    omega
  have hu1 : up.length + 1 < D.levels.length := by
    rw [hl]
    simp only [List.length_append, hrlen]
    omega
  have hcap : D.levels[up.length] = .cap (graftLeaf (.of () * P) t 0) 0
      (hi := leaf_lt_leftRingTree P t hi) := by
    simp only [hl, hring, ringBundleLeftShapes]
    rw [List.getElem_append_right le_rfl]
    simp
  -- the place of the ring on the edges at the first cut inside it
  have hwidth : Level.Shape.cutWidth D.levels (up.length + 1) = t.length + P.length + 1 := by
    rw [← D.chained.below_eq hu, hcap, (width_cap _ _ _).2]
    have := length_graftLeaf (.of () * P : FreeMagma Unit) t hi
    have e : ((.of () : FreeMagma Unit) * P).length = 1 + P.length := rfl
    omega
  have hdead1 : D.dead (up.length + 1) = D.dead up.length := by
    rw [ParenthesizedDiagram.dead, deadAt_succ _ _ _ hu, hcap]
    rfl
  have hfit := D.chained.fits (j := up.length + 1) hu1.le
  change 2 * D.dead (up.length + 1) + _ ≤ 2 * D.maxima at hfit
  obtain ⟨htu, hdu⟩ := toTop_dead_of_eq_append D hl
  set za : D.Strand := ⟨(up.length + 1, 0),
    D.mem_cutPoints_iff.2 ⟨hu1, by rw [hwidth]; exact Nat.succ_pos _⟩⟩ with hza
  set zb : D.Strand := ⟨(up.length + 1, 1),
    D.mem_cutPoints_iff.2 ⟨hu1, by rw [hwidth]; omega⟩⟩ with hzb
  have hca : D.componentOf za = c :=
    (D.componentOf_eq_iff _ _).2 ((hwalk _).2 ⟨0, Nat.zero_le _, rfl, Or.inl rfl⟩)
  have hcb : D.componentOf zb = c :=
    (D.componentOf_eq_iff _ _).2 ((hwalk _).2 ⟨0, Nat.zero_le _, rfl, Or.inr rfl⟩)
  have hcomp : ∀ e, (D.isBase_pairBelow p hp).comp e = c ↔ e = D.edge za ∨ e = D.edge zb := by
    intro e
    constructor
    · intro he
      obtain ⟨z, rfl⟩ := D.exists_edge_eq e
      rw [D.comp_edge p hp] at he
      exact edge_eq_of_isRingPlace hl rfl rfl ((hwalk _).1 ((D.componentOf_eq_iff _ _).1 he))
    · rintro (rfl | rfl) <;> rwa [D.comp_edge p hp]
  have hup : StrandChord.Plat.isUp (D.edge zb) = !StrandChord.Plat.isUp (D.edge za) := by
    rw [← D.isUp_eq_isUp_edge, ← D.isUp_eq_isUp_edge]
    exact isUp_ne_of_isCapEnd D hu (p := 0) (q := 1)
      (by rw [hcap]; exact Or.inl rfl) (by rw [hcap]; exact Or.inr rfl) (by omega)
  have hne : D.edge za ≠ D.edge zb := fun e => by
    rw [e] at hup
    cases hb : StrandChord.Plat.isUp (D.edge zb) <;> simp [hb] at hup
  -- the chords of the levels, split at the ring
  set σ : Equiv.Perm (Fin (2 * D.maxima)) := D.toTop (up.length + 1) with hσ
  set s := 2 * deadAt up 0 up.length with hs
  set cab : Fin (2 * D.maxima) → Option (Fin 3) := fun e =>
    (cable (2 * D.maxima) (s + 0) (s + 0 + 1) (s + 0 + 2) (s + 0 + 2 + P.length) (σ.symm e)).bind
      ![some 2, some 1, some 0] with hcab
  have hσ' : σ = (steps h (2 * D.maxima) up D.dirs 0).right *
      stepPerm (2 * D.maxima) (.cap (graftLeaf (.of () * P) t 0) 0
        (hi := leaf_lt_leftRingTree P t hi)) (D.dirs.drop up.length).headI
        (D.dirs.drop up.length).tail.headI (deadAt up 0 up.length) := by
    rw [hσ, ParenthesizedDiagram.toTop, prefixPerm_succ _ _ _ _ _ hu, right_steps_eq, hcap,
      ← hdu, ← htu, headI_eq_getD, headI_eq_getD, getD_tail]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    rfl
  have hcab_eq : ∀ e, cab e = if e = D.edge za then some 2 else if e = D.edge zb then some 1
      else if s + 2 ≤ (σ.symm e).val ∧ (σ.symm e).val < s + 2 + P.length then some 0 else none := by
    intro e
    have hva : D.edge za = σ ⟨s, by omega⟩ :=
      congrArg σ (Fin.ext (by simp [ParenthesizedDiagram.edgePlace, hza, hdead1, hdu, hs]))
    have hvb : D.edge zb = σ ⟨s + 1, by omega⟩ :=
      congrArg σ (Fin.ext (by simp [ParenthesizedDiagram.edgePlace, hzb, hdead1, hdu, hs]))
    rw [hva, hvb]
    simp only [← Equiv.symm_apply_eq, Fin.ext_iff, hcab, cable]
    split_ifs <;> first | rfl | omega
  have hsteps : (steps h (2 * D.maxima) D.levels D.dirs 0).left =
      (permAut k (Fin (2 * D.maxima)) (D.toTop 0)
          (steps h (2 * D.maxima) up (D.dirs.drop 0) (D.dead 0)).left) *
        pullU k cab (ringElement h pos) *
        permAut k (Fin (2 * D.maxima)) (D.toTop (up ++ ring).length)
          (steps h (2 * D.maxima) down (D.dirs.drop (up ++ ring).length)
            (D.dead (up ++ ring).length)).left := by
    have h0 : D.toTop 0 = 1 ∧ D.dead 0 = 0 := ⟨prefixPerm_zero .., deadAt_zero ..⟩
    rw [h0.1, h0.2, map_one, List.drop_zero]
    have hmid := steps_append_ringBundleLeft h (2 * D.maxima) up [] pos P t 0 hi D.dirs 0
      (by omega)
    rw [List.append_nil] at hmid
    simp only [steps, mul_one] at hmid
    have hleft : (steps h (2 * D.maxima) (up ++ ring) D.dirs 0).left =
        (steps h (2 * D.maxima) up D.dirs 0).left * pullU k cab (ringElement h pos) := by
      rw [hmid, hcab, hσ']
      simp only [mul_left, mul_right, left_inl, right_inl, left_inr, right_inr, map_one, one_mul,
        mul_one, permAut_pullU k]
      rfl
    obtain ⟨htr, hdr⟩ := toTop_dead_of_eq_append D (a := up ++ ring) (b := down) (by simp [hl])
    conv_lhs => rw [hl, ← List.append_assoc, steps_append, mul_left, right_steps_eq, hleft]
    rw [htr, hdr]
    rfl
  obtain ⟨hA, hA0, hA1⟩ := stretch_awayFrom D h p hp (c := c) (pre := []) (run := up)
    (post := ring ++ down) (by simpa using hl) fun j q _ hj hm => by
      obtain ⟨d, -, hd, -⟩ := (hwalk _).1 hm
      simp at hj hd
      omega
  obtain ⟨hB, hB0, hB1⟩ := stretch_awayFrom D h p hp (c := c) (pre := up ++ ring) (run := down)
    (post := []) (by simp [hl]) fun j q hj _ hm => by
      obtain ⟨d, hd', hd, -⟩ := (hwalk _).1 hm
      simp [hrlen] at hj hd
      omega
  refine ⟨D.edge za, D.edge zb, cab, _, _, hne, hup,
    (D.isUp_eq_isUp_edge za).symm, hcomp, by rw [hcab_eq, if_pos rfl],
    by rw [hcab_eq, if_neg hne.symm, if_pos rfl], fun e h1 h2 => ?_, fun e => ?_, hA, hB, hA0, hB0,
    fun hΦ => ⟨hA1 hΦ, hB1 hΦ⟩, ?_⟩
  · rw [hcab_eq, if_neg h1, if_neg h2]
    split_ifs <;> simp
  · have hplace : ∀ z : D.Strand, z.1.1 = up.length + 1 →
        (σ.symm (D.edge z)).val = s + z.1.2 := fun z hz => by
      simp only [hσ, ParenthesizedDiagram.edge, hz, Equiv.symm_apply_apply,
        ParenthesizedDiagram.edgePlace, hdead1, hdu, hs]
    have hza' := hplace za rfl
    have hzb' := hplace zb rfl
    rw [hcab_eq]
    constructor
    · intro he
      split_ifs at he with h1 h2 h3 <;> simp at he
      refine ⟨⟨(up.length + 1, (σ.symm e).val - s),
        D.mem_cutPoints_iff.2 ⟨hu1, show _ - s < _ by rw [hwidth]; omega⟩⟩,
        (σ.symm e).val - s - 2, by omega, Prod.ext rfl (show _ - s = _ by omega),
        σ.symm.injective (Fin.ext ?_)⟩
      rw [hplace _ rfl]
      show s + ((σ.symm e).val - s) = _
      omega
    · rintro ⟨z, q, hq, hz, rfl⟩
      have hz' := hplace z (by rw [hz])
      simp only [hz, hza, hzb] at hz' hza' hzb'
      have h1 : D.edge z ≠ D.edge za := fun e => by
        rw [e] at hz'
        simp only [hza] at hz'
        omega
      have h2 : D.edge z ≠ D.edge zb := fun e => by
        rw [e] at hz'
        simp only [hzb] at hz'
        omega
      rw [if_neg h1, if_neg h2, if_pos]
      omega
  · rw [hsteps, Units.val_mul, Units.val_mul]
    rfl

end SkeinStructure.LoopExpansion
