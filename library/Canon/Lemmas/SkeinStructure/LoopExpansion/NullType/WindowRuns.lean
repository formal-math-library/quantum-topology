/-
The levels of windows one above the other.
-/
import Canon.Lemmas.Autonomous.Sweep.Soundness
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherDraws
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.BracketMoves
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowBundles
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.CrossingKinds

/-!
# Windows one above the other

Windows at separated places are drawn one above the other inside brackets with a bundle for each,
and one diagram serves all states: levels are determined by their shadow and the kinds of their
crossings.

## Main definitions

* `SkeinStructure.NullType.crossingKinds`: the kinds of the crossings of levels.
* `SkeinStructure.NullType.windowBlocks`: the levels of all windows.

## Main results

* `SkeinStructure.NullType.exists_cuts_flatten_ofFn`: the cuts between windows.
* `SkeinStructure.NullType.exists_windowBlocks`: the levels of all windows in every state.
* `SkeinStructure.NullType.eq_of_crossingKinds`: kinds determine levels with one shadow.
-/

open Autonomous.WordCat TangleB
open Kontsevich (Level ParenthesizedDiagram leftNormed)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion

namespace SkeinStructure.NullType

/-- The cuts between words of slabs one above the other. -/
theorem exists_cuts_flatten_ofFn : ∀ {m : ℕ} {w : Fin m → List (Slab RibbonCat.sig)}
    {X Y : List Bool}, IsPath (S := RibbonCat.sig) X (List.ofFn w).flatten Y →
      ∃ C : Fin (m + 1) → List Bool, C 0 = X ∧ C (Fin.last m) = Y ∧
        ∀ i : Fin m, IsPath (S := RibbonCat.sig) (C i.castSucc) (w i) (C i.succ)
  | 0, w, X, Y, h => ⟨fun _ => X, rfl, by simpa [IsPath] using h, fun i => i.elim0⟩
  | m + 1, w, X, Y, h => by
    rw [List.ofFn_succ, List.flatten_cons, isPath_append_iff] at h
    obtain ⟨Z, h1, h2⟩ := h
    obtain ⟨C, h0, hl, hC⟩ := exists_cuts_flatten_ofFn h2
    refine ⟨Fin.cons X C, rfl, by simpa [← Fin.succ_last] using hl, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [h0] using h1
    · simpa [← Fin.succ_castSucc] using hC i

/-- The kind of a level that is a crossing. -/
def kindOf : Level.Shape → Option Bool
  | .inl (pos, _) => some pos
  | _ => none

/-- The kinds of the crossings of levels, from the top down. -/
def crossingKinds (ls : List Level.Shape) : List Bool := ls.filterMap kindOf

/-- The kind of a slab that is a crossing. -/
def slabKind (s : Slab RibbonCat.sig) : Option Bool :=
  match s.gen with
  | .box g => some g.1
  | _ => none

/-- Levels that draw slabs have their kinds of crossings. -/
theorem DrawsLevels.crossingKinds_eq {ls : List Level.Shape} {ss : List (Slab RibbonCat.sig)}
    {Y X : List Bool} (h : DrawsLevels ls ss Y X) : crossingKinds ls = ss.filterMap slabKind := by
  induction h with
  | nil => rfl
  | @cons l o ls ss Y Z X h _ ih =>
    have e : (kindOf l).toList = (o.toList).filterMap slabKind := by
      have hrow := h.row_eq
      cases o with
      | none =>
        simp only [Option.elim_none] at hrow
        have hid : ∀ e ∈ l.row, e = Diagram.Elementary.id := fun e he =>
          List.eq_of_mem_replicate (hrow ▸ he)
        cases l with
        | crossing pos t i => cases pos <;> simp [Level.Shape.row, or_imp] at hid
        | cap t i => rfl
        | cup t i => rfl
        | move => rfl
      | some s =>
        simp only [Option.elim_some, Kontsevich.CutWalk.slabRow] at hrow
        obtain ⟨L, g, R⟩ := s
        have hmem : Kontsevich.CutWalk.piece g ∈ l.row := by rw [hrow]; simp
        cases l with
        | crossing pos t i =>
          simp only [Level.Shape.row, List.mem_append, List.mem_singleton, List.mem_replicate]
            at hmem
          rcases g with ⟨p, u, v⟩ | b | b
          · cases p <;> cases pos <;> simp_all [Kontsevich.CutWalk.piece, kindOf, slabKind]
          · cases pos <;> simp [Kontsevich.CutWalk.piece] at hmem
          · cases pos <;> simp [Kontsevich.CutWalk.piece] at hmem
        | cap t i | cup t i =>
          simp only [Level.Shape.row, List.mem_append, List.mem_singleton, List.mem_replicate]
            at hmem
          rcases g with ⟨p, u, v⟩ | b | b
          · cases p <;> simp [Kontsevich.CutWalk.piece] at hmem
          · simp [kindOf, slabKind]
          · simp [kindOf, slabKind]
        | @move rev t i A B C hi =>
          rw [Level.Shape.row_move] at hmem
          have := List.eq_of_mem_replicate hmem
          rcases g with ⟨p, u, v⟩ | b | b
          · cases p <;> simp [Kontsevich.CutWalk.piece] at this
          · simp [Kontsevich.CutWalk.piece] at this
          · simp [Kontsevich.CutWalk.piece] at this
    rw [crossingKinds, List.filterMap_cons, List.filterMap_append, ← e, ← ih, crossingKinds]
    cases kindOf l <;> rfl

/-- The word of a diagram has the kinds of its crossings. -/
theorem crossingKinds_levels {k : ℕ} (D : ParenthesizedDiagram k) :
    crossingKinds D.levels = D.slabWord.reverse.filterMap slabKind := by
  rw [ParenthesizedDiagram.slabWord, List.reverse_flatten, List.map_reverse, List.map_map,
    List.reverse_reverse, List.filterMap_flatten, List.map_map, crossingKinds]
  conv_lhs => rw [List.filterMap_eq_flatMap_toList, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun j h₁ h₂ => ?_)
  have hj : j < D.levels.length := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
    ParenthesizedDiagram.window, List.getElem?_eq_getElem hj]
  cases hl : D.levels[j] <;> simp [kindOf, ParenthesizedDiagram.slab, slabKind]

/-- Two levels with one shadow. -/
def SameShadow (l l' : Level.Shape) : Prop := ∃ p, l' = shapeWithPos p l

/-- Levels with one shadow. -/
theorem SameShadow.refl (l : Level.Shape) : SameShadow l l := by
  cases l with
  | crossing pos t i => exact ⟨pos, rfl⟩
  | cap t i => exact ⟨true, rfl⟩
  | cup t i => exact ⟨true, rfl⟩
  | move => exact ⟨true, rfl⟩

/-- **Kinds determine levels with one shadow.** -/
theorem eq_of_crossingKinds : ∀ {ls ls₁ ls₂ : List Level.Shape},
    List.Forall₂ SameShadow ls ls₁ → List.Forall₂ SameShadow ls ls₂ →
      crossingKinds ls₁ = crossingKinds ls₂ → ls₁ = ls₂
  | [], _, _, .nil, .nil, _ => rfl
  | l :: ls, _, _, .cons ⟨p, hp⟩ h₁, .cons ⟨q, hq⟩ h₂, h => by
    subst hp hq
    cases l with
    | crossing pos t i =>
      change p :: crossingKinds _ = q :: crossingKinds _ at h
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      exact congrArg _ (eq_of_crossingKinds h₁ h₂ h')
    | cap t i => exact congrArg _ (eq_of_crossingKinds h₁ h₂ h)
    | cup t i => exact congrArg _ (eq_of_crossingKinds h₁ h₂ h)
    | move => exact congrArg _ (eq_of_crossingKinds h₁ h₂ h)

/-- Levels with other kinds of crossings have the same shadows. -/
theorem forall₂_mapIdx_withPos (ls : List Level.Shape) (c : ℕ → Bool) :
    List.Forall₂ SameShadow ls (ls.mapIdx fun j l => shapeWithPos (c j) l) := by
  induction ls generalizing c with
  | nil => exact .nil
  | cons l ls ih =>
    rw [List.mapIdx_cons]
    exact .cons ⟨c 0, rfl⟩ (ih fun j => c (j + 1))

/-- The levels of all windows, from the top down, for windows listed from the bottom up. -/
def windowBlocks {m : ℕ} (g : Fin m → List Level.Shape) : List Level.Shape :=
  (List.ofFn g).reverse.flatten

/-- One window more at the top. -/
theorem windowBlocks_succ {m : ℕ} (g : Fin (m + 1) → List Level.Shape) :
    windowBlocks g = g (Fin.last m) ++ windowBlocks fun i : Fin m => g i.castSucc := by
  rw [windowBlocks, windowBlocks, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp

/-- Runs one above the other. -/
theorem drawsLevels_windowBlocks : ∀ {m : ℕ} {g : Fin m → List Level.Shape}
    {w : Fin m → List (Slab RibbonCat.sig)} {C : Fin (m + 1) → List Bool}
    {T : Fin (m + 1) → NonAssocWord Unit},
    (∀ i, DrawsLevels (g i) (w i).reverse (C i.succ) (C i.castSucc)) →
    (∀ i, LoopExpansion.IsChain (T i.succ) (g i) (T i.castSucc)) →
      DrawsLevels (windowBlocks g) (List.ofFn w).flatten.reverse (C (Fin.last m)) (C 0) ∧
        LoopExpansion.IsChain (T (Fin.last m)) (windowBlocks g) (T 0)
  | 0, g, w, C, T, _, _ => ⟨.nil _, LoopExpansion.IsChain.nil _⟩
  | m + 1, g, w, C, T, hd, hc => by
    obtain ⟨h1, h2⟩ := drawsLevels_windowBlocks (C := fun i => C i.castSucc)
      (T := fun i => T i.castSucc) (fun i => hd i.castSucc) (fun i => hc i.castSucc)
    refine ⟨?_, ?_⟩
    · rw [windowBlocks_succ, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
        List.flatten_singleton, List.reverse_append]
      exact (hd (Fin.last m)).append h1
    · rw [windowBlocks_succ]
      exact (hc (Fin.last m)).append h2

/-- The marks of the bundles below the window `j`: a window that is still to come has its bundle
bracketed to the right. -/
noncomputable def bundleMarks {m : ℕ} (a : Fin m → ℕ) (j : ℕ) (x : ℕ) : Option Bool :=
  open Classical in
  if h : ∃ i, a i = x then some (decide (h.choose.val < j)) else none

/-- **The levels of all windows.**  Windows at separated places between two cuts are drawn by
levels that in all states differ only in the kinds of the crossings, between brackets that join
the left-normed ones by moves. -/
theorem exists_windowBlocks {m : ℕ} (W : Fin m → Window)
    (hsep : Pairwise fun i j => (W i).left.length + 3 ≤ (W j).left.length ∨
      (W j).left.length + 3 ≤ (W i).left.length)
    {X Y : List Bool}
    (hpath : ∀ b : Fin m → Bool,
      IsPath (S := RibbonCat.sig) X (List.ofFn fun i => (W i).slabs (b i)).flatten Y) :
    ∃ (C : Fin (m + 1) → List Bool) (t : Fin m → FreeMagma Unit)
      (hi : ∀ i, (W i).left.length < (t i).length) (M₁ M₂ : List Level.Shape),
      C 0 = X ∧ C (Fin.last m) = Y ∧
      (∀ i, C i.castSucc = (W i).bot ∧ C i.succ = (W i).top) ∧
      DrawsLevels M₁ [] Y Y ∧ DrawsLevels M₂ [] X X ∧
      ∀ b : Fin m → Bool,
        DrawsLevels
          (M₁ ++ (windowBlocks (fun i => windowShapes (W i).inner (b i) (t i) _ (hi i)) ++ M₂))
          (List.ofFn fun i => (W i).slabs (b i)).flatten.reverse Y X ∧
        LoopExpansion.IsChain (leftNormed Y.length)
          (M₁ ++ (windowBlocks (fun i => windowShapes (W i).inner (b i) (t i) _ (hi i)) ++ M₂))
          (leftNormed X.length) := by
  obtain ⟨C, hC0, hCl, hC⟩ := exists_cuts_flatten_ofFn (hpath fun _ => true)
  have hcut : ∀ i, C i.castSucc = (W i).bot ∧ C i.succ = (W i).top := fun i => by
    have hne : (W i).slabs true ≠ [] := by simp [Window.slabs]
    have h1 := IsPath.src_unique hne (hC i) ((W i).isPath_slabs true)
    exact ⟨h1, IsPath.tgt_unique (h1 ▸ hC i) ((W i).isPath_slabs true)⟩
  have hlen : ∀ j, (C j).length = X.length := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hC0]
    | succ i ih =>
      rw [(hcut i).1] at ih
      rw [(hcut i).2, ← ih]
      simp [Window.top, Window.bot]
  set n := X.length with hn
  set a := fun i => (W i).left.length with ha
  have hinj : Function.Injective a := fun i j e => by
    by_contra hne
    rcases hsep hne with h | h <;> simp only [ha] at e <;> omega
  have hmark : ∀ j i, bundleMarks a j (a i) = some (decide (i.val < j)) := fun j i => by
    have h : ∃ i', a i' = a i := ⟨i, rfl⟩
    rw [bundleMarks, dif_pos h, hinj h.choose_spec]
  have hspaced : ∀ j, Spaced (bundleMarks a j) := fun j x hx => by
    have hx' : ∃ i, a i = x := by_contra fun h => hx (dif_neg h)
    obtain ⟨i, rfl⟩ := hx'
    constructor <;>
    · refine dif_neg fun ⟨i', hi'⟩ => ?_
      rcases eq_or_ne i i' with rfl | hne
      · omega
      · rcases hsep hne with h | h <;> simp only [ha] at hi' <;> omega
  have hfit : ∀ i, a i + 3 ≤ n := fun i => by
    rw [← hlen i.castSucc, (hcut i).1]
    simp [ha, Window.bot]
  choose t ht htb using fun i : Fin m =>
    exists_substAt_bundleWord (hspaced (i.val + 1)) (a := a i) (by rw [hmark]; simp) (hfit i)
  have hi : ∀ i, (W i).left.length < (t i).length := fun i => by
    have := hfit i
    have := ht i
    simp only [ha] at *
    omega
  set T : Fin (m + 1) → NonAssocWord Unit := fun j => bundleWord (bundleMarks a j) n with hT
  have hTtop : ∀ i : Fin m,
      T i.succ = NonAssocWord.substAt (rightWord leaf leaf leaf) (t i) (a i) := by
    intro i
    have e : bundleMarks a i.succ =
        Function.update (bundleMarks a (i.val + 1)) (a i) (some true) := by
      rw [Fin.val_succ, ← Function.update_eq_self (a i) (bundleMarks a (i.val + 1)), hmark]
      simp
    simp only [hT, e, htb i true]
    rfl
  have hTbot : ∀ i : Fin m,
      T i.castSucc = NonAssocWord.substAt (leftWord leaf leaf leaf) (t i) (a i) := by
    intro i
    have e : bundleMarks a i.castSucc =
        Function.update (bundleMarks a (i.val + 1)) (a i) (some false) := by
      funext x
      rcases eq_or_ne x (a i) with rfl | hx
      · rw [Function.update_self, hmark]
        simp
      · rw [Function.update_of_ne hx]
        simp only [bundleMarks, Fin.val_castSucc]
        split_ifs with h
        · have : h.choose ≠ i := fun e => hx (by rw [← h.choose_spec, e])
          have := Fin.val_ne_of_ne this
          refine congrArg some (decide_eq_decide.2 ?_)
          omega
        · rfl
    simp only [hT, e, htb i false]
    rfl
  have hmoves : ∀ j : Fin (m + 1), ∃ ls ls' : List Level.Shape,
      LoopExpansion.IsChain (leftNormed n) ls (T j) ∧
      LoopExpansion.IsChain (T j) ls' (leftNormed n) ∧
      ∀ Z : List Bool, Z.length = n → DrawsLevels ls [] Z Z ∧ DrawsLevels ls' [] Z Z := by
    intro j
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have e : T j = leftNormed n := by
        simp only [hT, h0]
        rfl
      exact ⟨[], [], e ▸ LoopExpansion.IsChain.nil _, e ▸ LoopExpansion.IsChain.nil _,
        fun Z _ => ⟨.nil Z, .nil Z⟩⟩
    · obtain ⟨u, hu, hu'⟩ := exists_bundleWord_eq_coe (bundleMarks a j) hpos
      obtain ⟨c, hc⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
      obtain ⟨ls, h1, -, h2⟩ := exists_bracketMoves (u := Kontsevich.leftComb c) (v := u)
        (by simp [hu, hc])
      obtain ⟨ls', h1', -, h2'⟩ := exists_bracketMoves (u := u) (v := Kontsevich.leftComb c)
        (by simp [hu, hc])
      refine ⟨ls, ls', ?_, ?_, fun Z hZ => ⟨h2 Z (by simp [hZ, hc]), h2' Z (by rw [hu, hZ])⟩⟩
      · rw [show T j = _ from hu', hc]
        exact h1
      · rw [show T j = _ from hu', hc]
        exact h1'
  obtain ⟨M₁, M₁', hM₁, -, hd₁⟩ := hmoves (Fin.last m)
  obtain ⟨M₂', M₂, -, hM₂, hd₂⟩ := hmoves 0
  refine ⟨C, t, hi, M₁, M₂, hC0, hCl, hcut, (hd₁ _ (hCl ▸ hlen _)).1, (hd₂ _ rfl).2, fun b => ?_⟩
  obtain ⟨hd, hc⟩ := drawsLevels_windowBlocks
    (g := fun i => windowShapes (W i).inner (b i) (t i) _ (hi i))
    (w := fun i => (W i).slabs (b i)) (C := C) (T := T)
    (fun i => by
      rw [(hcut i).1, (hcut i).2]
      refine drawsLevels_windowShapes (W i) (b i) (t i) ?_
      have := hlen i.castSucc
      rw [(hcut i).1] at this
      have := ht i
      simp [Window.bot] at *
      omega)
    (fun i => by
      rw [hTtop, hTbot]
      exact chain_windowShapes _ _ _ _ (hi i))
  have hY : Y.length = n := hCl ▸ hlen _
  refine ⟨?_, ?_⟩
  · rw [← hC0, ← hCl]
    simpa using (hd₁ _ (hlen _)).1.append (hd.append (hd₂ _ (hlen _)).2)
  · rw [hY]
    exact hM₁.append (hc.append hM₂)

end SkeinStructure.NullType
