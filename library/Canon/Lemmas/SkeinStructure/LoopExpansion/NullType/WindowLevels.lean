/-
The diagrams of tangles that read windows between two words.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Redraw
import Canon.Lemmas.SkeinStructure.LoopExpansion.Normalisation
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowKinds
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.DepthChange

/-!
# Diagrams with windows

Tangles with one shadow that read windows in all states between two fixed words are drawn by
diagrams that differ only in the kinds of crossings inside the bundles of the windows.  On the
edges of one of them, all their integrals are closures of a product with one factor for each
window, on the three edges through the window, and fixed factors above and below.

## Main results

* `SkeinStructure.NullType.exists_cut_below_window`: the cut below a window.
* `SkeinStructure.NullType.supportedOn_permAut`: moved series live on the moved strands.
* `SkeinStructure.NullType.exists_windowDiagrams`: the diagrams and the series.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct GradedCompletion
open Autonomous.WordCat TangleB
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.NullType

variable {m : ℕ}

/-- Two states of a window have levels with one shadow. -/
theorem forall₂_windowShapes (p : Bool × Bool) (s s' : Bool) (t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) :
    List.Forall₂ SameShadow (windowShapes p s t i hi) (windowShapes p s' t i hi) :=
  .cons ⟨_, rfl⟩ (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _)
    (.cons (.refl _) (.cons ⟨_, rfl⟩ .nil))))))

/-- Levels with one shadow in every window have one shadow. -/
theorem forall₂_windowBlocks : ∀ {m : ℕ} {g g' : Fin m → List Level.Shape},
    (∀ i, List.Forall₂ SameShadow (g i) (g' i)) →
      List.Forall₂ SameShadow (windowBlocks g) (windowBlocks g')
  | 0, _, _, _ => .nil
  | m + 1, g, g', h => by
    rw [windowBlocks_succ, windowBlocks_succ]
    exact List.rel_append (h _) (forall₂_windowBlocks fun i => h i.castSucc)

/-- Windows with levels of four pieces each have four pieces each. -/
theorem sum_pieceCount_windowBlocks : ∀ {m : ℕ} {g : Fin m → List Level.Shape},
    (∀ i, ((g i).map pieceCount).sum = 4) → ((windowBlocks g).map pieceCount).sum = 4 * m
  | 0, _, _ => rfl
  | m + 1, g, h => by
    rw [windowBlocks_succ, List.map_append, List.sum_append, h,
      sum_pieceCount_windowBlocks fun i => h i.castSucc]
    omega

/-- The levels of all windows split below the levels of one. -/
theorem exists_windowBlocks_eq_append : ∀ {m : ℕ} {g : Fin m → List Level.Shape},
    (∀ i, ((g i).map pieceCount).sum = 4) → ∀ i : Fin m, ∃ up down,
      windowBlocks g = up ++ g i ++ down ∧ (down.map pieceCount).sum = 4 * i.val
  | 0, _, _, i => i.elim0
  | m + 1, g, h, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨[], windowBlocks fun i : Fin m => g i.castSucc,
        by rw [windowBlocks_succ, List.nil_append],
        sum_pieceCount_windowBlocks fun i => h i.castSucc⟩
    · obtain ⟨up, down, e, hd⟩ :=
        exists_windowBlocks_eq_append (g := fun i : Fin m => g i.castSucc) (fun i => h i.castSucc) j
      exact ⟨g (Fin.last m) ++ up, down, by simp [windowBlocks_succ, e], hd⟩

/-- **The cut below a window** in levels with windows between two runs: the levels below it have
the pieces of the windows below and of the run below, and it has points at the three places of
the bundle. -/
theorem exists_cut_below_window {k : ℕ} (D : ParenthesizedDiagram k) {pre post : List Level.Shape}
    (p : Fin m → Bool × Bool) (b : Fin m → Bool) (t : Fin m → FreeMagma Unit) {a : Fin m → ℕ}
    (hi : ∀ i, a i < (t i).length)
    (hD : D.levels =
      pre ++ (windowBlocks (fun i => windowShapes (p i) (b i) (t i) (a i) (hi i)) ++ post))
    (i : Fin m) :
    ∃ r ≤ (windowBlocks fun i => windowShapes (p i) (b i) (t i) (a i) (hi i)).length,
      ((D.levels.drop (pre.length + r)).map pieceCount).sum =
        4 * i.val + (post.map pieceCount).sum ∧
      ∀ q < 3, ∃ s : D.Strand, s.1 = (pre.length + r, a i + q) := by
  obtain ⟨up, down, e, hdown⟩ := exists_windowBlocks_eq_append
    (g := fun i => windowShapes (p i) (b i) (t i) (a i) (hi i)) (fun _ => rfl) i
  set last := Level.Shape.crossing (b i) (tripleTree (t i) (a i)) (a i)
    (hi := (lt_length_tripleTree (hi i)).1) with hlast
  obtain ⟨init, hinit, hlen⟩ : ∃ init, windowShapes (p i) (b i) (t i) (a i) (hi i) =
      init ++ [last] ∧ init.length = 6 := ⟨_, (List.dropLast_append_getLast
        (l := windowShapes (p i) (b i) (t i) (a i) (hi i)) (by simp [windowShapes])).symm, rfl⟩
  refine ⟨up.length + 7, ?_, ?_, fun q hq => ?_⟩
  · rw [e]
    simp [windowShapes]
  · rw [hD, e, show pre ++ (up ++ windowShapes (p i) (b i) (t i) (a i) (hi i) ++ down ++ post) =
      (pre ++ up ++ windowShapes (p i) (b i) (t i) (a i) (hi i)) ++ (down ++ post) by simp,
      List.drop_left' (by simp [windowShapes]), List.map_append, List.sum_append, hdown]
  · have hsplit : D.levels = (pre ++ up ++ init) ++ last :: (down ++ post) := by
      rw [hD, e, hinit]
      simp
    have hj : pre.length + up.length + 6 < D.levels.length := by
      rw [hsplit]
      simp [hlen]
      omega
    have hget : D.levels[pre.length + up.length + 6] = last := by
      simp only [hsplit]
      rw [List.getElem_append_right (by simp [hlen, Nat.add_assoc])]
      simp [hlen, Nat.add_assoc]
    have hb := D.chained.below_eq hj
    rw [hget, hlast, (Level.Shape.width_crossing _ _ _ (lt_length_tripleTree (hi i)).1).2] at hb
    have h2 := (lt_length_tripleTree (hi i)).2
    have hlt : pre.length + up.length + 7 < D.levels.length := by
      by_contra hle
      rw [Level.Shape.cutWidth_of_le (by omega)] at hb
      omega
    refine ⟨⟨(pre.length + (up.length + 7), a i + q),
      D.mem_cutPoints_iff.2 ⟨(Nat.add_assoc _ _ 7).symm ▸ hlt, ?_⟩⟩, rfl⟩
    show a i + q < Level.Shape.cutWidth D.levels (pre.length + (up.length + 7))
    rw [show pre.length + (up.length + 7) = pre.length + up.length + 6 + 1 by omega, ← hb]
    omega

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- A series moved by a permutation of the strands lives on the moved strands. -/
theorem supportedOn_permAut {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ι}
    {x : (CompletedChordAlgebra R ι)ˣ} (hx : SupportedOn R S x.val) (σ : Equiv.Perm ι) :
    SupportedOn R (σ '' S) (permAut R ι σ x).val := by
  classical
  have e : (permAut R ι σ x).val =
      pull R (fun c => if σ.symm c ∈ S then some (σ.symm c) else none) x.val := by
    rw [permAut_apply, val_pullU]
    conv_lhs => rw [← pull_eq_self_of_supportedOn
      (g := fun c => if c ∈ S then some c else none) (fun c d hd => by
        constructor
        · intro h
          split_ifs at h
          exact Option.some_injective _ h
        · rintro rfl
          rw [if_pos hd]) hx, pull_pull]
    rfl
  rw [e]
  refine (supportedOn_pull _ _).mono fun c hc => ?_
  simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at hc
  exact ⟨σ.symm c, hc, σ.apply_symm_apply c⟩

variable {Φ : CompletedChordAlgebra R (Fin 3)} {k : ℕ}

/-- **The series on the edges of levels with windows**: fixed series above and below and one
factor for each window, on the edges through its bundle. -/
theorem exists_left_steps_windowLevels (h : IsAssociator R Φ) (hc : IsComulSquare R Φ)
    (D₀ : ParenthesizedDiagram k) {pre post : List Level.Shape}
    (p : Fin m → Bool × Bool) (t : Fin m → FreeMagma Unit) (a : Fin m → ℕ)
    (hi : ∀ i, a i < (t i).length)
    (hsep : Pairwise fun i j => a i + 3 ≤ a j ∨ a j + 3 ≤ a i) (b₀ : Fin m → Bool)
    (hD₀ : D₀.levels =
      pre ++ (windowBlocks (fun i => windowShapes (p i) (b₀ i) (t i) (a i) (hi i)) ++ post))
    (hNi : ∀ i, 2 * D₀.dead pre.length + a i + 2 < 2 * D₀.maxima) :
    ∃ (A B : CompletedChordAlgebra R (Fin (2 * D₀.maxima)))
      (v : Fin m → Bool → CompletedChordAlgebra R (Fin (2 * D₀.maxima))),
      component (ChordAlgebra.degreePart R _) 0 A = 1 ∧
      component (ChordAlgebra.degreePart R _) 0 B = 1 ∧
      IsComulSquare R A ∧ IsComulSquare R B ∧
      (∀ i x, component (ChordAlgebra.degreePart R _) 0 (v i x) = 1) ∧
      (∀ i x, IsComulSquare R (v i x)) ∧
      (∀ i, component (ChordAlgebra.degreePart R _) 1 (v i true) =
        component (ChordAlgebra.degreePart R _) 1 (v i false)) ∧
      (∀ i x, SupportedOn R (D₀.toTop pre.length '' {c : Fin (2 * D₀.maxima) |
        2 * D₀.dead pre.length + a i ≤ c.val ∧ c.val < 2 * D₀.dead pre.length + a i + 3})
        (v i x)) ∧
      ∀ (c : ℕ → Bool) (b : Fin m → Bool), (withPos D₀ c).levels =
          pre ++ (windowBlocks (fun i => windowShapes (p i) (b i) (t i) (a i) (hi i)) ++ post) →
        (steps h (2 * D₀.maxima) (withPos D₀ c).levels D₀.dirs 0).left.val =
          A * (List.ofFn fun i => v i (b i)).prod * B := by
  set bl := fun b : Fin m → Bool =>
    windowBlocks fun i => windowShapes (p i) (b i) (t i) (a i) (hi i)
  have hblen : ∀ b, (bl b).length = (bl b₀).length := fun b =>
    (forall₂_windowBlocks fun i => forall₂_windowShapes _ _ _ _ _ _).length_eq
  have hbun : ∀ b, ∀ l ∈ bl b, InBundle a l := fun b =>
    inBundle_of_mem_windowBlocks fun i l hl => inBundle_of_mem_windowShapes hl
  replace hD₀ : D₀.levels = pre ++ (bl b₀ ++ post) := hD₀
  set N := 2 * D₀.maxima with hN
  set σ := D₀.toTop pre.length with hσ
  set d₁ := D₀.dead pre.length with hd₁
  obtain ⟨M, hM0, hMg, hMs, hM⟩ := exists_left_steps_windowBlocks h (N := N) (d := d₁)
    p t a hi hsep hNi
  set u : Fin m → Bool → (CompletedChordAlgebra R (Fin N))ˣ := fun i x =>
    permAut R (Fin N) σ (crossingEl R N (2 * d₁ + a i + 1) (!x) * M i *
      crossingEl R N (2 * d₁ + a i + 1) x) with hu
  set τ := D₀.toTop (pre.length + (bl b₀).length) with hτ
  have hfit : ∀ j, (hj : j < D₀.levels.length) →
      2 * deadAt D₀.levels 0 j + D₀.levels[j].above.length ≤ N := fun j hj => by
    have := D₀.chained.fits hj.le
    rwa [Level.Shape.cutWidth_eq hj] at this
  have hdpre : deadAt pre 0 pre.length = d₁ := by
    rw [hd₁, ParenthesizedDiagram.dead, hD₀, deadAt_append pre _ 0 le_rfl]
  have hA := isComulSquare_left_steps h (N := N) (ls := pre) (o := D₀.dirs) (d := 0)
    (fun j hj => by
      have := hfit j (by rw [hD₀]; simp; omega)
      simpa [hD₀, deadAt_append pre _ 0 hj.le, List.getElem_append_left hj] using this) 1
  have hB := isComulSquare_left_steps h (N := N) (ls := post)
    (o := (D₀.dirs.drop pre.length).drop (bl b₀).length) (d := d₁)
    (fun j hj => by
      have := hfit (pre.length + ((bl b₀).length + j)) (by rw [hD₀]; simp; omega)
      simpa [hD₀, deadAt_append_add, hdpre, deadAt_of_inBundle (hbun b₀),
        List.getElem_append_right] using this) τ
  simp only [map_one, MulAut.one_apply] at hA
  have hcr0 : ∀ P x,
      component (ChordAlgebra.degreePart R (Fin N)) 0 (crossingEl R N P x).val = 1 := by
    intro P x
    cases x
    · simp only [crossingEl, Bool.false_eq_true, if_false, rPair, ← map_inv, val_pullU]
      exact component_zero_pull_eq_one R _ (component_zero_inv (component_zero_rMatrix R _ _))
    · simp only [crossingEl, if_true, rPair, val_pullU]
      exact component_zero_pull_eq_one R _ (component_zero_rMatrix R _ _)
  have hperm0 : ∀ y : (CompletedChordAlgebra R (Fin N))ˣ,
      component (ChordAlgebra.degreePart R (Fin N)) 0 y.val = 1 →
      component (ChordAlgebra.degreePart R (Fin N)) 0 (permAut R (Fin N) σ y).val = 1 :=
    fun y hy => by
      rw [permAut_apply, val_pullU]
      exact component_zero_pull_eq_one R _ hy
  have hcrg : ∀ P x, IsComulSquare R (crossingEl R N P x).val := by
    intro P x
    cases x
    · simp only [crossingEl, Bool.false_eq_true, if_false, rPair, ← map_inv, val_pullU]
      exact (isComulSquare_rMatrix_inv _ _).pull _
    · simp only [crossingEl, if_true, rPair, val_pullU]
      exact (isComulSquare_rMatrix _ _).pull _
  refine ⟨(steps h N pre D₀.dirs 0).left.val,
    (permAut R (Fin N) τ
      (steps h N post ((D₀.dirs.drop pre.length).drop (bl b₀).length) d₁).left).val,
    fun i x => (u i x).val, hA.1, hB.1, hA.2 hc, hB.2 hc, fun i x => ?_,
    fun i x => ?_, fun i => ?_, fun i x => ?_,
    fun c b (hlev : (withPos D₀ c).levels = pre ++ (bl b ++ post)) => ?_⟩
  · refine hperm0 _ ?_
    rw [Units.val_mul, Units.val_mul, component_zero_mul, component_zero_mul, hcr0, hcr0, hM0,
      one_mul, one_mul]
  · simp only [hu, permAut_apply, val_pullU]
    refine IsComulSquare.pull ?_ _
    rw [Units.val_mul, Units.val_mul]
    exact ((hcrg _ _).mul (hMg i hc)).mul (hcrg _ _)
  · set q := permAut R (Fin N) σ (crossingEl R N (2 * d₁ + a i + 1) true)
    have hq := hperm0 _ (hcr0 (2 * d₁ + a i + 1) true)
    have e1 : u i true = q⁻¹ * permAut R (Fin N) σ (M i) * q := by
      simp only [hu, q, map_mul, crossingEl_not, map_inv]
    have e2 : u i false = (q⁻¹)⁻¹ * permAut R (Fin N) σ (M i) * q⁻¹ := by
      simp only [hu, q, map_mul, inv_inv, Bool.not_false,
        show crossingEl R N (2 * d₁ + a i + 1) false =
          (crossingEl R N (2 * d₁ + a i + 1) true)⁻¹ from crossingEl_not _ true, map_inv]
    show component (ChordAlgebra.degreePart R (Fin N)) 1 (u i true).val =
      component (ChordAlgebra.degreePart R (Fin N)) 1 (u i false).val
    rw [e1, e2, component_one_crossings hq (hperm0 _ (hM0 i)),
      component_one_crossings (component_zero_inv hq) (hperm0 _ (hM0 i))]
  · refine supportedOn_permAut ?_ σ
    rw [Units.val_mul, Units.val_mul]
    exact ((supportedOn_crossingEl _ _).mul (hMs i)).mul (supportedOn_crossingEl _ _)
  · have hσ' : prefixPerm N pre D₀.dirs 0 pre.length = σ := by
      rw [hσ, ParenthesizedDiagram.toTop, hD₀, prefixPerm_append _ pre _ _ _ le_rfl]
    have hτ' : σ * prefixPerm N (bl b) (D₀.dirs.drop pre.length) d₁ (bl b₀).length = τ := by
      have e := prefixPerm_mapIdx_withPos N D₀.levels c D₀.dirs 0
        (pre.length + (bl b₀).length)
      rw [← levels_withPos D₀ c, hlev] at e
      rw [hτ, ParenthesizedDiagram.toTop, ← e, prefixPerm_append_add, hdpre, hσ',
        prefixPerm_append _ (bl b) post _ _ (hblen b).ge]
    have hlift : permAut R (Fin N) σ (steps h N (bl b) (D₀.dirs.drop pre.length) d₁).left =
        (List.ofFn fun i => u i (b i)).prod := by
      have e : (steps h N (bl b) (D₀.dirs.drop pre.length) d₁).left = (List.ofFn fun i =>
          crossingEl R N (2 * d₁ + a i + 1) (!b i) * M i *
            crossingEl R N (2 * d₁ + a i + 1) (b i)).prod := Units.ext <| by
        conv_rhs => rw [← Units.coeHom_apply, map_list_prod, List.map_ofFn]
        exact hM b _
      rw [e, map_list_prod, List.map_ofFn]
      rfl
    have hprod : (List.ofFn fun i => u i (b i)).prod.val =
        (List.ofFn fun i => (u i (b i)).val).prod := by
      rw [← Units.coeHom_apply, map_list_prod, List.map_ofFn]
      rfl
    have e : (steps h N (pre ++ (bl b ++ post)) D₀.dirs 0).left =
        (steps h N pre D₀.dirs 0).left * (List.ofFn fun i => u i (b i)).prod *
          permAut R (Fin N) τ
            (steps h N post ((D₀.dirs.drop pre.length).drop (bl b₀).length) d₁).left := by
      rw [steps_append h N pre (bl b ++ post), steps_append h N (bl b) post, mul_left, mul_left,
        right_steps_eq, hσ', hdpre, deadAt_of_inBundle (hbun b), map_mul, hlift,
        ← MulAut.mul_apply, ← map_mul, right_steps_eq, hblen b, hτ', mul_assoc]
    rw [hlev, e, Units.val_mul, Units.val_mul, hprod]

/-- **Diagrams with windows.**  Closed tangles with one shadow reading windows in all states,
the cores `core i` through the places of the window `i` and no component through two places of
windows, are drawn by diagrams with one self-writhe and one number of maxima on every component,
whose integrals are closures on edges of products of group-like series with one factor for each
window on its three edges, the two states of a window equal in degree one. -/
theorem exists_windowDiagrams (h : IsAssociator R Φ) (hc : IsComulSquare R Φ)
    (T : (Fin m → Bool) → TangleB 0 k) (U V : List (Slab RibbonCat.sig)) (W : Fin m → Window)
    (b₀ : Fin m → Bool) (hW : ∀ b, (T b).IsMorseWord (windowsWord U W V b))
    (hwidth : ∀ b, (T b).width = (T b₀).width)
    (hproj : ∀ b c t, proj ((T b).circle c t) = proj ((T b₀).circle c t))
    (core : Fin m → Fin 3 → Fin k)
    (hcore : Function.Injective fun x : Fin m × Fin 3 => core x.1 x.2)
    (hsep : Pairwise fun i j => (W i).left.length + 3 ≤ (W j).left.length ∨
      (W j).left.length + 3 ≤ (W i).left.length)
    (hpt : ∀ i q, ∃ ζ l, 0 < ζ ∧ ζ < (T b₀).height ∧
      (T b₀).IsLevelWord 0 (T b₀).width ζ l ∧
      (T b₀).IsWordIn 0 (T b₀).width 0 ζ []
        (U ++ ((List.ofFn fun j => (W j).slabs (b₀ j)).take i.val).flatten) ∧
      Kontsevich.Plat.IsPointAt (T b₀) ζ (core i q) ((W i).left.length + q.val)) :
    ∃ (D : (Fin m → Bool) → ParenthesizedDiagram k) (sw : Fin k → ℤ) (nm : Fin k → ℕ) (n : ℕ)
      (comp : Fin (2 * n) → Fin k) (o : Fin k → List (Fin (2 * n))) (s : Fin k → Fin (2 * n))
      (E : Fin m → Set (Fin (2 * n))) (A B : CompletedChordAlgebra R (Fin (2 * n)))
      (v : Fin m → Bool → CompletedChordAlgebra R (Fin (2 * n))),
      (∀ b, (D b).Draws (T b)) ∧ (∀ b c, (D b).selfWrithe c = sw c) ∧
      (∀ b c, (D b).numMaxima c = nm c) ∧
      (∀ e c, e ∈ o c ↔ comp e = c) ∧ (∀ c, (o c).Nodup) ∧
      (∀ c, comp (s c) = c) ∧ (∀ c, StrandChord.Plat.isUp (s c) = false) ∧
      (∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f) ∧
      (∀ i, comp '' E i = Set.range (core i)) ∧
      component (ChordAlgebra.degreePart R (Fin (2 * n))) 0 A = 1 ∧
      component (ChordAlgebra.degreePart R (Fin (2 * n))) 0 B = 1 ∧
      IsComulSquare R A ∧ IsComulSquare R B ∧
      (∀ i x, component (ChordAlgebra.degreePart R (Fin (2 * n))) 0 (v i x) = 1) ∧
      (∀ i x, IsComulSquare R (v i x)) ∧
      (∀ i, component (ChordAlgebra.degreePart R (Fin (2 * n))) 1 (v i true) =
        component (ChordAlgebra.degreePart R (Fin (2 * n))) 1 (v i false)) ∧
      (∀ i x, SupportedOn R (E i) (v i x)) ∧
      ∀ b d, ((D b).combinatorialIntegral Φ d : Space R k) =
        ChordAlgebra.closures R comp o (component (ChordAlgebra.degreePart R (Fin (2 * n))) d
          (glue R (fun e => (e, 0)) StrandChord.Plat.isUp
            (A * (List.ofFn fun i => v i (b i)).prod * B))) := by
  set a := fun i => (W i).left.length with ha
  -- the cuts at the ends of the windows
  have hnil : ∀ b, IsPath (S := RibbonCat.sig) [] (windowsWord U W V b) [] := fun b => by
    have := IsMorseWord.isPath (hW b)
    rwa [show (T b).botWord = [] from faceWord_of_no_arcs _ false,
      show (T b).topWord = [] from faceWord_of_no_arcs _ true] at this
  obtain ⟨Y, hUXY, hVY⟩ := isPath_append_iff.1 (hnil b₀)
  obtain ⟨X, hUX, -⟩ := isPath_append_iff.1 hUXY
  have hpath : ∀ b : Fin m → Bool,
      IsPath (S := RibbonCat.sig) X (List.ofFn fun i => (W i).slabs (b i)).flatten Y := fun b => by
    obtain ⟨Y', hUXY', hVY'⟩ := isPath_append_iff.1 (hnil b)
    obtain ⟨X', hUX', hXY'⟩ := isPath_append_iff.1 hUXY'
    obtain rfl := IsPath.tgt_unique hUX' hUX
    obtain rfl : Y' = Y := by
      by_cases hV : V = []
      · subst hV
        exact hVY'.trans hVY.symm
      · exact IsPath.src_unique hV hVY' hVY
    exact hXY'
  -- the levels
  obtain ⟨C, t, hi, M₁, M₂, -, -, -, hM₁, hM₂, hwin⟩ := exists_windowBlocks W hsep hpath
  obtain ⟨Ul, hUl, hUlc⟩ := drawsLevels_leftNormed hUX
  obtain ⟨Vl, hVl, hVlc⟩ := drawsLevels_leftNormed hVY
  set pre := Vl ++ M₁ with hpre
  set post := M₂ ++ Ul with hpost
  set bl := fun b : Fin m → Bool =>
    windowBlocks fun i => windowShapes (W i).inner (b i) (t i) (a i) (hi i) with hbl
  have hblen : ∀ b, (bl b).length = (bl b₀).length := fun b => by
    exact (forall₂_windowBlocks fun i => forall₂_windowShapes _ _ _ _ _ _).length_eq
  have hdraw : ∀ b, DrawsLevels (pre ++ (bl b ++ post)) (windowsWord U W V b).reverse [] [] :=
    fun b => by
      simpa [windowsWord, hpre, hpost, hbl, List.append_assoc] using
        hVl.append ((hwin b).1.append hUl)
  have hchain : ∀ b, LoopExpansion.IsChain 1 (pre ++ (bl b ++ post)) 1 := fun b => by
    have := hVlc.append ((hwin b).2.append hUlc)
    rw [show Kontsevich.leftNormed ([] : List Bool).length = 1 from rfl] at this
    simpa [hpre, hpost, hbl, List.append_assoc] using this
  have hsumpost : (post.map pieceCount).sum = U.length := by
    rw [(hM₂.append hUl).sum_pieceCount]
    simp
  obtain ⟨D₀, hD₀, hT₀⟩ := exists_draws_of_drawsLevels (hW b₀) (hdraw b₀) (hchain b₀)
  -- the states as changes of crossings
  choose c hTc using fun b => exists_draws_withPos hT₀ (hwidth b) (hproj b)
  have hlev : ∀ b, (withPos D₀ (c b)).levels = pre ++ (bl b ++ post) := fun b => by
    refine eq_of_crossingKinds (ls := pre ++ (bl b₀ ++ post)) ?_ ?_ ?_
    · rw [levels_withPos D₀ (c b), hD₀]
      exact forall₂_mapIdx_withPos _ _
    · refine List.rel_append (List.forall₂_same.2 fun l _ => SameShadow.refl l)
        (List.rel_append (forall₂_windowBlocks fun i => forall₂_windowShapes _ _ _ _ _ _)
          (List.forall₂_same.2 fun l _ => SameShadow.refl l))
    · rw [crossingKinds_levels, SkeinStructure.NullType.DrawsLevels.crossingKinds_eq (hdraw b),
        IsWordIn.unique (isMorseWord_slabWord (hTc b)) (hW b)]
  -- the edges
  obtain ⟨p, hp⟩ := exists_strand_of_component D₀
  set N := 2 * D₀.maxima with hN
  set comp := (D₀.isBase_pairBelow p hp).comp with hcompdef
  set σ := D₀.toTop pre.length with hσ
  set d₁ := D₀.dead pre.length with hd₁
  set S : Fin m → Set (Fin N) :=
    fun i => {x | 2 * d₁ + a i ≤ x.val ∧ x.val < 2 * d₁ + a i + 3} with hS
  have hbun : ∀ b, ∀ l ∈ bl b, InBundle a l := fun b =>
    inBundle_of_mem_windowBlocks fun i l hl => inBundle_of_mem_windowShapes hl
  choose r hr hrsum hrpt using fun i =>
    exists_cut_below_window D₀ (a := a) (fun i => (W i).inner) b₀ t hi hD₀ i
  have hNi : ∀ i, 2 * d₁ + a i + 2 < N := fun i => by
    obtain ⟨s, hs⟩ := hrpt i 2 (by omega)
    obtain ⟨x, hx, -⟩ := edge_eq_of_append D₀ hD₀ (hbun b₀) (hr i) (s := s) (by rw [hs])
    have := x.isLt
    rw [hx, hs] at this
    show 2 * d₁ + a i + 2 < 2 * D₀.maxima
    omega
  have hedge : ∀ (r : ℕ), r ≤ (bl b₀).length → ∀ (i : Fin m) (s : D₀.Strand),
      s.1.1 = pre.length + r → a i ≤ s.1.2 → s.1.2 < a i + 3 → D₀.edge s ∈ σ '' S i := by
    intro r hr i s hs h1 h2
    obtain ⟨x, hx, he⟩ := edge_eq_of_append D₀ hD₀ (hbun b₀) hr hs
    refine he ▸ Set.mem_image_of_mem σ ?_
    exact (prefixPerm_mem_bundle_iff (a := a) hsep (hbun b₀) _ hNi r i x).2 ⟨by omega, by omega⟩
  -- the three edges of a window and their components
  have hE3 : ∀ i, ∀ e ∈ σ '' S i, ∃ q : Fin 3, comp e = core i q ∧
      ∀ s : D₀.Strand, s.1 = (pre.length + r i, a i + q.val) → D₀.edge s = e := by
    rintro i _ ⟨y, hy, rfl⟩
    set ρ := prefixPerm N (bl b₀) (D₀.dirs.drop pre.length) d₁ (r i) with hρ
    have hx := (prefixPerm_mem_bundle_iff (a := a) hsep (hbun b₀) (D₀.dirs.drop pre.length) hNi
      (r i) i
      (ρ.symm y)).1 (by rw [← hρ, Equiv.apply_symm_apply]; exact hy)
    refine ⟨⟨(ρ.symm y).val - (2 * d₁ + a i), by omega⟩, ?_, fun s hs => ?_⟩
    swap
    · obtain ⟨x, hxv, he⟩ := edge_eq_of_append D₀ hD₀ (hbun b₀) (hr i) (s := s) (by rw [hs])
      rw [hs] at hxv
      obtain rfl : x = ρ.symm y := Fin.ext (by simp only at hxv ⊢; omega)
      rw [he]
      exact congrArg σ (ρ.apply_symm_apply y)
    obtain ⟨s, hs⟩ := hrpt i ((ρ.symm y).val - (2 * d₁ + a i)) (by omega)
    obtain ⟨x, hxv, he⟩ := edge_eq_of_append D₀ hD₀ (hbun b₀) (hr i) (s := s) (by rw [hs])
    rw [hs] at hxv
    obtain rfl : x = ρ.symm y := Fin.ext (by simp only at hxv ⊢; omega)
    have he' : D₀.edge s = σ y := he.trans (congrArg σ (ρ.apply_symm_apply y))
    obtain ⟨ζ, l, hζ0, hζ1, hl, hlo, hcp⟩ :=
      hpt i ⟨(ρ.symm y).val - (2 * d₁ + a i), by omega⟩
    rw [← he', hcompdef, D₀.comp_edge p hp]
    refine componentOf_eq_of_isPointAt hT₀ hs ?_ hζ0 hζ1 hl hlo hcp
    rw [hrsum, hsumpost, List.length_append, List.length_flatten, List.map_take, List.map_ofFn,
      show ((List.length ∘ fun j => (W j).slabs (b₀ j)) : Fin m → ℕ) = fun _ => 4 from
        funext fun j => rfl,
      List.ofFn_const, List.take_replicate, List.sum_replicate, smul_eq_mul,
      Nat.min_eq_left i.isLt.le]
    omega
  have hE : ∀ i j, ∀ e ∈ σ '' S i, ∀ f ∈ σ '' S j, comp e = comp f → i = j ∧ e = f := by
    intro i j e he f hf hef
    obtain ⟨q, hq, hqe⟩ := hE3 i e he
    obtain ⟨q', hq', hqf⟩ := hE3 j f hf
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (@hcore (i, q) (j, q') (hq.symm.trans (hef.trans hq')))
    obtain ⟨s, hs⟩ := hrpt i q.val q.isLt
    exact ⟨rfl, (hqe s hs).symm.trans (hqf s hs)⟩
  have hrange : ∀ i, comp '' (σ '' S i) = Set.range (core i) := by
    intro i
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨e, he, rfl⟩
      obtain ⟨q, hq, -⟩ := hE3 i e he
      exact ⟨q, hq.symm⟩
    · rintro _ ⟨q, rfl⟩
      obtain ⟨s, hs⟩ := hrpt i q.val q.isLt
      have he : D₀.edge s ∈ σ '' S i :=
        hedge (r i) (hr i) i s (by rw [hs]) (by rw [hs]; exact Nat.le_add_right _ _)
          (by rw [hs]; have := q.isLt; show a i + q.val < a i + 3; omega)
      obtain ⟨q', hq', hqe⟩ := hE3 i _ he
      obtain ⟨s', hs'⟩ := hrpt i q'.val q'.isLt
      have hss := congrArg (fun z : D₀.Strand => z.1.2)
        (D₀.edge_injective_level (by rw [hs, hs']) (hqe s' hs').symm)
      simp only [hs, hs'] at hss
      exact ⟨D₀.edge s, he, hq'.trans (congrArg (core i) (Fin.ext (by omega)))⟩
  -- one writhe
  have hsw : ∀ b c', (withPos D₀ (c b)).selfWrithe c' = D₀.selfWrithe c' := fun b c' => by
    refine selfWrithe_withPos_eq D₀ (c b) (fun j hj pos T' x hx hl hne c'' hboth => ?_) c'
    have hl' : (pre ++ (bl b ++ post))[j]? = some (.crossing (c b j) T' x (hi := hx)) := by
      rw [← hlev b, levels_withPos D₀ (c b), List.getElem?_mapIdx,
        List.getElem?_eq_getElem hj, hl]
      rfl
    have hl₀ : (pre ++ (bl b₀ ++ post))[j]? = some (.crossing pos T' x (hi := hx)) := by
      rw [← hD₀, List.getElem?_eq_getElem hj, hl]
    have key : ¬ some (Level.Shape.crossing (c b j) T' x (hi := hx)) =
        some (Level.Shape.crossing pos T' x (hi := hx)) := fun e =>
      hne (congrArg (fun l => (kindOf l).getD true) (Option.some_injective _ e))
    rcases lt_or_ge j pre.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hl' hl₀
      exact key (hl'.symm.trans hl₀)
    rw [List.getElem?_append_right h1] at hl' hl₀
    rcases lt_or_ge (j - pre.length) (bl b₀).length with h2 | h2
    swap
    · rw [List.getElem?_append_right (by rw [hblen]; exact h2), hblen] at hl'
      rw [List.getElem?_append_right h2] at hl₀
      exact key (hl'.symm.trans hl₀)
    rw [List.getElem?_append_left h2] at hl₀
    obtain ⟨i, hxi⟩ : ∃ i, x = a i ∨ x = a i + 1 := hbun b₀ _ (List.mem_of_getElem? hl₀)
    let s : D₀.Strand := ⟨(j, x), D₀.mem_cutPoints_of_mem_walk hboth.1⟩
    let s' : D₀.Strand := ⟨(j, x + 1), D₀.mem_cutPoints_of_mem_walk hboth.2⟩
    have hjr : j = pre.length + (j - pre.length) := by omega
    have hs := hedge _ h2.le i s hjr (show a i ≤ x by omega) (show x < a i + 3 by omega)
    have hs' := hedge _ h2.le i s' hjr (show a i ≤ x + 1 by omega) (show x + 1 < a i + 3 by omega)
    have heq := (hE i i _ hs _ hs' (by
      rw [hcompdef, D₀.comp_edge p hp, D₀.comp_edge p hp, (D₀.componentOf_eq_iff s _).2 hboth.1,
        (D₀.componentOf_eq_iff s' _).2 hboth.2])).2
    have := congrArg (fun z : D₀.Strand => z.1.2)
      (D₀.edge_injective_level (s := s) (s' := s') rfl heq)
    simp [s, s'] at this
  -- the series
  obtain ⟨A, B, v, hA0, hB0, hA, hB, hv0, hv, hv1, hvS, hsteps⟩ :=
    exists_left_steps_windowLevels h hc D₀ (fun i => (W i).inner) t a hi hsep b₀ hD₀ hNi
  refine ⟨fun b => withPos D₀ (c b), D₀.selfWrithe, D₀.numMaxima, D₀.maxima, comp,
    StrandChord.Plat.order D₀.platPerm fun c => D₀.pairBelow (p c),
    fun c' => D₀.platPerm (StrandChord.Plat.odd (D₀.pairBelow (p c'))), fun i => σ '' S i,
    A, B, v, hTc, hsw, fun b c' => numMaxima_withPos D₀ _ c',
    (D₀.isBase_pairBelow p hp).mem_order_iff, (D₀.isBase_pairBelow p hp).nodup_order,
    fun c' => ?_, fun c' => ?_, hE, hrange, hA0, hB0, hA, hB, hv0, hv, hv1, hvS, fun b d => ?_⟩
  · rw [hcompdef, StrandChord.Plat.IsBase.comp_apply]
    exact (D₀.isBase_pairBelow p hp).edgeComp_eq ⟨0, by simp⟩
  · rw [StrandChord.Plat.isUp_apply D₀.platPerm_mod_two, StrandChord.Plat.isUp_odd]
  · rw [combinatorialIntegral_withPos D₀ (c b) h p hp d, hsteps (c b) b (hlev b)]

end SkeinStructure.NullType

end
