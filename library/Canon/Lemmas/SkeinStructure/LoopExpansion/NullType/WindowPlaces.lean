/-
The places of the bundles of windows one above the other.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.ZeroFramedEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowRuns
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowSteps

/-!
# The places of the bundles

The levels of windows move places only inside the bundles, so every bundle keeps its places, and
the chords of the windows are the product of the chords of single windows.  The component through
a place of a cut is the one through that place of any level that cuts the word in the same slabs.

## Main definitions

* `SkeinStructure.NullType.InBundle`: a level of crossings and moves inside the bundles.

## Main results

* `SkeinStructure.NullType.prefixPerm_mem_bundle_iff`: bundles keep their places.
* `SkeinStructure.NullType.exists_left_steps_windowBlocks`: the chords of the windows.
* `SkeinStructure.NullType.componentOf_eq_of_isPointAt`: the component through a place.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct GradedCompletion
open Autonomous.WordCat TangleB
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion

noncomputable section

namespace SkeinStructure.NullType

variable {m : ℕ} {a : Fin m → ℕ}

/-- A level that ends no pair and crosses only neighbours inside one of the bundles at the
places `a`. -/
def InBundle (a : Fin m → ℕ) : Level.Shape → Prop
  | .inl (_, ⟨_, x, _⟩) => ∃ i, x = a i ∨ x = a i + 1
  | .inr (.inr (.inr _)) => True
  | _ => False

/-- The levels of a window are inside its bundle. -/
theorem inBundle_of_mem_windowShapes {p : Bool × Bool} {s : Bool} {t : FreeMagma Unit} {i : Fin m}
    {hi : a i < t.length} {l : Level.Shape} (hl : l ∈ windowShapes p s t (a i) hi) :
    InBundle a l := by
  simp only [windowShapes, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨i, Or.inr rfl⟩, trivial, ⟨i, Or.inl rfl⟩, trivial, ⟨i, Or.inr rfl⟩, trivial,
    ⟨i, Or.inl rfl⟩]

/-- The levels of all windows are inside the bundles. -/
theorem inBundle_of_mem_windowBlocks {g : Fin m → List Level.Shape}
    (hg : ∀ i, ∀ l ∈ g i, InBundle a l) : ∀ l ∈ windowBlocks g, InBundle a l := by
  intro l hl
  simp only [windowBlocks, List.mem_flatten, List.mem_reverse, List.mem_ofFn] at hl
  obtain ⟨_, ⟨i, rfl⟩, hl⟩ := hl
  exact hg i l hl

/-- Levels inside bundles end no pair. -/
theorem InBundle.deadBelow {l : Level.Shape} (h : InBundle a l) (d : ℕ) : l.deadBelow d = d := by
  cases l with
  | crossing pos t i => rfl
  | cap t i => exact h.elim
  | cup t i => exact h.elim
  | move => rfl

/-- No pair ends in a run inside bundles. -/
theorem deadAt_of_inBundle {ls : List Level.Shape} (h : ∀ l ∈ ls, InBundle a l) (d j : ℕ) :
    deadAt ls d j = d := by
  induction ls generalizing d j with
  | nil => rfl
  | cons l ls ih =>
    cases j with
    | zero => rfl
    | succ j =>
      show deadAt ls (l.deadBelow d) j = d
      rw [(h l List.mem_cons_self).deadBelow, ih fun l' hl => h l' (List.mem_cons_of_mem _ hl)]

/-- A level inside bundles keeps the places of every bundle, when the bundles do not overlap. -/
theorem InBundle.stepPerm_mem_iff
    (hsep : Pairwise fun i j => a i + 3 ≤ a j ∨ a j + 3 ≤ a i) {l : Level.Shape}
    (h : InBundle a l) {N d : ℕ} (hN : ∀ i, 2 * d + a i + 2 < N) (t b : List Bool) (i : Fin m)
    (c : Fin N) :
    (2 * d + a i ≤ (l.stepPerm N t b d c).val ∧ (l.stepPerm N t b d c).val < 2 * d + a i + 3) ↔
      (2 * d + a i ≤ c.val ∧ c.val < 2 * d + a i + 3) := by
  cases l with
  | @crossing pos T x hx =>
    obtain ⟨j, hj⟩ := (h : ∃ j, x = a j ∨ x = a j + 1)
    simp only [stepPerm]
    have := hN j
    rw [sw_apply (by omega)]
    rcases eq_or_ne i j with rfl | hne
    · split_ifs <;> omega
    · rcases hsep hne with h' | h' <;> split_ifs <;> omega
  | cap t i => exact (show False from h).elim
  | cup t i => exact (show False from h).elim
  | move => exact Iff.rfl

/-- **Bundles keep their places** through any levels inside them. -/
theorem prefixPerm_mem_bundle_iff (hsep : Pairwise fun i j => a i + 3 ≤ a j ∨ a j + 3 ≤ a i)
    {N : ℕ} : ∀ {ls : List Level.Shape}, (∀ l ∈ ls, InBundle a l) → ∀ (o : List (List Bool))
      {d : ℕ}, (∀ i, 2 * d + a i + 2 < N) → ∀ (j : ℕ) (i : Fin m) (c : Fin N),
    (2 * d + a i ≤ (prefixPerm N ls o d j c).val ∧
        (prefixPerm N ls o d j c).val < 2 * d + a i + 3) ↔
      (2 * d + a i ≤ c.val ∧ c.val < 2 * d + a i + 3)
  | [], _, _, _, _, _, _, _ => Iff.rfl
  | l :: ls, h, o, d, hN, 0, _, _ => by rw [prefixPerm_zero]; exact Iff.rfl
  | l :: ls, h, o, d, hN, j + 1, i, c => by
    rw [show prefixPerm N (l :: ls) o d (j + 1) = l.stepPerm N o.headI o.tail.headI d *
      prefixPerm N ls o.tail (l.deadBelow d) j from rfl, Equiv.Perm.mul_apply]
    rw [(h l List.mem_cons_self).stepPerm_mem_iff hsep hN,
      (h l List.mem_cons_self).deadBelow]
    exact prefixPerm_mem_bundle_iff hsep (fun l' hl => h l' (List.mem_cons_of_mem _ hl)) _ hN _ _ _

/-- A place outside the bundle of a window stays in the window. -/
theorem right_steps_windowShapes_fix {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) (p : Bool × Bool) (s : Bool)
    (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) {N : ℕ} (o : List (List Bool)) (d : ℕ)
    {c : Fin N} (hc : c.val < 2 * d + i ∨ 2 * d + i + 3 ≤ c.val) :
    (steps h N (windowShapes p s t i hi) o d).right c = c := by
  simp only [windowShapes, steps, stepEl, stepPerm, deadBelow, mul_right, right_inl, right_inr,
    one_mul, mul_one, Equiv.Perm.mul_apply]
  simp only [sw_fix (2 * d + i) (c := c) (by omega) (by omega),
    sw_fix (2 * d + (i + 1)) (c := c) (by omega) (by omega)]

/-- **The chords of the windows** are the product of the chords of single windows, every one on
the places of its bundle, with the outer crossings of opposite kinds about a middle part. -/
theorem exists_left_steps_windowBlocks {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) {N d : ℕ} :
    ∀ {m : ℕ} (p : Fin m → Bool × Bool) (t : Fin m → FreeMagma Unit) (a : Fin m → ℕ)
      (hi : ∀ i, a i < (t i).length),
      (Pairwise fun i j => a i + 3 ≤ a j ∨ a j + 3 ≤ a i) → (∀ i, 2 * d + a i + 2 < N) →
    ∃ M : Fin m → (CompletedChordAlgebra R (Fin N))ˣ,
      (∀ i, component (ChordAlgebra.degreePart R (Fin N)) 0 (M i).val = 1) ∧
      (∀ i, IsComulSquare R Φ → IsComulSquare R (M i).val) ∧
      (∀ i, SupportedOn R {c : Fin N | 2 * d + a i ≤ c.val ∧ c.val < 2 * d + a i + 3}
        (M i).val) ∧
      ∀ (b : Fin m → Bool) (o : List (List Bool)),
        (steps h N (windowBlocks fun i => windowShapes (p i) (b i) (t i) (a i) (hi i))
            o d).left.val =
          (List.ofFn fun i => (crossingEl R N (2 * d + a i + 1) (!b i) * M i *
            crossingEl R N (2 * d + a i + 1) (b i)).val).prod
  | 0, _, _, _, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun _ _ => rfl⟩
  | m + 1, p, t, a, hi, hsep, hN => by
    obtain ⟨M, hM0, hMg, hMs, hM⟩ := exists_left_steps_windowBlocks h
      (fun i : Fin m => p i.castSucc) (fun i => t i.castSucc) (fun i => a i.castSucc)
      (fun i => hi i.castSucc)
      (fun i j hij => hsep fun e => hij (Fin.castSucc_injective _ e)) fun i => hN i.castSucc
    obtain ⟨L, hL0, hLg, hLs, hL⟩ := exists_left_steps_windowShapes h (p (Fin.last m))
      (t (Fin.last m)) (a (Fin.last m)) (hi _) d (hN _)
    refine ⟨Fin.snoc M L, fun i => ?_, fun i => ?_, fun i => ?_, fun b o => ?_⟩
    iterate 3
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
        first | exact hL0 | exact hLg | exact hLs
      · simp only [Fin.snoc_castSucc]
        first | exact hM0 i | exact hMg i | exact hMs i
    set P := 2 * d + a (Fin.last m)
    set top := windowShapes (p (Fin.last m)) (b (Fin.last m)) (t (Fin.last m)) (a (Fin.last m))
      (hi _) with htop
    rw [windowBlocks_succ, steps_append, mul_left, Units.val_mul, ← htop,
      deadAt_of_inBundle (a := a) fun l hl => inBundle_of_mem_windowShapes hl]
    have hsupp : SupportedOn R {c : Fin N | c.val < P ∨ P + 3 ≤ c.val}
        (steps h N (windowBlocks fun i : Fin m => windowShapes (p i.castSucc) (b i.castSucc)
          (t i.castSucc) (a i.castSucc) (hi _)) (o.drop top.length) d).left.val := by
      rw [hM]
      refine supportedOn_list_prod fun X hX => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
      have hS : {c : Fin N | 2 * d + a i.castSucc ≤ c.val ∧ c.val < 2 * d + a i.castSucc + 3} ⊆
          {c : Fin N | c.val < P ∨ P + 3 ≤ c.val} := fun c hc => by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        rcases hsep (ne_of_lt (Fin.castSucc_lt_last i)) with h' | h' <;> omega
      exact (((supportedOn_crossingEl _ _).mul (hMs i)).mul
        (supportedOn_crossingEl _ _)).mono hS
    have hfix : (permAut R (Fin N) (steps h N top o d).right _).val = _ :=
      (val_pullU (R := R) _ _).trans (pull_eq_self_of_supportedOn (fun x c hc => by
        constructor
        · intro e
          rw [← Option.some_injective _ e]
          rw [← Option.some_injective _ e] at hc
          conv_lhs => rw [← (steps h N top o d).right.apply_symm_apply x]
          exact right_steps_windowShapes_fix h _ _ _ _ _ _ _ hc
        · rintro rfl
          exact congrArg some ((Equiv.symm_apply_eq _).2
            (right_steps_windowShapes_fix h _ _ _ _ _ _ _ hc).symm)) hsupp)
    rw [hfix, hL, hM, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine (commute_of_supportedOn_of_disjoint ?_
      (((supportedOn_crossingEl _ _).mul hLs).mul (supportedOn_crossingEl _ _))
      (hM (fun i => b i.castSucc) (o.drop top.length) ▸ hsupp)).eq
    exact Set.disjoint_left.2 fun c h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega

/-- **The component through a place.** A place of a cut of a drawn diagram lies on the component
through the same place of any level of the tangle below which the word reads as many slabs. -/
theorem componentOf_eq_of_isPointAt {k : ℕ} {D : ParenthesizedDiagram k} {T : TangleB 0 k}
    (hT : D.Draws T) {j i : ℕ} {s : D.Strand} (hs : s.1 = (j, i))
    {w : List (Slab RibbonCat.sig)}
    (hw : w.length = ((D.levels.drop j).map pieceCount).sum) {ζ : ℝ} {l : List Bool} {c : Fin k}
    (hζ0 : 0 < ζ) (hζ1 : ζ < T.height) (hl : T.IsLevelWord 0 T.width ζ l)
    (hlo : T.IsWordIn 0 T.width 0 ζ [] w) (hc : Kontsevich.Plat.IsPointAt T ζ c i) :
    D.componentOf s = c := by
  have hwalk : (j, i) ∈ D.walk (D.componentOf s) := hs ▸ (D.componentOf_eq_iff s _).1 rfl
  obtain ⟨η, w', v', l', hη0, hη1, hl', hlo', hhi', hlen, hu, -⟩ := exists_cut_of_draws hT hwalk
  have hMorse := isMorseWord_slabWord hT
  obtain ⟨w₁, v, he, hw₁, hhi⟩ := IsWordIn.exists_split hMorse hζ0.le hζ1.le hl
    fun _ hm => absurd hm List.not_mem_nil
  obtain rfl := hw₁.unique hlo
  have hplain := hlo'.append hη0.le hη1.le hhi'
  obtain ⟨rfl, rfl⟩ : w' = w₁ ∧ v' = v :=
    List.append_inj ((hplain.unique hMorse).trans he) (hlen.trans hw.symm)
  have hnil : T.IsLevelWord 0 T.width 0 [] := by
    have := IsMorseWord.isLevelWord_botWord hMorse
    rwa [show T.botWord = [] from TangleB.faceWord_of_no_arcs _ false] at this
  obtain rfl : l' = l := IsPath.tgt_unique
    (hlo'.isPath hη0.le le_rfl hη1.le hnil hl') (hlo.isPath hζ0.le le_rfl hζ1.le hnil hl)
  rcases lt_trichotomy η ζ with h | rfl | h
  · exact eq_of_isPointAt_of_isWordIn hη0 h hζ1 hl' hl hlo' hlo hhi hu hc
  · obtain ⟨_, ⟨σ, rfl⟩, hσ, hσn⟩ := hu
    obtain ⟨_, ⟨τ, rfl⟩, hτ, hτn⟩ := hc
    change TangleB.circleHeight T _ σ = η at hσ
    change TangleB.circleHeight T c τ = η at hτ
    have e : Kontsevich.CutWalk.circlePlace T (D.componentOf s) σ =
        Kontsevich.CutWalk.circlePlace T c τ := by
      rw [Kontsevich.CutWalk.circlePlace_eq_ncard_carrier,
        Kontsevich.CutWalk.circlePlace_eq_ncard_carrier, hσ, hτ, hσn, hτn]
    unfold Kontsevich.CutWalk.circlePlace at e
    rw [hσ, hτ] at e
    have hjet := hl.2.eq_of_place_eq (hσ ▸ Kontsevich.CutWalk.jet_mem_levelJets T _ σ)
      (hτ ▸ Kontsevich.CutWalk.jet_mem_levelJets T c τ) e
    exact (T.circle_eq_imp (congrArg Prod.fst hjet)).1
  · exact (eq_of_isPointAt_of_isWordIn hζ0 h hη1 hl hl' hlo hlo' hhi' hc hu).symm

end SkeinStructure.NullType
