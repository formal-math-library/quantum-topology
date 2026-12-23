import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.HorizontalLoop
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.LiftSlide

/-!
# Diagrams inside a doubled zigzag

Four strands are joined into a circle: up the third, down the second, up the first and on up the
fourth. Each of them is doubled, and the eight strands are glued into one circle that follows
these four twice. If chords at the caps live over the second and third strand and chords at the
cups over the first and second, then the glued value of a doubled diagram between them depends
only on its own glued circle.

## Main definitions

* `Canon.FiniteType.DoubledZigzag.slidePath`, `doublePath`, `pairStrand`: the two gluings and
  the map of strands.

## Main results

* `Canon.FiniteType.DoubledZigzag.glueCircle_pullStrands_congr`
-/

noncomputable section

namespace Canon.FiniteType.DoubledZigzag

open Gluing FramedChordSpace ChordWord StrandBlocks HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {j : ℕ}

/-- The circle through the four strands. -/
def slidePath : Fin 1 → List (Fin 4 × Bool) :=
  fun _ => [(2, true), (1, false), (0, true), (3, true)]

/-- The circle through the eight strands, twice along that of the four. -/
def doublePath : Fin 1 → List (Fin 8 × Bool) :=
  fun _ => [(4, true), (3, false), (0, true), (6, true), (5, true), (2, false), (1, true),
    (7, true)]

/-- The strand over which each of the eight lies. -/
def pairStrand : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]

theorem isGluing_slidePath : IsGluing slidePath := fun s => by revert s; decide

theorem isGluing_doublePath : IsGluing doublePath := fun s => by revert s; decide

/-- The lifts of a diagram on the four strands glue to those of its reading along the circle,
concentrated on the first strand. -/
theorem glueLifts_collect {α δ : Type*} [DecidableEq α] [Fintype α] [DecidableEq δ] [Fintype δ]
    {n : ℕ} (hn : Fintype.card ((α ⊕ Fin j) ⊕ δ) = n) {u : Fin 8 → List α} {v : Fin 8 → List δ}
    (hu : ∀ b, ∑ c, (u c).count b = 2) (hv : ∀ b, ∑ c, (v c).count b = 2)
    (hus : ∀ c, u c ≠ [] → pairStrand c = 2 ∨ pairStrand c = 1)
    (hvs : ∀ c, v c ≠ [] → pairStrand c = 1 ∨ pairStrand c = 0)
    (w : ChordWord (Skeleton.strands 4) (Fin j)) :
    glueLifts R n doublePath pairStrand u v (ChordWord.ends w.word) =
      glueSign slidePath w.word • glueLifts R n doublePath pairStrand u v
        (((slidePath 0).flatMap (piece w.word)).map fun a => ((0 : Fin 4), a)) := by
  let T : Fin 4 → List (Fin j) → List (Fin 4 × Fin j) := fun s l => l.map fun a => (s, a)
  let W : Fin 4 → List (Fin j) := fun s => w.word (.inr s)
  let F := glueLifts R n doublePath pairStrand u v (β := Fin j)
  have hcomm : ∀ (A D : List (Fin 4 × Fin j)) (s t : Fin 4) (l l' : List (Fin j)), s ≠ t →
      F (A ++ (T s l ++ T t l') ++ D) = F (A ++ (T t l' ++ T s l) ++ D) := fun A D s t l l' h =>
    glueLifts_append_comm (by simp [T]; exact fun _ _ => h)
  have hcount : ∀ b, (W 0).count b + (W 1).count b + (W 2).count b + (W 3).count b = 2 := fun b =>
      by
    rw [← w.count_eq_two b, Fintype.sum_sum_type]
    simp [W, Fin.sum_univ_four]
  have hends : ChordWord.ends w.word = T 0 (W 0) ++ (T 1 (W 1) ++ (T 2 (W 2) ++ T 3 (W 3))) := by
    simp [ChordWord.ends, List.finRange_succ, T, W]
  have hTsnd : ∀ s l, (T s l).map Prod.snd = l := fun s l => by simp [T, Function.comp_def]
  have hcap : F ((T 0 (W 0) ++ T 1 (W 1) ++ T 3 (W 3)) ++ T 2 (W 2)) =
      (-1 : ℤ) ^ (W 2).length •
        F ((T 0 (W 0) ++ T 1 (W 1) ++ T 3 (W 3)) ++ T 1 (W 2).reverse) :=
    glueLifts_cap isGluing_doublePath hn hu hv (by decide) hus ![0, 0, 0, 0, 3, 2, 0, 0]
      (fun c hc => by
        fin_cases c <;> simp [pairStrand] at hc
        · exact ⟨rfl, _, List.IsRotated.refl _⟩
        · exact ⟨rfl, [(1, true), (7, true), (4, true), (3, false), (0, true), (6, true)],
            ⟨4, rfl⟩⟩)
      (by decide) (by decide) _ _ fun b => by
        simp only [List.map_append, hTsnd, List.count_append]; have := hcount b; omega
  have hcup : F (T 1 (W 1 ++ (W 2).reverse) ++ (T 0 (W 0) ++ T 3 (W 3))) =
      (-1 : ℤ) ^ (W 1 ++ (W 2).reverse).length •
        F (T 0 (W 1 ++ (W 2).reverse).reverse ++ (T 0 (W 0) ++ T 3 (W 3))) :=
    glueLifts_cup isGluing_doublePath hn hu hv (by decide) hvs ![0, 0, 1, 0, 0, 0, 0, 0]
      (fun c hc => by
        fin_cases c <;> simp [pairStrand] at hc
        · exact ⟨rfl, [(7, true), (4, true), (3, false), (0, true), (6, true), (5, true)],
            ⟨5, rfl⟩⟩
        · exact ⟨rfl, [(6, true), (5, true), (2, false), (1, true), (7, true), (4, true)],
            ⟨1, rfl⟩⟩)
      (by decide) (by decide) _ _ fun b => by
        simp only [List.map_append, hTsnd, List.count_append, List.count_reverse]
        have := hcount b; omega
  have hjoin : F (T 3 (W 3) ++ (T 0 (W 1 ++ (W 2).reverse).reverse ++ T 0 (W 0))) =
      F ((T 0 (W 1 ++ (W 2).reverse).reverse ++ T 0 (W 0)) ++ T 0 (W 3)) :=
    glueLifts_join ![6, 7, 0, 0, 0, 0, 0, 0] (fun c hc => by
      fin_cases c <;> simp [pairStrand] at hc
      · exact ⟨rfl, Classical.byContradiction fun h => by simpa [pairStrand] using hus _ h,
          Classical.byContradiction fun h => by simpa [pairStrand] using hvs _ h,
          [(5, true), (2, false), (1, true), (7, true), (4, true), (3, false)], ⟨2, rfl⟩⟩
      · exact ⟨rfl, Classical.byContradiction fun h => by simpa [pairStrand] using hus _ h,
          Classical.byContradiction fun h => by simpa [pairStrand] using hvs _ h,
          [(4, true), (3, false), (0, true), (6, true), (5, true), (2, false)], ⟨6, rfl⟩⟩)
      (by decide) (by decide) isGluing_doublePath _ _
  have e1 : F (ChordWord.ends w.word) = F ((T 0 (W 0) ++ T 1 (W 1) ++ T 3 (W 3)) ++ T 2 (W 2)) := by
    rw [hends]
    have h := hcomm (T 0 (W 0) ++ T 1 (W 1)) [] 2 3 (W 2) (W 3) (by decide)
    simpa [List.append_assoc] using h
  have e2 : F ((T 0 (W 0) ++ T 1 (W 1) ++ T 3 (W 3)) ++ T 1 (W 2).reverse) =
      F (T 1 (W 1 ++ (W 2).reverse) ++ (T 0 (W 0) ++ T 3 (W 3))) := by
    have h1 := hcomm (T 0 (W 0) ++ T 1 (W 1)) [] 3 1 (W 3) (W 2).reverse (by decide)
    have h2 := hcomm [] (T 3 (W 3)) 0 1 (W 0) (W 1 ++ (W 2).reverse) (by decide)
    simp only [T, List.map_append, List.append_assoc, List.nil_append, List.append_nil] at h1 h2 ⊢
    rw [h1, h2]
  have e3 : F (T 0 (W 1 ++ (W 2).reverse).reverse ++ (T 0 (W 0) ++ T 3 (W 3))) =
      F (T 3 (W 3) ++ (T 0 (W 1 ++ (W 2).reverse).reverse ++ T 0 (W 0))) := by
    have h := hcomm [] [] 0 3 ((W 1 ++ (W 2).reverse).reverse ++ W 0) (W 3) (by decide)
    simpa [T, List.append_assoc] using h
  have hread : (slidePath 0).flatMap (piece w.word) = W 2 ++ ((W 1).reverse ++ (W 0 ++ W 3)) := by
    simp [slidePath, piece, W]
  show F _ = glueSign slidePath w.word • F _
  rw [e1, hcap, e2, hcup, e3, hjoin, smul_smul, hread,
    show glueSign slidePath w.word = (-1) ^ (W 1).length by simp [glueSign_circle, slidePath, W]]
  refine congrArg₂ (· • ·) ?_ (congrArg F ?_)
  · rw [List.length_append, List.length_reverse, pow_add, mul_left_comm, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, mul_one]
  · simp [T, List.append_assoc]

/-- The glued value of a doubled diagram between chords at the caps and chords at the cups
depends only on its glued circle. -/
theorem glueCircle_pullStrands_congr {u v : List (Fin 8 × Fin 8)}
    (hu : ∀ e ∈ u, e.1 ∈ ({2, 3, 4, 5} : Finset (Fin 8)) ∧ e.2 ∈ ({2, 3, 4, 5} : Finset (Fin 8)))
    (hv : ∀ e ∈ v, e.1 ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ∧ e.2 ∈ ({0, 1, 2, 3} : Finset (Fin 8)))
    (x y : FramedChordSpace R (Skeleton.strands 4) j)
    (h : glue isGluing_slidePath x = glue isGluing_slidePath y) :
    ChordSum.glueCircle isGluing_doublePath (toChordAlgebra (chordWordProd R u) *
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 8)) j (pullStrands pairStrand x) *
        toChordAlgebra (chordWordProd R v)) =
      ChordSum.glueCircle isGluing_doublePath (toChordAlgebra (chordWordProd R u) *
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 8)) j (pullStrands pairStrand y) *
        toChordAlgebra (chordWordProd R v)) := by
  rcases ChordSum.exists_word_of_inside (R := R) hu with h0 | ⟨i, U, hUs, hU⟩
  · simp [h0]
  rcases ChordSum.exists_word_of_inside (R := R) hv with h0 | ⟨k, V, hVs, hV⟩
  · simp [h0]
  rw [hU, hV]
  let Φ : FramedChordSpace R (Skeleton.strands 4) j →ₗ[R]
      FramedChordSpace R Skeleton.circle (i + j + k) :=
    glue isGluing_doublePath ∘ₗ (stack (i := i + j) (j := k)).flip (classOf R k V.word) ∘ₗ
      stack (classOf R i U.word) ∘ₗ pullStrands pairStrand
  have hval : ∀ z, ChordSum.glueCircle isGluing_doublePath
      (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 8)) i (classOf R i U.word) *
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 8)) j (pullStrands pairStrand z) *
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 8)) k (classOf R k V.word)) =
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) (i + j + k) (Φ z) := fun z => by
    refine Eq.trans (congrArg _ ((congrArg (· * _) (DirectSum.of_mul_of _ _)).trans
      (DirectSum.of_mul_of (A := fun n => FramedChordSpace R (Skeleton.strands 8) n) _ _))) ?_
    exact ChordSum.glueCircle_lof _ _
  let c₀ : Fin 1 ↪ Fin 4 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  have key : ∀ z, Φ z = Φ (extendStrands c₀ (closeUpEquiv.symm (glue isGluing_slidePath z))) := by
    intro z
    induction z using FramedChordSpace.induction_on with
    | diagram D =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      let C : ChordWord Skeleton.circle (Fin j) :=
        ⟨fun _ => (slidePath 0).flatMap (piece w.word), fun a => by
          refine Eq.trans ?_ ((count_glueWord isGluing_slidePath w.word a).trans (w.count_eq_two a))
          refine Finset.sum_congr rfl fun c _ => ?_
          rcases c with c | c
          · rw [Subsingleton.elim c 0]; rfl
          · exact c.elim0⟩
      have hΦ : ∀ w' : ChordWord (Skeleton.strands 4) (Fin j), Φ (ofDiagram R (.mk w')) =
          glueLifts R (i + j + k) doublePath pairStrand (fun c => U.word (.inr c))
            (fun c => V.word (.inr c)) (ChordWord.ends w'.word) := fun w' =>
        glue_stack_pullStrands_stack isGluing_doublePath pairStrand U w' V
      rw [glue_ofDiagram_mk, glueClass_circle,
        show (fun _ : Skeleton.circle.Component => (slidePath 0).flatMap (piece w.word)) = C.word
          from rfl, classOf_word_fin, map_zsmul, map_zsmul, map_zsmul,
        closeUpEquiv_symm_ofDiagram, ChordDiagram.cutClass_mk, extendStrands_ofDiagram,
        ChordDiagram.extendStrands_mk, hΦ, hΦ]
      have hu' : ∀ b, ∑ c, (U.word (.inr c)).count b = 2 := fun b => by
        simpa [Fintype.sum_sum_type] using U.count_eq_two b
      have hv' : ∀ b, ∑ c, (V.word (.inr c)).count b = 2 := fun b => by
        simpa [Fintype.sum_sum_type] using V.count_eq_two b
      refine (glueLifts_collect (by simp) hu' hv' (fun c hc => ?_) (fun c hc => ?_) w).trans
        (congrArg (fun L => glueSign slidePath w.word •
          glueLifts R (i + j + k) doublePath pairStrand _ _ L) ?_)
      · exact (by decide : ∀ c, c ∈ ({2, 3, 4, 5} : Finset (Fin 8)) →
          pairStrand c = 2 ∨ pairStrand c = 1) c (hUs c hc)
      · exact (by decide : ∀ c, c ∈ ({0, 1, 2, 3} : Finset (Fin 8)) →
          pairStrand c = 1 ∨ pairStrand c = 0) c (hVs c hc)
      · simp [ChordWord.ends, List.finRange_succ, ChordWord.extendStrands, extendWord,
          ChordWord.cutOpen, C, Function.extend_def, show c₀ 0 = 0 from rfl]
    | zero => simp
    | add a b ha hb => simp only [map_add, ← ha, ← hb]
    | smul r a ha => simp only [map_smul, ← ha]
  rw [hval, hval, key x, key y, h]

end Canon.FiniteType.DoubledZigzag
