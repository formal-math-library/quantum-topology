import Canon.Other.Proofs.Lemmas.Knot.Tangle.PlatClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Serpentine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Serpentines as plats

The arcs and minima of a serpentine are minima side by side under a braid that keeps the downward
ends and turns the upward ends of each block round cyclically. So when a braid word moves the
places of each block cyclically, its closure is the closure of a serpentine bottom tangle of a pure
braid, colour by colour.

## Main definitions

* `Canon.BottomTangleDiagram.blockIndex`, `Canon.BottomTangleDiagram.blockTurn`: the component of
  a pair of a serpentine, and the next pair of the same component.

## Main results

* `Canon.BottomTangleDiagram.exists_serpentine_plat`
* `Canon.BottomTangleDiagram.exists_serpentine_closure`
-/

namespace Canon.BottomTangleDiagram

open SlicedTangle hiding pairEnds
open BraidWord (upEnds wordSlices topColours)

variable {κ : Type} {n k : ℕ}

/-- The component of the pair `p` of a serpentine. -/
def blockIndex (k : Fin n → ℕ) (p : Fin (∑ i, (k i + 1))) : Fin n :=
  ((finSigmaFinEquiv (n := fun i => k i + 1)).symm p).1

/-- The pairs of each block turned round by one. -/
def blockTurn (k : Fin n → ℕ) : Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  (finSigmaFinEquiv (n := fun i => k i + 1)).symm.trans
    ((Equiv.sigmaCongrRight fun i => finRotate (k i + 1)).trans finSigmaFinEquiv)

theorem pairEnds_append {m₁ m₂ m : ℕ} (c₁ : Fin m₁ → κ) (c₂ : Fin m₂ → κ) (c : Fin m → κ)
    (hm : m = m₁ + m₂) (h₁ : ∀ (j : Fin m₁) (p : Fin m), (p : ℕ) = j → c p = c₁ j)
    (h₂ : ∀ (j : Fin m₂) (p : Fin m), (p : ℕ) = m₁ + j → c p = c₂ j) :
    pairEnds c = pairEnds c₁ ++ pairEnds c₂ ∧
      colouredCaps c = (colouredCaps c₂).map (Slice.whisker · (pairEnds c₁) []) ++
        colouredCaps c₁ ∧
      colouredArcs c 0 = colouredArcs c₁ 0 ++
        (colouredArcs c₂ 0).map (Slice.whisker · (pairEnds c₁) []) := by
  induction m₁ generalizing m with
  | zero =>
    obtain rfl : m = m₂ := by omega
    obtain rfl : c = c₂ := funext fun p => h₂ p p (by simp)
    simp [pairEnds, colouredCaps, colouredArcs]
  | succ m₁ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m₁ + m₂, by omega⟩
    obtain ⟨e₁, e₂, e₃⟩ := ih (fun j => c₁ j.succ) (c := fun j => c j.succ) (by omega)
      (fun j p hp => h₁ j.succ p.succ (by simp [hp]))
      (fun j p hp => h₂ j p.succ (by simp [hp]; omega))
    have h0 : c 0 = c₁ 0 := h₁ 0 0 rfl
    refine ⟨by simp [pairEnds, h0, e₁], ?_, ?_⟩
    · simp only [colouredCaps, show Fin.tail c = fun j => c j.succ from rfl,
        show Fin.tail c₁ = fun j => c₁ j.succ from rfl, e₂, h0, pairEnds]
      simp [List.map_map, Function.comp_def, Slice.whisker_whisker]
    · simp only [colouredArcs, Pi.zero_apply, h0, pairEnds]
      rw [show (fun i : Fin m => (0 : ℤ)) = 0 from rfl, e₃]
      simp [List.map_map, Function.comp_def, Slice.whisker_whisker, colouredArc, Pi.zero_def]

/-- The first block of the pairs of a serpentine, and the others. -/
theorem finSigmaFinEquiv_succ (k : Fin (n + 1) → ℕ) :
    (∀ j, ((finSigmaFinEquiv (n := fun i => k i + 1)) ⟨0, j⟩ : ℕ) = j) ∧
      ∀ i j, ((finSigmaFinEquiv (n := fun i => k i + 1)) ⟨Fin.succ i, j⟩ : ℕ) =
        (k 0 + 1) + (finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)) ⟨i, j⟩ := by
  refine ⟨fun j => by simp [finSigmaFinEquiv_apply], fun i j => ?_⟩
  simp only [finSigmaFinEquiv_apply, Fin.val_succ, Fin.sum_univ_succ]
  simp [add_assoc]

/-- The line of a serpentine and its maxima are those of pairs side by side, coloured by their
blocks. -/
theorem serpentineLine_eq : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    serpentineLine c k = pairEnds (c ∘ blockIndex k) ∧
      serpentineCaps c k = colouredCaps (c ∘ blockIndex k)
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, c, k => by
    obtain ⟨hl, hc⟩ := serpentineLine_eq (fun i => c i.succ) fun i => k i.succ
    obtain ⟨e₀, e₁⟩ := finSigmaFinEquiv_succ k
    have g₁ : ∀ (j : Fin (k 0 + 1)) (p : Fin (∑ i, (k i + 1))), (p : ℕ) = j →
        c (blockIndex k p) = c 0 := fun j p hp => by
      obtain rfl : p = (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨0, j⟩ :=
        Fin.ext (by rw [e₀, hp])
      simp [blockIndex]
    have g₂ : ∀ (j : Fin (∑ i : Fin n, (k i.succ + 1))) (p : Fin (∑ i, (k i + 1))),
        (p : ℕ) = k 0 + 1 + j →
        c (blockIndex k p) = c (Fin.succ (blockIndex (fun i => k i.succ) j)) := fun j p hp => by
      obtain ⟨⟨i, l⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)).surjective j
      obtain rfl : p = (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨i.succ, l⟩ :=
        Fin.ext (by rw [e₁, hp])
      simp [blockIndex]
    obtain ⟨a₁, a₂, -⟩ := pairEnds_append (fun _ : Fin (k 0 + 1) => c 0)
      ((fun i : Fin n => c i.succ) ∘ blockIndex fun i => k i.succ) (c ∘ blockIndex k)
      (Fin.sum_univ_succ _) g₁ g₂
    have hb : ∀ m : ℕ, blockCaps (c 0) m = colouredCaps fun _ : Fin m => c 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [blockCaps, colouredCaps, Fin.tail_def, ih]
    rw [serpentineLine, serpentineCaps, hl, hc, hb]
    exact ⟨a₁.symm, a₂.symm⟩

/-- A word that turns every pair over. -/
def turnWord : ∀ m : ℕ, BraidWord (2 * m)
  | 0 => []
  | m + 1 => shiftWord 2 (by omega) (turnWord m) ++ [(⟨0, by omega⟩, true)]

/-- Minima opened upwards, each new one to the left of the others, are minima side by side under
turns. -/
theorem exists_inner (a : κ) : ∀ m : ℕ, ∃ X : List (Slice κ (NoCoupon κ)),
    blockCups a m = X.map (Slice.whisker · [(a, false)] [(a, true)]) ∧
      PlainIsotopic [] (braidEnds (pairEnds fun _ : Fin m => a) (turnWord m))
        X (colouredArcs (fun _ : Fin m => a) 0 ++
          braidSlices (pairEnds fun _ : Fin m => a) (turnWord m)) ∧
      (a, true) :: pairEnds (fun _ : Fin m => a) =
        braidEnds (pairEnds fun _ : Fin m => a) (turnWord m) ++ [(a, true)]
  | 0 => ⟨[], rfl, .refl rfl, rfl⟩
  | m + 1 => by
    obtain ⟨X, hX, hi, hline⟩ := exists_inner a m
    set u : TangleEnd κ := (a, true)
    set d : TangleEnd κ := (a, false)
    set r := pairEnds fun _ : Fin m => a with hr'
    set T := braidEnds r (turnWord m) with hT'
    have hr : r.length = 2 * m := length_pairEnds _
    have hk : ([u, d] : List (TangleEnd κ)).length + 2 * m ≤ 2 * (m + 1) := by simp; omega
    have e₁ := braidEnds_shiftWord (l := [u, d]) (r := []) hr hk (turnWord m)
    have b₁ := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := [u, d]) (r := []) hr hk
      (turnWord m)
    simp only [List.length_cons, List.length_nil, List.append_nil, List.cons_append,
      List.nil_append] at e₁ b₁
    have hp : pairEnds (fun _ : Fin (m + 1) => a) = d :: u :: r := rfl
    have hE : braidEnds (pairEnds fun _ : Fin (m + 1) => a) (turnWord (m + 1)) = u :: d :: T := by
      simp only [turnWord, braidEnds_append, hp, braidEnds, swapAt]
      exact e₁
    have hS : braidSlices (Coupon := NoCoupon κ) (pairEnds fun _ : Fin (m + 1) => a)
        (turnWord (m + 1)) = [⟨[], .crossing d u true, r⟩] ++
          (braidSlices r (turnWord m)).map (Slice.whisker · [u, d] []) := by
      simp only [turnWord, braidSlices_append, hp, braidEnds, swapAt]
      rw [b₁]
      rfl
    refine ⟨X ++ [⟨[], .cup u, T⟩], ?_, ?_, ?_⟩
    · rw [blockCups, hX, List.map_append]
      simp [Slice.whisker, ← hline, u, d, blockEnds, r]
    · have pX : IsPath [] X T := hi.1
      have pA := isPath_colouredArcs (fun _ : Fin m => a) 0
      rw [← hr'] at pA
      have pu : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup u, []⟩] [u, d] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, u, d, TangleEnd.flip]
      have pd : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup d, []⟩] [d, u] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, u, d, TangleEnd.flip]
      have px : IsPath (Coupon := NoCoupon κ) [d, u] [⟨[], .crossing d u true, []⟩] [u, d] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have c₁ := ((wordIsotopic_comm pu pX []).plain).cast (t' := u :: d :: T) rfl (by simp)
      have c₂ := ((PlainIsotopic.refl pu).append (hi.whisker [u, d] [])).cast
        (t' := u :: d :: T) rfl (by simp)
      have t : PlainIsotopic [] [u, d] [⟨[], .cup u, []⟩]
          [⟨[], .cup d, []⟩, ⟨[], .crossing d u true, []⟩] :=
        (Marked.plainIsotopic_cup_turn d true).symm
      have pA' : IsPath [u, d] ((colouredArcs (fun _ : Fin m => a) 0).map
          (Slice.whisker · [u, d] [])) (u :: d :: r) := by
        simpa using pA.whisker [u, d] []
      have pW : IsPath (u :: d :: r) ((braidSlices (Coupon := NoCoupon κ) r (turnWord m)).map
          (Slice.whisker · [u, d] [])) (u :: d :: T) := by
        simpa [hT'] using (isPath_braidSlices r (turnWord m)).whisker [u, d] []
      have c₃ := (t.append (.refl pA')).append (.refl pW)
      have c₄ := ((((wordIsotopic_comm px pA []).symm.appendLeft pd)).cast (t' := u :: d :: r)
        rfl (by simp)).appendRight pW |>.plain
      have harc : colouredArcs (fun _ : Fin (m + 1) => a) 0 = [⟨[], .cup d, []⟩] ++
          (colouredArcs (fun _ : Fin m => a) 0).map (Slice.whisker · [d, u] []) := by
        simp [colouredArcs, colouredArc, d, u, Pi.zero_def]
      refine PlainIsotopic.cast ?_ rfl hE.symm
      rw [hS, harc]
      simp only [List.map_append, List.map_cons, List.map_nil,
        Slice.whisker, List.nil_append, List.append_nil, List.cons_append,
        List.append_assoc] at c₁ c₂ c₃ c₄ ⊢
      simp only [List.map_id'] at c₁
      exact c₁.symm.trans (c₂.trans (c₃.trans c₄.symm))
    · rw [hE, hp, List.cons_append, List.cons_append, ← hline]

/-- The word from minima side by side to one block. -/
def snakeWord (m : ℕ) : BraidWord (2 * (m + 1)) :=
  shiftWord 1 (by omega) (turnWord m) ++ (blockWord 1 (2 * m) (by omega) false).reverse

theorem mixedEnds_succ {m : ℕ} (f g : Fin (m + 1) → κ) :
    mixedEnds f g = (f 0, false) :: (g 0, true) :: mixedEnds (Fin.tail f) (Fin.tail g) := by
  simp only [mixedEnds, pairEnds, List.map_cons, if_true, Bool.false_eq_true, if_false]
  refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl ?_)
  rw [show pairEnds (fun i : Fin m => (_root_.id i.succ : Fin (m + 1))) =
      (pairEnds (_root_.id : Fin m → Fin m)).map (Prod.map Fin.succ _root_.id) from
        (map_pairEndsLine Fin.succ _root_.id).symm, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  obtain ⟨j, b⟩ := e
  cases b <;> rfl

theorem braidEnds_snakeWord (m : ℕ) (d c : Fin (m + 1) → κ) :
    braidEnds (mixedEnds d c) (snakeWord m) = mixedEnds d (c ∘ finRotate (m + 1)) := by
  have key : ∀ (m : ℕ) (f g : Fin (m + 1) → κ),
      (f 0, false) :: (braidEnds (mixedEnds (Fin.tail f) (Fin.tail g)) (turnWord m) ++
          [(g 0, true)]) = mixedEnds f (g ∘ finRotate (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro f g
      have : (g ∘ finRotate 1) = g := funext fun i => by simp [Subsingleton.elim _ i]
      rw [this, mixedEnds_succ]
      simp [mixedEnds, pairEnds, turnWord, braidEnds]
    | succ m ih =>
      intro f g
      have hlast : ∀ i : Fin (m + 1), finRotate (m + 1 + 1) i.castSucc = i.succ := fun i =>
        Fin.ext (by simp)
      set R := mixedEnds (Fin.tail (Fin.tail f)) (Fin.tail (Fin.tail g)) with hR'
      have hr : R.length = 2 * m := length_mixedEnds _ _
      have hk : ([(g 1, true), (f 1, false)] : List (TangleEnd κ)).length + 2 * m ≤
          2 * (m + 1) := by simp; omega
      have e₁ := braidEnds_shiftWord (l := [(g 1, true), (f 1, false)]) (r := []) hr hk (turnWord m)
      simp only [List.length_cons, List.length_nil, List.append_nil, List.cons_append,
        List.nil_append] at e₁
      rw [mixedEnds_succ (Fin.tail f) (Fin.tail g)]
      simp only [turnWord, braidEnds_append, braidEnds, swapAt]
      rw [show Fin.tail f 0 = f 1 from rfl, show Fin.tail g 0 = g 1 from rfl, e₁]
      have h := ih (Fin.tail f) (Function.update (Fin.tail g) 0 (g 0))
      rw [show Fin.tail (Function.update (Fin.tail g) 0 (g 0)) = Fin.tail (Fin.tail g) from
        funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _,
        Function.update_self, show Fin.tail f 0 = f 1 from rfl, ← hR'] at h
      have hg : Fin.tail (g ∘ finRotate (m + 1 + 1)) =
          Function.update (Fin.tail g) 0 (g 0) ∘ finRotate (m + 1) := funext fun i => by
        induction i using Fin.lastCases with
        | last => simp [Fin.tail, Fin.succ_last]
        | cast i =>
          have hi : finRotate (m + 1) i.castSucc = i.succ :=
            Fin.ext (by simp)
          show g (finRotate _ i.castSucc.succ) =
            Function.update (Fin.tail g) 0 (g 0) (finRotate _ i.castSucc)
          rw [hi, Fin.succ_castSucc, hlast, Function.update_of_ne (Fin.succ_ne_zero _)]
          rfl
      rw [mixedEnds_succ f, hg, ← h]
      simp [show finRotate (m + 1 + 1) 0 = 1 from by simp]
  set R := mixedEnds (Fin.tail d) (Fin.tail c) with hR'
  have hR : R.length = 2 * m := length_mixedEnds _ _
  obtain ⟨e₁, -⟩ := braidSlices_reverse_blockWord (M := 2 * (m + 1))
    (Coupon := NoCoupon κ) false (c 0, true) R [(d 0, false)] [] (by simp [hR]; omega)
  have hk : ([(d 0, false)] : List (TangleEnd κ)).length + 2 * m ≤ 2 * (m + 1) := by simp; omega
  have e₂ := braidEnds_shiftWord (l := [(d 0, false)]) (r := [(c 0, true)]) hR hk (turnWord m)
  simp only [List.append_nil, List.cons_append, List.nil_append, List.length_singleton,
    hR] at e₁ e₂
  rw [snakeWord, braidEnds_append, mixedEnds_succ, ← hR', e₁, e₂, key]

/-- The arc and the minima of one block are minima side by side under the block's braid. -/
theorem plainIsotopic_blockCups (a : κ) (m : ℕ) :
    PlainIsotopic [] (pairEnds fun _ : Fin (m + 1) => a)
      (colouredArc a 0 ++ blockCups a m)
      (colouredArcs (fun _ : Fin (m + 1) => a) 0 ++
        braidSlices (pairEnds fun _ : Fin (m + 1) => a) (snakeWord m)) := by
  obtain ⟨X, hX, hi, hline⟩ := exists_inner a m
  set u : TangleEnd κ := (a, true)
  set d : TangleEnd κ := (a, false)
  set r := pairEnds fun _ : Fin m => a with hr'
  set T := braidEnds r (turnWord m)
  have hr : r.length = 2 * m := length_pairEnds _
  obtain ⟨e₁, b₁⟩ := braidSlices_reverse_blockWord (M := 2 * (m + 1))
    (Coupon := NoCoupon κ) false u r [d] [] (by simp [hr]; omega)
  have hk : ([d] : List (TangleEnd κ)).length + 2 * m ≤ 2 * (m + 1) := by simp; omega
  have b₂ := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := [d]) (r := [u]) hr hk (turnWord m)
  simp only [List.append_nil, List.cons_append, List.nil_append, List.length_singleton,
    hr] at e₁ b₁ b₂
  have hS : braidSlices (Coupon := NoCoupon κ) (pairEnds fun _ : Fin (m + 1) => a) (snakeWord m) =
      (braidWord false [u] r).map (Slice.whisker · [d] []) ++
        (braidSlices r (turnWord m)).map (Slice.whisker · [d] [u]) := by
    rw [snakeWord, braidSlices_append,
      show pairEnds (fun _ : Fin (m + 1) => a) = d :: u :: r from rfl, b₁, e₁, b₂]
  have pA := isPath_colouredArcs (fun _ : Fin m => a) 0
  rw [← hr'] at pA
  have pd : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup d, []⟩] [d, u] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, u, d, TangleEnd.flip]
  have hT : d :: (T ++ [u]) = pairEnds fun _ : Fin (m + 1) => a :=
    congrArg (d :: ·) hline.symm
  have pW : IsPath (d :: (r ++ [u])) ((braidSlices (Coupon := NoCoupon κ) r (turnWord m)).map
      (Slice.whisker · [d] [u])) (d :: (T ++ [u])) := by
    simpa using (isPath_braidSlices r (turnWord m)).whisker [d] [u]
  have c₁ := ((PlainIsotopic.refl pd).append ((hi.whisker [d] [u]).cast (s' := [d, u])
    (t' := d :: (T ++ [u])) (by simp) (by simp)))
  have c₂ := ((PlainIsotopic.refl pd).append
    (((wordIsotopic_braidWord_natural_right false [u] pA).plain.symm.whisker [d] []).cast
      (s' := [d, u]) (t' := d :: (r ++ [u])) (by simp) (by simp))).append (.refl pW)
  have harc : colouredArcs (fun _ : Fin (m + 1) => a) 0 = [⟨[], .cup d, []⟩] ++
      (colouredArcs (fun _ : Fin m => a) 0).map (Slice.whisker · [d, u] []) := by
    simp [colouredArcs, colouredArc, d, u, Pi.zero_def]
  refine PlainIsotopic.cast ?_ rfl hT
  rw [hS, harc, hX, show colouredArc a 0 = [⟨[], .cup d, []⟩] by simp [colouredArc, d]]
  simp only [List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, braidWord_nil_right, List.nil_append, List.append_nil, List.cons_append,
    List.append_assoc] at c₁ c₂ ⊢
  exact c₁.trans c₂

/-- The arcs and minima of a serpentine are minima side by side under a braid that keeps the
downward ends and turns the upward ones round in each block. -/
theorem exists_serpentine_plat : ∀ {n : ℕ} (k : Fin n → ℕ),
    ∃ U : BraidWord (2 * ∑ i, (k i + 1)),
      (∀ {γ : Type} (d e : Fin (∑ i, (k i + 1)) → γ),
        braidEnds (mixedEnds d e) U = mixedEnds d (e ∘ blockTurn k)) ∧
      ∀ {γ : Type} (c : Fin n → γ), PlainIsotopic [] (serpentineLine c k)
        (colouredArcs c 0 ++ serpentineCups c k)
        (colouredArcs (c ∘ blockIndex k) 0 ++
          braidSlices (pairEnds (c ∘ blockIndex k)) U)
  | 0, _ => ⟨[], fun _ _ => rfl, fun c => .refl rfl⟩
  | n + 1, k => by
    obtain ⟨U', hE', hI'⟩ := exists_serpentine_plat fun i => k i.succ
    obtain ⟨e₀, e₁⟩ := finSigmaFinEquiv_succ k
    have hM : ∑ i, (k i + 1) = k 0 + 1 + (∑ i : Fin n, (k i.succ + 1)) := Fin.sum_univ_succ _
    have h₀ : 0 + 2 * (k 0 + 1) ≤ 2 * ∑ i, (k i + 1) := by omega
    have h₁ : 2 * (k 0 + 1) + 2 * (∑ i : Fin n, (k i.succ + 1)) ≤ 2 * ∑ i, (k i + 1) := by omega
    have gs : ∀ {γ : Type} (f : Fin (∑ i, (k i + 1)) → γ)
        (f₁ : Fin (k 0 + 1) → γ) (f₂ : Fin (∑ i : Fin n, (k i.succ + 1)) → γ),
        (∀ j, f ((finSigmaFinEquiv (n := fun i => k i + 1)) ⟨0, j⟩) = f₁ j) →
        (∀ i j, f ((finSigmaFinEquiv (n := fun i => k i + 1)) ⟨Fin.succ i, j⟩) =
          f₂ ((finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)) ⟨i, j⟩)) →
        pairEnds f = pairEnds f₁ ++ pairEnds f₂ ∧
          colouredArcs f 0 = colouredArcs f₁ 0 ++
            (colouredArcs f₂ 0).map (Slice.whisker · (pairEnds f₁) []) := by
      intro γ f f₁ f₂ hf₁ hf₂
      obtain ⟨a₁, -, a₃⟩ := pairEnds_append f₁ f₂ f hM
        (fun j p hp => by
          obtain rfl : p = (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨0, j⟩ :=
            Fin.ext (by rw [e₀, hp])
          exact hf₁ j)
        (fun j p hp => by
          obtain ⟨⟨i, l⟩, rfl⟩ :=
            (finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)).surjective j
          obtain rfl : p = (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨i.succ, l⟩ :=
            Fin.ext (by rw [e₁, hp])
          exact hf₂ i l)
      exact ⟨a₁, a₃⟩
    refine ⟨shiftWord (2 * (k 0 + 1)) h₁ U' ++ shiftWord 0 h₀ (snakeWord (k 0)),
      fun {γ} d e => ?_, fun {γ} c => ?_⟩
    · have hmix : ∀ {m : ℕ} (d e : Fin m → γ), mixedEnds d e =
          (pairEnds fun p => (d p, e p)).map fun x => (if x.2 then x.1.2 else x.1.1, x.2) := by
        intro m d e
        rw [show (pairEnds fun p => (d p, e p)) = (pairEnds (_root_.id : Fin m → Fin m)).map
          (Prod.map (fun p => (d p, e p)) _root_.id) from
            (map_pairEndsLine (fun p => (d p, e p)) _root_.id).symm,
          List.map_map]
        rfl
      let l := fun j => (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨0, j⟩
      let r : Fin (∑ i : Fin n, (k i.succ + 1)) → Fin (∑ i, (k i + 1)) := fun p =>
        (fun x : (i : Fin n) × Fin (k i.succ + 1) =>
            (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨Fin.succ x.1, x.2⟩)
          ((finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)).symm p)
      have hr : ∀ x, r ((finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)) x) =
          (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨Fin.succ x.1, x.2⟩ := fun x =>
        congrArg (fun x : (i : Fin n) × Fin (k i.succ + 1) =>
          (finSigmaFinEquiv (n := fun i => k i + 1)) ⟨Fin.succ x.1, x.2⟩)
          (Equiv.symm_apply_apply _ x)
      have split : ∀ d e : Fin (∑ i, (k i + 1)) → γ,
          mixedEnds d e = mixedEnds (d ∘ l) (e ∘ l) ++ mixedEnds (d ∘ r) (e ∘ r) := by
        intro d e
        rw [hmix d e, (gs (fun p => (d p, e p)) (fun j => (d (l j), e (l j)))
          (fun j => (d (r j), e (r j))) (fun j => rfl) fun i j => by simp only [hr]).1,
          List.map_append, hmix, hmix]
        rfl
      have t₁ : (e ∘ blockTurn k) ∘ l = (e ∘ l) ∘ finRotate (k 0 + 1) := by
        funext j
        simp [l, blockTurn]
      have t₂ : (e ∘ blockTurn k) ∘ r = (e ∘ r) ∘ blockTurn fun i => k i.succ := by
        funext p
        obtain ⟨⟨i, j⟩, rfl⟩ :=
          (finSigmaFinEquiv (n := fun i => k (Fin.succ i) + 1)).surjective p
        simp only [Function.comp_apply, hr, blockTurn, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.sigmaCongrRight_apply]
      have a₁ := braidEnds_shiftWord (l := []) (r := mixedEnds (d ∘ r) (e ∘ r))
        (length_mixedEnds (d ∘ l) (e ∘ l)) h₀ (snakeWord (k 0))
      have hl : (mixedEnds (d ∘ l) ((e ∘ l) ∘ finRotate (k 0 + 1))).length = 2 * (k 0 + 1) :=
        length_mixedEnds _ _
      have a₂ := braidEnds_shiftWord (n := 2 * ∑ i, (k i + 1))
        (l := mixedEnds (d ∘ l) ((e ∘ l) ∘ finRotate (k 0 + 1))) (r := [])
        (length_mixedEnds (d ∘ r) (e ∘ r)) (by rw [hl]; exact h₁) U'
      simp only [hl, List.nil_append, List.append_nil, List.length_nil] at a₁ a₂
      rw [split d e, braidEnds_append, a₁, braidEnds_snakeWord, a₂, hE', split, t₁, t₂]
    · set a := c 0
      set c' := fun i : Fin n => c i.succ
      set f₁ := fun _ : Fin (k 0 + 1) => a
      obtain ⟨hl, hA⟩ := gs (c ∘ blockIndex k) f₁ (c' ∘ blockIndex fun i => k i.succ)
        (fun j => by simp [blockIndex, f₁, a]) fun i j => by simp [blockIndex, c']
      have hline' := (serpentineLine_eq c' fun i => k i.succ).1
      set R := pairEnds c' with hR
      set B := pairEnds f₁ with hB'
      have hB : B.length = 2 * (k 0 + 1) := length_pairEnds _
      set R' := pairEnds (c' ∘ blockIndex fun i => k i.succ) with hR'
      have hR'' : R'.length = 2 * (∑ i : Fin n, (k i.succ + 1)) := length_pairEnds _
      have a₁ := braidSlices_shiftWord (Coupon := NoCoupon γ) (l := []) (r := R') hB h₀
        (snakeWord (k 0))
      have eB : braidEnds B (snakeWord (k 0)) = B := by
        have := braidEnds_snakeWord (κ := γ) (k 0) f₁ f₁
        rwa [show f₁ ∘ finRotate (k 0 + 1) = f₁ from rfl, mixedEnds_self] at this
      have a₁' := braidEnds_shiftWord (l := []) (r := R') hB h₀ (snakeWord (k 0))
      have a₂ := braidSlices_shiftWord (Coupon := NoCoupon γ) (n := 2 * ∑ i, (k i + 1)) (l := B)
        (r := []) hR'' (by rw [hB]; exact h₁) U'
      simp only [hB, List.nil_append, List.append_nil, List.length_nil] at a₁ a₁' a₂
      rw [eB] at a₁'
      have hU : braidSlices (Coupon := NoCoupon γ) (pairEnds (c ∘ blockIndex k))
          (shiftWord (2 * (k 0 + 1)) h₁ U' ++ shiftWord 0 h₀ (snakeWord (k 0))) =
          (braidSlices B (snakeWord (k 0))).map (Slice.whisker · [] R') ++
            (braidSlices R' U').map (Slice.whisker · B []) := by
        rw [hl, braidSlices_append, a₁, a₁', a₂]
      have pK : IsPath [(a, false), (a, true)] (blockCups a (k 0)) B := isPath_blockCups a (k 0)
      have pA' := isPath_colouredArcs c' 0
      rw [← hR] at pA'
      have pS : IsPath R (serpentineCups c' fun i => k i.succ) R' :=
        hline' ▸ isPath_serpentineCups c' fun i => k i.succ
      have pS' : IsPath (B ++ R) ((serpentineCups c' fun i => k i.succ).map
          (Slice.whisker · B [])) (B ++ R') := by
        simpa using pS.whisker B []
      have pa : IsPath [] (colouredArc a 0) [(a, false), (a, true)] := isPath_colouredArc a 0
      have c₁ := (((wordIsotopic_comm pK pA' []).symm.appendLeft pa).cast (t' := B ++ R) rfl
        (by simp)).appendRight pS' |>.plain
      have hb := plainIsotopic_blockCups a (k 0)
      have hI := ((hI' c').cast rfl (t' := R') hline').whisker B []
      have c₂ := (hb.append ((hI.cast (s' := B) (t' := B ++ R') (by simp) (by simp))))
      have pSn : IsPath B (braidSlices (Coupon := NoCoupon γ) B (snakeWord (k 0))) B := by
        simpa [eB] using isPath_braidSlices (Coupon := NoCoupon γ) B (snakeWord (k 0))
      have pA'' := isPath_colouredArcs (c' ∘ blockIndex fun i => k i.succ) 0
      have pW : IsPath (B ++ R') ((braidSlices (Coupon := NoCoupon γ) R' U').map
          (Slice.whisker · B [])) (B ++ R') := by
        have := hI.2.1
        have hU' : braidEnds R' U' = R' := by
          have := hE' (c' ∘ blockIndex fun i => k i.succ) (c' ∘ blockIndex fun i => k i.succ)
          rwa [show (c' ∘ blockIndex fun i => k i.succ) ∘ blockTurn (fun i => k i.succ) =
            c' ∘ blockIndex fun i => k i.succ from funext fun p => by simp [blockIndex, blockTurn],
            mixedEnds_self] at this
        simpa [hU'] using (isPath_braidSlices (Coupon := NoCoupon γ) R' U').whisker B []
      have c₃ := ((((wordIsotopic_comm pSn pA'' []).symm.cast (s' := B) (t' := B ++ R') (by simp)
        (by simp [R'])).appendLeft (isPath_colouredArcs f₁ 0)).appendRight pW).plain
      refine PlainIsotopic.cast ?_ rfl
        (show B ++ R' = serpentineLine c k by rw [(serpentineLine_eq c k).1, hl])
      rw [hU, hA, show colouredArcs c 0 = colouredArc a 0 ++
        (colouredArcs c' 0).map (Slice.whisker · [(a, false), (a, true)] []) from rfl,
        serpentineCups]
      simp only [List.map_append, Function.comp_def, map_whisker_nil,
        List.nil_append, List.append_nil] at c₁ c₂ c₃ ⊢
      simp only [Slice.whisker, List.nil_append, List.append_nil, List.append_assoc] at c₁ c₂ c₃ ⊢
      exact c₁.trans (c₂.trans c₃.symm)

/-- **Closures of braids that turn the blocks round are closures of serpentines.** If the word
takes the colour of each place to the next place of its block, then its closure is plain isotopic,
colour by colour, to the closure of a serpentine bottom tangle of a pure braid. -/
theorem exists_serpentine_closure {n N : ℕ} (k : Fin n → ℕ) (w : BraidWord (N + 1))
    (hN : N + 1 = ∑ i, (k i + 1))
    (hw : ∀ {γ : Type} (e : Fin (∑ i, (k i + 1)) → γ),
      topColours (e ∘ Fin.cast hN) w = (e ∘ blockTurn k) ∘ Fin.cast hN) :
    ∃ P : BraidWord (2 * ∑ i, (k i + 1)),
      BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _ ∧
      ∀ c : Fin n → κ, let f := (c ∘ blockIndex k) ∘ Fin.cast hN
        PlainIsotopic [] [] (cupsWord (upEnds f) ++
            ((wordSlices f w).map (Slice.whisker · [] (dualEnds (upEnds f))) ++
              capsWord (upEnds f)))
          (colouredArcs c 0 ++ serpentineWord k P c) := by
  obtain ⟨U, hUE, hUI⟩ := exists_serpentine_plat k
  have hbt : blockIndex k ∘ blockTurn k = blockIndex k := funext fun p => by
    simp [blockIndex, blockTurn]
  suffices ∀ (M : ℕ) (hM : N + 1 = M) (b : Fin M → Fin n) (ρ : Equiv.Perm (Fin M))
      (U : BraidWord (2 * M)),
      b ∘ ρ = b →
      (∀ {γ : Type} (e : Fin M → γ), topColours (e ∘ Fin.cast hM) w = (e ∘ ρ) ∘ Fin.cast hM) →
      (∀ {γ : Type} (d e : Fin M → γ), braidEnds (mixedEnds d e) U = mixedEnds d (e ∘ ρ)) →
      ∃ P : BraidWord (2 * M), BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _ ∧
        ∀ (c : Fin n → κ) (S : List (Slice κ (NoCoupon κ))),
          PlainIsotopic [] (pairEnds (c ∘ b)) S
            (colouredArcs (c ∘ b) 0 ++ braidSlices (pairEnds (c ∘ b)) U) →
          let f := (c ∘ b) ∘ Fin.cast hM
          PlainIsotopic [] [] (cupsWord (upEnds f) ++
              ((wordSlices f w).map (Slice.whisker · [] (dualEnds (upEnds f))) ++
                capsWord (upEnds f)))
            (S ++ (braidSlices (pairEnds (c ∘ b)) P ++ colouredCaps (c ∘ b))) by
    obtain ⟨P, hP, hPI⟩ := this _ hN (blockIndex k) (blockTurn k) U hbt hw hUE
    refine ⟨P, hP, fun c => ?_⟩
    obtain ⟨hl, hc⟩ := serpentineLine_eq c k
    have := hPI c _ ((hUI c).cast rfl hl)
    rw [serpentineWord, hl, hc]
    simpa [List.append_assoc] using this
  rintro M rfl b ρ U hb hw hUE
  obtain ⟨g, hgE, hgI⟩ := exists_plat_closure (κ := κ) w
  obtain ⟨V, hV⟩ := BraidGroup.ofWord_surjective (BraidGroup.ofWord U)⁻¹
  have hVU : BraidGroup.ofWord (V ++ U) = BraidGroup.ofWord ([] : BraidWord (2 * (N + 1))) := by
    simp [hV]
  have hVE : ∀ {γ : Type} (d e : Fin (N + 1) → γ),
      braidEnds (mixedEnds d (e ∘ ρ)) V = mixedEnds d e := fun d e => by
    have := braidEnds_congr (length_mixedEnds d e) hVU
    rwa [braidEnds_append, hUE] at this
  refine ⟨g ++ V, mem_pure_of_braidEnds (length_mixedEnds _root_.id _root_.id)
    (mixedEnds_self (_root_.id : Fin (N + 1) → _) ▸ nodup_pairEnds Function.injective_id) ?_,
    fun c S hS => ?_⟩
  · have hρ : ⇑ρ.symm ∘ ⇑ρ = _root_.id := funext ρ.symm_apply_apply
    have h := hVE (_root_.id : Fin (N + 1) → Fin (N + 1)) ⇑ρ.symm
    have h' := hw (⇑ρ.symm : Fin (N + 1) → Fin (N + 1))
    simp only [Fin.cast_refl, Function.comp_id] at h'
    rw [hρ] at h h'
    rw [braidEnds_append, h, hgE, h']
  · have hc : (c ∘ b) ∘ ρ = c ∘ b := by rw [Function.comp_assoc, hb]
    have h' := hw (c ∘ b)
    simp only [Fin.cast_refl, Function.comp_id, hc] at h'
    have hg := hgI (c ∘ b) h'
    have eU : braidEnds (pairEnds (c ∘ b)) U = pairEnds (c ∘ b) := by
      have := hUE (c ∘ b) (c ∘ b)
      rwa [hc, mixedEnds_self] at this
    have eV : braidEnds (pairEnds (c ∘ b)) V = pairEnds (c ∘ b) := by
      have := hVE (c ∘ b) (c ∘ b)
      rwa [hc, mixedEnds_self] at this
    have eg : braidEnds (pairEnds (c ∘ b)) g = pairEnds (c ∘ b) := by
      have := hgE (c ∘ b) (c ∘ b)
      rwa [h', mixedEnds_self] at this
    have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) (length_pairEnds (c ∘ b)) hVU).plain
    simp only [braidSlices_append, eU, eV, braidEnds_append, braidSlices] at i
    have pA := isPath_colouredArcs (c ∘ b) 0
    have pT : IsPath (pairEnds (c ∘ b))
        (braidSlices (pairEnds (c ∘ b)) g ++ colouredCaps (c ∘ b)) [] :=
      IsPath.append (by simpa [eg] using
          isPath_braidSlices (Coupon := NoCoupon κ) (pairEnds (c ∘ b)) g)
        (isPath_colouredCaps _)
    have pV : IsPath (Coupon := NoCoupon κ) (pairEnds (c ∘ b))
        (braidSlices (pairEnds (c ∘ b)) V) (pairEnds (c ∘ b)) := by
      simpa [eV] using isPath_braidSlices (Coupon := NoCoupon κ) (pairEnds (c ∘ b)) V
    have s₁ := (PlainIsotopic.refl pA).append (i.symm.append (.refl pT))
    have s₂ := hS.symm.append ((PlainIsotopic.refl pV).append (.refl pT))
    show PlainIsotopic _ _ (cupsWord (upEnds (c ∘ b)) ++ _) _
    rw [braidSlices_append, eV]
    simp only [Fin.cast_refl, Function.comp_id, List.nil_append, List.append_assoc]
      at s₁ s₂ hg ⊢
    exact hg.trans (s₁.trans s₂)

end Canon.BottomTangleDiagram
