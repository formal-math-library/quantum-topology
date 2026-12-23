import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices

/-!
# Replacing one strand of a braid word by parallel strands

In a braid word the strand that starts at a given place at the bottom may be replaced by `c`
parallel strands: each of its crossings becomes the crossing of a bundle of `c` strands. Any
diagram between two bundles slides along the replaced strand.

## Main definitions

* `Canon.SlicedTangle.cableWord`: the word with one strand replaced by a bundle.

## Main results

* `Canon.SlicedTangle.exists_cableWord_natural`: diagrams on the bundle slide along it.
* `Canon.SlicedTangle.cableWord_mem_pure`: a pure braid stays pure.
-/

namespace Canon

universe u v

namespace SlicedTangle

open BraidGroup (left right)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {N M c : ℕ}

/-- The letters `i, …, i + c - 1`, all of sign `o`. -/
def blockWord (i c : ℕ) (h : i + c ≤ M - 1) (o : Bool) : BraidWord M :=
  List.ofFn fun j : Fin c => (⟨i + j, by omega⟩, o)

/-- A letter with the strand at the bottom place `p` replaced by `c` parallel strands. -/
def cableLetter (h : M + 1 = N + c) (p : Fin N) (l : Fin (N - 1) × Bool) : BraidWord M :=
  if _ : (p : ℕ) = l.1 then blockWord l.1 c (by omega) l.2
  else if _ : (p : ℕ) = (l.1 : ℕ) + 1 then (blockWord l.1 c (by omega) l.2).reverse
  else if _ : (p : ℕ) < l.1 then [(⟨l.1 + c - 1, by omega⟩, l.2)]
  else [(⟨l.1, by omega⟩, l.2)]

/-- A word with the strand that starts at the bottom place `p` replaced by `c` parallel
strands. -/
def cableWord (h : M + 1 = N + c) (p : Fin N) : BraidWord N → BraidWord M
  | [] => []
  | l :: w => cableLetter h (BraidGroup.toPerm (BraidGroup.ofWord w) p) l ++ cableWord h p w

theorem cableWord_append (h : M + 1 = N + c) (p : Fin N) (v w : BraidWord N) :
    cableWord h p (v ++ w) =
      cableWord h (BraidGroup.toPerm (BraidGroup.ofWord w) p) v ++ cableWord h p w := by
  induction v with
  | nil => simp [cableWord]
  | cons l v ih =>
    simp [cableWord, ih, List.append_assoc]

theorem cableLetter_one (h : N + 1 = N + 1) (p : Fin N) (l : Fin (N - 1) × Bool) :
    cableLetter h p l = [l] := by
  unfold cableLetter
  split_ifs <;> simp [blockWord, List.ofFn_succ]

/-- Replacing a strand by one strand changes nothing. -/
@[simp]
theorem cableWord_one (h : N + 1 = N + 1) (p : Fin N) :
    ∀ w : BraidWord N, cableWord h p w = w
  | [] => rfl
  | l :: w => by simp [cableWord, cableLetter_one, cableWord_one h p w]

/-- A bundle carried to the right across one strand. -/
theorem braidSlices_blockWord (o : Bool) (b : TangleEnd κ) :
    ∀ (t L R : List (TangleEnd κ)) (h : L.length + t.length ≤ M - 1),
      braidEnds (L ++ (t ++ b :: R)) (blockWord (M := M) L.length t.length h o) =
          L ++ b :: (t ++ R) ∧
        braidSlices (Coupon := Coupon) (L ++ (t ++ b :: R))
            (blockWord (M := M) L.length t.length h o) =
          (braidWord o t [b]).map (Slice.whisker · L R)
  | [], L, R, h => by simp [blockWord, braidEnds, braidSlices, braidWord]
  | a :: t, L, R, h => by
    obtain ⟨h₁, h₂⟩ := braidSlices_blockWord o b t (L ++ [a]) R (by simp at h ⊢; omega)
    have e : blockWord (M := M) L.length (a :: t).length h o =
        (⟨L.length, by simp at h; omega⟩, o) ::
          blockWord (M := M) (L ++ [a]).length t.length (by simp at h ⊢; omega) o := by
      simp [blockWord, List.ofFn_succ, Nat.add_comm, Nat.add_left_comm]
    rw [e]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂
    have hs : L ++ (a :: t ++ b :: R) = L ++ a :: (t ++ b :: R) := rfl
    refine ⟨?_, ?_⟩
    · rw [hs, braidEnds, h₁]
      simpa [swapAt] using swapAt_append_left L (a :: b :: (t ++ R)) 0
    · rw [hs, braidSlices, h₁, h₂]
      have := crossingAt_append_left (Coupon := Coupon) L (a :: b :: (t ++ R)) 0 o
      simp only [Nat.add_zero] at this
      simp [this, crossingAt, braidWord, passRight, Slice.whisker, Function.comp_def]

/-- One strand carried to the right across a bundle. -/
theorem braidSlices_reverse_blockWord (o : Bool) (b : TangleEnd κ) :
    ∀ (t L R : List (TangleEnd κ)) (h : L.length + t.length ≤ M - 1),
      braidEnds (L ++ b :: (t ++ R)) (blockWord (M := M) L.length t.length h o).reverse =
          L ++ (t ++ b :: R) ∧
        braidSlices (Coupon := Coupon) (L ++ b :: (t ++ R))
            (blockWord (M := M) L.length t.length h o).reverse =
          (braidWord o [b] t).map (Slice.whisker · L R)
  | [], L, R, h => by simp [blockWord, braidEnds, braidSlices, braidWord, passRight]
  | a :: t, L, R, h => by
    obtain ⟨h₁, h₂⟩ := braidSlices_reverse_blockWord o b t (L ++ [a]) R
      (by simp at h ⊢; omega)
    have e : (blockWord (M := M) L.length (a :: t).length h o).reverse =
        (blockWord (M := M) (L ++ [a]).length t.length (by simp at h ⊢; omega) o).reverse ++
          [(⟨L.length, by simp at h; omega⟩, o)] := by
      simp [blockWord, List.ofFn_succ, Nat.add_comm, Nat.add_left_comm]
    rw [e, braidEnds_append, braidSlices_append]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂
    have hs : swapAt (L ++ b :: (a :: t ++ R)) L.length = L ++ a :: b :: (t ++ R) := by
      simpa [swapAt] using swapAt_append_left L (b :: a :: (t ++ R)) 0
    have hc := crossingAt_append_left (Coupon := Coupon) L (b :: a :: (t ++ R)) 0 o
    simp only [Nat.add_zero] at hc
    simp only [braidEnds, braidSlices, hs, List.nil_append]
    refine ⟨by simpa using h₁, ?_⟩
    simp only [List.cons_append, h₂]
    simp [hc, crossingAt, braidWord, passRight, Slice.whisker, Function.comp_def]

/-- Diagrams on the bundle slide through a crossing. -/
theorem exists_cableLetter_natural {L R : List (TangleEnd κ)} {a : TangleEnd κ} {p : Fin N}
    (hs : (L ++ a :: R).length = N) (hp : L.length = p) (l : Fin (N - 1) × Bool) :
    ∃ L' R', swapAt (L ++ a :: R) l.1 = L' ++ a :: R' ∧
      L'.length = (Equiv.swap (left l.1) (right l.1) p : ℕ) ∧
      ∀ {M : ℕ} (t : List (TangleEnd κ)) (h : M + 1 = N + t.length),
        braidEnds (L ++ (t ++ R)) (cableLetter h p l) = L' ++ (t ++ R') ∧
        ∀ {M' : ℕ} (t' : List (TangleEnd κ)) (h' : M' + 1 = N + t'.length)
          (v : List (Slice κ Coupon)), IsPath t v t' →
            WordIsotopic (L ++ (t ++ R)) (L' ++ (t' ++ R'))
              (braidSlices (L ++ (t ++ R)) (cableLetter h p l) ++
                v.map (Slice.whisker · L' R'))
              (v.map (Slice.whisker · L R) ++
                braidSlices (L ++ (t' ++ R)) (cableLetter h' p l)) := by
  obtain ⟨⟨i, hi⟩, o⟩ := l
  have hlen : L.length + R.length + 1 = N := by simpa [← add_assoc] using hs
  by_cases h₁ : (p : ℕ) = i
  · obtain ⟨b, R, rfl⟩ : ∃ b R₁, R = b :: R₁ := by
      cases R with
      | nil => simp at hlen; omega
      | cons b R => exact ⟨b, R, rfl⟩
    obtain rfl : i = L.length := by omega
    have hsw : Equiv.swap (left (⟨L.length, hi⟩ : Fin (N - 1))) (right ⟨L.length, hi⟩) p =
        right ⟨L.length, hi⟩ := by
      rw [show p = left ⟨L.length, hi⟩ from Fin.ext (by simpa [left] using h₁),
        Equiv.swap_apply_left]
    refine ⟨L ++ [b], R, ?_, by rw [hsw]; simp [right], fun {M} t h => ?_⟩
    · simpa [swapAt] using swapAt_append_left L (a :: b :: R) 0
    have e₁ : ∀ {M : ℕ} (t : List (TangleEnd κ)) (h : M + 1 = N + t.length),
        cableLetter h p (⟨L.length, hi⟩, o) = blockWord L.length t.length (by omega) o :=
      fun t h => by simp [cableLetter, h₁]
    obtain ⟨g₁, g₂⟩ := braidSlices_blockWord (Coupon := Coupon) (M := M) o b t L R (by omega)
    refine ⟨by simpa [e₁] using g₁, fun {M'} t' h' v hv => ?_⟩
    obtain ⟨-, k₂⟩ := braidSlices_blockWord (Coupon := Coupon) (M := M') o b t' L R (by omega)
    have := (wordIsotopic_braidWord_natural_left o [b] hv).symm.whisker L R
    rw [e₁, e₁, g₂, k₂]
    simpa [Function.comp_def, Slice.whisker_whisker] using this
  by_cases h₂ : (p : ℕ) = i + 1
  · obtain ⟨L, b, rfl⟩ : ∃ L₁ b, L = L₁ ++ [b] := by
      rcases List.eq_nil_or_concat' L with rfl | ⟨L', b, rfl⟩
      · simp at hp; omega
      · exact ⟨L', b, rfl⟩
    obtain rfl : i = L.length := by simp at hp; omega
    have hsw : Equiv.swap (left (⟨L.length, hi⟩ : Fin (N - 1))) (right ⟨L.length, hi⟩) p =
        left ⟨L.length, hi⟩ := by
      rw [show p = right ⟨L.length, hi⟩ from Fin.ext (by simpa [right] using h₂),
        Equiv.swap_apply_right]
    refine ⟨L, b :: R, ?_, by rw [hsw]; simp [left], fun {M} t h => ?_⟩
    · simpa [swapAt] using swapAt_append_left L (b :: a :: R) 0
    have e₁ : ∀ {M : ℕ} (t : List (TangleEnd κ)) (h : M + 1 = N + t.length),
        cableLetter h p (⟨L.length, hi⟩, o) =
          (blockWord L.length t.length (by omega) o).reverse :=
      fun t h => by simp [cableLetter, h₂]
    obtain ⟨g₁, g₂⟩ :=
      braidSlices_reverse_blockWord (Coupon := Coupon) (M := M) o b t L R (by omega)
    refine ⟨by simpa [e₁] using g₁, fun {M'} t' h' v hv => ?_⟩
    obtain ⟨-, k₂⟩ :=
      braidSlices_reverse_blockWord (Coupon := Coupon) (M := M') o b t' L R (by omega)
    have := (wordIsotopic_braidWord_natural_right o [b] hv).symm.whisker L R
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e₁, e₁, g₂, k₂]
    simpa [Function.comp_def, Slice.whisker_whisker] using this
  have hsw : Equiv.swap (left (⟨i, hi⟩ : Fin (N - 1))) (right ⟨i, hi⟩) p = p :=
    Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff, h₁])
      (by simp [right, Fin.ext_iff, h₂])
  by_cases h₃ : (p : ℕ) < i
  · obtain ⟨j, rfl⟩ : ∃ j, i = L.length + 1 + j := ⟨i - L.length - 1, by omega⟩
    refine ⟨L, swapAt R j, ?_, by rw [hsw, hp], fun {M} t h => ?_⟩
    · simpa [swapAt] using swapAt_append_left (L ++ [a]) R j
    have e₁ : ∀ {M : ℕ} (t : List (TangleEnd κ)) (h : M + 1 = N + t.length),
        cableLetter h p (⟨L.length + 1 + j, hi⟩, o) =
          [(⟨(L ++ t).length + j, by simp; omega⟩, o)] := fun t h => by
      simp [cableLetter, h₁, h₂, h₃]; omega
    have g : ∀ t : List (TangleEnd κ),
        swapAt (L ++ (t ++ R)) ((L ++ t).length + j) = L ++ (t ++ swapAt R j) ∧
          crossingAt (Coupon := Coupon) (L ++ (t ++ R)) ((L ++ t).length + j) o =
            (crossingAt R j o).map (Slice.whisker · (L ++ t) []) := fun t => by
      rw [← List.append_assoc, swapAt_append_left, crossingAt_append_left, List.append_assoc]
      exact ⟨rfl, rfl⟩
    refine ⟨by simpa [e₁, braidEnds] using (g t).1, fun {M'} t' h' v hv => ?_⟩
    have := ((wordIsotopic_comm hv (isPath_crossingAt (Coupon := Coupon) R j o) []).symm.whisker L
      []).cast (s' := L ++ (t ++ R)) (t' := L ++ (t' ++ swapAt R j)) (by simp) (by simp)
    simp only [e₁, braidSlices, braidEnds, (g t).2, (g t').2, List.nil_append]
    simpa [Function.comp_def, Slice.whisker_whisker] using this
  · have hiL : i + 1 < L.length := by omega
    refine ⟨swapAt L i, R, ?_, by simp [hsw, hp], fun {M} t h => ?_⟩
    · exact swapAt_append_right L (a :: R) hiL
    have e₁ : ∀ {M : ℕ} (t : List (TangleEnd κ)) (h : M + 1 = N + t.length),
        cableLetter h p (⟨i, hi⟩, o) = [(⟨i, by omega⟩, o)] := fun t h => by
      simp [cableLetter, h₁, h₂, h₃]
    refine ⟨by simpa [e₁, braidEnds] using swapAt_append_right L (t ++ R) hiL,
      fun {M'} t' h' v hv => ?_⟩
    have := ((wordIsotopic_comm (isPath_crossingAt (Coupon := Coupon) L i o) hv []).whisker []
      R).cast (s' := L ++ (t ++ R)) (t' := swapAt L i ++ (t' ++ R)) (by simp) (by simp)
    simp only [e₁, braidSlices, braidEnds, List.nil_append,
      crossingAt_append_right _ _ _ hiL]
    simpa [Function.comp_def, Slice.whisker_whisker] using this

open BraidGroup in
/-- Diagrams on the bundle slide along the whole word. -/
theorem exists_cableWord_natural {L R : List (TangleEnd κ)} {a : TangleEnd κ} {p : Fin N}
    (hs : (L ++ a :: R).length = N) (hp : L.length = p) (w : BraidWord N) :
    ∃ L' R', braidEnds (L ++ a :: R) w = L' ++ a :: R' ∧
      L'.length = (toPerm (ofWord w) p : ℕ) ∧
      ∀ {M : ℕ} (t : List (TangleEnd κ)) (h : M + 1 = N + t.length),
        braidEnds (L ++ (t ++ R)) (cableWord h p w) = L' ++ (t ++ R') ∧
        ∀ {M' : ℕ} (t' : List (TangleEnd κ)) (h' : M' + 1 = N + t'.length)
          (v : List (Slice κ Coupon)), IsPath t v t' →
            WordIsotopic (L ++ (t ++ R)) (L' ++ (t' ++ R'))
              (braidSlices (L ++ (t ++ R)) (cableWord h p w) ++
                v.map (Slice.whisker · L' R'))
              (v.map (Slice.whisker · L R) ++
                braidSlices (L ++ (t' ++ R)) (cableWord h' p w)) := by
  induction w with
  | nil =>
    refine ⟨L, R, rfl, by simp [hp], fun t h => ⟨rfl, fun t' h' v hv => ?_⟩⟩
    simpa [cableWord, braidSlices] using WordIsotopic.refl (hv.whisker L R)
  | cons l w ih =>
    obtain ⟨L₁, R₁, e₁, hp₁, i₁⟩ := ih
    have hs₁ : (L₁ ++ a :: R₁).length = N := by rw [← e₁, length_braidEnds, hs]
    obtain ⟨L₂, R₂, e₂, hp₂, i₂⟩ :=
      exists_cableLetter_natural (Coupon := Coupon) hs₁ hp₁ l
    have hperm : toPerm (ofWord (l :: w)) p =
        Equiv.swap (left l.1) (right l.1) (toPerm (ofWord w) p) := by
      obtain ⟨i, o⟩ := l
      cases o <;> simp
    refine ⟨L₂, R₂, by rw [braidEnds, e₁, e₂], by rw [hperm, hp₂], fun t h => ?_⟩
    obtain ⟨f₁, g₁⟩ := i₁ t h
    obtain ⟨f₂, g₂⟩ := i₂ t h
    refine ⟨by rw [cableWord, braidEnds_append, f₁, f₂], fun t' h' v hv => ?_⟩
    simp only [cableWord, braidSlices_append, f₁, (i₁ t' h').1, List.append_assoc]
    have p₁ := isPath_braidSlices (Coupon := Coupon) (L ++ (t ++ R)) (cableWord h p w)
    rw [f₁] at p₁
    have p₂ := isPath_braidSlices (Coupon := Coupon) (L₁ ++ (t' ++ R₁))
      (cableLetter h' (toPerm (ofWord w) p) l)
    rw [(i₂ t' h').1] at p₂
    have h₁ := (g₂ t' h' v hv).appendLeft p₁
    have h₂ := (g₁ t' h' v hv).appendRight p₂
    simp only [List.append_assoc] at h₁ h₂
    exact h₁.trans h₂

/-- Along a pure word a diagram on the bundle comes back to its place. -/
theorem wordIsotopic_cableWord_of_pure {L R : List (TangleEnd κ)} {a : TangleEnd κ} {p : Fin N}
    (hs : (L ++ a :: R).length = N) (hp : L.length = p) {w : BraidWord N}
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup N) (t : List (TangleEnd κ))
    (h : M + 1 = N + t.length) :
    braidEnds (L ++ (t ++ R)) (cableWord h p w) = L ++ (t ++ R) ∧
      ∀ {M' : ℕ} (t' : List (TangleEnd κ)) (h' : M' + 1 = N + t'.length)
        (v : List (Slice κ Coupon)), IsPath t v t' →
          WordIsotopic (L ++ (t ++ R)) (L ++ (t' ++ R))
            (braidSlices (L ++ (t ++ R)) (cableWord h p w) ++ v.map (Slice.whisker · L R))
            (v.map (Slice.whisker · L R) ++
              braidSlices (L ++ (t' ++ R)) (cableWord h' p w)) := by
  obtain ⟨L', R', e, hL', i⟩ := exists_cableWord_natural (Coupon := Coupon) hs hp w
  rw [braidEnds_of_pure hs hw] at e
  obtain ⟨rfl, e'⟩ := List.append_inj e (by
    rw [hL', MonoidHom.mem_ker.1 hw, hp]
    rfl)
  obtain ⟨-, rfl⟩ := List.cons.inj e'
  exact i t h

/-- A pure word stays pure when a strand is replaced by a bundle. -/
theorem cableWord_mem_pure (h : M + 1 = N + c) (p : Fin N) {w : BraidWord N}
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup N) :
    BraidGroup.ofWord (cableWord h p w) ∈ BraidGroup.pureBraidGroup M := by
  let f : ℕ → TangleEnd ℕ := fun x => (x, false)
  let L := (List.range' 0 p).map f
  let t := (List.range' p c).map f
  let R := (List.range' (p + c) (N - 1 - p)).map f
  have hall : L ++ (t ++ R) = (List.range M).map f := by
    simp only [L, t, R, ← List.map_append, List.range_eq_range']
    rw [List.range'_append_1]
    have e := List.range'_append_1 (s := 0) (m := (p : ℕ)) (n := c + (N - 1 - (p : ℕ)))
    rw [zero_add] at e
    rw [e, show (p : ℕ) + (c + (N - 1 - (p : ℕ))) = M by omega]
  have i := fun (t : List (TangleEnd ℕ)) (h : M + 1 = N + t.length) =>
    (wordIsotopic_cableWord_of_pure (Coupon := fun _ _ => PEmpty.{1}) (L := L) (R := R) (a := f 0)
      (p := p) (by simp [L, R]; omega) (by simp [L]) hw t h).1
  have ht : t.length = c := by simp [t]
  have hends := i t (by rw [ht]; exact h)
  have hc : ∀ (d : ℕ) (_ : d = c) (hd : M + 1 = N + d), cableWord hd p w = cableWord h p w := by
    rintro d rfl hd
    rfl
  rw [hc _ ht] at hends
  rw [hall] at hends
  refine MonoidHom.mem_ker.2 (Equiv.ext fun x => ?_)
  have := getElem?_braidEnds ((List.range M).map f) (by simp) (cableWord h p w) x
  rw [hends] at this
  simpa [f, List.getElem?_map, List.getElem?_range, Fin.ext_iff] using this

/-- The letter undone has the bundle undone. -/
theorem ofWord_cableLetter_inv (h : M + 1 = N + c) (p : Fin N) (i : Fin (N - 1)) (o : Bool) :
    BraidGroup.ofWord (cableLetter h (Equiv.swap (left i) (right i) p) (i, !o)) =
      (BraidGroup.ofWord (cableLetter h p (i, o)))⁻¹ := by
  have inv : ∀ w : BraidWord M, BraidGroup.ofWord (w.map (Prod.map _root_.id (! ·))).reverse =
      (BraidGroup.ofWord w)⁻¹ := fun w => by
    induction w with
    | nil => simp
    | cons l w ih =>
      obtain ⟨j, b⟩ := l
      cases b <;> simp [ih]
  rw [← inv]
  congr 1
  have hb : ∀ (hc : (i : ℕ) + c ≤ M - 1),
      (blockWord i c hc o).map (Prod.map _root_.id (! ·)) = blockWord i c hc !o := fun hc => by
    simp [blockWord, Function.comp_def]
  rcases eq_or_ne p (left i) with rfl | h₁
  · simp [cableLetter, left, right, hb]
  rcases eq_or_ne p (right i) with rfl | h₂
  · simp [cableLetter, left, right, hb]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp only [left, right, ne_eq, Fin.ext_iff] at h₁ h₂
  unfold cableLetter
  split_ifs <;> simp_all

open BraidGroup in
/-- The inverse word has the bundle of the inverse braid. -/
theorem ofWord_cableWord_invRev (h : M + 1 = N + c) (p : Fin N) (w : BraidWord N) :
    ofWord (cableWord h (toPerm (ofWord w) p) (FreeGroup.invRev w)) =
      (ofWord (cableWord h p w))⁻¹ := by
  induction w with
  | nil => simp [cableWord, FreeGroup.invRev]
  | cons l w ih =>
    obtain ⟨i, o⟩ := l
    have hperm : toPerm (ofWord ((i, o) :: w)) p =
        Equiv.swap (left i) (right i) (toPerm (ofWord w) p) := by
      cases o <;> simp
    have hback : toPerm (ofWord [(i, !o)]) (toPerm (ofWord ((i, o) :: w)) p) =
        toPerm (ofWord w) p := by
      rw [hperm]
      cases o <;> simp
    rw [show FreeGroup.invRev ((i, o) :: w) = FreeGroup.invRev w ++ [(i, !o)] by
      simp [FreeGroup.invRev], cableWord_append, hback, ofWord_append, ih]
    simp only [cableWord, ofWord_append, ofWord_nil, map_one, List.append_nil,
      Equiv.Perm.coe_one, id_eq, mul_inv_rev]
    rw [hperm, ofWord_cableLetter_inv]

end SlicedTangle

end Canon
