/-
The sides of few crossed edges in a complex that passes the final test.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndParts

/-!
# The sides of few crossed edges

In a complex that passes the final test two crossed edges whose faces close up bound a line and
three bound a vertex of three marks: with them removed the pattern has two sides, told apart by a
colour that changes at them only, and the small one holds one dart of each.

## Main results

* `PatternedComplex.PassesEndTest.exists_parts`, `exists_smallSide`: the two sides.
* `PatternedComplex.PassesEndTest.isLine_of_faces`: two crossed edges bound a line.
* `PatternedComplex.PassesEndTest.exists_tripod`: three bound a vertex of three marks.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {φ₀ : C.BoundaryFlag} {d x : Fin C.size}

namespace PassesEndTest

variable (hP : C.PassesEndTest)
include hP

/-- **Colours of the two sides**: with the edges removed the other edges keep the colour. -/
private theorem exists_sideColour {k : ℕ} (d : Fin (k + 1) → Fin C.size)
    (h₀ : C.kind φ₀.1.1 = .lake) (hd : ∀ i, C.IsLineDart (d i))
    (hK : ∀ i, C.OnSphere φ₀ (d i))
    (hdist : ∀ i j, i ≠ j → d i ≠ d j ∧ d i ≠ C.boundaryMate (d j))
    (hsum : ∑ i, (C.faceClass (d i) + C.faceClass (C.boundaryMate (d i))) = 0)
    {X : List (Fin C.size)}
    (hcut : ∀ y, C.IsCutDart X y ↔ ∃ i, y = d i ∨ y = C.boundaryMate (d i)) :
    ∃ t : Fin C.size → ZMod 2, (∀ z, t (C.turn z) = t z) ∧
      (∀ y, C.OnSphere φ₀ y → C.IsLineDart y → ¬ C.IsCutDart X y →
        t y = t (C.boundaryMate y)) ∧
      ∀ i, t (C.boundaryMate (d i)) = t (d i) + 1 := by
  classical
  let w : Fin C.size → ZMod 2 :=
    ∑ i, (Pi.single (d i) 1 + Pi.single (C.boundaryMate (d i)) 1)
  have hw : w ∈ C.slitSubmodule := by
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    rw [← Submodule.mkQ_apply, map_sum, ← hsum]
    exact Finset.sum_congr rfl fun i _ => map_add _ _ _
  have hmate : ∀ z, w (C.boundaryMate z) = w z := fun z => by
    have hiff : ∀ y, C.boundaryMate z = y ↔ z = C.boundaryMate y := fun y =>
      ⟨fun h => by rw [← h, boundaryMate_boundaryMate], fun h => by
        rw [h, boundaryMate_boundaryMate]⟩
    simp only [w, Finset.sum_apply, Pi.add_apply, Pi.single_apply, hiff, boundaryMate_boundaryMate]
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  obtain ⟨t, ht, htw⟩ := exists_turnPotential (hP.sphere φ₀ h₀) hmate hw
  have hkeep : ∀ y, C.OnSphere φ₀ y → C.IsLineDart y → ¬ C.IsCutDart X y →
      t y = t (C.boundaryMate y) := fun y hy hyl hyX => by
    have hw0 : w y = 0 := by
      simp only [w, Finset.sum_apply, Pi.add_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.single_eq_of_ne fun h => hyX ((hcut y).2 ⟨i, Or.inl h⟩),
        Pi.single_eq_of_ne fun h => hyX ((hcut y).2 ⟨i, Or.inr h⟩), add_zero]
    exact CharTwo.add_eq_zero.1 ((htw y hy hyl.1).symm.trans hw0)
  have hflip : ∀ i, t (C.boundaryMate (d i)) = t (d i) + 1 := fun i => by
    have h := htw (d i) (hK i) (hd i).1
    have hw1 : w (d i) = 1 := by
      simp only [w, Finset.sum_apply, Pi.add_apply]
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp [(hdist i j hji.symm).1, (hdist i j hji.symm).2])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [(boundaryMate_ne (hd i).kind_ne).symm]
    rw [hw1] at h
    rw [h]
    generalize t (d i) = a, t (C.boundaryMate (d i)) = b
    revert a b
    decide
  exact ⟨t, ht, hkeep, hflip⟩

/-- **The two sides of a circle through at most three edges** of the pattern: on each side the
darts of the edges removed lie in one part, one dart of each edge. -/
theorem exists_parts {k : ℕ} (hk : k ≤ 2) (d : Fin (k + 1) → Fin C.size)
    (h₀ : C.kind φ₀.1.1 = .lake) (hd : ∀ i, C.IsLineDart (d i))
    (hK : ∀ i, C.OnSphere φ₀ (d i))
    (hdist : ∀ i j, i ≠ j → d i ≠ d j ∧ d i ≠ C.boundaryMate (d j))
    (hsum : ∑ i, (C.faceClass (d i) + C.faceClass (C.boundaryMate (d i))) = 0) :
    ∃ e : Fin (k + 1) → Fin C.size, (∀ i, e i = d i ∨ e i = C.boundaryMate (d i)) ∧ e 0 = d 0 ∧
      ¬ C.lineSetoid (List.ofFn d) (d 0) (C.boundaryMate (d 0)) ∧
      ∀ i, C.lineSetoid (List.ofFn d) (d 0) (e i) ∧
        C.lineSetoid (List.ofFn d) (C.boundaryMate (d 0)) (C.boundaryMate (e i)) := by
  classical
  set X := List.ofFn d with hX
  have hcut : ∀ y, C.IsCutDart X y ↔ ∃ i, y = d i ∨ y = C.boundaryMate (d i) := fun y => by
    simp only [IsCutDart, hX, List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ => ⟨i, hi ▸ h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  obtain ⟨t, ht, hkeep, hflip⟩ := hP.exists_sideColour d h₀ hd hK hdist hsum hcut
  let e : Fin (k + 1) → Fin C.size := fun i =>
    if t (d i) = t (d 0) then d i else C.boundaryMate (d i)
  have he : ∀ i, e i = d i ∨ e i = C.boundaryMate (d i) := fun i => by
    simp only [e]
    split
    exacts [Or.inl rfl, Or.inr rfl]
  have he0 : e 0 = d 0 := if_pos rfl
  have hte : ∀ i, t (e i) = t (d 0) ∧ t (C.boundaryMate (e i)) = t (d 0) + 1 := fun i => by
    have h := hflip i
    by_cases h' : t (d i) = t (d 0)
    · simp only [e, if_pos h']
      exact ⟨h', by rw [h, h']⟩
    · simp only [e, if_neg h', boundaryMate_boundaryMate]
      revert h h'
      generalize t (d i) = a, t (d 0) = b, t (C.boundaryMate (d i)) = c
      revert a b c
      decide
  -- all darts of one colour are in one part
  have hone : ∀ (f : Fin (k + 1) → Fin C.size) (b : ZMod 2),
      (∀ i, f i = d i ∨ f i = C.boundaryMate (d i)) → (∀ i, t (f i) = b) →
      (∀ y, C.IsCutDart X y → t y = b → ∃ i, y = f i) → ∀ i, C.lineSetoid X (f 0) (f i) := by
    intro f b hf htf hall
    have hoth : ∀ i, ∃ j, j ≠ i ∧ C.lineSetoid X (f i) (f j) := fun i => by
      have hfl : C.IsLineDart (f i) ∧ C.OnSphere φ₀ (f i) ∧ C.IsCutDart X (f i) := by
        rcases hf i with h | h <;> rw [h]
        exacts [⟨hd i, hK i, (hcut _).2 ⟨i, Or.inl rfl⟩⟩, ⟨(hd i).boundaryMate,
          onSphere_boundaryMate_iff.2 (hK i), (hcut _).2 ⟨i, Or.inr rfl⟩⟩]
      obtain ⟨y, hy, hyX, hne⟩ := hP.exists_other_cut hfl.1 hfl.2.2
      obtain ⟨j, rfl⟩ := hall y hyX ((eq_of_lineSetoid ht hkeep hfl.2.1 hy).2.trans (htf i))
      exact ⟨j, fun h => hne (congrArg f h), hy⟩
    obtain ⟨l, hl, h0l⟩ := hoth 0
    intro i
    obtain ⟨j, hj, hij⟩ := hoth i
    by_cases hi0 : i = 0
    · exact hi0 ▸ Setoid.refl' _ _
    by_cases hil : i = l
    · exact hil ▸ h0l
    have hj' : j = 0 ∨ j = l := by
      simp only [Fin.ext_iff, ne_eq, Fin.val_zero] at *
      omega
    rcases hj' with rfl | rfl
    exacts [Setoid.symm' _ hij, Setoid.trans' _ h0l (Setoid.symm' _ hij)]
  have hcases : ∀ y, C.IsCutDart X y → ∃ i, y = e i ∨ y = C.boundaryMate (e i) := fun y hy => by
    obtain ⟨i, hi⟩ := (hcut y).1 hy
    refine ⟨i, ?_⟩
    rcases he i with h | h <;> rw [h]
    · exact hi
    · rw [boundaryMate_boundaryMate]
      exact hi.symm
  refine ⟨e, he, he0, fun h => ?_, fun i => ⟨he0 ▸ hone e (t (d 0)) he (fun j => (hte j).1)
    (fun y hy hty => ?_) i, ?_⟩⟩
  · have := (eq_of_lineSetoid ht hkeep (hK 0) h).2
    rw [hflip 0] at this
    simp at this
  · obtain ⟨j, rfl | rfl⟩ := hcases y hy
    · exact ⟨j, rfl⟩
    · rw [(hte j).2] at hty
      simp at hty
  · rw [← he0]
    refine hone (fun j => C.boundaryMate (e j)) (t (d 0) + 1) (fun j => ?_) (fun j => (hte j).2)
      (fun y hy hty => ?_) i
    · rcases he j with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (boundaryMate_boundaryMate _)]
    · obtain ⟨j, rfl | rfl⟩ := hcases y hy
      · rw [(hte j).1] at hty
        simp at hty
      · exact ⟨j, rfl⟩

/-- **A small side** of the edges removed: its part is small and holds one dart of each edge. -/
theorem exists_smallSide {k : ℕ} (hk : k ≤ 2) (d : Fin (k + 1) → Fin C.size)
    (h₀ : C.kind φ₀.1.1 = .lake) (hd : ∀ i, C.IsLineDart (d i))
    (hK : ∀ i, C.OnSphere φ₀ (d i))
    (hdist : ∀ i j, i ≠ j → d i ≠ d j ∧ d i ≠ C.boundaryMate (d j))
    (hsum : ∑ i, (C.faceClass (d i) + C.faceClass (C.boundaryMate (d i))) = 0) :
    ∃ (X : List (Fin C.size)) (f : Fin (k + 1) → Fin C.size),
      (∀ i, f i = d i ∨ f i = C.boundaryMate (d i)) ∧ C.IsSmallPart X (f 0) ∧
        (∀ i, C.lineSetoid X (f 0) (f i)) ∧
          Nat.card {y // C.lineSetoid X (f 0) y ∧ C.IsCutDart X y} ≤ k + 1 := by
  classical
  obtain ⟨e, he, he0, hsep, hjoin⟩ := hP.exists_parts hk d h₀ hd hK hdist hsum
  obtain ⟨b, c, hX⟩ : ∃ b c, (∀ y, y ∈ [d 0, b, c] ↔ y ∈ List.ofFn d) := by
    refine ⟨d (Fin.last k), d ⟨k / 2, by omega⟩, fun y => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn]
    constructor
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi : i = 0 ∨ i = Fin.last k ∨ i = ⟨k / 2, by omega⟩ := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      rcases hi with rfl | rfl | rfl <;> simp
  have hXeq : C.lineSetoid [d 0, b, c] = C.lineSetoid (List.ofFn d) := by
    unfold lineSetoid IsCutDart
    simp only [hX]
  have hcut' : ∀ y, C.IsCutDart [d 0, b, c] y ↔ ∃ i, y = d i ∨ y = C.boundaryMate (d i) :=
    fun y => by
      unfold IsCutDart
      simp only [hX]
      simp only [List.mem_ofFn]
      exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ => ⟨i, hi ▸ h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
  have hpair : ∀ y ∈ [b, c], (C.lineSetoid [d 0, b, c] y (d 0) ∧
        C.lineSetoid [d 0, b, c] (C.boundaryMate y) (C.boundaryMate (d 0))) ∨
      (C.lineSetoid [d 0, b, c] y (C.boundaryMate (d 0)) ∧
        C.lineSetoid [d 0, b, c] (C.boundaryMate y) (d 0)) := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ((hX y).1 (List.mem_cons_of_mem _ hy))
    rw [hXeq]
    obtain ⟨h₁, h₂⟩ := hjoin i
    rcases he i with h | h <;> rw [h] at h₁ h₂
    · exact Or.inl ⟨Setoid.symm' _ h₁, Setoid.symm' _ h₂⟩
    · rw [boundaryMate_boundaryMate] at h₂
      exact Or.inr ⟨Setoid.symm' _ h₂, Setoid.symm' _ h₁⟩
  have hbound : ∀ f : Fin (k + 1) → Fin C.size,
      (∀ i, f i = d i ∨ f i = C.boundaryMate (d i)) →
      (∀ i, ¬ C.lineSetoid [d 0, b, c] (f 0) (C.boundaryMate (f i))) →
      Nat.card {y // C.lineSetoid [d 0, b, c] (f 0) y ∧ C.IsCutDart [d 0, b, c] y} ≤ k + 1 := by
    intro f hf hnot
    refine (Nat.card_le_card_of_surjective
      (α := {i : Fin (k + 1) // C.lineSetoid [d 0, b, c] (f 0) (f i)})
      (fun i => ⟨f i.1, i.2, (hcut' _).2 ⟨i.1, hf i.1⟩⟩) fun y => ?_).trans
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_fin _).le)
    obtain ⟨i, hi⟩ := (hcut' y.1).1 y.2.2
    have hy : y.1 = f i ∨ y.1 = C.boundaryMate (f i) := by
      rcases hf i with h | h <;> rw [h]
      · exact hi
      · rw [boundaryMate_boundaryMate]
        exact hi.symm
    rcases hy with hy | hy
    · exact ⟨⟨i, hy ▸ y.2.1⟩, Subtype.ext hy.symm⟩
    · exact absurd (hy ▸ y.2.1) (hnot i)
  have hsep' : ¬ C.lineSetoid [d 0, b, c] (d 0) (C.boundaryMate (d 0)) := hXeq ▸ hsep
  have hlb : ∀ y, y ∈ [d 0, b, c] → C.IsLineDart y := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ((hX y).1 hy)
    exact hd i
  have hmd : ∀ i, e i = d i ∨ e i = C.boundaryMate (d i) → C.boundaryMate (e i) = d i ∨
      C.boundaryMate (e i) = C.boundaryMate (d i) := fun i h => by
    rcases h with h | h <;> rw [h]
    exacts [Or.inr rfl, Or.inl (boundaryMate_boundaryMate _)]
  rw [← hXeq] at hjoin
  rcases hP.cut (d 0) b c (hd 0) (hlb b (by simp)) (hlb c (by simp)) hsep' hpair with h | h
  · refine ⟨_, e, he, he0 ▸ h, fun i => he0 ▸ (hjoin i).1,
      hbound e he fun i h' => hsep' ?_⟩
    rw [he0] at h'
    exact Setoid.trans' _ h' (Setoid.symm' _ (hjoin i).2)
  · refine ⟨_, fun i => C.boundaryMate (e i), fun i => hmd i (he i), he0.symm ▸ h,
      fun i => he0.symm ▸ (hjoin i).2,
      hbound _ (fun i => hmd i (he i)) fun i h' => hsep' ?_⟩
    rw [boundaryMate_boundaryMate, he0] at h'
    exact Setoid.trans' _ (hjoin i).1 (Setoid.symm' _ h')

/-- **Two crossed edges bound a line.** -/
theorem isLine_of_faces {e : Fin C.size} (hd : C.IsLineDart d) (he : C.IsLineDart e)
    (hdK : C.OnSphere φ₀ d) (heK : C.OnSphere φ₀ e) (h₀ : C.kind φ₀.1.1 = .lake)
    (hde : C.faceClass (C.boundaryMate d) = C.faceClass e)
    (hed : C.faceClass (C.boundaryMate e) = C.faceClass d) :
    C.IsLine d (C.boundaryMate e) := by
  by_cases h1 : e = d
  · exact absurd (hde.trans (congrArg _ h1)) (hP.faceClass_boundaryMate_ne hd)
  by_cases h2 : e = C.boundaryMate d
  · rw [h2, boundaryMate_boundaryMate]
    exact ⟨_, _, .refl d⟩
  have h3 : d ≠ C.boundaryMate e := fun h => h2 (by rw [h, boundaryMate_boundaryMate])
  obtain ⟨X, f, hf, hsmall, hjoin, hcard⟩ := hP.exists_smallSide (k := 1) one_le_two ![d, e] h₀
    (by simp [Fin.forall_fin_two, hd, he]) (by simp [Fin.forall_fin_two, hdK, heK])
    (by simp [Fin.forall_fin_two, Ne.symm h1, h1, h2, h3]) (by
      refine (Fin.sum_univ_two _).trans ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hde, hed, add_comm (C.faceClass e) (C.faceClass d), ZModModule.add_self])
  obtain ⟨hf0, hf1⟩ := Fin.forall_fin_two.1 hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf0 hf1
  have hl : C.IsLineDart (f 0) := by rcases hf0 with h | h <;> rw [h]; exacts [hd, hd.boundaryMate]
  obtain ⟨c, rfl, h⟩ := isLine_of_lineSetoid (B := {f 0}) rfl (fun u hu hne => absurd
    (le_antisymm ((hsmall.card_le hP.closed hl hu).trans hcard)
      (hP.closed.two_le_card (isLineDart_of_lineSetoid hl hu))) hne) (hjoin 1)
  have h' : C.IsLine e d ∨ C.IsLine (C.boundaryMate e) d := by
    rcases hf0 with e0 | e0 <;> rcases hf1 with e1 | e1 <;> rw [e0, e1] at h
    · exact h
    · rw [boundaryMate_boundaryMate] at h
      exact h.symm
    all_goals
      have h'' := h.imp IsLine.reverse IsLine.reverse
      simp only [boundaryMate_boundaryMate] at h''
      first
        | exact h''
        | exact h''.symm
  rcases h' with h | h
  · exact absurd (hde.trans h.faceClass_eq.1) (hP.faceClass_boundaryMate_ne hd)
  · exact h.symm

/-- Three edges with faces in a cycle are no lines of each other. -/
private theorem not_isLine_of_faces {d : Fin 3 → Fin C.size} (hd : ∀ i, C.IsLineDart (d i))
    (hF : ∀ i, C.faceClass (C.boundaryMate (d i)) = C.faceClass (d (i + 1))) :
    ∀ i j, i ≠ j → ∀ u ∈ [d i, C.boundaryMate (d i)],
      ∀ v ∈ [d j, C.boundaryMate (d j)], ¬ C.IsLine u v := by
  have hne : ∀ i, C.faceClass (d (i + 1)) ≠ C.faceClass (d i) := fun i h =>
    hP.faceClass_boundaryMate_ne (hd i) ((hF i).trans h)
  have hnoslide : ∀ i, ¬ C.IsLine (d i) (d (i + 1)) ∧
      ¬ C.IsLine (d i) (C.boundaryMate (d (i + 1))) := fun i => by
    refine ⟨fun h => hne i h.faceClass_eq.1.symm, fun h => hne (i + 2) ?_⟩
    rw [add_assoc i 2 1, show (2 : Fin 3) + 1 = 0 from rfl, add_zero, h.faceClass_eq.1, hF,
      add_assoc i 1 1, show (1 : Fin 3) + 1 = 2 from rfl]
  intro i j hij u hu v hv h
  suffices C.IsLine (d i) (d j) ∨ C.IsLine (d i) (C.boundaryMate (d j)) by
    have hor : j = i + 1 ∨ i = j + 1 := (by decide : ∀ a b : Fin 3, a ≠ b →
      b = a + 1 ∨ a = b + 1) i j hij
    rcases hor with rfl | rfl
    · exact this.elim (hnoslide i).1 (hnoslide i).2
    · rcases this with h | h
      · exact (hnoslide j).1 h.symm
      · refine (hnoslide j).2 ?_
        simpa [boundaryMate_boundaryMate] using h.symm.reverse
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by simpa [boundaryMate_boundaryMate] using h.reverse)
  · exact Or.inl (by simpa [boundaryMate_boundaryMate] using h.reverse)

/-- Round a vertex of three marks the faces are different. -/
private theorem faceClass_injective_of_sectors {B : Fin 3 → Fin C.size}
    (hBsec : ∀ j, C.Sector (B j) (B (j + 1)) ∧ C.IsLineDart (B j)) :
    Function.Injective fun j => C.faceClass (B j) := fun a b h => by
  have hPne : ∀ j, C.faceClass (B j) ≠ C.faceClass (B (j + 1)) := fun j e =>
    hP.faceClass_boundaryMate_ne (hBsec j).2 ((hBsec j).1.faceClass_eq.trans e.symm)
  by_contra hab
  rcases (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1) a b hab with rfl | rfl
  exacts [hPne a h, hPne b h.symm]

/-- **Three crossed edges bound a vertex of three marks.** -/
theorem exists_tripod (d : Fin 3 → Fin C.size) (h₀ : C.kind φ₀.1.1 = .lake)
    (hd : ∀ i, C.IsLineDart (d i)) (hK : ∀ i, C.OnSphere φ₀ (d i))
    (hF : ∀ i, C.faceClass (C.boundaryMate (d i)) = C.faceClass (d (i + 1))) :
    ∃ x : Fin 3 → Fin C.size, Function.Injective x ∧
      ((∀ i, C.Sector (x i) (x (i + 1)) ∧ C.IsLine (d i) (x i)) ∨
        ∀ i, C.Sector (x (i + 1)) (x i) ∧ C.IsLine (d i) (C.boundaryMate (x i))) := by
  classical
  have hedge := hP.not_isLine_of_faces hd hF
  obtain ⟨X, f, hf, hsmall, hjoin, hcard⟩ := hP.exists_smallSide (k := 2) le_rfl d h₀ hd hK
    (fun i j hij => ⟨fun h => hedge i j hij (d i) (by simp) (d j) (by simp)
        (show C.IsLine (d i) (d j) from h ▸ ⟨_, _, .refl (d i)⟩),
      fun h => hedge i j hij (d i) (by simp) (C.boundaryMate (d j)) (by simp)
        (show C.IsLine (d i) (C.boundaryMate (d j)) from h ▸ ⟨_, _, .refl (d i)⟩)⟩) (by
      refine (Fin.sum_univ_three _).trans ?_
      simp only [hF, show (0 : Fin 3) + 1 = 1 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
      rw [add_comm (C.faceClass (d 2)) (C.faceClass (d 0))]
      generalize C.faceClass (d 0) = a, C.faceClass (d 1) = b, C.faceClass (d 2) = c
      rw [show a + b + (b + c) + (a + c) = (a + a) + (b + b) + (c + c) by abel]
      simp only [ZModModule.add_self])
  have hmem : ∀ i, f i ∈ [d i, C.boundaryMate (d i)] := fun i => by simpa using hf i
  have hmem' : ∀ i, C.boundaryMate (f i) ∈ [d i, C.boundaryMate (d i)] := fun i => by
    rcases hf i with h | h <;> simp [h, boundaryMate_boundaryMate]
  have hl : ∀ i, C.IsLineDart (f i) := fun i => by
    rcases hf i with h | h <;> rw [h]
    exacts [hd i, (hd i).boundaryMate]
  obtain ⟨z, hz, hzbig⟩ : ∃ z, C.lineSetoid X (f 0) z ∧
      Nat.card {g // C.IsLineDart g ∧ C.turn.SameCycle z g} ≠ 2 := by
    by_contra! hall
    obtain ⟨c, rfl, h | h⟩ := isLine_of_lineSetoid (B := {f 0}) rfl
      (fun u hu h => absurd (hall u hu) h) (hjoin 1)
    · exact hedge 1 0 (by decide) _ (hmem 1) _ (hmem 0) h
    · exact hedge 1 0 (by decide) _ (hmem' 1) _ (hmem 0) h
  have hthree : ∀ u, C.lineSetoid X (f 0) u →
      Nat.card {g // C.IsLineDart g ∧ C.turn.SameCycle u g} ≠ 2 →
        Nat.card {g // C.IsLineDart g ∧ C.turn.SameCycle u g} = 3 := fun u hu hne => by
    have := (hsmall.card_le hP.closed (hl 0) hu).trans hcard
    have := hP.closed.two_le_card (isLineDart_of_lineSetoid (hl 0) hu)
    omega
  have hzl := isLineDart_of_lineSetoid (hl 0) hz
  obtain ⟨B, hB, hBsec, hBall⟩ := exists_three_sectors hzl (hthree z hz hzbig)
  have hbranch : ∀ u, C.lineSetoid X (f 0) u →
      Nat.card {g // C.IsLineDart g ∧ C.turn.SameCycle u g} ≠ 2 → u ∈ Set.range B := by
    intro u hu hne
    have hbig : ∀ v, C.lineSetoid X (f 0) v →
        Nat.card {g // C.IsLineDart g ∧ C.turn.SameCycle v g} ≠ 2 → C.IsBranchDart v :=
      fun v hv hv' => (hthree v hv hv').ge
    obtain ⟨i, hi⟩ := hBall u (isLineDart_of_lineSetoid (hl 0) hu)
      (hsmall.2 z u hz hu (hbig z hz hzbig) (hbig u hu hne))
    exact ⟨i, hi.symm⟩
  have hto : C.lineSetoid X (f 0) (B 0) :=
    Setoid.trans' _ hz (lineSetoid_of_sameCycle hzl (hBsec 0).2.1 (hBsec 0).2.2)
  have hslide : ∀ i, ∃ j, C.IsLine (d i) (B j) ∨ C.IsLine (d i) (C.boundaryMate (B j)) := by
    intro i
    obtain ⟨_, ⟨j, rfl⟩, h⟩ := isLine_of_lineSetoid (B := Set.range B) ⟨0, rfl⟩
      (fun u hu => hbranch u (Setoid.trans' _ hto hu))
      (Setoid.trans' _ (Setoid.symm' _ hto) (hjoin i))
    refine ⟨j, ?_⟩
    rcases hf i with e | e <;> rw [e] at h
    · exact h.imp id fun h => by simpa [boundaryMate_boundaryMate] using h.reverse
    · rw [boundaryMate_boundaryMate] at h
      exact h.symm.imp id fun h => by simpa [boundaryMate_boundaryMate] using h.reverse
  let P : Fin 3 → _ := fun j => C.faceClass (B j)
  have hPmate : ∀ j, C.faceClass (C.boundaryMate (B j)) = P (j + 1) := fun j =>
    (hBsec j).1.faceClass_eq
  have hPinj : Function.Injective P :=
    hP.faceClass_injective_of_sectors fun j => ⟨(hBsec j).1, (hBsec j).2.1⟩
  have hends : ∀ i, ∃ a b : Fin 3, C.faceClass (d i) = P a ∧
      C.faceClass (C.boundaryMate (d i)) = P b ∧
      ((b = a + 1 ∧ C.IsLine (d i) (B a)) ∨
        (a = b + 1 ∧ C.IsLine (d i) (C.boundaryMate (B b)))) := fun i => by
    obtain ⟨j, h | h⟩ := hslide i
    · exact ⟨j, j + 1, h.faceClass_eq.1, h.faceClass_eq.2.trans (hPmate j), Or.inl ⟨rfl, h⟩⟩
    · refine ⟨j + 1, j, h.faceClass_eq.1.trans (hPmate j), ?_, Or.inr ⟨rfl, h⟩⟩
      rw [h.faceClass_eq.2, boundaryMate_boundaryMate]
  choose g g' hg hg' hgor using hends
  have hnext : ∀ i, g' i = g (i + 1) := fun i => hPinj (by rw [← hg', hF, hg])
  simp only [hnext] at hgor
  rcases (by decide : ∀ g : Fin 3 → Fin 3, (∀ i, g (i + 1) = g i + 1 ∨ g i = g (i + 1) + 1) →
      (∀ i, g (i + 1) = g i + 1) ∨ ∀ i, g i = g (i + 1) + 1) g
      (fun i => (hgor i).imp And.left And.left) with hrot | hrot
  · refine ⟨fun i => B (g i), fun a b h =>
      (by decide : ∀ g : Fin 3 → Fin 3, (∀ i, g (i + 1) = g i + 1) → ∀ a b, g a = g b → a = b)
        g hrot a b (hB h), Or.inl fun i => ⟨?_, ?_⟩⟩
    · show C.Sector (B (g i)) (B (g (i + 1)))
      rw [hrot i]
      exact (hBsec _).1
    · rcases hgor i with h | h
      · exact h.2
      · exact absurd h.1 ((by decide : ∀ u v : Fin 3, v = u + 1 → u ≠ v + 1) _ _ (hrot i))
  · refine ⟨fun i => B (g (i + 1)), fun a b h =>
      (by decide : ∀ g : Fin 3 → Fin 3, (∀ i, g i = g (i + 1) + 1) → ∀ a b,
        g (a + 1) = g (b + 1) → a = b) g hrot a b (hB h), Or.inr fun i => ⟨?_, ?_⟩⟩
    · show C.Sector (B (g (i + 1 + 1))) (B (g (i + 1)))
      rw [hrot (i + 1)]
      exact (hBsec _).1
    · rcases hgor i with h | h
      · exact absurd h.1 ((by decide : ∀ u v : Fin 3, u = v + 1 → v ≠ u + 1) _ _ (hrot i))
      · exact h.2

end PassesEndTest

end NormalSurfaces.Knottedness.PatternedComplex
