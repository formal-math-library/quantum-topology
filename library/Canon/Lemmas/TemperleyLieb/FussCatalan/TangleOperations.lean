/-
Doubling of strings and the operations on tangles.
-/
import Canon.Lemmas.PlanarAlgebra.Generation
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.PresentedAct
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleMap

/-!
# Doubling of strings and the operations on tangles

The value of tangles under doubling takes stacking to the product, a single box to its label,
a string added on the right to `incl`, and two strings added on the left to `inclLeft`; the
value after closing a string depends only on the value before.

* `TemperleyLiebB.FussCatalan.tangleMap_mul`, `tangleMap_box`, `tangleMap_addStrand`;
* `TemperleyLiebB.FussCatalan.tangleMap_closeRight_congr`, `tangleMap_capLeft_congr`;
* `TemperleyLiebB.FussCatalan.tangleMap_eq_smul_basis`: recognition of a value in the colours.
-/

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB PlanarAlgebraB.WordCalc ColourModel

universe u

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K] (a : Fin k → K) {n : ℕ}

/-- A value is a multiple of a basis diagram when the tensor evaluations say so in every
colour. -/
theorem tangleMap_eq_smul_basis {v : List (Slice fun j => AdmissibleDiagram k j)}
    (h : Valid false n (v.map (basisSlice a)) n) (D : AdmissibleDiagram k n) (e : Fin k → ℕ)
    (hm : ∀ i, toMat n n (wordOp (boxMat i) v) = (2 : ℤ) ^ e i • mat i n n D.1) :
    tangleMap a (TangleB.ofWord (v.map (basisSlice a)) h) = (∏ i, a i ^ e i) • basis K a n D := by
  obtain ⟨D', e', hD', hm'⟩ := exists_wordValue_eq a v n n ((valid_basisSlice a).1 h) h
  obtain ⟨rfl, rfl⟩ := eq_of_forall_mat (D := D') (D' := D) (e := e') (e' := e) fun i => by
    rw [← hm' i, hm i]
  refine hD'.trans ?_
  exact ((Finsupp.smul_single _ _ _).trans (congrArg _ (by rw [smul_eq_mul, mul_one]))).symm

/-- The identity tangle has the unit as its value. -/
theorem tangleMap_one :
    tangleMap a (1 : TangleB (fun j => FussCatalan K a j) false n n) = 1 :=
  rfl

/-- The unit is the diagram of vertical strands. -/
theorem one_eq_basis_id :
    (1 : FussCatalan K a n) = basis K a n (ColouredDiagram.id (colour k) (n * k)) :=
  rfl

/-- Stacking of tangles multiplies the values. -/
theorem tangleMap_mul (T T' : TangleB (fun j => FussCatalan K a j) false n n) :
    tangleMap a (T * T') = tangleMap a T * tangleMap a T' := by
  obtain ⟨w⟩ := T
  obtain ⟨w'⟩ := T'
  exact wordValue_append a w.1 w'.1 w.2 w'.2 (w.2.append w'.2)

/-- A single box has its label as value. -/
theorem tangleMap_box (x : FussCatalan K a n) : tangleMap a (TangleB.box x) = x := by
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a (u := []) (v := []) (c := n) (b := n)
    (j := n) (p := 0) rfl rfl (Nat.zero_add n).le rfl
  have hid : F = LinearMap.id := (basis K a n).ext fun D => by
    have h : Valid (L := fun j => FussCatalan K a j) false n
        ([Slice.box 0 (L := fun j => AdmissibleDiagram k j) D].map (basisSlice a)) n :=
      ⟨⟨(Nat.zero_add n).le, rfl⟩, by show n - n + n = n; omega⟩
    have h1 := tangleMap_eq_smul_basis a h D (fun _ => 0) fun i => by
      rw [pow_zero, one_smul]
      exact toMat_box (boxMat i) D
    simp only [pow_zero, Finset.prod_const_one, one_smul] at h1
    exact (hF (basis K a n D) h).symm.trans h1
  exact (hF x ⟨⟨(Nat.zero_add n).le, rfl⟩, by show n - n + n = n; omega⟩).trans
    (LinearMap.congr_fun hid x)

/-- An identity between the value of a list of slices and that of the list moved to the right is
true for all labels once it is true for single diagrams. -/
theorem wordValue_shift_induction {c b c' b' : ℕ} (s : ℕ)
    (T : (ColouredDiagram (colour k) (b * k) (c * k) →₀ K) →ₗ[K]
      (ColouredDiagram (colour k) (b' * k) (c' * k) →₀ K))
    (hbasis : ∀ (v : List (Slice fun j => AdmissibleDiagram k j))
      (h : Valid false c (v.map (basisSlice a)) b)
      (h' : Valid false c' ((v.map (Slice.shift s)).map (basisSlice a)) b'),
      T (wordValue a _ c b h) = wordValue a _ c' b' h')
    (w : List (Slice fun j => FussCatalan K a j)) (h : Valid false c w b)
    (h' : Valid false c' (w.map (Slice.shift s)) b') :
    T (wordValue a _ c b h) = wordValue a _ c' b' h' := by
  suffices key : ∀ (w : List (Slice fun j => FussCatalan K a j))
      (u : List (Slice fun j => AdmissibleDiagram k j))
      (h : Valid false c (u.map (basisSlice a) ++ w) b)
      (h' : Valid false c' ((u.map (basisSlice a) ++ w).map (Slice.shift s)) b'),
      T (wordValue a _ c b h) = wordValue a _ c' b' h' from key w [] h h'
  have hcomm : ∀ g : Slice fun j => AdmissibleDiagram k j,
      (basisSlice a g).shift s = basisSlice a (g.shift s) := by
    rintro ⟨p, c₁ | x⟩ <;> rfl
  have congr : ∀ {c b : ℕ} {l l' : List (Slice fun j => FussCatalan K a j)} (_ : l = l')
      (hl : Valid false c l b) (hl' : Valid false c l' b),
      wordValue a l c b hl = wordValue a l' c b hl' := by
    intro c b l l' e hl hl'
    subst e
    rfl
  intro w
  induction w with
  | nil =>
    intro u h h'
    have e : (u.map (basisSlice a) ++ []).map (Slice.shift s) =
        (u.map (Slice.shift s)).map (basisSlice a) := by
      simp [Function.comp_def, hcomm]
    rw [congr (List.append_nil _) h (by rwa [List.append_nil] at h), congr e h' (e ▸ h')]
    exact hbasis u _ _
  | cons g w ih =>
    intro u h h'
    rcases g with ⟨p, c₁ | ⟨j, x⟩⟩
    · have e : u.map (basisSlice a) ++ (p, Sum.inl c₁) :: w =
          (u ++ [(p, Sum.inl c₁)]).map (basisSlice a) ++ w := by
        simp [basisSlice, Slice.relabel]
      rw [congr e h (e ▸ h), congr (congrArg (List.map (Slice.shift s)) e) h' (e ▸ h')]
      exact ih _ _ _
    · have e : ∀ y : FussCatalan K a j,
          (u.map (basisSlice a) ++ Slice.box p y :: w).map (Slice.shift s) =
            (u.map (basisSlice a)).map (Slice.shift s) ++
              Slice.box (s + p) y :: w.map (Slice.shift s) := by
        intro y
        simp [Slice.shift, Slice.box]
      refine Eq.trans ?_ (congr (e x) h' (e x ▸ h')).symm
      refine wordValue_box_induction a T (fun D hD hD' => ?_) x h (e x ▸ h')
      have e' : u.map (basisSlice a) ++ Slice.box p (basis K a j D) :: w =
          (u ++ [Slice.box p D]).map (basisSlice a) ++ w := by
        simp [basisSlice, Slice.relabel, Slice.box]
      have hD'' := (e _).symm ▸ hD'
      rw [congr e' hD (e' ▸ hD), congr (e _).symm hD' hD'',
        congr (congrArg (List.map (Slice.shift s)) e') hD'' (e' ▸ hD'')]
      exact ih _ _ _

/-- A string added on the right becomes the inclusion. -/
theorem tangleMap_addStrand (T : TangleB (fun j => FussCatalan K a j) false n n) :
    tangleMap a T.addStrand = incl a n (tangleMap a T) := by
  classical
  obtain ⟨w, hw⟩ := T
  refine Eq.symm ?_
  have h1 := wordValue_shift_induction a 0 (c := n) (b := n) (c' := n + 1) (b' := n + 1)
    (incl a n) ?_ w hw (by rw [map_shift_zero]; exact hw.add_right 1)
  · refine h1.trans ?_
    congr 1
    exact map_shift_zero w
  intro v h h'
  obtain ⟨D, e, hD, hm⟩ := exists_wordValue_eq a v n n ((valid_basisSlice a).1 h) h
  obtain ⟨D', e', hD', hm'⟩ := exists_wordValue_eq a (v.map (Slice.shift 0)) (n + 1) (n + 1)
    ((valid_basisSlice a).1 h') h'
  rw [hD, hD']
  let E : ColouredDiagram (colour k) ((n + 1) * k) ((n + 1) * k) :=
    ColouredDiagram.cast (Nat.succ_mul n k).symm (Nat.succ_mul n k).symm
      ⟨D.1.tensor (Diagram.id k), D.2.tensor (Diagram.isColoured_id _ _) fun _ => rfl⟩
  have hE : ∀ i : Fin k, mat i (n + 1) (n + 1) E.1 = addStrandMat (mat i n n D.1) := by
    intro i
    rw [mat_cast]
    ext α β
    rw [addStrandMat_apply]
    unfold mat
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    rw [rel_tensor, rel_id, and_comm]
    have hlast : ∀ γ : Fin (n + 1) → Bool, colExt γ n = γ (Fin.last n) := fun γ =>
      colExt_apply γ (Nat.lt_succ_self n)
    have h1 := ext_eq_iff i (X := colExt β) (Y := colExt α) (s := n) (s' := n) (q := 1)
      fun _ => rfl
    rw [Nat.one_mul] at h1
    have hinit : ∀ γ : Fin (n + 1) → Bool, colRestr (n * k) (ext i (colExt γ)) =
        colRestr (n * k) (ext i (colExt (Fin.init γ))) := by
      intro γ
      funext x
      have hxn : (x : ℕ) / k < n :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (Nat.mul_comm n k))
      simp only [colRestr, ext, colExt_apply _ hxn,
        colExt_apply _ (Nat.lt_succ_of_lt hxn), Fin.init]
      rfl
    refine and_congr ?_ ?_
    · rw [h1]
      constructor
      · intro h
        have := h 0 Nat.one_pos
        simp only [Nat.add_zero, hlast] at this
        exact this.symm
      · intro h u hu
        obtain rfl : u = 0 := by omega
        simp only [Nat.add_zero, hlast, h]
    · unfold ColourModel.Rel
      rw [hinit, hinit]
  obtain ⟨hEq, rfl⟩ := eq_of_forall_mat (D := E) (D' := D') (e := e) (e' := e') fun i => by
    rw [← hm' i, hE i, ← addStrandMat_smul, ← hm i, map_shift_zero]
    exact (toMat_wordOp_succ (boxMat i)
      (PlanarAlgebraB.Tensor.wf_of_valid ((valid_basisSlice a).1 h))).symm
  rw [← hEq]
  show incl a n ((Finsupp.single D (∏ i, a i ^ e i) : _ →₀ K) : FussCatalan K a n) = _
  have hs : ((Finsupp.single D (∏ i, a i ^ e i) : _ →₀ K) : FussCatalan K a n) =
      (∏ i, a i ^ e i) • basis K a n D :=
    ((Finsupp.smul_single _ _ _).trans (congrArg _ (by rw [smul_eq_mul, mul_one]))).symm
  rw [hs, map_smul, incl, Module.Basis.constr_basis]
  exact (Finsupp.smul_single _ _ _).trans (congrArg _ (by rw [smul_eq_mul, mul_one]))

/-- Two more blocks of vertical strands on the left of each diagram. -/
noncomputable def inclLeft (n : ℕ) : FussCatalan K a n →ₗ[K] FussCatalan K a (n + 2) :=
  (basis K a n).constr K fun D => basis K a (n + 2)
    (ColouredDiagram.cast (m := 2 * k + n * k) (n := 2 * k + n * k)
      (by rw [← Nat.add_mul, Nat.add_comm]) (by rw [← Nat.add_mul, Nat.add_comm])
      ⟨(Diagram.id (2 * k)).tensor D.1, (Diagram.isColoured_id _ _).tensor (fun y => by
        rw [show (fun t => colour k (2 * k + t)) = colour k from
          funext fun t => colour_add_mul_of_even even_two t]
        exact D.2 y) fun _ => rfl⟩)

/-- A list moved two strings to the right has `inclLeft` of its value as value. -/
theorem wordValue_shift_two (w : List (Slice fun j => FussCatalan K a j))
    (h : Valid false n w n) (h' : Valid false (n + 2) (w.map (Slice.shift 2)) (n + 2)) :
    inclLeft a n (wordValue a w n n h) = wordValue a _ (n + 2) (n + 2) h' := by
  classical
  refine wordValue_shift_induction a 2 (inclLeft a n) (fun v h h' => ?_) w h h'
  obtain ⟨D, e, hD, hm⟩ := exists_wordValue_eq a v n n ((valid_basisSlice a).1 h) h
  obtain ⟨D', e', hD', hm'⟩ := exists_wordValue_eq a (v.map (Slice.shift 2)) (n + 2) (n + 2)
    ((valid_basisSlice a).1 h') h'
  rw [hD, hD']
  have hs : ((Finsupp.single D (∏ i, a i ^ e i) : _ →₀ K) : FussCatalan K a n) =
      (∏ i, a i ^ e i) • basis K a n D :=
    ((Finsupp.smul_single _ _ _).trans (congrArg _ (by rw [smul_eq_mul, mul_one]))).symm
  show inclLeft a n ((Finsupp.single D (∏ i, a i ^ e i) : _ →₀ K) : FussCatalan K a n) = _
  rw [hs, map_smul, inclLeft, Module.Basis.constr_basis]
  refine ((Finsupp.smul_single _ _ _).trans (congrArg _ (by rw [smul_eq_mul, mul_one]))).trans ?_
  generalize hG : ColouredDiagram.cast _ _ _ = G
  suffices key : G = D' ∧ e = e' by rw [key.1, key.2]
  subst hG
  refine eq_of_forall_mat fun i => ?_
  have e2 : (v.map (Slice.shift 2) : List (Slice fun j => AdmissibleDiagram k j)) =
      (v.map fun g => (1 + g.1, g.2)).map fun g => (1 + g.1, g.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun g _ => ?_
    rcases g with ⟨p, t⟩
    show (2 + p, t) = (1 + (1 + p), t)
    rw [← Nat.add_assoc]
  rw [← hm' i, e2, toMat_addStrandLeft, toMat_addStrandLeft, hm i, mat_cast]
  ext α β
  simp only [Matrix.smul_apply, smul_eq_mul, addStrandLeftMat_apply]
  unfold mat
  have hshift : ∀ γ : Fin (n + 2) → Bool,
      colRestr (n * k) (ext i fun u => colExt γ (2 + u)) =
        colRestr (n * k) (ext i (colExt (Fin.tail (Fin.tail γ)))) := by
    intro γ
    funext x
    have hxn : (x : ℕ) / k < n :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (Nat.mul_comm n k))
    simp only [colRestr, ext, colExt_apply _ hxn, colExt_apply γ (show 2 + (x : ℕ) / k < n + 2 by omega),
      Fin.tail]
    congr 2
    exact Fin.ext (by simp only [Fin.val_succ]; omega)
  have hfirst : (∀ t < 2 * k, ext i (colExt β) t = ext i (colExt α) t) ↔
      α 0 = β 0 ∧ Fin.tail α 0 = Fin.tail β 0 := by
    have h1 := ext_eq_iff i (X := colExt β) (Y := colExt α) (s := 0) (s' := 0) (q := 2)
      fun _ => rfl
    simp only [Nat.zero_mul, Nat.zero_add] at h1
    rw [h1]
    have h0 : ∀ γ : Fin (n + 2) → Bool, colExt γ 0 = γ 0 ∧ colExt γ 1 = Fin.tail γ 0 := fun γ =>
      ⟨colExt_apply γ (by omega), colExt_apply γ (by omega)⟩
    constructor
    · intro h
      have ha := h 0 (by omega)
      have hb := h 1 (by omega)
      rw [(h0 α).1, (h0 β).1] at ha
      rw [(h0 α).2, (h0 β).2] at hb
      exact ⟨ha.symm, hb.symm⟩
    · rintro ⟨ha, hb⟩ u hu
      obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
      · rw [(h0 α).1, (h0 β).1, ha]
      · rw [(h0 α).2, (h0 β).2, hb]
  rw [rel_tensor, rel_id, ext_shift i even_two, ext_shift i even_two, hfirst]
  unfold ColourModel.Rel
  rw [hshift, hshift]
  by_cases ha : α 0 = β 0 <;> by_cases hb : Fin.tail α 0 = Fin.tail β 0 <;>
    simp [ha, hb]

/-- The value after closing the last string depends only on the value. -/
theorem tangleMap_closeRight_congr
    {T T' : TangleB (fun j => FussCatalan K a j) false (n + 1) (n + 1)}
    (h : tangleMap a T = tangleMap a T') :
    tangleMap a T.closeRight = tangleMap a T'.closeRight := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  have hcap : Valid (L := fun j => FussCatalan K a j) false n [Slice.cap n] (n + 1 + 1) :=
    ⟨Nat.le_refl n, rfl⟩
  have hcup : Valid (L := fun j => FussCatalan K a j) false (n + 1 + 1) [Slice.cup n] n :=
    ⟨Nat.le_refl (n + 2), rfl⟩
  have hinc : tangleMap a (TangleB.addStrand (TangleB.ofWord w hw)) =
      tangleMap a (TangleB.addStrand (TangleB.ofWord w' hw')) := by
    rw [tangleMap_addStrand, tangleMap_addStrand]
    exact congrArg _ h
  show wordValue a ([Slice.cap n] ++ (w ++ [Slice.cup n])) n n
      (hcap.append ((hw.add_right 1).append hcup)) =
    wordValue a ([Slice.cap n] ++ (w' ++ [Slice.cup n])) n n
      (hcap.append ((hw'.add_right 1).append hcup))
  rw [wordValue_append a _ _ hcap ((hw.add_right 1).append hcup),
    wordValue_append a _ _ (hw.add_right 1) hcup,
    wordValue_append a _ _ hcap ((hw'.add_right 1).append hcup),
    wordValue_append a _ _ (hw'.add_right 1) hcup]
  exact congrArg (fun z => colouredCompose (colour k) a
    (colouredCompose (colour k) a (wordValue a [Slice.cup n] _ n hcup) z)
    (wordValue a [Slice.cap n] n _ hcap)) hinc

/-- The value after closing the first string behind a new one depends only on the value. -/
theorem tangleMap_capLeft_congr
    {T T' : TangleB (fun j => FussCatalan K a j) false (n + 1) (n + 1)}
    (h : tangleMap a T = tangleMap a T') :
    tangleMap a T.capLeft = tangleMap a T'.capLeft := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  have hcap : Valid (L := fun j => FussCatalan K a j) false (n + 1) [Slice.cap 1] (n + 1 + 2) :=
    ⟨Nat.le_add_left 1 n, rfl⟩
  have hcup : Valid (L := fun j => FussCatalan K a j) false (n + 1 + 2) [Slice.cup 1] (n + 1) :=
    ⟨Nat.le_add_left 3 n, rfl⟩
  have hinc : wordValue a _ (n + 1 + 2) (n + 1 + 2) (valid_shift_two hw) =
      wordValue a _ (n + 1 + 2) (n + 1 + 2) (valid_shift_two hw') := by
    rw [← wordValue_shift_two a w hw, ← wordValue_shift_two a w' hw']
    exact congrArg (inclLeft a (n + 1)) h
  show wordValue a ([Slice.cap 1] ++ (w.map (Slice.shift 2) ++ [Slice.cup 1])) (n + 1) (n + 1)
      (hcap.append ((valid_shift_two hw).append hcup)) =
    wordValue a ([Slice.cap 1] ++ (w'.map (Slice.shift 2) ++ [Slice.cup 1])) (n + 1) (n + 1)
      (hcap.append ((valid_shift_two hw').append hcup))
  rw [wordValue_append a _ _ hcap ((valid_shift_two hw).append hcup),
    wordValue_append a _ _ (valid_shift_two hw) hcup,
    wordValue_append a _ _ hcap ((valid_shift_two hw').append hcup),
    wordValue_append a _ _ (valid_shift_two hw') hcup]
  exact congrArg (fun z => colouredCompose (colour k) a
    (colouredCompose (colour k) a (wordValue a [Slice.cup 1] _ (n + 1) hcup) z)
    (wordValue a [Slice.cap 1] (n + 1) _ hcap)) hinc

/-- Closing the last string of a single box is linear in the label. -/
theorem exists_linearMap_closeRight (n : ℕ) :
    ∃ F : FussCatalan K a (n + 1) →ₗ[K] FussCatalan K a n, ∀ x : FussCatalan K a (n + 1),
      tangleMap a (TangleB.box (L := fun j => FussCatalan K a j) x).closeRight = F x := by
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a (u := [Slice.cap n]) (v := [Slice.cup n])
    (c := n) (d := n + 1 + 1) (b := n) (j := n + 1) (p := 0) ⟨Nat.le_refl n, rfl⟩
    ⟨Nat.le_refl (n + 2), rfl⟩ (by omega) rfl
  refine ⟨F, fun x => hF x ?_⟩
  exact Valid.append (b := n + 1 + 1) ⟨Nat.le_refl n, rfl⟩
    ⟨⟨by show 0 + (n + 1) ≤ n + 1 + 1; omega, rfl⟩, by
      show Valid false (n + 1 + 1 - (n + 1) + (n + 1)) [Slice.cup n] n
      rw [Nat.sub_add_cancel (by omega)]
      exact ⟨Nat.le_refl (n + 2), rfl⟩⟩

/-- Closing the first string of a single box behind a new one is linear in the label. -/
theorem exists_linearMap_capLeft (n : ℕ) :
    ∃ F : FussCatalan K a (n + 1) →ₗ[K] FussCatalan K a (n + 1), ∀ x : FussCatalan K a (n + 1),
      tangleMap a (TangleB.box (L := fun j => FussCatalan K a j) x).capLeft = F x := by
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a (u := [Slice.cap 1]) (v := [Slice.cup 1])
    (c := n + 1) (d := n + 1 + 2) (b := n + 1) (j := n + 1) (p := 2)
    ⟨Nat.le_add_left 1 n, rfl⟩ ⟨Nat.le_add_left 3 n, rfl⟩ (by omega) rfl
  refine ⟨F, fun x => hF x ?_⟩
  exact Valid.append (b := n + 1 + 2) ⟨Nat.le_add_left 1 n, rfl⟩
    ⟨⟨by show 2 + (n + 1) ≤ n + 1 + 2; omega, rfl⟩, by
      show Valid false (n + 1 + 2 - (n + 1) + (n + 1)) [Slice.cup 1] (n + 1)
      rw [Nat.sub_add_cancel (by omega)]
      exact ⟨Nat.le_add_left 3 n, rfl⟩⟩

end TemperleyLiebB.FussCatalan

namespace PlanarAlgebraB.TangleB

universe u

variable {L : ℕ → Type u} {m : ℕ}

/-- Closing the first string behind a new one commutes with a tangle below or above on the right
of a straight first string. -/
theorem capLeft_addStrandLeft_mul_mul_addStrandLeft (X Y : TangleB L true m m)
    (T U V : TangleB L false (m + 1) (m + 1)) (hU : U = X.addStrandLeft)
    (hV : V = Y.addStrandLeft) : (U * T * V).capLeft = U * T.capLeft * V := by
  subst hU
  subst hV
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  obtain ⟨y, hy, rfl⟩ := Y.exists_ofWord
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  have e₃ : ∀ w : List (Slice L),
      (w.map (Slice.shift 1)).map (Slice.shift 2) = w.map (Slice.shift 3) := fun w => by
    rw [List.map_map]
    exact List.map_congr_left fun g _ => Slice.shift_shift 2 1 g
  have hxs : Valid false (m + 1) (x.map (Slice.shift 1)) (m + 1) := hx.shift_left 1
  have hys : Valid false (m + 1) (y.map (Slice.shift 1)) (m + 1) := hy.shift_left 1
  have h₁ : Valid false (m + 1) (Slice.cap 1 ::
      ((x.map (Slice.shift 1) ++ t ++ y.map (Slice.shift 1)).map (Slice.shift 2) ++
        [Slice.cup 1])) (m + 1) :=
    ⟨Nat.le_add_left 1 m,
      (valid_shift_two ((hxs.append ht).append hys)).append ⟨Nat.le_add_left 3 m, rfl⟩⟩
  have h₂ : Valid false (m + 1) (x.map (Slice.shift 1) ++
      Slice.cap 1 :: (t.map (Slice.shift 2) ++ [Slice.cup 1]) ++ y.map (Slice.shift 1)) (m + 1) :=
    (hxs.append (w' := Slice.cap 1 :: (t.map (Slice.shift 2) ++ [Slice.cup 1])) (c := m + 1)
      ⟨Nat.le_add_left 1 m,
        (valid_shift_two ht).append ⟨Nat.le_add_left 3 m, rfl⟩⟩).append hys
  show ofWord _ h₁ = ofWord _ h₂
  refine IsotopicB.ofWord_eq ?_ h₁ h₂
  have hcap : Valid (L := L) false 1 [Slice.cap 1] 3 := ⟨Nat.le_refl 1, rfl⟩
  have hcup : Valid (L := L) false 3 [Slice.cup 1] 1 := ⟨Nat.le_refl 3, rfl⟩
  have e1 : Slice.cap 1 :: ((x.map (Slice.shift 1) ++ t ++ y.map (Slice.shift 1)).map
      (Slice.shift 2) ++ [Slice.cup 1]) =
      [] ++ ([Slice.cap 1] ++ x.map (Slice.shift 3)) ++
        (t.map (Slice.shift 2) ++ y.map (Slice.shift 3) ++ [Slice.cup 1]) := by
    simp [e₃]
  have i1 := IsotopicB.block_up_list [Slice.cap 1] hcap x [] _ (e1 ▸ h₁)
  have h₁' := (IsotopicB.valid_iff i1).1 (e1 ▸ h₁)
  have e2 : [] ++ (x.map (Slice.shift 1) ++ [Slice.cap 1]) ++
        (t.map (Slice.shift 2) ++ y.map (Slice.shift 3) ++ [Slice.cup 1]) =
      (x.map (Slice.shift 1) ++ Slice.cap 1 :: t.map (Slice.shift 2)) ++
        (y.map (Slice.shift 3) ++ [Slice.cup 1]) ++ [] := by
    simp
  have e4 : x.map (Slice.shift 1) ++ Slice.cap 1 :: (t.map (Slice.shift 2) ++ [Slice.cup 1]) ++
        y.map (Slice.shift 1) =
      (x.map (Slice.shift 1) ++ Slice.cap 1 :: t.map (Slice.shift 2)) ++
        ([Slice.cup 1] ++ y.map (Slice.shift 1)) ++ [] := by
    simp
  have i2 := IsotopicB.block_up_list [Slice.cup 1] hcup y _ [] (e4 ▸ h₂)
  rw [e2] at i1
  rw [e1, e4]
  exact Relation.EqvGen.trans _ _ _ i1 (Relation.EqvGen.symm _ _ i2)

end PlanarAlgebraB.TangleB
