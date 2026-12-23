/-
The slices of a doubled tangle seen in one colour.
-/
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourModel
import Canon.TemperleyLieb.FussCatalan.TangleValue

/-!
# The slices of a doubled tangle seen in one colour

In each colour a doubled cup, cap or box has the matrix of the operator of that slice in the
tensor evaluation with two colours, the box being given the matrix of its diagram in that colour.

* `TemperleyLiebB.FussCatalan.exists_sliceValue_eq`: this comparison.
-/

namespace PlanarAlgebraB.WordCalc

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The coefficient of a word made of three blocks in a combination of words with given first
and last block. -/
theorem cf_three_blocks {m : ℕ} {u u' v' t t' : List I} (hu : u'.length = u.length)
    (hv : v'.length = m) {Y : W K I} (hY : Y ∈ Deg K I m) :
    cf (u' ++ v' ++ t') (wd u * Y * wd t) = if u' = u ∧ t' = t then cf v' Y else 0 := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨z, hz, rfl⟩ := hY
    rw [← wd_append, ← wd_append, cf_wd, cf_wd]
    by_cases h : u' = u ∧ t' = t
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h, if_neg]
      intro e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [hu, hv, hz])
      obtain ⟨e3, -⟩ := List.append_inj e1 hu.symm
      exact h ⟨e3.symm, e2.symm⟩
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => rw [mul_add, add_mul, cf_add, cf_add, hy, hz]; split_ifs <;> simp
  | smul r y _ hy =>
    rw [mul_smul_comm, smul_mul_assoc, cf_smul, cf_smul, hy]
    split_ifs <;> simp

end PlanarAlgebraB.WordCalc

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB PlanarAlgebraB.WordCalc

universe u

variable {k : ℕ} [NeZero k]

namespace ColourModel

variable (i : Fin k)

/-- A list that reads the first `a` colours of a colouring, then the next `m`, then the next
`r`. -/
theorem ofFn_three_blocks {a m r : ℕ} (α : Fin (a + m + r) → Bool) :
    List.ofFn α = (List.range a).map (colExt α) ++
      List.ofFn (fun t : Fin m => colExt α (a + t)) ++
      (List.range r).map fun t => colExt α (a + m + t) := by
  refine List.ext_getElem (by simp; omega) fun t h1 h2 => ?_
  rw [List.getElem_ofFn]
  have hlt : t < a + m + r := by simpa using h1
  rcases Nat.lt_or_ge t a with ht | ht
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa)]
    simp [colExt_apply α hlt]
  · rcases Nat.lt_or_ge t (a + m) with ht' | ht'
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simpa)]
      simp [Nat.add_sub_cancel' ht, colExt_apply α hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [Nat.add_sub_cancel' ht', colExt_apply α hlt]

/-- The matrix of an operator that acts on a block of letters. -/
theorem toMat_locAt {a m m' r : ℕ} {F : W ℤ Bool →ₗ[ℤ] W ℤ Bool} (hF : MapsDeg F m m')
    (α : Fin (a + m' + r) → Bool) (β : Fin (a + m + r) → Bool) :
    toMat (a + m' + r) (a + m + r) (locAt a m F) α β =
      if (∀ t < a, colExt β t = colExt α t) ∧
        ∀ t < r, colExt β (a + m + t) = colExt α (a + m' + t)
      then toMat m' m F (fun t => colExt α (a + t)) (fun t => colExt β (a + t)) else 0 := by
  rw [toMat_apply, ofFn_three_blocks α, ofFn_three_blocks β, wd_append, wd_append,
    locAt_wd_mul a m F _ _ _ (by simp) (by simp),
    cf_three_blocks (by simp) (List.length_ofFn) (hF _ List.length_ofFn), toMat_apply]
  refine if_congr (and_congr ?_ ?_) rfl rfl <;>
  · rw [List.map_inj_left]
    simp only [List.mem_range]
    exact ⟨fun h t ht => (h t ht).symm, fun h t ht => (h t ht).symm⟩

open Classical in
/-- The matrix of a diagram between blocks of vertical strands, the blocks on its left being
`a` and those on its right `r`, in terms of the colourings of the middle blocks. -/
theorem mat_three_blocks {a m m' r M M' : ℕ} (D : Diagram M M') (hM : M = m * k)
    (hM' : M' = m' * k) (hcol : ∀ t, colour k ((a + m) * k + t) = colour k ((a + m') * k + t))
    (α : Fin (a + m' + r) → Bool) (β : Fin (a + m + r) → Bool) :
    mat i (a + m' + r) (a + m + r) (((Diagram.id (a * k)).tensor D).tensor (Diagram.id (r * k)))
        α β =
      if (∀ t < a, colExt β t = colExt α t) ∧
        ∀ t < r, colExt β (a + m + t) = colExt α (a + m' + t)
      then (if Rel D (fun t => ext i (colExt β) (a * k + t))
        (fun t => ext i (colExt α) (a * k + t)) then 1 else 0) else 0 := by
  subst hM
  subst hM'
  unfold mat
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  rw [rel_tensor, rel_tensor, rel_id, rel_id, ← Nat.add_mul, ← Nat.add_mul,
    ext_eq_iff i hcol]
  have h0 := ext_eq_iff i (X := colExt β) (Y := colExt α) (s := 0) (s' := 0) (q := a) fun _ => rfl
  simp only [Nat.zero_mul, Nat.zero_add] at h0
  rw [h0]
  tauto

/-- The colours repeat after two blocks. -/
theorem colour_two_blocks (s : ℕ) (t : ℕ) :
    colour k ((s + 2) * k + t) = colour k (s * k + t) := by
  rw [Nat.add_mul, Nat.add_comm (s * k), Nat.add_assoc]
  exact colour_add_mul_of_even even_two _

/-- A pair of nested arcs between two neighbouring blocks, seen in one colour, is one arc
between the blocks. -/
theorem rel_rainbowCup_iff (a : ℕ) (X Y : ℕ → Bool) :
    Rel (Diagram.rainbowCup k) X (fun t => ext i Y (a * k + t)) ↔ Y a = Y (a + 1) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hmir : ∀ r, r < k → colour k (a * k + (k - 1 - r)) = colour k ((a + 1) * k + r) :=
    fun r hr => by
      rw [← colour_mirror (Nat.le_add_left 1 a) hr]
      congr 1
      rw [Nat.succ_mul]
      omega
  obtain ⟨D, hD, hR⟩ := isRel_rainbowCup (k := ℤ) k
  obtain rfl : Diagram.rainbowCup k = D := (Finsupp.single_left_inj one_ne_zero).1 hD
  refine (hR X _).trans ⟨fun h => ?_, fun h p q hpq => ?_⟩
  · obtain ⟨r, hr, hc⟩ := exists_colour_eq i (a + 1)
    have h1 := h (k - 1 - r) (k + r) (by omega)
    have e : a * k + (k + r) = (a + 1) * k + r := by rw [Nat.succ_mul, Nat.add_assoc]
    simp only [e] at h1
    rw [ext_block i _ a (by omega), ext_block i _ (a + 1) hr, hmir r hr, if_pos hc, if_pos hc]
      at h1
    exact h1
  · have key : ∀ r, r < k → ext i Y (a * k + (k - 1 - r)) = ext i Y (a * k + (k + r)) := by
      intro r hr
      have e : a * k + (k + r) = (a + 1) * k + r := by rw [Nat.succ_mul, Nat.add_assoc]
      rw [e, ext_block i _ a (by omega), ext_block i _ (a + 1) hr, hmir r hr, h]
    rcases Nat.lt_or_ge p k with hp | hp
    · have h1 := key (k - 1 - p) (by omega)
      rwa [show k - 1 - (k - 1 - p) = p by omega, show k + (k - 1 - p) = q by omega] at h1
    · have h1 := key (p - k) (by omega)
      rw [show k - 1 - (p - k) = q by omega, show k + (p - k) = p by omega] at h1
      exact h1.symm

/-- The matrices of the labels in the colour `i`. -/
noncomputable def boxMat (j : ℕ) (D : AdmissibleDiagram k j) :
    Matrix (Fin j → Bool) (Fin j → Bool) ℤ :=
  mat i j j D.1

/-- The matrix of a reflected diagram is the transposed matrix. -/
theorem mat_flip {m n : ℕ} (D : Diagram m n) (c b : ℕ) (α : Fin c → Bool) (β : Fin b → Bool) :
    mat i c b D.flip α β = mat i b c D β α := by
  classical
  exact if_congr (rel_flip D _ _) rfl rfl

/-- A cast of a coloured diagram keeps its matrix. -/
theorem mat_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (D : ColouredDiagram (colour k) m n) (c b : ℕ) :
    mat i c b (ColouredDiagram.cast hm hn D).1 = mat i c b D.1 := by
  classical
  ext α β
  exact if_congr (rel_cast hm hn D _ _) rfl rfl

end ColourModel

open ColourModel

variable {K : Type u} [CommRing K] (a : Fin k → K)

/-- A slice labelled by diagrams, with the labels replaced by their basis vectors. -/
noncomputable def basisSlice :
    Slice (fun j => AdmissibleDiagram k j) → Slice (fun j => FussCatalan K a j) :=
  Slice.relabel fun j D => basis K a j D

/-- A list of slices with diagrams as labels is valid exactly when the list with their basis
vectors is. -/
theorem valid_basisSlice {s : Bool} {c b : ℕ} {v : List (Slice fun j => AdmissibleDiagram k j)} :
    Valid s c (v.map (basisSlice a)) b ↔ Valid s c v b :=
  valid_map_relabel _

/-- The value of a slice labelled by a diagram is a single diagram, and in each colour its
matrix is that of the operator of the slice. -/
theorem exists_sliceValue_eq (g : Slice fun j => AdmissibleDiagram k j) (c : ℕ)
    (hg : g.Fits false c) (h : (basisSlice a g).Fits false c) :
    ∃ D : ColouredDiagram (colour k)
        ((c - (basisSlice a g).top + (basisSlice a g).bot) * k) (c * k),
      sliceValue a (basisSlice a g) c h = Finsupp.single D 1 ∧
      ∀ i, toMat c (c - g.top + g.bot) (sliceOp (boxMat i) g) =
        mat i c (c - g.top + g.bot) D.1 := by
  classical
  rcases g with ⟨p, (_ | _) | ⟨j, D⟩⟩
  · have hc : p + 2 ≤ c := hg
    refine ⟨ColouredDiagram.cast (m := p * k + 0 + (c - 2 - p) * k)
      (n := p * k + (k + k) + (c - 2 - p) * k)
      (by rw [Nat.add_zero, ← Nat.add_mul]; congr 1; show p + (c - 2 - p) = c - 2 + 0; omega)
      (by rw [← Nat.two_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega)
      ⟨_, isColoured_insertArcs p _⟩, rfl, fun i => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, c = p + 2 + r := ⟨c - (p + 2), by omega⟩
    rw [mat_cast]
    show toMat (p + 2 + r) (p + 2 + r - 2 + 0) (locAt p 0 cupOp) = _
    have e : p + 2 + r - 2 + 0 = p + 0 + r := by omega
    have e' : p + 2 + r - 2 - p = r := by omega
    change _ = mat i (p + 2 + r) (p + 2 + r - 2 + 0) _
    rw [e, e']
    ext α β
    rw [toMat_locAt mapsDeg_cupOp, mat_three_blocks i (m := 0) (m' := 2) _ (Nat.zero_mul k).symm
      (Nat.two_mul k).symm fun t => (colour_two_blocks p t).symm]
    refine if_congr Iff.rfl ?_ rfl
    rw [rel_rainbowCup_iff, toMat_apply, List.ofFn_zero, wd_nil, cupOp_one, pairElt,
      Fintype.sum_bool, cf_add, cf_wd, cf_wd, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    cases hp : colExt α p <;> cases hq : colExt α (p + 1) <;> simp [hq]
  · have hc : p ≤ c := hg
    refine ⟨ColouredDiagram.flip (ColouredDiagram.cast (m := p * k + 0 + (c - p) * k)
      (n := p * k + (k + k) + (c - p) * k)
      (by rw [Nat.add_zero, ← Nat.add_mul]; congr 1; omega)
      (by rw [← Nat.two_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1
          show p + 2 + (c - p) = c - 0 + 2
          omega)
      ⟨_, isColoured_insertArcs p _⟩), rfl, fun i => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, c = p + 0 + r := ⟨c - p, by omega⟩
    show toMat (p + 0 + r) (p + 0 + r - 0 + 2) (locAt p 2 capOp) = _
    have e : p + 0 + r - 0 + 2 = p + 2 + r := by omega
    have e' : p + 0 + r - p = r := by omega
    ext α β
    show _ = mat i (p + 0 + r) (p + 0 + r - 0 + 2) (Diagram.flip _) α β
    rw [mat_flip, mat_cast]
    revert α β
    rw [e, e']
    intro α β
    rw [toMat_locAt mapsDeg_capOp, mat_three_blocks i (m := 0) (m' := 2) _ (Nat.zero_mul k).symm
      (Nat.two_mul k).symm fun t => (colour_two_blocks p t).symm]
    refine if_congr ?_ ?_ rfl
    · exact and_congr ⟨fun h t ht => (h t ht).symm, fun h t ht => (h t ht).symm⟩
        ⟨fun h t ht => (h t ht).symm, fun h t ht => (h t ht).symm⟩
    · rw [rel_rainbowCup_iff, toMat_apply]
      simp only [List.ofFn_succ, List.ofFn_zero]
      rw [capOp_wd_pair]
      cases hp : colExt β p <;> cases hq : colExt β (p + 1) <;>
        simp [hq, cf_zero, ← wd_nil, cf_wd]
  · have hc : p + j ≤ c := hg.1
    have hp : Even p := even_of_shade_eq_false hg.2
    refine ⟨_, Finsupp.mapDomain_single, fun i => ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, c = p + j + r := ⟨c - (p + j), by omega⟩
    show toMat (p + j + r) (p + j + r - j + j) (locAt p j (matOp (boxMat i j D))) =
      mat i (p + j + r) (p + j + r - j + j) _
    have e : p + j + r - j + j = p + j + r := by omega
    have e' : p + j + r - p - j = r := by omega
    refine Eq.trans ?_ (mat_cast i _ _ _ _ _).symm
    show _ = mat i (p + j + r) _
      ((((Diagram.id (p * k)).tensor D.1).tensor (Diagram.id ((p + j + r - p - j) * k))))
    rw [e, e']
    ext α β
    rw [toMat_locAt (mapsDeg_matOp _), mat_three_blocks i (m := j) (m' := j) _ rfl rfl
      fun _ => rfl, toMat_matOp, ext_shift i hp, ext_shift i hp]
    refine if_congr Iff.rfl ?_ rfl
    have hres : ∀ (γ : ℕ → Bool) (x : Fin (j * k)),
        ext i (colExt fun t : Fin j => γ (p + t)) x = ext i (fun u => γ (p + u)) x := by
      intro γ x
      have hxj : (x : ℕ) / k < j :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (Nat.mul_comm j k))
      unfold ext
      rw [colExt_apply _ hxj]
    refine if_congr ?_ rfl rfl
    unfold ColourModel.Rel
    rw [show colRestr (j * k) (ext i (colExt fun t : Fin j => colExt β (p + t))) =
        colRestr (j * k) (ext i fun u => colExt β (p + u)) from funext (hres _),
      show colRestr (j * k) (ext i (colExt fun t : Fin j => colExt α (p + t))) =
        colRestr (j * k) (ext i fun u => colExt α (p + u)) from funext (hres _)]

end TemperleyLiebB.FussCatalan
