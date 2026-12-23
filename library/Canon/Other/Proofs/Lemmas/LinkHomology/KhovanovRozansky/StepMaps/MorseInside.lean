import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.InnerDifferential
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Points
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Replacements with no crossing inside

When every crossing is outside, a chain free of the outside lies over the resolution without wide
edges and has no rows but those of arcs inside. So a map linear over the outside is prescribed by
its values there, its degree is read from them, and it is not null-homotopic if one of them has a
constant term where the differentials inside give none.

## Main results

* `exists_isOutsideLinear_of_values`, `IsOutsideLinear.isHomogeneous_of_values`;
* `IsOutsideLinear.not_isNullHomotopic`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (n : ℕ)

/-- A rational number is a constant polynomial. -/
lemma C_smul_eq (a : MvPolynomial (Fin 0) ℚ) (v : μ.Chain) :
    (C a : μ.Ring) • v = constantCoeff a • v := by
  conv_lhs => rw [eq_C_of_isEmpty a]
  exact algebraMap_smul μ.Ring (constantCoeff a) v

lemma cell_smul (s : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) (P Q : μ.Ring) :
    μ.cell s S (P * Q) = P • μ.cell s S Q := by
  simp [cell, ← smul_eq_mul, Pi.single_smul']

lemma baseChain_eq : μ.baseChain = μ.cell ∅ ∅ 1 :=
  rfl

lemma addArc_smul (j : Fin μ.arcs.length) (P : μ.Ring) (v : μ.Chain) :
    μ.addArc j (P • v) = P • μ.addArc j v :=
  ((μ.skew_smul_row P (Fin.natAdd _ j)).1.apply v).trans (one_smul _ _)

lemma rowDown_baseChain (r : Fin μ.numRows) : μ.rowDown r μ.baseChain = 0 :=
  (μ.rowDown_eq_zero_iff r _).2 fun s S h => by
    have hS : S ≠ ∅ := Finset.ne_empty_of_mem h
    by_cases hs : s = ∅ <;> simp [baseChain, hs, hS]

lemma addArc_addArc_self (j : Fin μ.arcs.length) (v : μ.Chain) :
    μ.addArc j (μ.addArc j v) = 0 :=
  LinearMap.congr_fun (μ.rowUp_rowUp (Fin.natAdd _ j)) v

lemma addArc_addArc_comm {i j : Fin μ.arcs.length} (h : i ≠ j) (v : μ.Chain) :
    μ.addArc i (μ.addArc j v) = -μ.addArc j (μ.addArc i v) :=
  ((μ.skew_rows ((Fin.natAdd_injective _ _).ne h)).1.apply v).trans (neg_one_smul ℚ _)

lemma rowDown_addArc_self (j : Fin μ.arcs.length) (v : μ.Chain) :
    μ.rowDown (Fin.natAdd _ j) (μ.addArc j v) =
      v - μ.addArc j (μ.rowDown (Fin.natAdd _ j) v) := by
  refine eq_sub_of_add_eq ?_
  exact LinearMap.congr_fun (μ.rowDown_rowUp_add (Fin.natAdd _ j)) v

lemma rowDown_addArc_of_ne {i j : Fin μ.arcs.length} (h : i ≠ j) (v : μ.Chain) :
    μ.rowDown (Fin.natAdd _ i) (μ.addArc j v) =
      -μ.addArc j (μ.rowDown (Fin.natAdd _ i) v) :=
  ((μ.skew_rows ((Fin.natAdd_injective _ _).ne h)).2.2.1.apply v).trans (neg_one_smul ℚ _)

/-- The term of an arc from `l` to `m`. -/
lemma rowTerm_arc_apply (j : Fin μ.arcs.length) (v : μ.Chain) :
    μ.rowTerm n (Fin.natAdd _ j) v =
      arcPolynomial n (μ.arcs.get j).1 (μ.arcs.get j).2 • μ.addArc j v +
        ((μ.arcs.get j).1 - (μ.arcs.get j).2) • μ.rowDown (Fin.natAdd _ j) v := by
  rw [rowTerm_eq_const (Fin.natAdd _ j) (fun _ => Fin.append_right _ _ j)
    (fun _ => Fin.append_right _ _ j)]
  rfl

/-- Adding the arc `j` to a cell without it. -/
lemma addArc_cell {j : Fin μ.arcs.length} {s : Finset (Fin D.numCrossings)}
    {S : Finset (Fin μ.numRows)} (h : Fin.natAdd _ j ∉ S) (P : μ.Ring) :
    μ.addArc j (μ.cell s S P) =
      μ.cell s (insert (Fin.natAdd _ j) S)
        (koszulSign (insert (Fin.natAdd _ j) S) (Fin.natAdd _ j) * P) := by
  funext t T
  set r : Fin μ.numRows := Fin.natAdd _ j
  refine (μ.rowUp_apply_apply r _ t T).trans ?_
  have he : symmDiff (insert r S) {r} = S := by
    ext x
    by_cases hx : x = r <;> simp [Finset.mem_symmDiff, hx, h]
  by_cases ht : t = s
  · subst ht
    by_cases hT : T = insert r S
    · subst hT
      simp [cell, he]
    · by_cases hr : r ∈ T
      · have hne : symmDiff T {r} ≠ S := fun e => hT <| by
          rw [← he] at e
          exact symmDiff_left_injective _ e
        simp [cell, hT, hr, hne]
      · simp [cell, hT, hr]
  · simp [cell, ht]

/-- A homogeneous polynomial of degree `k` raises the quantum degree by `2k`. -/
lemma smul_mem_part_of_isHomogeneous {P : μ.Ring} {k : ℕ} (hP : P.IsHomogeneous k) {p : ZMod 2}
    {i j : ℤ} {v : μ.Chain} (hv : v ∈ μ.part n p i j) : P • v ∈ μ.part n p i (j + 2 * k) := by
  classical
  intro s S a b h
  change (((P * v s S).coeff a)).coeff b ≠ 0 at h
  rw [coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.antidiagonal a)
    (f := fun x => P.coeff x.1 * (v s S).coeff x.2) fun e => h (by rw [e]; simp)
  obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.1 hne
  have hb : ((v s S).coeff x.2).coeff b ≠ 0 := fun e => hne₂ (MvPolynomial.ext _ _ fun b' => by
    rw [Subsingleton.elim b' b, e, coeff_zero])
  obtain ⟨h₁, h₂, h₃⟩ := hv s S x.2 b hb
  refine ⟨h₁, h₂, ?_⟩
  have hk : x.1.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP hne₁
  rw [← Finset.mem_antidiagonal.1 hx, Finsupp.degree.map_add, hk, ← h₃]
  push_cast
  ring

/-- A cell in a part has homogeneous value. -/
lemma exists_isHomogeneous_of_cell_mem_part {s : Finset (Fin D.numCrossings)}
    {S : Finset (Fin μ.numRows)} {P : μ.Ring} (hP : P ≠ 0) {p : ZMod 2} {i j : ℤ}
    (h : μ.cell s S P ∈ μ.part n p i j) :
    ∃ k : ℕ, P.IsHomogeneous k ∧ (S.card : ZMod 2) = p ∧ resolutionHeight D s = i ∧
      2 * (k : ℤ) + (∑ r ∈ S, μ.rowDegree n s r) - s.card + resolutionShift n D s = j := by
  have key : ∀ a, P.coeff a ≠ 0 → (S.card : ZMod 2) = p ∧ resolutionHeight D s = i ∧
      2 * (a.degree : ℤ) + (∑ r ∈ S, μ.rowDegree n s r) - s.card + resolutionShift n D s = j :=
    fun a ha => h s S a 0 (by
      simp only [cell, Pi.single_eq_same]
      exact fun e => ha (MvPolynomial.ext _ _ fun b => by
        rw [Subsingleton.elim b 0, e, coeff_zero]))
  obtain ⟨a, ha⟩ : ∃ a, P.coeff a ≠ 0 := by
    by_contra hcon
    exact hP (MvPolynomial.ext _ _ fun a => by simpa using not_exists.1 hcon a)
  obtain ⟨h₁, h₂, h₃⟩ := key a ha
  refine ⟨a.degree, fun c hc => ?_, h₁, h₂, h₃⟩
  have := (key c hc).2.2
  have e : c.degree = a.degree := by omega
  rw [Finsupp.degree_eq_weight_one] at e ⊢
  exact e

lemma baseChain_mem_part : μ.baseChain ∈ μ.part n 0 0 (resolutionShift n D ∅) := by
  classical
  intro s S a b h
  obtain rfl : s = ∅ := by_contra fun hs => h (by simp [baseChain, hs])
  obtain rfl : S = ∅ := by_contra fun hS => h (by simp [baseChain, hS])
  obtain rfl : a = 0 := by_contra fun ha => h (by simp [baseChain, coeff_one, Ne.symm ha])
  simp [resolutionHeight]

lemma addArc_mem_part (j : Fin μ.arcs.length) {p : ZMod 2} {i k : ℤ} {v : μ.Chain}
    (hv : v ∈ μ.part n p i k) : μ.addArc j v ∈ μ.part n (p + 1) i (k + (1 - n)) :=
  μ.rowUp_mem_part n hv fun s _ => μ.rowDegree_arcRow n s j

/-- The cell of one arc. -/
lemma cell_singleton (j : Fin μ.arcs.length) :
    μ.cell ∅ {Fin.natAdd _ j} 1 = μ.addArc j μ.baseChain := by
  rw [baseChain_eq, addArc_cell _ (Finset.notMem_empty _), insert_empty_eq]
  simp [koszulSign, Finset.filter_singleton]

/-- The cell of two arcs, up to their sign. -/
lemma cell_pair {i j : Fin μ.arcs.length} (h : i ≠ j) :
    let r : Fin μ.arcs.length → Fin μ.numRows := Fin.natAdd _
    μ.addArc i (μ.addArc j μ.baseChain) =
      (koszulSign {r i, r j} (r i) : μ.Ring) • μ.cell ∅ {r i, r j} 1 := by
  intro r
  have hne : r i ≠ r j := fun e => h (Fin.natAdd_injective _ _ e)
  rw [← cell_singleton, addArc_cell _ (Finset.notMem_singleton.2 hne), cell_smul]

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D') (n : ℕ)

/-- The marks outside renamed, those inside sent to zero. -/
def markHom : L.marking.Ring →ₐ[MvPolynomial (Fin 0) ℚ] L.marking'.Ring :=
  aeval fun m => (L.marks m).elim 0 X

lemma markHom_X {m : L.marking.InternalMark} {m' : L.marking'.InternalMark} (h : m' ∈ L.marks m) :
    L.markHom (X m) = X m' := by
  simp [markHom, show L.marks m = some m' from h]

/-- Renaming keeps the degree. -/
lemma isHomogeneous_markHom {P : L.marking.Ring} {k : ℕ} (hP : P.IsHomogeneous k) :
    (L.markHom P).IsHomogeneous k := by
  have h := hP.aeval (R := MvPolynomial (Fin 0) ℚ) (n := 1)
    (fun m => (L.marks m).elim (0 : L.marking'.Ring) X) fun m => by
      cases L.marks m
      exacts [MvPolynomial.isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at h

/-- The value at the origin is kept by renaming. -/
lemma constantCoeff_markHom (P : L.marking.Ring) :
    constantCoeff (L.markHom P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [markHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, constantCoeff_X, mul_zero]
    cases h : L.marks m <;> simp [markHom, h]

variable {L} in
/-- If all marks of the first diagram are outside, a map linear over the outside is semilinear
for the renaming. -/
lemma IsOutsideLinear.map_smul_markHom {p h : ZMod 2}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsOutsideLinear p h f)
    (hall : ∀ m, L.marks m ≠ none) (P : L.marking.Ring) (v : L.marking.Chain) :
    f (P • v) = L.markHom P • f v := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C a =>
    rw [show L.markHom (C a) = C a from aeval_C _ a, LinkMarking.C_smul_eq, LinkMarking.C_smul_eq,
      map_smul]
  | add p q hp hq => rw [add_smul, map_add, map_add, add_smul, hp, hq]
  | mul_X p m hp =>
    obtain ⟨m', hm⟩ := Option.ne_none_iff_exists'.1 (hall m)
    rw [mul_smul, hp, hf.1 m m' hm, map_mul, L.markHom_X hm, mul_smul]

/-- The row of an arc is inside exactly if the arc is. -/
lemma natAdd_mem_innerRows (j : Fin L.marking.arcs.length) :
    Fin.natAdd _ j ∈ L.innerRows ↔ L.arcs j = none := by
  rw [L.mem_innerRows, Option.eq_none_iff_forall_not_mem]
  constructor
  · exact fun h j' hj => h _ (.inr ⟨j, j', hj, rfl, rfl⟩)
  · rintro h r' (⟨c, c', t, -, e, -⟩ | ⟨i, i', hi, e, -⟩)
    · exact absurd (congrArg Fin.val e).symm
        (Nat.ne_of_lt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))
    · obtain rfl := Fin.natAdd_injective _ _ e
      exact h i' hi

variable {L}

/-- With every crossing outside, the rows inside are those of arcs inside. -/
lemma exists_of_mem_innerRows (hcr : ∀ c, L.crossings c ≠ none) {r : Fin L.marking.numRows}
    (hr : r ∈ L.innerRows) : ∃ j, L.arcs j = none ∧ r = Fin.natAdd _ j := by
  induction r using Fin.addCases with
  | left r =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨c', hc⟩ := Option.ne_none_iff_exists'.1 (hcr c)
    exact absurd (.inl ⟨c, c', t, hc, rfl, rfl⟩) (L.mem_innerRows.1 hr _)
  | right j => exact ⟨j, (L.natAdd_mem_innerRows j).1 hr, rfl⟩

/-- With every crossing outside, the rows inside are those of a list of the arcs inside. -/
lemma innerRows_eq (hcr : ∀ c, L.crossings c ≠ none) (t : Finset (Fin L.marking.arcs.length))
    (ht : ∀ j, j ∈ t ↔ L.arcs j = none) :
    L.innerRows = t.map (Fin.natAddEmb _) := by
  ext r
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := exists_of_mem_innerRows hcr hr
    exact Finset.mem_map.2 ⟨j, (ht j).2 hj, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hr
    exact (L.natAdd_mem_innerRows j).2 ((ht j).1 hj)

lemma cell_mem_outerFree {S : Finset (Fin L.marking.numRows)} (hS : S ⊆ L.innerRows)
    (P : L.marking.Ring) : L.marking.cell ∅ S P ∈ L.outerFree := by
  intro s T h
  by_contra hne
  obtain rfl : s = ∅ := by_contra fun hs => hne (by simp [LinkMarking.cell, hs])
  obtain rfl : T = S := by_contra fun hT => hne (by simp [LinkMarking.cell, hT])
  rcases h with ⟨c, hc, -⟩ | ⟨r, hr, r', hm⟩
  · exact absurd hc (Finset.notMem_empty c)
  · exact L.mem_innerRows.1 (hS hr) r' hm

lemma baseChain_mem_outerFree : L.marking.baseChain ∈ L.outerFree :=
  cell_mem_outerFree (Finset.empty_subset _) 1

/-- An arc inside keeps chains free of the outside. -/
lemma addArc_mem_outerFree {j : Fin L.marking.arcs.length} (hj : L.arcs j = none)
    {v : L.marking.Chain} (hv : v ∈ L.outerFree) : L.marking.addArc j v ∈ L.outerFree := by
  intro s S h
  rw [LinkMarking.addArc, LinkMarking.rowUp_apply_apply]
  split_ifs with hr
  · refine mul_eq_zero_of_right _ (hv _ _ ?_)
    rcases h with h | ⟨r, hrS, r', hm⟩
    · exact .inl h
    · refine .inr ⟨r, Finset.mem_symmDiff.2 (.inl ⟨hrS, ?_⟩), r', hm⟩
      rw [Finset.mem_singleton]
      rintro rfl
      exact L.mem_innerRows.1 ((L.natAdd_mem_innerRows j).2 hj) r' hm
  · rfl

open scoped Classical in
/-- With every crossing outside, a chain free of the outside is the sum of its cells on rows
inside. -/
lemma eq_sum_cell (hcr : ∀ c, L.crossings c ≠ none) {v : L.marking.Chain} (hv : v ∈ L.outerFree) :
    v = ∑ S ∈ L.innerRows.powerset, L.marking.cell ∅ S (v ∅ S) := by
  funext s T
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hs : s = ∅
  · subst hs
    by_cases hT : T ⊆ L.innerRows
    · rw [Finset.sum_eq_single T (fun S _ hS => by simp [LinkMarking.cell, Ne.symm hS])
        fun h => absurd (Finset.mem_powerset.2 hT) h]
      simp [LinkMarking.cell]
    · obtain ⟨r, hr, hr'⟩ := Finset.not_subset.1 hT
      obtain ⟨r', hm⟩ := not_forall.1 (mt L.mem_innerRows.2 hr')
      rw [hv ∅ T (.inr ⟨r, hr, r', not_not.1 hm⟩), Finset.sum_eq_zero]
      intro S hS
      have hne : T ≠ S := fun e => hT (e ▸ Finset.mem_powerset.1 hS)
      simp [LinkMarking.cell, hne]
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hs
    rw [hv s T (.inl ⟨c, hc, hcr c⟩), Finset.sum_eq_zero]
    intro S _
    simp [LinkMarking.cell, hs]

open scoped Classical in
variable (L) in
/-- A map linear over the outside with given values on the cells inside, for coefficients
renamed by a map that is semilinear in the marks outside. -/
theorem exists_isOutsideLinear_of_values (p : ZMod 2) (τ : L.marking.Ring →ₗ[ℚ] L.marking'.Ring)
    (hτ : ∀ m m', m' ∈ L.marks m → ∀ P, τ (X m * P) = X m' * τ P)
    (val : Finset (Fin L.marking.numRows) → L.marking'.Chain)
    (hval : ∀ S ∈ L.innerRows.powerset, val S ∈ L.symm.outerFree) :
    ∃ f, L.IsOutsideLinear p 0 f ∧
      ∀ S ⊆ L.innerRows, ∀ P, f (L.marking.cell ∅ S P) = τ P • val S := by
  let g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain :=
    ∑ S ∈ L.innerRows.powerset,
      ((LinearMap.toSpanSingleton L.marking'.Ring L.marking'.Chain (val S)).restrictScalars ℚ) ∘ₗ
        τ ∘ₗ LinearMap.proj S ∘ₗ LinearMap.proj (∅ : Finset (Fin D.numCrossings))
  have hg : ∀ v, g v = ∑ S ∈ L.innerRows.powerset, τ (v ∅ S) • val S := fun v => by
    simp [g]
  obtain ⟨f, hf, hfg⟩ := L.exists_isOutsideLinear p 0 g
    (fun m m' hm v _ => by
      simp only [hg, Pi.smul_apply, smul_eq_mul, hτ m m' hm, Finset.smul_sum, smul_smul])
    (fun v _ => by
      rw [hg]
      exact sum_mem fun S hS => Submodule.smul_mem _ _ (hval S hS))
  refine ⟨f, hf, fun S hS P => ?_⟩
  rw [hfg _ (cell_mem_outerFree hS P), hg,
    Finset.sum_eq_single S (fun T _ hT => by simp [LinkMarking.cell, hT])
      fun h => absurd (Finset.mem_powerset.2 hS) h]
  simp [LinkMarking.cell]

variable {n} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

open scoped Classical in
/-- The degree of a map with given values on the cells inside. -/
theorem IsOutsideLinear.isHomogeneous_of_values (hcr : ∀ c, L.crossings c ≠ none)
    {a b p : ZMod 2} {q d : ℤ} (hf : L.IsOutsideLinear a b f)
    (τ : L.marking.Ring →ₗ[ℚ] L.marking'.Ring)
    (hτ : ∀ P k, P.IsHomogeneous k → τ P = 0 ∨
      ∃ k' : ℕ, (τ P).IsHomogeneous k' ∧ 2 * (k' : ℤ) = 2 * k + d)
    (val : Finset (Fin L.marking.numRows) → L.marking'.Chain)
    (hfval : ∀ S ⊆ L.innerRows, ∀ P, f (L.marking.cell ∅ S P) = τ P • val S)
    (hval : ∀ S ⊆ L.innerRows, val S ∈ L.marking'.part n (S.card + p) 0
      (S.card * (1 - (n : ℤ)) + resolutionShift n D ∅ + q - d)) :
    L.IsHomogeneous n p 0 q f := by
  refine hf.isHomogeneous_of_outerFree fun p₀ i j v hv hfree => ?_
  rw [eq_sum_cell hcr hfree, map_sum]
  refine L.marking'.sum_mem_part n _ _ fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  rw [hfval S hS']
  by_cases hP : v ∅ S = 0
  · rw [hP, map_zero, zero_smul]
    exact L.marking'.zero_mem_part n
  obtain ⟨k, hk, h₁, h₂, h₃⟩ := L.marking.exists_isHomogeneous_of_cell_mem_part n hP
    (L.marking.cell_mem_part n hv ∅ S)
  rcases hτ _ k hk with h | ⟨k', hk', hd⟩
  · rw [h, zero_smul]
    exact L.marking'.zero_mem_part n
  have hsum : ∑ r ∈ S, L.marking.rowDegree n ∅ r = S.card * (1 - (n : ℤ)) := by
    rw [Finset.sum_congr rfl fun r hr => ?_, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨l, -, rfl⟩ := exists_of_mem_innerRows hcr (hS' hr)
    exact L.marking.rowDegree_arcRow n ∅ l
  have h := L.marking'.smul_mem_part_of_isHomogeneous n hk' (hval S hS')
  have hi : i = 0 := by rw [← h₂]; simp [resolutionHeight]
  rw [h₁, hd] at h
  have hj : j + q = S.card * (1 - (n : ℤ)) + resolutionShift n D ∅ + q - d + (2 * k + d) := by
    have e : 2 * (k : ℤ) + S.card * (1 - (n : ℤ)) -
        ((∅ : Finset (Fin D.numCrossings)).card : ℤ) + resolutionShift n D ∅ = j :=
      (congrArg (fun x : ℤ => 2 * (k : ℤ) + x - ((∅ : Finset (Fin D.numCrossings)).card : ℤ) +
        resolutionShift n D ∅) hsum).symm.trans h₃
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at e
    linarith
  rw [hi, add_zero, hj]
  exact h

/-- Without a crossing inside, the differential of the cube has no part inside. -/
lemma innerEdge_eq_zero (hcr : ∀ c, L.crossings c ≠ none) : L.innerEdge n = 0 :=
  Finset.sum_eq_zero fun c hc => absurd (L.mem_innerCrossings.1 hc) (hcr c)

/-- With no crossing inside, a map is a chain map if it commutes with the differentials inside on
the chains free of the outside. -/
theorem IsOutsideLinear.isChainMap_of_inner (hcr : ∀ c, L.crossings c ≠ none)
    (hcr' : ∀ c, L.symm.crossings c ≠ none) {p : ZMod 2} {q : ℤ} (hf : L.IsOutsideLinear p 0 f)
    (hq : L.IsHomogeneous n p 0 q f)
    (hd : ∀ v ∈ L.outerFree, L.innerTotal' n (f v) = (-1 : ℚ) ^ p.val • f (L.innerTotal n v)) :
    L.IsChainMap n p q f := by
  refine ⟨hf, hq, hf.totalDifferential_comp_iff.2 hd, 0, isOutsideLinear_zero _ _ _,
    fun _ _ _ v _ => L.marking'.zero_mem_part n,
    (hf.edgeDifferential_comp_iff (isOutsideLinear_zero _ _ _)).2 fun v _ => ?_⟩
  have h₀ : L.innerEdge n v = 0 := LinearMap.congr_fun (innerEdge_eq_zero hcr) v
  have h₀' : L.innerEdge' n (f v) = 0 :=
    LinearMap.congr_fun (innerEdge_eq_zero (L := L.symm) hcr') (f v)
  simp [h₀, h₀']

/-- The polynomial of an arc between two marks has no constant term. -/
lemma constantCoeff_arcPolynomial_X (hn : 0 < n) (m l : L.marking.InternalMark) :
    constantCoeff (arcPolynomial n (X m : L.marking.Ring) (X l)) = 0 := by
  rw [map_arcPolynomial, constantCoeff_X, constantCoeff_X, arcPolynomial]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · simp [zero_pow hn.ne']
  · simp [zero_pow hi'.ne']

/-- The differential inside has no constant term. -/
lemma constantCoeff_innerTotal (hn : 0 < n) (hcr : ∀ c, L.crossings c ≠ none)
    (v : L.marking.Chain) (s : Finset (Fin D.numCrossings)) (S : Finset (Fin L.marking.numRows)) :
    constantCoeff (L.innerTotal n v s S) = 0 := by
  rw [innerTotal, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨j, -, rfl⟩ := exists_of_mem_innerRows hcr hr
  obtain ⟨m, l, e, -⟩ := L.marking.exists_arc_eq j
  rw [LinkMarking.rowTerm_arc_apply, e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, constantCoeff_X,
    sub_self, zero_mul, add_zero]
  rw [constantCoeff_arcPolynomial_X hn, zero_mul]

/-- A map linear over the outside is not null-homotopic if on some chain free of the outside its
value has a constant term, while the differential inside of that chain goes under every homotopy
to a chain with none. -/
theorem IsOutsideLinear.not_isNullHomotopic (hn : 0 < n) (hcr : ∀ c, L.crossings c ≠ none)
    (hcr' : ∀ c, L.symm.crossings c ≠ none) {p : ZMod 2} {q : ℤ} (hf : L.IsOutsideLinear p 0 f)
    {v : L.marking.Chain} (hv : v ∈ L.outerFree) {s : Finset (Fin D'.numCrossings)}
    {S : Finset (Fin L.marking'.numRows)} (hne : constantCoeff (f v s S) ≠ 0)
    (hzero : ∀ K : L.marking.Chain →ₗ[ℚ] L.marking'.Chain, L.IsOutsideLinear (p + 1) 0 K →
      constantCoeff (K (L.innerTotal n v) s S) = 0) :
    ¬ L.IsNullHomotopic n p q f := by
  rintro ⟨H, K, hH, -, -, hK, -, he⟩
  have e := ((hf.nullHomotopy_iff hH hK).1 he) v hv
  have h₀ : L.innerEdge n v = 0 := LinearMap.congr_fun (innerEdge_eq_zero hcr) v
  have h₀' : L.innerEdge' n (H v) = 0 :=
    LinearMap.congr_fun (innerEdge_eq_zero (L := L.symm) hcr') (H v)
  rw [h₀, h₀', map_zero, zero_add, zero_add] at e
  refine hne ?_
  rw [e, Pi.add_apply, Pi.add_apply, map_add, Pi.smul_apply, Pi.smul_apply]
  refine (congrArg₂ (· + ·) (constantCoeff_innerTotal (L := L.symm) hn hcr' (K v) s S) ?_).trans
    (add_zero _)
  rw [← algebraMap_smul L.marking'.Ring, smul_eq_mul, map_mul]
  exact mul_eq_zero_of_right _ (hzero K hK)

/-- Where all crossings and marks are outside, a map linear over the outside is not
null-homotopic if on some chain free of the outside its value has a constant term. -/
theorem IsOutsideLinear.not_isNullHomotopic_of_marks (hn : 0 < n)
    (hcr : ∀ c, L.crossings c ≠ none) (hcr' : ∀ c, L.symm.crossings c ≠ none)
    (hall : ∀ m, L.marks m ≠ none) {p : ZMod 2} {q : ℤ} (hf : L.IsOutsideLinear p 0 f)
    {v : L.marking.Chain} (hv : v ∈ L.outerFree) {s : Finset (Fin D'.numCrossings)}
    {S : Finset (Fin L.marking'.numRows)} (hne : constantCoeff (f v s S) ≠ 0) :
    ¬ L.IsNullHomotopic n p q f :=
  hf.not_isNullHomotopic hn hcr hcr' hv hne fun K hK => by
    rw [innerTotal, LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨j, -, rfl⟩ := exists_of_mem_innerRows hcr hr
    obtain ⟨m, l, e, -⟩ := L.marking.exists_arc_eq j
    rw [LinkMarking.rowTerm_arc_apply, e, map_add, hK.map_smul_markHom hall,
      hK.map_smul_markHom hall]
    simp [constantCoeff_markHom, constantCoeff_arcPolynomial_X hn]

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
