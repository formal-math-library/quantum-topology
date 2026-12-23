import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseInside
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The unit and the trace are chain maps that are not null

On a replacement made by a birth the unit exists, and on one made by a death the trace. Any such
map anticommutes with the factorizations, has quantum degree `1 - n`, and is not null-homotopic
when `n` is positive.

## Main results

* `exists_isUnitMap`, `IsUnitMap.isChainMap`, `IsUnitMap.not_isNullHomotopic`;
* `exists_isCounitMap`, `IsCounitMap.isChainMap`, `IsCounitMap.not_isNullHomotopic`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

namespace DiagramMatching

open Outside MvPolynomial

variable {E : LinkDiagram} {n : ℕ}

section Birth

variable {L : DiagramMatching E E.addCircle}

/-- Every crossing, and every mark before, is outside a birth, and no arc before is inside. -/
lemma IsBirth.outside (hL : IsBirth E L) :
    (∀ c, L.crossings c ≠ none) ∧ (∀ c, L.symm.crossings c ≠ none) ∧
      (∀ m, L.marks m ≠ none) ∧ ∀ j, L.arcs j ≠ none := by
  have hc : ∀ c, c ∈ L.crossings c := fun c => (hL.1 c c).2 ⟨Finset.notMem_empty _, rfl⟩
  refine ⟨fun c h => ?_, fun c h => ?_, fun m h => ?_, fun j h => ?_⟩
  · exact Option.not_mem_none _ (h ▸ hc c)
  · exact Option.not_mem_none _ (h ▸ (PEquiv.mem_iff_mem L.crossings).2 (hc c))
  · obtain ⟨z, hz, -⟩ := (hL.2.2.2.2.1 m).1 h
    exact absurd hz List.not_mem_nil
  · exact ((Nat.card_eq_zero.1 hL.2.2.2.2.2.2.2.2.1).resolve_right fun h' =>
      not_finite_iff_infinite.2 h' inferInstance).elim ⟨j, h⟩

/-- Inside after a birth are one mark and the arc from it to itself. -/
lemma IsBirth.exists_loop (hL : IsBirth E L) :
    ∃ (m : L.marking'.InternalMark) (j : Fin L.marking'.arcs.length),
      L.marks.symm m = none ∧ L.arcs.symm j = none ∧
      L.marking'.arcs.get j = (X m, X m) ∧ (∀ j', L.arcs.symm j' = none → j' = j) ∧
      ∀ m', L.marks.symm m' = none → m' = m := by
  obtain ⟨-, -, -, -, -, hside, -, hone, -, hcard⟩ := hL
  let k : Fin E.addCircle.numFreeCircles := Fin.last E.numFreeCircles
  let m : L.marking'.InternalMark := .inr ⟨k, ⟨0, L.circleMarks_pos' k⟩⟩
  have hm : L.marks.symm m = none := (hside m).2 ⟨_, List.mem_singleton_self _, rfl⟩
  have huniq : ∀ m', L.marks.symm m' = none → m' = m := fun m' h => by
    obtain ⟨z, hz, hzm⟩ := (hside m').1 h
    obtain rfl := List.mem_singleton.1 hz
    exact hone _ (List.mem_singleton_self _) m' m hzm rfl
  have hsize : L.marking'.circleMarks k = 1 := by
    by_contra hne
    have h1 : 1 < L.marking'.circleMarks k :=
      lt_of_le_of_ne (L.circleMarks_pos' k) (Ne.symm hne)
    have h := hone _ (List.mem_singleton_self _) (.inr ⟨k, ⟨1, h1⟩⟩) m rfl rfl
    have h' := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
    simp at h'
  let j := L.marking'.circleRow L.circleMarks_pos' k
  obtain ⟨i, hi⟩ := LinkMarking.IsOnCircle.exists_eq
    (L.marking'.isOnCircle_circleRow L.circleMarks_pos' k)
  have hget : L.marking'.arcs.get j = (X m, X m) := by
    refine hi.trans (Prod.ext ?_ ?_) <;> refine congrArg X (congrArg Sum.inr ?_) <;>
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    · show (_ + 1) % _ = 0
      exact (congrArg ((i.1 + 1) % ·) hsize).trans (Nat.mod_one _)
    · show (i : ℕ) = 0
      exact Nat.lt_one_iff.1 (Nat.lt_of_lt_of_eq i.2 hsize)
  have hj : L.arcs.symm j = none := by
    rw [Option.eq_none_iff_forall_not_mem]
    intro i' hi'
    obtain ⟨a, a', b, b', ha, -, -, e⟩ := L.arc_eq i' j ((PEquiv.mem_iff_mem _).1 hi')
    obtain rfl : m = a' := X_injective (congrArg Prod.fst (hget.symm.trans e))
    exact Option.not_mem_none _ (hm ▸ (PEquiv.mem_iff_mem L.marks).2 ha)
  refine ⟨m, j, hm, hj, hget, fun j' hj' => ?_, huniq⟩
  have := (Nat.card_eq_one_iff_unique.1 hcard).1
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨j', hj'⟩ : {j // L.arcs.symm j = none}) ⟨j, hj⟩)

open scoped Classical in
/-- No row is inside before a birth. -/
lemma IsBirth.innerRows_eq (hL : IsBirth E L) : L.innerRows = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hr =>
    have ⟨j, hj, _⟩ := exists_of_mem_innerRows hL.outside.1 hr
    hL.outside.2.2.2 j hj

/-- The differential inside after a birth. -/
lemma IsBirth.innerTotal'_apply (hL : IsBirth E L) {m : L.marking'.InternalMark}
    {j : Fin L.marking'.arcs.length} (hj : L.arcs.symm j = none)
    (hget : L.marking'.arcs.get j = (X m, X m)) (v : L.marking'.Chain) :
    L.innerTotal' n v =
      arcPolynomial n (X m : L.marking'.Ring) (X m) • L.marking'.addArc j v := by
  classical
  obtain ⟨m₀, j₀, -, -, -, huniq, -⟩ := hL.exists_loop
  have hrows : L.innerRows' = {Fin.natAdd _ j} := by
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨(L.symm.natAdd_mem_innerRows j).2 hj, fun r hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_innerRows (L := L.symm) hL.outside.2.1 hr
    exact congrArg (Fin.natAdd _) ((huniq i hi).trans (huniq j hj).symm)
  rw [innerTotal', hrows, Finset.sum_singleton, LinkMarking.rowTerm_arc_apply, hget]
  simp only [sub_self, zero_smul, add_zero]

variable {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- The value of a unit on the chains free of the outside. -/
lemma IsUnitMap.apply_eq (hf : L.IsUnitMap f) {v : L.marking.Chain} (hv : v ∈ L.outerFree) :
    f v = L.markHom (v ∅ ∅) • f L.marking.baseChain := by
  classical
  obtain ⟨hL, hlin, -⟩ := hf
  obtain ⟨hcr, -, hall, -⟩ := IsBirth.outside hL
  conv_lhs => rw [eq_sum_cell hcr hv, IsBirth.innerRows_eq hL]
  rw [Finset.powerset_empty, Finset.sum_singleton, ← mul_one (v ∅ ∅), LinkMarking.cell_smul,
    hlin.map_smul_markHom hall, mul_one]
  rfl

/-- A unit anticommutes with the factorizations inside. -/
lemma IsUnitMap.innerTotal_comm (hf : L.IsUnitMap f) :
    ∀ v ∈ L.outerFree, L.innerTotal' n (f v) = (-1 : ℚ) ^ (1 : ZMod 2).val •
      f (L.innerTotal n v) := by
  classical
  intro v hv
  rw [hf.apply_eq hv]
  obtain ⟨hL, -, j, hj, hbase⟩ := hf
  obtain ⟨m, j₀, -, -, hget, huniq, -⟩ := IsBirth.exists_loop hL
  obtain rfl := huniq j hj
  have h₀ : L.innerTotal n v = 0 := by
    rw [innerTotal, IsBirth.innerRows_eq hL, Finset.sum_empty, LinearMap.zero_apply]
  rw [h₀, map_zero, smul_zero, IsBirth.innerTotal'_apply hL hj hget, LinkMarking.addArc_smul,
    hbase, LinkMarking.addArc_addArc_self, smul_zero, smul_zero]

/-- The quantum degree of a unit is `1 - n`. -/
lemma IsUnitMap.isHomogeneous (hf : L.IsUnitMap f) :
    L.IsHomogeneous n 1 0 ((1 - (n : ℤ)) * (MovieStep.birth E).degree) f := by
  classical
  obtain ⟨hL, hlin, j, hj, hbase⟩ := hf
  obtain ⟨hcr, -, hall, -⟩ := IsBirth.outside hL
  refine hlin.isHomogeneous_of_values hcr (p := 1) (d := 0)
    (L.markHom.toLinearMap.restrictScalars ℚ)
    (fun P k hP => .inr ⟨k, L.isHomogeneous_markHom hP, (add_zero _).symm⟩)
    (fun S => f (L.marking.cell ∅ S 1))
    (fun S _ P => by
      conv_lhs => rw [← mul_one P, LinkMarking.cell_smul, hlin.map_smul_markHom hall]
      rfl)
    fun S hS => ?_
  rw [IsBirth.innerRows_eq hL] at hS
  obtain rfl := Finset.subset_empty.1 hS
  show f L.marking.baseChain ∈ _
  rw [hbase, show (1 - (n : ℤ)) * (MovieStep.birth E).degree = 1 - (n : ℤ) from mul_one _,
    Finset.card_empty, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_add, sub_zero]
  have h := L.marking'.addArc_mem_part n j (L.marking'.baseChain_mem_part n)
  simp only [zero_add] at h ⊢
  exact h

/-- A unit is a chain map. -/
theorem IsUnitMap.isChainMap (hf : L.IsUnitMap f) :
    L.IsChainMap n 1 ((1 - (n : ℤ)) * (MovieStep.birth E).degree) f :=
  hf.2.1.isChainMap_of_inner (IsBirth.outside hf.1).1 (IsBirth.outside hf.1).2.1
    hf.isHomogeneous hf.innerTotal_comm

/-- A unit is not null-homotopic. -/
theorem IsUnitMap.not_isNullHomotopic (hn : 0 < n) (hf : L.IsUnitMap f) (q : ℤ) :
    ¬ L.IsNullHomotopic n 1 q f := by
  classical
  obtain ⟨hL, hlin, j, hj, hbase⟩ := hf
  obtain ⟨hcr, hcr', -, -⟩ := IsBirth.outside hL
  refine hlin.not_isNullHomotopic hn hcr hcr' baseChain_mem_outerFree
    (s := ∅) (S := {Fin.natAdd _ j}) ?_ fun K _ => ?_
  · rw [hbase, ← LinkMarking.cell_singleton]
    simp [LinkMarking.cell]
  · rw [innerTotal, IsBirth.innerRows_eq hL, Finset.sum_empty, LinearMap.zero_apply, map_zero]
    exact map_zero _

open scoped Classical in
/-- Every replacement made by a birth has a unit. -/
theorem exists_isUnitMap (hL : L.IsMadeBy (.birth E)) : ∃ f, L.IsUnitMap f := by
  obtain ⟨m, j, -, hj, -, -, -⟩ := IsBirth.exists_loop hL
  obtain ⟨f, hf, hfv⟩ := L.exists_isOutsideLinear_of_values 1
    (L.markHom.toLinearMap.restrictScalars ℚ) (fun l l' hl P => by simp [L.markHom_X hl])
    (fun _ => L.marking'.addArc j L.marking'.baseChain)
    fun _ _ => addArc_mem_outerFree (L := L.symm) hj (baseChain_mem_outerFree (L := L.symm))
  refine ⟨f, hL, hf, j, hj, ?_⟩
  rw [LinkMarking.baseChain_eq, hfv ∅ (Finset.empty_subset _)]
  simp

end Birth

section Death

variable {L : DiagramMatching E.addCircle E}

/-- The coefficient of the power `n - 1` of the mark `m`, renamed. -/
def traceCoeff (L : DiagramMatching E.addCircle E) (n : ℕ) (m : L.marking.InternalMark) :
    L.marking.Ring →ₗ[ℚ] L.marking'.Ring where
  toFun P := if n = 0 then 0 else L.markHom (P.divMonomial (Finsupp.single m (n - 1)))
  map_add' P Q := by
    split
    · exact (add_zero 0).symm
    · rw [add_divMonomial, map_add]
  map_smul' q P := by
    simp only [RingHom.id_apply]
    split
    · exact (smul_zero q).symm
    · rw [show (q • P).divMonomial (Finsupp.single m (n - 1)) =
        q • P.divMonomial (Finsupp.single m (n - 1)) from
          MvPolynomial.ext _ _ fun a => by simp [coeff_divMonomial]]
      exact map_rat_smul L.markHom.toAddMonoidHom q _

/-- Outside marks come out of the trace. -/
lemma traceCoeff_X_mul {m l : L.marking.InternalMark} {l' : L.marking'.InternalMark}
    (hm : L.marks m = none) (hl : l' ∈ L.marks l) (P : L.marking.Ring) :
    L.traceCoeff n m (X l * P) = X l' * L.traceCoeff n m P := by
  classical
  have hne : l ≠ m := fun h => Option.not_mem_none _ (hm ▸ h ▸ hl)
  show (if n = 0 then 0 else _) = X l' * (if n = 0 then 0 else _)
  split
  · exact (mul_zero _).symm
  · rw [← L.markHom_X hl, ← map_mul]
    refine congrArg _ (MvPolynomial.ext _ _ fun a => ?_)
    rw [coeff_divMonomial, coeff_X_mul', coeff_X_mul']
    by_cases ha : l ∈ a.support
    · have ha' : l ∈ (Finsupp.single m (n - 1) + a).support := by
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at ha ⊢
        omega
      rw [if_pos ha, if_pos ha', coeff_divMonomial]
      congr 1
      ext x
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply]
      rcases eq_or_ne x l with rfl | hx
      · simp [Finsupp.single_eq_of_ne hne]
      · simp [Finsupp.single_eq_of_ne hx]
    · have ha' : l ∉ (Finsupp.single m (n - 1) + a).support := by
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, ne_eq, not_not] at ha ⊢
        rw [Finsupp.single_eq_of_ne hne, ha, add_zero]
      rw [if_neg ha, if_neg ha']

/-- The trace of a power of the mark inside. -/
lemma traceCoeff_X_pow {m : L.marking.InternalMark} (hm : L.marks m = none) (k : ℕ) :
    L.traceCoeff n m (X m ^ k) = if k + 1 = n then 1 else 0 := by
  show (if n = 0 then 0 else _) = _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [if_neg hn.ne', X_pow_eq_monomial]
  by_cases hk : n - 1 ≤ k
  · rw [show Finsupp.single m k = Finsupp.single m (n - 1) + Finsupp.single m (k - (n - 1)) by
      rw [← Finsupp.single_add, Nat.add_sub_cancel' hk]]
    rw [monomial_add_single, divMonomial_monomial_mul, map_pow]
    have h0 : L.markHom (X m) = 0 := by simp [markHom, hm]
    by_cases hk' : k + 1 = n
    · rw [if_pos hk', show k - (n - 1) = 0 by omega, pow_zero]
    · rw [if_neg hk', h0, zero_pow (by omega)]
  · rw [if_neg (by omega), show (monomial (Finsupp.single m k) (1 : MvPolynomial (Fin 0) ℚ)
        ).divMonomial (Finsupp.single m (n - 1)) = 0 from MvPolynomial.ext _ _ fun a => by
      rw [coeff_divMonomial, coeff_zero, coeff_monomial, if_neg]
      intro h
      have := DFunLike.congr_fun h m
      simp at this
      omega, map_zero]

/-- The trace of a multiple of the power `n` of the mark inside vanishes. -/
lemma traceCoeff_mul_X_pow_self {m : L.marking.InternalMark} (hm : L.marks m = none)
    (P : L.marking.Ring) : L.traceCoeff n m (P * X m ^ n) = 0 := by
  show (if n = 0 then 0 else _) = _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [if_neg hn.ne', show n = (n - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel,
    show P * (X m ^ (n - 1) * X m) = monomial (Finsupp.single m (n - 1)) 1 * (P * X m) by
      rw [← X_pow_eq_monomial]; ring,
    divMonomial_monomial_mul, map_mul, show L.markHom (X m) = 0 by simp [markHom, hm], mul_zero]

/-- The trace lowers the degree by `n - 1`. -/
lemma traceCoeff_isHomogeneous {m : L.marking.InternalMark} {P : L.marking.Ring} {k : ℕ}
    (hP : P.IsHomogeneous k) : L.traceCoeff n m P = 0 ∨
      ∃ k' : ℕ, (L.traceCoeff n m P).IsHomogeneous k' ∧
        2 * (k' : ℤ) = 2 * k + -(2 * ((n : ℤ) - 1)) := by
  show (if n = 0 then 0 else _) = (0 : L.marking'.Ring) ∨
    ∃ k' : ℕ, (if n = 0 then (0 : L.marking'.Ring) else _).IsHomogeneous k' ∧ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .inl rfl
  rw [if_neg hn.ne']
  have hdeg : ∀ a, (P.divMonomial (Finsupp.single m (n - 1))).coeff a ≠ 0 →
      n - 1 + a.degree = k := by
    intro a ha
    rw [coeff_divMonomial] at ha
    have h := hP ha
    rw [← Finsupp.degree_single m (n - 1), ← Finsupp.degree.map_add,
      Finsupp.degree_eq_weight_one]
    exact h
  by_cases hk : n - 1 ≤ k
  · refine .inr ⟨k - (n - 1), L.isHomogeneous_markHom fun a ha => ?_, by omega⟩
    have h := hdeg a ha
    have e : a.degree = k - (n - 1) := by omega
    rw [Finsupp.degree_eq_weight_one] at e
    exact e
  · refine .inl ?_
    have h0 : P.divMonomial (Finsupp.single m (n - 1)) = 0 :=
      MvPolynomial.ext _ _ fun a => by
        rw [coeff_zero]
        by_contra ha
        have := hdeg a ha
        omega
    rw [h0, map_zero]

/-- The mark and the arc inside before a death. -/
lemma exists_loop_of_death (hL : L.IsMadeBy (.death E)) :
    ∃ (m : L.marking.InternalMark) (j : Fin L.marking.arcs.length),
      L.marks m = none ∧ L.arcs j = none ∧ L.marking.arcs.get j = (X m, X m) ∧
      (∀ j', L.arcs j' = none → j' = j) ∧ ∀ m', L.marks m' = none → m' = m :=
  IsBirth.exists_loop (L := L.symm) hL

/-- Every crossing is outside a death. -/
lemma crossings_of_death (hL : L.IsMadeBy (.death E)) :
    (∀ c, L.crossings c ≠ none) ∧ ∀ c, L.symm.crossings c ≠ none :=
  have h := IsBirth.outside (L := L.symm) hL
  ⟨h.2.1, h.1⟩

/-- Before a death one row is inside, after it none. -/
lemma innerRows_of_death (hL : L.IsMadeBy (.death E)) {j : Fin L.marking.arcs.length}
    (hj : L.arcs j = none) :
    L.innerRows = {Fin.natAdd _ j} ∧ L.innerRows' = ∅ := by
  classical
  obtain ⟨m, j₀, -, -, -, huniq, -⟩ := exists_loop_of_death hL
  refine ⟨Finset.eq_singleton_iff_unique_mem.2
    ⟨(L.natAdd_mem_innerRows j).2 hj, fun r hr => ?_⟩, IsBirth.innerRows_eq (L := L.symm) hL⟩
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_innerRows (crossings_of_death hL).1 hr
  exact congrArg (Fin.natAdd _) ((huniq i hi).trans (huniq j hj).symm)

variable {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A map semilinear in the marks outside is the trace on a chain if it is so on the powers of
the mark inside. -/
lemma map_smul_traceCoeff (hlin : L.IsOutsideLinear 1 0 f) {m : L.marking.InternalMark}
    (hm : L.marks m = none) (huniq : ∀ m', L.marks m' = none → m' = m) {u : L.marking.Chain}
    {z : L.marking'.Chain}
    (hu : ∀ k : ℕ, f ((X m : L.marking.Ring) ^ k • u) = L.traceCoeff n m (X m ^ k) • z)
    (P : L.marking.Ring) : f (P • u) = L.traceCoeff n m P • z := by
  suffices h : ∀ k : ℕ, f ((P * X m ^ k) • u) = L.traceCoeff n m (P * X m ^ k) • z by
    simpa using h 0
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro k
    have e : (C a : L.marking.Ring) * X m ^ k = constantCoeff a • (X m ^ k : L.marking.Ring) := by
      conv_lhs => rw [eq_C_of_isEmpty a]
      exact (Algebra.smul_def (A := L.marking.Ring) (constantCoeff a) (X m ^ k)).symm
    rw [e, smul_assoc, map_smul, hu, map_smul, smul_assoc]
  | add p q hp hq =>
    intro k
    rw [add_mul, add_smul, map_add, map_add, add_smul, hp, hq]
  | mul_X p l hp =>
    intro k
    by_cases hl : L.marks l = none
    · obtain rfl := huniq l hl
      rw [mul_assoc, ← pow_succ']
      exact hp (k + 1)
    · obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.1 hl
      rw [show p * X l * X m ^ k = X l * (p * X m ^ k) by ring, mul_smul, hlin.1 l l' hl', hp,
        traceCoeff_X_mul hm hl', mul_smul]

/-- A trace on the two kinds of chains inside. -/
lemma IsCounitMap.exists_apply_eq {ζ : ℚ} (hf : L.IsCounitMap n ζ f) :
    ∃ (m : L.marking.InternalMark) (j : Fin L.marking.arcs.length),
      L.marks m = none ∧ L.arcs j = none ∧ L.marking.arcs.get j = (X m, X m) ∧
      (∀ P : L.marking.Ring, f (P • L.marking.baseChain) = 0) ∧
      ∀ P : L.marking.Ring, f (P • L.marking.addArc j L.marking.baseChain) =
        L.traceCoeff n m P • ζ • L.marking'.baseChain := by
  obtain ⟨hL, hlin, -, j, m, hj, hm, hv⟩ := hf
  obtain ⟨m₀, j₀, -, -, hget, hjuniq, hmuniq⟩ := exists_loop_of_death hL
  obtain rfl := hjuniq j hj
  obtain rfl := hmuniq m hm
  refine ⟨m, j, hm, hj, hget, fun P => ?_, fun P => ?_⟩
  · rw [map_smul_traceCoeff (n := n) hlin hm hmuniq (z := 0)
      (fun k => (hv k).1.trans (smul_zero _).symm) P, smul_zero]
  · refine map_smul_traceCoeff hlin hm hmuniq (fun k => (hv k).2.trans ?_) P
    rw [traceCoeff_X_pow hm]
    split <;> simp

/-- A trace anticommutes with the factorizations inside. -/
lemma IsCounitMap.innerTotal_comm {ζ : ℚ} (hf : L.IsCounitMap n ζ f) :
    ∀ v ∈ L.outerFree, L.innerTotal' n (f v) = (-1 : ℚ) ^ (1 : ZMod 2).val •
      f (L.innerTotal n v) := by
  classical
  obtain ⟨m, j, hm, hj, hget, hbase, harc⟩ := hf.exists_apply_eq
  obtain ⟨hrows, hrows'⟩ := innerRows_of_death hf.1 hj
  intro v hv
  have h' : L.innerTotal' n (f v) = 0 := by
    rw [innerTotal', hrows', Finset.sum_empty, LinearMap.zero_apply]
  have hpi : arcPolynomial n (X m : L.marking.Ring) (X m) = (n + 1) • X m ^ n := by
    rw [arcPolynomial, Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  have h : f (L.innerTotal n v) = 0 := by
    rw [eq_sum_cell (crossings_of_death hf.1).1 hv, hrows, map_sum, map_sum]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [innerTotal, hrows, Finset.sum_singleton, LinkMarking.rowTerm_arc_apply, hget, sub_self,
      zero_smul, add_zero, ← mul_one (v ∅ S), LinkMarking.cell_smul, LinkMarking.addArc_smul,
      smul_smul]
    rcases Finset.subset_singleton_iff.1 (Finset.mem_powerset.1 hS) with rfl | rfl
    · rw [← LinkMarking.baseChain_eq, harc, hpi, smul_mul_assoc, mul_comm (X m ^ n), map_nsmul,
        traceCoeff_mul_X_pow_self hm, smul_zero, zero_smul]
    · rw [LinkMarking.cell_singleton, LinkMarking.addArc_addArc_self, smul_zero, map_zero]
  rw [h', h, smul_zero]

/-- The quantum degree of a trace is `1 - n`. -/
lemma IsCounitMap.isHomogeneous {ζ : ℚ} (hf : L.IsCounitMap n ζ f) :
    L.IsHomogeneous n 1 0 ((1 - (n : ℤ)) * (MovieStep.death E).degree) f := by
  classical
  obtain ⟨m, j, hm, hj, hget, hbase, harc⟩ := hf.exists_apply_eq
  obtain ⟨hrows, -⟩ := innerRows_of_death hf.1 hj
  refine hf.2.1.isHomogeneous_of_values (crossings_of_death hf.1).1
    (p := 1) (d := -(2 * ((n : ℤ) - 1))) (L.traceCoeff n m)
    (fun P k hP => traceCoeff_isHomogeneous hP)
    (fun S => if S = ∅ then 0 else ζ • L.marking'.baseChain)
    (fun S hS P => ?_) fun S hS => ?_ <;> rw [hrows] at hS <;>
    rcases Finset.subset_singleton_iff.1 hS with rfl | rfl
  · rw [← mul_one P, LinkMarking.cell_smul, ← LinkMarking.baseChain_eq, hbase, if_pos rfl,
      smul_zero]
  · rw [← mul_one P, LinkMarking.cell_smul, LinkMarking.cell_singleton, harc, mul_one,
      if_neg (Finset.singleton_ne_empty _)]
  · rw [if_pos rfl]
    exact L.marking'.zero_mem_part n
  · rw [if_neg (Finset.singleton_ne_empty _), Finset.card_singleton, Nat.cast_one, Nat.cast_one,
      show (1 : ZMod 2) + 1 = 0 from by decide,
      show (1 - (n : ℤ)) * (MovieStep.death E).degree = 1 - (n : ℤ) from mul_one _,
      show 1 * (1 - (n : ℤ)) + resolutionShift n E.addCircle ∅ + (1 - n) -
        -(2 * ((n : ℤ) - 1)) = resolutionShift n E.addCircle ∅ by ring]
    exact L.marking'.smul_mem_part n _ (L.marking'.baseChain_mem_part n)

/-- A trace is a chain map. -/
theorem IsCounitMap.isChainMap {ζ : ℚ} (hf : L.IsCounitMap n ζ f) :
    L.IsChainMap n 1 ((1 - (n : ℤ)) * (MovieStep.death E).degree) f :=
  hf.2.1.isChainMap_of_inner (crossings_of_death hf.1).1
    (crossings_of_death hf.1).2 hf.isHomogeneous hf.innerTotal_comm

/-- A trace is not null-homotopic. -/
theorem IsCounitMap.not_isNullHomotopic (hn : 0 < n) {ζ : ℚ} (hf : L.IsCounitMap n ζ f) (q : ℤ) :
    ¬ L.IsNullHomotopic n 1 q f := by
  classical
  obtain ⟨m, j, hm, hj, hget, -, harc⟩ := hf.exists_apply_eq
  refine hf.2.1.not_isNullHomotopic hn (crossings_of_death hf.1).1
    (crossings_of_death hf.1).2
    (Submodule.smul_mem L.outerFree ((X m : L.marking.Ring) ^ (n - 1))
      (addArc_mem_outerFree hj baseChain_mem_outerFree))
    (s := ∅) (S := ∅) ?_ fun K _ => ?_
  · rw [harc, traceCoeff_X_pow hm, if_pos (by omega), one_smul,
      ← algebraMap_smul L.marking'.Ring ζ]
    simp [LinkMarking.baseChain, hf.2.2.1]
  · rw [innerTotal, (innerRows_of_death hf.1 hj).1, Finset.sum_singleton,
      LinkMarking.rowTerm_arc_apply, hget, sub_self, zero_smul, add_zero, LinkMarking.addArc_smul,
      LinkMarking.addArc_addArc_self, smul_zero, smul_zero, map_zero]
    exact map_zero _

open scoped Classical in
/-- Every replacement made by a death has a trace, with any non-zero `ζ`. -/
theorem exists_isCounitMap (hL : L.IsMadeBy (.death E)) (n : ℕ) {ζ : ℚ} (hζ : ζ ≠ 0) :
    ∃ f, L.IsCounitMap n ζ f := by
  obtain ⟨m, j, hm, hj, -, -, hmuniq⟩ := exists_loop_of_death hL
  obtain ⟨f, hf, hfv⟩ := L.exists_isOutsideLinear_of_values 1 (L.traceCoeff n m)
    (fun l l' hl P => traceCoeff_X_mul hm hl P)
    (fun S => if S = ∅ then 0 else ζ • L.marking'.baseChain)
    fun S _ => by
      split
      · exact L.symm.outerFree.zero_mem
      · rw [← algebraMap_smul L.marking'.Ring ζ]
        exact Submodule.smul_mem _ _ (baseChain_mem_outerFree (L := L.symm))
  refine ⟨f, hL, hf, hζ, j, m, hj, hm, fun k => ⟨?_, ?_⟩⟩
  · rw [LinkMarking.baseChain_eq, ← LinkMarking.cell_smul, mul_one, hfv ∅ (Finset.empty_subset _),
      if_pos rfl, smul_zero]
  · rw [← LinkMarking.cell_singleton, ← LinkMarking.cell_smul, mul_one,
      hfv _ (Finset.singleton_subset_iff.2 ((L.natAdd_mem_innerRows _).2 hj)),
      if_neg (Finset.singleton_ne_empty _), traceCoeff_X_pow hm]
    split <;> simp

end Death

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
