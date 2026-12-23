import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.BoundaryScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerComponent
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sliding
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.SaddleReturn

/-!
# Marks inside slide to the rim, where degree `n - 1` acts non-null

Inside a replacement the second entries of the rows act as zero up to homotopy, so both strands of
a crossing slide. Where every strand of the code inside reaches the rim each of its marks thus
acts as a boundary point does. So if the code has non-null scalars of degree `n - 1`, the
polynomial `πₙ₋₁` in any two marks inside is not null.

## Main definitions

* `DiagramMatching.ActAlike`.

## Main results

* `DiagramMatching.isNullHomotopic_seconds`;
* `InnerTangle.exists_isNullHomotopic_mark_sub`;
* `InnerTangle.not_isNullHomotopic_scale_arcPolynomial`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)

/-- The rows of a crossing whose second entries add up to `x₁ + x₂ - x₃ - x₄`. -/
private def sumRows (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings)) :
    Finset (Fin μ.numRows) :=
  if c ∈ s then {PairMap.row c 0} else {PairMap.row c 0, PairMap.row c 1}

private lemma exists_row_of_mem_sumRows {c : Fin D.numCrossings}
    {s : Finset (Fin D.numCrossings)} {r : Fin μ.numRows} (hr : r ∈ μ.sumRows c s) :
    (∃ t, r = PairMap.row c t) ∧ μ.rowDegree n s r = 1 - (n : ℤ) := by
  rw [sumRows] at hr
  split at hr <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  · subst hr
    exact ⟨⟨0, rfl⟩, (μ.rowDegree_row n s c 0).trans (if_neg (by simp))⟩
  · next hs =>
    rcases hr with rfl | rfl <;>
      exact ⟨⟨_, rfl⟩, (μ.rowDegree_row n s c _).trans (if_neg fun h => hs h.1)⟩

private lemma sumRows_congr {c : Fin D.numCrossings} {s s' : Finset (Fin D.numCrossings)}
    (h : c ∈ s ↔ c ∈ s') : μ.sumRows c s = μ.sumRows c s' := by
  simp only [sumRows, h]

private lemma sum_second_sumRows (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings)) :
    ∑ r ∈ μ.sumRows c s, μ.second s r = μ.cornerVariable c 0 + μ.cornerVariable c 1 -
      μ.cornerVariable c 2 - μ.cornerVariable c 3 := by
  by_cases hs : c ∈ s
  · simp [sumRows, hs, second_row]
  · rw [sumRows, if_neg hs, Finset.sum_pair fun e => by simpa using (PairMap.row_inj.1 e).2]
    simp [hs, second_row]
    ring

end Marking

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ}

variable (L n) in
/-- A polynomial that is in each resolution the sum of second entries of rows inside of degree
`1 - n`, chosen alike whatever the crossings outside, acts as zero up to homotopy. -/
theorem isNullHomotopic_seconds {P : L.marking.Ring}
    (T : Finset (Fin D.numCrossings) → Finset (Fin L.marking.numRows))
    (hinner : ∀ s, ∀ r ∈ T s, ∀ r', ¬ L.RowsMatch r r')
    (hout : ∀ s c, L.crossings c ≠ none → T (symmDiff s {c}) = T s)
    (hT : ∀ s, ∀ r ∈ T s, L.marking.rowDegree n s r = 1 - (n : ℤ))
    (hP : ∀ s, ∑ r ∈ T s, L.marking.second s r = P) :
    L.source.IsNullHomotopic n 0 2 (LinkMarking.scale L.marking P) := by
  classical
  let A : Finset (Fin D.numCrossings) →
      (Finset (Fin L.marking.numRows) → L.marking.Ring) →ₗ[L.marking.Ring]
        (Finset (Fin L.marking.numRows) → L.marking.Ring) :=
    fun s => ∑ r ∈ T s, rowGenerator 1 0 r
  let K : L.marking.Chain →ₗ[ℚ] L.marking.Chain :=
    LinearMap.pi fun s => ((A s).restrictScalars ℚ).comp (LinearMap.proj s)
  have hK : ∀ v s, K v s = A s (v s) := fun v s => rfl
  have hA : ∀ {s r'} (u : L.marking.Ring) (u' : L.marking.Ring), (∀ r ∈ T s, r ≠ r') →
      ∀ f, A s (rowGenerator u u' r' f) = -rowGenerator u u' r' (A s f) := by
    intro s r' u u' hne f
    simp only [A, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r hr =>
      LinearMap.congr_fun (rowGenerator_anticomm (1 : L.marking.Ring) 0 u u' (hne r hr)) f
  refine ⟨0, K, DiagramMatching.isOutsideLinear_zero _ 0 1,
    DiagramMatching.isHomogeneous_zero _ 0 (-1) 2, by simp, ?_, ?_, ?_⟩
  · refine L.isOutsideLinear_source (ε := -1) (δ := 1) (by simp [ZMod.val_one]) (by simp)
      (fun Q v => funext fun s => ?_) (fun k k' hk => ?_) fun k hk => ?_
    · rw [hK, Pi.smul_apply, map_smul, Pi.smul_apply, hK]
    · have hne : ∀ s, ∀ r ∈ T s, r ≠ k := fun s r hr e => hinner s r hr k' (e ▸ hk)
      constructor <;> refine .of_apply fun v => funext fun s => ?_ <;> rw [neg_one_smul, hK]
      · rw [LinkMarking.rowUp_apply_eq_koszulTerm, Pi.neg_apply,
          LinkMarking.rowUp_apply_eq_koszulTerm, hK, koszulTerm_eq_rowGenerator]
        exact hA _ _ (hne s) _
      · rw [LinkMarking.rowDown_apply_eq_koszulTerm, Pi.neg_apply,
          LinkMarking.rowDown_apply_eq_koszulTerm, hK, koszulTerm_eq_rowGenerator]
        exact hA _ _ (hne s) _
    · have e : ∀ s, A (symmDiff s {k}) = A s := fun s => by simp only [A, hout s k hk]
      constructor <;> refine .of_apply fun v => funext fun s => ?_ <;> rw [one_smul, hK]
      · rw [LinkMarking.wideUp_apply, LinkMarking.wideUp_apply, hK, e]
        split
        · exact LinearMap.map_smul_of_tower _ _ _
        · exact map_zero _
      · rw [LinkMarking.wideDown_apply, LinkMarking.wideDown_apply, hK, e]
        split
        · exact map_zero _
        · exact LinearMap.map_smul_of_tower _ _ _
  · intro p₀ i k (v : L.marking.Chain) hv
    have h := (L.marking.mem_part_iff_hasTotalDegree n).1 hv
    refine (L.marking.mem_part_iff_hasTotalDegree n).2 fun s S => ?_
    have hu : K v s S = ∑ r ∈ T s,
        koszulSign S r * (if r ∈ S then 1 else 0) * v s (symmDiff S {r}) := by
      rw [hK]
      show (∑ r ∈ T s, rowGenerator (R := L.marking.Ring) 1 0 r) (v s) S = _
      rw [LinearMap.sum_apply, Finset.sum_apply]
      rfl
    have key : ∀ U, U = ∑ r ∈ T s,
        koszulSign S r * (if r ∈ S then 1 else 0) * v s (symmDiff S {r}) →
        (U ≠ 0 → (S.card : ZMod 2) = p₀ + (0 + 1) ∧ resolutionHeight D s = i + 0) ∧
          HasTotalDegree U (k + (2 - ((n : ℤ) + 1)) - resolutionShift n D s + s.card -
            ∑ r ∈ S, L.marking.rowDegree n s r) := by
      rintro U rfl
      refine ⟨fun hne => ?_, HasTotalDegree.sum _ fun r hr => ?_⟩
      · obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨hp, hh⟩ := (h s _).1 (right_ne_zero_of_mul hne)
        refine ⟨?_, by rw [hh, add_zero]⟩
        rw [← hp, card_symmDiff_singleton, zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · by_cases hrS : r ∈ S
        · rw [if_pos hrS, mul_one]
          have he : symmDiff S {r} = S.erase r := by
            ext a
            by_cases ha : a = r <;> simp [Finset.mem_symmDiff, ha, hrS]
          refine ((hasTotalDegree_koszulSign S r).mul (h s _).2).congr ?_
          rw [he, ← Finset.add_sum_erase S _ hrS, hT s r hr]
          ring
        · rw [if_neg hrS, mul_zero, zero_mul]
          exact hasTotalDegree_zero _
    exact key _ hu
  · have htot : LinkMarking.scale L.marking P = L.marking.totalDifferential n ∘ₗ K +
        K ∘ₗ L.marking.totalDifferential n := by
      refine LinearMap.ext fun v => funext fun s => ?_
      have key : koszulDifferential (L.marking.first n s) (L.marking.second s) ∘ₗ A s +
          A s ∘ₗ koszulDifferential (L.marking.first n s) (L.marking.second s) =
            P • LinearMap.id := by
        refine LinearMap.ext fun f => ?_
        simp only [A, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
          ← Finset.sum_add_distrib]
        rw [← hP s]
        refine (Finset.sum_congr rfl fun r _ => LinearMap.congr_fun
          (koszulDifferential_rowGenerator (L.marking.first n s) (L.marking.second s) r) f).trans ?_
        simp [Finset.sum_smul]
      exact (LinearMap.congr_fun key (v s)).symm
    have hs₀ : (-1 : ℚ) ^ (0 : ZMod 2).val = 1 := by rw [ZMod.val_zero, pow_zero]
    rw [LinearMap.comp_zero, LinearMap.zero_comp, zero_add, zero_add]
    refine htot.trans
      (congrArg (fun g => L.marking.totalDifferential n ∘ₗ K + g) ?_)
    exact (one_smul ℚ _).symm.trans (congrArg (fun a : ℚ => a • _) hs₀.symm)

/-- A difference of null multiplications is null. -/
lemma isNullHomotopic_scale_sub {P Q R : L.marking.Ring} (hR : R = P - Q)
    (hP : L.source.IsNullHomotopic n 0 2 (LinkMarking.scale L.marking P))
    (hQ : L.source.IsNullHomotopic n 0 2 (LinkMarking.scale L.marking Q)) :
    L.source.IsNullHomotopic n 0 2 (LinkMarking.scale L.marking R) := by
  subst hR
  have e : LinkMarking.scale L.marking P - LinkMarking.scale L.marking Q =
      LinkMarking.scale L.marking (P - Q) := LinearMap.ext fun v => (sub_smul P Q v).symm
  exact Eq.mp (congrArg (L.source.IsNullHomotopic n 0 2) e) (hP.sub hQ)

/-- No matched row is one of a crossing inside. -/
lemma not_rowsMatch_row {c : Fin D.numCrossings} (hc : L.crossings c = none) (t : Fin 2)
    (r' : Fin L.marking'.numRows) : ¬ L.RowsMatch (PairMap.row c t) r' := by
  rintro (⟨d, d', u, hd, e, -⟩ | ⟨k, -, -, e, -⟩)
  · obtain rfl := (PairMap.row_inj.1 e).1
    exact Option.not_mem_none _ (hc ▸ hd)
  · exact absurd (congrArg Fin.val e)
      (Nat.ne_of_lt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))

/-- The difference of the two marks of the second strand at a crossing inside acts as zero up to
homotopy. -/
theorem isNullHomotopic_cornerVariable_sub' {c : Fin D.numCrossings} (hc : L.crossings c = none) :
    L.source.IsNullHomotopic n 0 2
      (LinkMarking.scale L.marking
        (L.marking.cornerVariable c 1 - L.marking.cornerVariable c 3)) := by
  classical
  have h := L.isNullHomotopic_seconds n (Marking.sumRows L.marking c)
    (fun s r hr r' => by
      obtain ⟨⟨t, rfl⟩, -⟩ := Marking.exists_row_of_mem_sumRows L.marking n hr
      exact not_rowsMatch_row hc t r')
    (fun s d hd => by
      have : c ≠ d := fun e => hd (e ▸ hc)
      have h' : c ∈ symmDiff s {d} ↔ c ∈ s := by simp [Finset.mem_symmDiff, this]
      exact Marking.sumRows_congr L.marking h')
    (fun s r hr => (Marking.exists_row_of_mem_sumRows L.marking n hr).2)
    (Marking.sum_second_sumRows L.marking c)
  refine isNullHomotopic_scale_sub ?_ h (L.isNullHomotopic_cornerVariable_sub n hc)
  ring

variable (L n) in
/-- Two polynomials act alike relative to the outside, up to homotopy. -/
def ActAlike (P Q : L.marking.Ring) : Prop :=
  L.source.IsNullHomotopic n 0 2 (LinkMarking.scale L.marking (P - Q))

lemma ActAlike.refl (P : L.marking.Ring) : L.ActAlike n P P := by
  rw [ActAlike, sub_self, show LinkMarking.scale L.marking 0 = 0 from
    LinearMap.ext fun v => zero_smul L.marking.Ring v]
  exact L.source.isNullHomotopic_zero 0 2

lemma ActAlike.symm {P Q : L.marking.Ring} (h : L.ActAlike n P Q) : L.ActAlike n Q P := by
  have e : -LinkMarking.scale L.marking (P - Q) = LinkMarking.scale L.marking (Q - P) :=
    LinearMap.ext fun v => (neg_smul (P - Q) v).symm.trans (by rw [neg_sub]; rfl)
  exact Eq.mp (congrArg (L.source.IsNullHomotopic n 0 2) e) h.neg

lemma ActAlike.trans {P Q R : L.marking.Ring} (h : L.ActAlike n P Q) (h' : L.ActAlike n Q R) :
    L.ActAlike n P R := by
  have e : LinkMarking.scale L.marking (P - Q) + LinkMarking.scale L.marking (Q - R) =
      LinkMarking.scale L.marking (P - R) :=
    LinearMap.ext fun v => (add_smul (P - Q) (Q - R) v).symm.trans (by rw [sub_add_sub_cancel]; rfl)
  exact Eq.mp (congrArg (L.source.IsNullHomotopic n 0 2) e) (h.add h')

/-- `πₖ` of two marks acts as `πₖ` of a mark acting like the first and the second. -/
lemma ActAlike.arcPolynomial {a a' c : L.marking.InternalMark}
    (h : L.ActAlike n (X a) (X a')) (k : ℕ) :
    L.source.IsNullHomotopic n 0 (2 * k) (LinkMarking.scale L.marking
      (KhovanovRozansky.arcPolynomial k (X a) (X c) -
        KhovanovRozansky.arcPolynomial k (X a') (X c))) := by
  classical
  let S : L.marking.Ring := ∑ m ∈ Finset.range (k + 1),
    (∑ i ∈ Finset.range m, X a ^ i * X a' ^ (m - 1 - i)) * X c ^ (k - m)
  have hS : HasTotalDegree S (2 * (k : ℤ) - 2) := HasTotalDegree.sum _ fun m hm => by
    have := Finset.mem_range.1 hm
    rcases m with _ | m
    · rw [Finset.range_zero, Finset.sum_empty, zero_mul]
      exact hasTotalDegree_zero _
    refine ((HasTotalDegree.sum (d := 2 * (m : ℤ)) _ fun i hi => ?_).mul
      ((hasTotalDegree_X c).pow (k - (m + 1)))).congr (by omega)
    have := Finset.mem_range.1 hi
    exact (((hasTotalDegree_X a).pow i).mul ((hasTotalDegree_X a').pow (m + 1 - 1 - i))).congr
      (by omega)
  have hmul : S * (X a - X a') = KhovanovRozansky.arcPolynomial k (X a) (X c) -
      KhovanovRozansky.arcPolynomial k (X a') (X c) := by
    simp only [KhovanovRozansky.arcPolynomial, ← Finset.sum_sub_distrib, S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, mul_right_comm, geom_sum₂_mul, sub_mul]
  have e : LinkMarking.scale L.marking S ∘ₗ LinkMarking.scale L.marking (X a - X a') =
      LinkMarking.scale L.marking (KhovanovRozansky.arcPolynomial k (X a) (X c) -
        KhovanovRozansky.arcPolynomial k (X a') (X c)) :=
    hmul ▸ LinearMap.ext fun v => (mul_smul S (X a - X a') v).symm
  have key := IsNullHomotopic.scale_comp (L := L.source) h hS
  rw [add_sub_cancel] at key
  exact Eq.mp (congrArg (L.source.IsNullHomotopic n 0 _) e) key

end DiagramMatching

namespace InnerTangle

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  (n : ℕ)

/-- The variable of a place of the code. -/
private def placeVariable (ν : Marking T) : (Fin T.numCrossings × Fin 4) ⊕ Fin b → ν.Ring :=
  Sum.elim ν.slotVariable fun o => C (X o)

include I in
/-- Consecutive variables along an edge act alike, so all of them. -/
private theorem actAlike_of_mem_edgePoints (x : DiagramEdge T) {P Q : ν.Ring}
    (hP : P ∈ ν.edgePoints x) (hQ : Q ∈ ν.edgePoints x) :
    L.ActAlike n (I.source.eval P) (I.source.eval Q) := by
  have harc : ∀ a ∈ ν.edgeArcs x, L.ActAlike n (I.source.eval a.1) (I.source.eval a.2) := by
    intro a ha
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (show a ∈ ν.arcs from List.mem_append_left _
      (List.mem_flatMap.2 ⟨x, by
        simp only [Marking.edgeList, List.mem_filterMap, List.mem_append, List.mem_flatMap,
          List.mem_map, List.mem_finRange, true_and]
        refine ⟨x.1, ?_, dif_pos x.2⟩
        rcases x.1 with ⟨c, k⟩ | o
        exacts [.inl ⟨c, k, rfl⟩, .inr ⟨o, rfl⟩], ha⟩))
    have h := L.isNullHomotopic_arc_sub n ((I.arcs_eq_none_iff _).2 ⟨j, rfl⟩)
    rw [I.source.arcs_get_arc, hj] at h
    exact h
  have key : ∀ l : List ν.Ring, (∀ a ∈ l.tail.zip l, L.ActAlike n (I.source.eval a.1)
      (I.source.eval a.2)) → ∀ h : l ≠ [], ∀ p ∈ l,
        L.ActAlike n (I.source.eval p) (I.source.eval (l.head h)) := by
    intro l
    induction l with
    | nil => exact fun _ h => absurd rfl h
    | cons y l ih =>
      intro ha _ p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact .refl _
      match l, hp with
      | z :: l, hp =>
        exact (ih (fun a h => ha a (List.mem_cons_of_mem _ h)) (List.cons_ne_nil _ _) p hp).trans
          (ha (z, y) List.mem_cons_self)
  exact (key _ harc (ν.edgePoints_ne_nil x) P hP).trans
    (key _ harc (ν.edgePoints_ne_nil x) Q hQ).symm

private lemma placeVariable_mem (x : DiagramEdge T) :
    placeVariable ν x.1 ∈ ν.edgePoints x ∧ placeVariable ν (T.edge x.1) ∈ ν.edgePoints x := by
  obtain ⟨z, hz⟩ := x
  refine ⟨?_, ?_⟩
  · rcases z with y | o
    · simp only [placeVariable, Sum.elim_inl, Marking.slotVariable, dif_pos hz]
      exact List.head_mem _
    · simp [placeVariable, Marking.edgePoints, Marking.endPoint]
  · rcases h : T.edge z with y | o
    · have hy : isSource T (.inl y) = false := by rw [← h, isSource_edge, hz]; rfl
      have he : T.edge (.inl y) = z := by rw [← h, T.edge_edge]
      simp only [placeVariable, Sum.elim_inl, Marking.slotVariable, hy, Bool.false_eq_true,
        dite_false]
      convert List.getLast_mem (ν.edgePoints_ne_nil _) using 1
      all_goals simp [he]
    · simp [placeVariable, Marking.edgePoints, Marking.endPoint, h]

include I in
/-- Joined places act alike. -/
private theorem actAlike_of_joined {z w : (Fin T.numCrossings × Fin 4) ⊕ Fin b}
    (h : generatedSetoid T.edge T.opposite z w) :
    L.ActAlike n (I.source.eval (placeVariable ν z)) (I.source.eval (placeVariable ν w)) := by
  induction h with
  | rel z w h =>
    rcases h with rfl | rfl
    · cases hz : isSource T z
      · have h := placeVariable_mem (ν := ν) ⟨T.edge z, by rw [isSource_edge, hz]; rfl⟩
        rw [T.edge_edge] at h
        exact actAlike_of_mem_edgePoints I n _ h.2 h.1
      · exact actAlike_of_mem_edgePoints I n _ (placeVariable_mem (ν := ν) ⟨z, hz⟩).1
          (placeVariable_mem (ν := ν) ⟨z, hz⟩).2
    · rcases z with ⟨c, k⟩ | o
      · have hc : L.crossings (I.source.crossing c) = none := (I.crossings_eq_none_iff _).2 ⟨c, rfl⟩
        have hcorner : ∀ j, L.marking.cornerVariable (I.source.crossing c) j =
            I.source.eval (ν.slotVariable
              (c, (if T.isPositive c then ![2, 1, 0, 3] else ![3, 2, 1, 0]) j)) := fun j => by
          show L.marking.slotVariable (I.source.crossing c,
            (if D.isPositive (I.source.crossing c) then ![2, 1, 0, 3] else ![3, 2, 1, 0]) j) = _
          rw [I.source.isPositive_crossing c]
          exact I.source.slotVariable_crossing c _
        have h₀ : L.ActAlike n (L.marking.cornerVariable (I.source.crossing c) 0)
            (L.marking.cornerVariable (I.source.crossing c) 2) :=
          L.isNullHomotopic_cornerVariable_sub n hc
        have h₁ : L.ActAlike n (L.marking.cornerVariable (I.source.crossing c) 1)
            (L.marking.cornerVariable (I.source.crossing c) 3) :=
          DiagramMatching.isNullHomotopic_cornerVariable_sub' hc
        have key : ∀ j : Fin 4, L.ActAlike n (L.marking.cornerVariable (I.source.crossing c) j)
            (L.marking.cornerVariable (I.source.crossing c) (j + 2)) := by
          intro j
          match j with
          | 0 => exact h₀
          | 1 => exact h₁
          | 2 => exact h₀.symm
          | 3 => exact h₁.symm
        have hσ : ∀ (p : Bool) (k : Fin 4), ∃ j : Fin 4,
            (if p then ![2, 1, 0, 3] else ![3, 2, 1, 0]) j = k ∧
              (if p then ![2, 1, 0, 3] else ![3, 2, 1, 0]) (j + 2) = k + 2 := by decide
        obtain ⟨j, hj, hj'⟩ := hσ (T.isPositive c) k
        have h := key j
        rw [hcorner, hcorner, hj, hj'] at h
        exact h
      · exact .refl _
  | refl z => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include I in
/-- Where every strand of the code inside reaches the rim and no circle is free, every mark inside
acts as a boundary point. -/
theorem exists_isNullHomotopic_mark_sub [IsEmpty (Fin T.numFreeCircles)]
    (hrim : ∀ z, ∃ o, generatedSetoid T.edge T.opposite z (Sum.inr o))
    (m : ν.InternalMark ⊕ Fin b) :
    ∃ o, L.ActAlike n (X (I.source.mark m)) (X (I.source.mark (.inr o))) := by
  rcases m with m | o
  swap
  · exact ⟨o, .refl _⟩
  rcases m with ⟨x, k⟩ | g
  swap
  · exact isEmptyElim g.1
  obtain ⟨o, ho⟩ := hrim x.1
  refine ⟨o, ?_⟩
  have hm : (X (Sum.inl ⟨x, k⟩) : ν.Ring) ∈ ν.edgePoints x :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨k, rfl⟩))
  have h := (actAlike_of_mem_edgePoints I n x hm (placeVariable_mem x).1).trans
    (actAlike_of_joined I n ho)
  simpa [placeVariable] using h

include I in
/-- **`πₙ₋₁` in two marks inside is not null** where every strand of the code inside reaches the
rim and the code has non-null scalars of degree `n - 1`. -/
theorem not_isNullHomotopic_scale_arcPolynomial [IsEmpty (Fin T.numFreeCircles)] (hn : 0 < n)
    (hrim : ∀ z, ∃ o, generatedSetoid T.edge T.opposite z (Sum.inr o))
    (hT : HasNonNullScalars n T) (m m' : ν.InternalMark ⊕ Fin b) :
    ¬ L.source.IsNullHomotopic n 0 (2 * ((n : ℤ) - 1)) (LinkMarking.scale L.marking
      (arcPolynomial (n - 1) (X (I.source.mark m)) (X (I.source.mark m')))) := by
  intro hnull
  have : IsEmpty ν.MarklessCircle := ⟨fun f => isEmptyElim f.1⟩
  obtain ⟨o, ho⟩ := I.exists_isNullHomotopic_mark_sub n hrim m
  obtain ⟨o', ho'⟩ := I.exists_isNullHomotopic_mark_sub n hrim m'
  let P : MvPolynomial (Fin b) ℚ := arcPolynomial (n - 1) (X o) (X o')
  have hP : P.IsHomogeneous (n - 1) := IsHomogeneous.sum _ _ _ fun k hk => by
    have hk' := Finset.mem_range.1 hk
    simpa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 hk')] using
      ((isHomogeneous_X ℚ o).pow k).mul ((isHomogeneous_X ℚ o').pow (n - 1 - k))
  have hP₁ : eval (fun _ => 1) P ≠ 0 := by
    simp only [P, map_arcPolynomial, eval_X, arcPolynomial_self, one_pow, mul_one, ne_eq]
    positivity
  have hd : (2 : ℤ) * ((n - 1 : ℕ) : ℤ) = 2 * ((n : ℤ) - 1) := by
    rw [Nat.cast_sub hn]; rfl
  refine hT ν T.isInward rfl P hP hP₁ ((ν.scalarMap_eq_zero_iff n hP rfl).2 ?_)
  rw [hd]
  have h₁ := ho.arcPolynomial (c := I.source.mark m') (n - 1)
  have h₂ := ho'.arcPolynomial (c := I.source.mark (.inr o)) (n - 1)
  rw [hd] at h₁ h₂
  have e : LinkMarking.scale L.marking
        (arcPolynomial (n - 1) (X (I.source.mark m)) (X (I.source.mark m'))) -
      LinkMarking.scale L.marking
        (arcPolynomial (n - 1) (X (I.source.mark m)) (X (I.source.mark m')) -
          arcPolynomial (n - 1) (X (I.source.mark (.inr o))) (X (I.source.mark m'))) -
      LinkMarking.scale L.marking
        (arcPolynomial (n - 1) (X (I.source.mark m')) (X (I.source.mark (.inr o))) -
          arcPolynomial (n - 1) (X (I.source.mark (.inr o'))) (X (I.source.mark (.inr o)))) =
      LinkMarking.scale L.marking (I.source.eval (C P)) := by
    have hC : I.source.eval (C P) = arcPolynomial (n - 1) (X (I.source.mark (.inr o)))
        (X (I.source.mark (.inr o'))) := by
      show (I.source.eval.comp C) P = _
      simp [P, map_arcPolynomial]
    rw [hC, arcPolynomial_comm (n - 1) (X (I.source.mark (.inr o'))) (X (I.source.mark (.inr o))),
      arcPolynomial_comm (n - 1) (X (I.source.mark m')) (X (I.source.mark (.inr o)))]
    refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
    simp only [LinearMap.sub_apply, LinkMarking.scale, DistribSMul.toLinearMap_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum : L.source.IsNullHomotopic n 0 (2 * ((n : ℤ) - 1))
      (LinkMarking.scale L.marking (I.source.eval (C P))) :=
    Eq.mp (congrArg (L.source.IsNullHomotopic n 0 _) e) ((hnull.sub h₁).sub h₂)
  have hlin := L.isOutsideLinear_source_scale (I.source.eval (C P))
  have hcomp : I.self.component (f := LinkMarking.scale L.marking (I.source.eval (C P))) hlin 0 =
      P • LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    refine (I.self.component_apply hlin 0 w).trans ?_
    show I.source.coefficient 0 (I.source.eval (C P) • I.source.extend w) = P • w
    rw [I.source.coefficient_eval_smul _ _ (by simpa using I.source.isSupported_smul_extend 1 w),
      I.source.coefficient_zero_extend]
    exact funext fun t => funext fun S => (smul_eq_C_mul (w t S) P).symm
  have := I.self.isStateNull_component hsum hlin 0
  rw [hcomp] at this
  simpa using this

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
