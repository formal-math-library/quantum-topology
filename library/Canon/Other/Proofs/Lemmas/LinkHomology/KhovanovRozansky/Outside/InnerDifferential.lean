import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Linearity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.DifferentialTerms
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.OutsideLinear
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SelfReplacement

/-!
# The conditions on maps of a replacement are conditions on the inside

The differentials of the factorizations and of the cube are sums of terms of rows and of
crossings. The terms outside commute up to sign with every map linear over the outside, so the
equations that define chain maps and null-homotopic maps hold if they hold for the inner parts of
the differentials on the chains free of the outside.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D') (n : ℕ)

open scoped Classical in
/-- The rows inside the first diagram. -/
def innerRows : Finset (Fin L.marking.numRows) :=
  Finset.univ.filter fun r => ∀ r', ¬ L.RowsMatch r r'

/-- The crossings inside the first diagram. -/
def innerCrossings : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => L.crossings c = none

/-- The part inside of the differential of the factorizations. -/
def innerTotal : L.marking.Chain →ₗ[ℚ] L.marking.Chain :=
  ∑ r ∈ L.innerRows, L.marking.rowTerm n r

/-- The part inside of the differential of the cube. -/
def innerEdge : L.marking.Chain →ₗ[ℚ] L.marking.Chain :=
  ∑ c ∈ L.innerCrossings, L.marking.crossingTerm n c

/-- The rows inside the second diagram. -/
def innerRows' : Finset (Fin L.marking'.numRows) := L.symm.innerRows

/-- The crossings inside the second diagram. -/
def innerCrossings' : Finset (Fin D'.numCrossings) := L.symm.innerCrossings

/-- The part inside of the differential of the factorizations of the second diagram. -/
def innerTotal' : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain :=
  ∑ r ∈ L.innerRows', L.marking'.rowTerm n r

/-- The part inside of the differential of the cube of the second diagram. -/
def innerEdge' : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain :=
  ∑ c ∈ L.innerCrossings', L.marking'.crossingTerm n c

lemma mem_innerRows {r : Fin L.marking.numRows} :
    r ∈ L.innerRows ↔ ∀ r', ¬ L.RowsMatch r r' := by
  simp [innerRows]

lemma mem_innerCrossings {c : Fin D.numCrossings} :
    c ∈ L.innerCrossings ↔ L.crossings c = none := by
  simp [innerCrossings]

open scoped Classical in
lemma totalDifferential_eq_inner_add :
    L.marking.totalDifferential n = L.innerTotal n +
      ∑ x : {x : Fin L.marking.numRows × Fin L.marking'.numRows // L.RowsMatch x.1 x.2},
        L.marking.rowTerm n x.1.1 := by
  rw [totalDifferential_eq_sum, innerTotal, ← Finset.sum_sdiff (Finset.subset_univ L.innerRows),
    add_comm]
  refine congrArg (_ + ·) (Eq.symm (Finset.sum_bij (fun x _ => x.1.1) (fun x _ => ?_)
    (fun x _ y _ h => ?_) (fun r hr => ?_) fun x _ => rfl))
  · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => L.mem_innerRows.1 h _ x.2⟩
  · obtain ⟨⟨a, a'⟩, ha⟩ := x
    obtain ⟨⟨b, b'⟩, hb⟩ := y
    obtain rfl : a = b := h
    cases ha.right_unique hb
    rfl
  · obtain ⟨r', hr'⟩ := not_forall.1 (mt L.mem_innerRows.2 (Finset.mem_sdiff.1 hr).2)
    exact ⟨⟨(r, r'), not_not.1 hr'⟩, Finset.mem_univ _, rfl⟩

open scoped Classical in
lemma totalDifferential'_eq_inner_add :
    L.marking'.totalDifferential n = L.innerTotal' n +
      ∑ x : {x : Fin L.marking.numRows × Fin L.marking'.numRows // L.RowsMatch x.1 x.2},
        L.marking'.rowTerm n x.1.2 := by
  rw [totalDifferential_eq_sum, innerTotal', ← Finset.sum_sdiff
    (Finset.subset_univ L.innerRows'), add_comm]
  refine congrArg (_ + ·) (Eq.symm (Finset.sum_bij (fun x _ => x.1.2) (fun x _ => ?_)
    (fun x _ y _ h => ?_) (fun r hr => ?_) fun x _ => rfl))
  · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h => L.symm.mem_innerRows.1 h _ (rowsMatch_symm x.2)⟩
  · obtain ⟨⟨a, a'⟩, ha⟩ := x
    obtain ⟨⟨b, b'⟩, hb⟩ := y
    obtain rfl : a' = b' := h
    cases ha.left_unique hb
    rfl
  · obtain ⟨r', hr'⟩ := not_forall.1 (mt L.symm.mem_innerRows.2 (Finset.mem_sdiff.1 hr).2)
    exact ⟨⟨(r', r), rowsMatch_symm (L := L.symm) (not_not.1 hr')⟩, Finset.mem_univ _, rfl⟩

open scoped Classical in
lemma edgeDifferential_eq_inner_add :
    L.marking.edgeDifferential n = L.innerEdge n +
      ∑ y : {y : Fin D.numCrossings × Fin D'.numCrossings // y.2 ∈ L.crossings y.1},
        L.marking.crossingTerm n y.1.1 := by
  rw [edgeDifferential_eq_sum, innerEdge, ← Finset.sum_sdiff
    (Finset.subset_univ L.innerCrossings), add_comm]
  refine congrArg (_ + ·) (Eq.symm (Finset.sum_bij (fun x _ => x.1.1) (fun x _ => ?_)
    (fun x _ y _ h => ?_) (fun c hc => ?_) fun x _ => rfl))
  · exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h =>
      Option.not_mem_none _ (L.mem_innerCrossings.1 h ▸ x.2)⟩
  · obtain ⟨⟨a, a'⟩, ha⟩ := x
    obtain ⟨⟨b, b'⟩, hb⟩ := y
    obtain rfl : a = b := h
    cases Option.mem_unique ha hb
    rfl
  · obtain ⟨c', hc'⟩ :=
      Option.ne_none_iff_exists'.1 (mt L.mem_innerCrossings.2 (Finset.mem_sdiff.1 hc).2)
    exact ⟨⟨(c, c'), hc'⟩, Finset.mem_univ _, rfl⟩

open scoped Classical in
lemma edgeDifferential'_eq_inner_add :
    L.marking'.edgeDifferential n = L.innerEdge' n +
      ∑ y : {y : Fin D.numCrossings × Fin D'.numCrossings // y.2 ∈ L.crossings y.1},
        L.marking'.crossingTerm n y.1.2 := by
  rw [edgeDifferential_eq_sum, innerEdge', ← Finset.sum_sdiff
    (Finset.subset_univ L.innerCrossings'), add_comm]
  refine congrArg (_ + ·) (Eq.symm (Finset.sum_bij (fun x _ => x.1.2) (fun x _ => ?_)
    (fun x _ y _ h => ?_) (fun c hc => ?_) fun x _ => rfl))
  · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    have h0 : L.crossings.symm x.1.2 = none := L.symm.mem_innerCrossings.1 h
    exact Option.not_mem_none _ (h0 ▸ (PEquiv.mem_iff_mem L.crossings).2 x.2)
  · obtain ⟨⟨a, a'⟩, ha⟩ := x
    obtain ⟨⟨b, b'⟩, hb⟩ := y
    obtain rfl : a' = b' := h
    cases L.crossings.inj ha hb
    rfl
  · obtain ⟨c', hc'⟩ :=
      Option.ne_none_iff_exists'.1 (mt L.symm.mem_innerCrossings.2 (Finset.mem_sdiff.1 hc).2)
    exact ⟨⟨(c', c), (PEquiv.mem_iff_mem L.crossings).1 hc'⟩, Finset.mem_univ _, rfl⟩

variable {L n} {p h : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- The sign of a parity squares to one. -/
lemma neg_one_pow_val_mul_self (p : ZMod 2) :
    (-1 : ℚ) ^ p.val * (-1 : ℚ) ^ p.val = 1 := by
  rw [← mul_pow]; simp

lemma IsOutsideLinear.mem_scalarPairs (hf : L.IsOutsideLinear p h f) {m : L.marking.InternalMark}
    {m' : L.marking'.InternalMark} (hm : m' ∈ L.marks m) :
    ((MvPolynomial.X m : L.marking.Ring), (MvPolynomial.X m' : L.marking'.Ring)) ∈
      scalarPairs f :=
  hf.1 m m' hm

/-- A map linear over the outside respects every crossing outside. -/
lemma IsOutsideLinear.respectsCrossing (hf : L.IsOutsideLinear p h f) {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (hc : c' ∈ L.crossings c) :
    RespectsCrossing f c c' ((-1) ^ p.val) ((-1) ^ h.val) where
  corner k := by
    have hpos := L.isPositive_eq c c' hc
    obtain ⟨m, m', hm, e, e'⟩ :=
      L.slot_eq c c' hc ((if D.isPositive c then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k)
    have h₁ : L.marking.cornerVariable c k = MvPolynomial.X m := e
    have h₂ : L.marking'.cornerVariable c' k = MvPolynomial.X m' := by
      rw [← e']
      exact congrArg (fun b : Bool => L.marking'.slotVariable
        (c', (if b then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k)) hpos
    rw [h₁, h₂]
    exact hf.mem_scalarPairs hm
  rowUp t := (hf.2.1 _ _ (.inl ⟨c, c', t, hc, rfl, rfl⟩)).1
  rowDown t := (hf.2.1 _ _ (.inl ⟨c, c', t, hc, rfl, rfl⟩)).2
  wideUp := (hf.2.2 c c' hc).1
  wideDown := (hf.2.2 c c' hc).2

/-- For a map linear over the outside, its commutator with the differential of the factorizations
is that with the part inside. -/
theorem IsOutsideLinear.totalDifferential_comm (hf : L.IsOutsideLinear p h f) :
    L.marking'.totalDifferential n ∘ₗ f -
        (-1 : ℚ) ^ p.val • f ∘ₗ L.marking.totalDifferential n =
      L.innerTotal' n ∘ₗ f - (-1 : ℚ) ^ p.val • f ∘ₗ L.innerTotal n := by
  classical
  have key : Skew f
      (∑ x : {x : Fin L.marking.numRows × Fin L.marking'.numRows // L.RowsMatch x.1 x.2},
        L.marking.rowTerm n x.1.1)
      (∑ x : {x : Fin L.marking.numRows × Fin L.marking'.numRows // L.RowsMatch x.1 x.2},
        L.marking'.rowTerm n x.1.2) ((-1) ^ p.val) := by
    refine Skew.sum _ ?_
    rintro ⟨⟨r, r'⟩, hr⟩ -
    rcases hr with ⟨c, c', t, hc, e, e'⟩ | ⟨j, j', hj, e, e'⟩
    · obtain rfl : r = _ := e
      obtain rfl : r' = _ := e'
      exact (hf.respectsCrossing hc).skew_rowTerm (neg_one_pow_val_mul_self h) t
    · obtain rfl : r = _ := e
      obtain rfl : r' = _ := e'
      obtain ⟨m, m', l, l', hm, hl, e, e'⟩ := L.arc_eq j j' hj
      refine skew_rowTerm_arc ?_ ?_ (hf.2.1 _ _ (.inr ⟨j, j', hj, rfl, rfl⟩)).1
        (hf.2.1 _ _ (.inr ⟨j, j', hj, rfl, rfl⟩)).2
      · rw [e, e']; exact hf.mem_scalarPairs hm
      · rw [e, e']; exact hf.mem_scalarPairs hl
  rw [L.totalDifferential_eq_inner_add n, L.totalDifferential'_eq_inner_add n]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    map_add, key.apply, smul_add, smul_smul, neg_one_pow_val_mul_self, one_smul]
  abel

/-- For a map linear over the outside, its commutator with the differential of the cube is that
with the part inside. -/
theorem IsOutsideLinear.edgeDifferential_comm (hf : L.IsOutsideLinear p h f) :
    L.marking'.edgeDifferential n ∘ₗ f -
        (-1 : ℚ) ^ h.val • f ∘ₗ L.marking.edgeDifferential n =
      L.innerEdge' n ∘ₗ f - (-1 : ℚ) ^ h.val • f ∘ₗ L.innerEdge n := by
  classical
  have key : Skew f
      (∑ y : {y : Fin D.numCrossings × Fin D'.numCrossings // y.2 ∈ L.crossings y.1},
        L.marking.crossingTerm n y.1.1)
      (∑ y : {y : Fin D.numCrossings × Fin D'.numCrossings // y.2 ∈ L.crossings y.1},
        L.marking'.crossingTerm n y.1.2) ((-1) ^ h.val) :=
    Skew.sum _ fun y _ => (hf.respectsCrossing y.2).skew_crossingTerm
      (neg_one_pow_val_mul_self p) (L.isPositive_eq _ _ y.2)
  rw [L.edgeDifferential_eq_inner_add n, L.edgeDifferential'_eq_inner_add n]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    map_add, key.apply, smul_add, smul_smul, neg_one_pow_val_mul_self, one_smul]
  abel

variable (L n)

lemma rowsMatch_of_source {r r' : Fin L.marking.numRows} (hr : L.source.RowsMatch r r') :
    r = r' ∧ ∃ k, L.RowsMatch r k := by
  rcases hr with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    obtain rfl := L.crossings.inj hd ((PEquiv.mem_iff_mem _).1 hd')
    exact ⟨rfl, _, .inl ⟨c, d, t, hd, rfl, rfl⟩⟩
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hj
    obtain rfl := L.arcs.inj hd ((PEquiv.mem_iff_mem _).1 hd')
    exact ⟨rfl, _, .inr ⟨j, d, hd, rfl, rfl⟩⟩

/-- An operator that commutes with all scalars and up to the signs `ε`, `δ` with the operators of
the rows and crossings inside commutes so with the differentials inside. -/
lemma skew_inner {X : L.marking.Chain →ₗ[ℚ] L.marking.Chain} {ε δ : ℚ} (hε : ε * ε = 1)
    (hδ : δ * δ = 1) (hX : ∀ (P : L.marking.Ring) v, X (P • v) = P • X v)
    (hrow : ∀ r ∈ L.innerRows, Skew X (L.marking.rowUp r) (L.marking.rowUp r) ε ∧
      Skew X (L.marking.rowDown r) (L.marking.rowDown r) ε)
    (hcr : ∀ c ∈ L.innerCrossings, Skew X (L.marking.wideUp c) (L.marking.wideUp c) δ ∧
      Skew X (L.marking.wideDown c) (L.marking.wideDown c) δ) :
    Skew X (L.innerTotal n) (L.innerTotal n) ε ∧
      Skew X (L.innerEdge n) (L.innerEdge n) δ := by
  classical
  have hc : ∀ c, L.crossings c = none → RespectsCrossing X c c ε δ := fun c hc => by
    have hin : ∀ t, PairMap.row c t ∈ L.innerRows := fun t =>
      (L.mem_innerRows).2 (by
        rintro r' (⟨d, d', u, hd, e, -⟩ | ⟨j, j', -, e, -⟩)
        · obtain ⟨rfl, -⟩ := Prod.ext_iff.1
            (finProdFinEquiv.injective ((Fin.castAdd_injective _ _) e))
          exact Option.not_mem_none _ (hc ▸ hd)
        · exact absurd (congrArg Fin.val e)
            (Nat.ne_of_lt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _))))
    have hmem : c ∈ L.innerCrossings := L.mem_innerCrossings.2 hc
    exact ⟨fun k => hX _, fun t => (hrow _ (hin t)).1, fun t => (hrow _ (hin t)).2,
      (hcr c hmem).1, (hcr c hmem).2⟩
  refine ⟨Skew.sum _ fun r hr => ?_, Skew.sum _ fun c hcm => ?_⟩
  · induction r using Fin.addCases with
    | left r =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective r
      refine (hc c ?_).skew_rowTerm hδ t
      by_contra hne
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hne
      exact L.mem_innerRows.1 hr _ (.inl ⟨c, c', t, hc', rfl, rfl⟩)
    | right j => exact skew_rowTerm_arc (hX _) (hX _) (hrow _ hr).1 (hrow _ hr).2
  · exact (hc c (L.mem_innerCrossings.1 hcm)).skew_crossingTerm hε rfl

/-- An operator that commutes up to sign with a family commutes so the other way round. -/
lemma skew_flip {X B : L.marking.Chain →ₗ[ℚ] L.marking.Chain} {ε : ℚ} (hε : ε * ε = 1)
    (hX : Skew X B B ε) : Skew B X X ε :=
  .of_apply fun v => by rw [hX.apply, smul_smul, hε, one_smul]

/-- The differentials inside commute with multiplication by polynomials. -/
lemma inner_smul (P : L.marking.Ring) (v : L.marking.Chain) :
    L.innerTotal n (P • v) = P • L.innerTotal n v ∧
      L.innerEdge n (P • v) = P • L.innerEdge n v := by
  obtain ⟨h₁, h₂⟩ := L.skew_inner n (X := DistribSMul.toLinearMap ℚ L.marking.Chain P)
    (one_mul 1) (one_mul 1) (fun Q v => smul_comm P Q v)
    (fun r _ => ⟨L.skew_flip (one_mul 1) (L.marking.skew_smul_row P r).1,
      L.skew_flip (one_mul 1) (L.marking.skew_smul_row P r).2⟩)
    (fun c _ => ⟨L.skew_flip (one_mul 1) (L.marking.skew_smul_crossing P c).1,
      L.skew_flip (one_mul 1) (L.marking.skew_smul_crossing P c).2⟩)
  exact ⟨((L.skew_flip (one_mul 1) h₁).apply v).trans (one_smul _ _),
    ((L.skew_flip (one_mul 1) h₂).apply v).trans (one_smul _ _)⟩

/-- The differentials inside commute up to sign with the operators of a row outside. -/
lemma skew_inner_row {k : Fin L.marking.numRows} {k' : Fin L.marking'.numRows}
    (hk : L.RowsMatch k k') :
    (Skew (L.innerTotal n) (L.marking.rowUp k) (L.marking.rowUp k) (-1) ∧
      Skew (L.innerEdge n) (L.marking.rowUp k) (L.marking.rowUp k) 1) ∧
    (Skew (L.innerTotal n) (L.marking.rowDown k) (L.marking.rowDown k) (-1) ∧
      Skew (L.innerEdge n) (L.marking.rowDown k) (L.marking.rowDown k) 1) := by
  have hne : ∀ r ∈ L.innerRows, k ≠ r := fun r hr h => L.mem_innerRows.1 hr k' (h ▸ hk)
  obtain ⟨h₁, h₂⟩ := L.skew_inner n (ε := -1) (X := L.marking.rowUp k) (by norm_num) (one_mul 1)
    (fun Q v => by simpa using (L.marking.skew_smul_row Q k).1.apply v)
    (fun r hr => ⟨(L.marking.skew_rows (hne r hr)).1, (L.marking.skew_rows (hne r hr)).2.1⟩)
    (fun c _ => ⟨(L.marking.skew_row_crossing k c).1, (L.marking.skew_row_crossing k c).2.1⟩)
  obtain ⟨h₃, h₄⟩ := L.skew_inner n (ε := -1) (X := L.marking.rowDown k) (by norm_num) (one_mul 1)
    (fun Q v => by simpa using (L.marking.skew_smul_row Q k).2.apply v)
    (fun r hr => ⟨(L.marking.skew_rows (hne r hr)).2.2.1,
      (L.marking.skew_rows (hne r hr)).2.2.2⟩)
    (fun c _ => ⟨(L.marking.skew_row_crossing k c).2.2.1,
      (L.marking.skew_row_crossing k c).2.2.2⟩)
  exact ⟨⟨L.skew_flip (by norm_num) h₁, L.skew_flip (one_mul 1) h₂⟩,
    L.skew_flip (by norm_num) h₃, L.skew_flip (one_mul 1) h₄⟩

/-- The differentials inside commute up to sign with the changes of a crossing outside. -/
lemma skew_inner_crossing {k : Fin D.numCrossings} (hk : L.crossings k ≠ none) :
    (Skew (L.innerTotal n) (L.marking.wideUp k) (L.marking.wideUp k) 1 ∧
      Skew (L.innerEdge n) (L.marking.wideUp k) (L.marking.wideUp k) (-1)) ∧
    (Skew (L.innerTotal n) (L.marking.wideDown k) (L.marking.wideDown k) 1 ∧
      Skew (L.innerEdge n) (L.marking.wideDown k) (L.marking.wideDown k) (-1)) := by
  have hne : ∀ c ∈ L.innerCrossings, k ≠ c := fun c hc h =>
    hk (h ▸ L.mem_innerCrossings.1 hc)
  obtain ⟨h₁, h₂⟩ := L.skew_inner n (δ := -1) (X := L.marking.wideUp k) (one_mul 1) (by norm_num)
    (fun Q v => by simpa using (L.marking.skew_smul_crossing Q k).1.apply v)
    (fun r _ => ⟨L.skew_flip (one_mul 1) (L.marking.skew_row_crossing r k).1,
      L.skew_flip (one_mul 1) (L.marking.skew_row_crossing r k).2.2.1⟩)
    (fun c hc => ⟨(L.marking.skew_crossings (hne c hc)).1,
      (L.marking.skew_crossings (hne c hc)).2.1⟩)
  obtain ⟨h₃, h₄⟩ := L.skew_inner n (δ := -1) (X := L.marking.wideDown k) (one_mul 1) (by norm_num)
    (fun Q v => by simpa using (L.marking.skew_smul_crossing Q k).2.apply v)
    (fun r _ => ⟨L.skew_flip (one_mul 1) (L.marking.skew_row_crossing r k).2.1,
      L.skew_flip (one_mul 1) (L.marking.skew_row_crossing r k).2.2.2⟩)
    (fun c hc => ⟨(L.marking.skew_crossings (hne c hc)).2.2.1,
      (L.marking.skew_crossings (hne c hc)).2.2.2⟩)
  exact ⟨⟨L.skew_flip (one_mul 1) h₁, L.skew_flip (by norm_num) h₂⟩,
    L.skew_flip (one_mul 1) h₃, L.skew_flip (by norm_num) h₄⟩

/-- A map of the chains is linear over the outside when it is linear in the marks and commutes up
to the signs with the operators of the rows and crossings outside. -/
lemma isOutsideLinear_source {A : L.marking.Chain →ₗ[ℚ] L.marking.Chain} {a b : ZMod 2} {ε δ : ℚ}
    (hε : (-1 : ℚ) ^ a.val = ε) (hδ : (-1 : ℚ) ^ b.val = δ)
    (hsmul : ∀ (P : L.marking.Ring) v, A (P • v) = P • A v)
    (hrow : ∀ k k', L.RowsMatch k k' → Skew A (L.marking.rowUp k) (L.marking.rowUp k) ε ∧
      Skew A (L.marking.rowDown k) (L.marking.rowDown k) ε)
    (hcr : ∀ k, L.crossings k ≠ none → Skew A (L.marking.wideUp k) (L.marking.wideUp k) δ ∧
      Skew A (L.marking.wideDown k) (L.marking.wideDown k) δ) :
    L.source.IsOutsideLinear a b A := by
  subst hε hδ
  refine ⟨fun m m' hm v => ?_, fun r r' hr => ?_, fun c c' hc => ?_⟩
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hm
    obtain rfl := L.marks.inj ((PEquiv.mem_iff_mem _).1 hd') hd
    exact hsmul _ v
  · obtain ⟨rfl, k, hk⟩ := L.rowsMatch_of_source hr
    exact hrow _ _ hk
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    obtain rfl := L.crossings.inj ((PEquiv.mem_iff_mem _).1 hd') hd
    exact hcr _ fun h0 => Option.not_mem_none _ (h0 ▸ hd)

variable {L n}

/-- A map that is linear in the marks and commutes up to the signs with the operators outside is
linear over the outside. -/
lemma isOutsideLinear_of_skew {g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {a b : ZMod 2}
    {ε δ : ℚ} (hε : (-1 : ℚ) ^ a.val = ε) (hδ : (-1 : ℚ) ^ b.val = δ)
    (hsmul : ∀ m m', m' ∈ L.marks m → ∀ v, g ((MvPolynomial.X m : L.marking.Ring) • v) =
      (MvPolynomial.X m' : L.marking'.Ring) • g v)
    (hrow : ∀ r r', L.RowsMatch r r' → Skew g (L.marking.rowUp r) (L.marking'.rowUp r') ε ∧
      Skew g (L.marking.rowDown r) (L.marking'.rowDown r') ε)
    (hcr : ∀ c c', c' ∈ L.crossings c → Skew g (L.marking.wideUp c) (L.marking'.wideUp c') δ ∧
      Skew g (L.marking.wideDown c) (L.marking'.wideDown c') δ) :
    L.IsOutsideLinear a b g := by
  subst hε hδ
  exact ⟨hsmul, hrow, hcr⟩

/-- Adding one to a parity changes its sign. -/
lemma neg_one_pow_val_succ (x : ZMod 2) : (-1 : ℚ) ^ (x + 1).val = -(-1) ^ x.val := by
  have key : ∀ y : ZMod 2, (y + 1).val % 2 = (y.val + 1) % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two, pow_succ]
  ring

variable (n) in
/-- The commutators of a map linear over the outside with the differentials inside are linear
over the outside. -/
theorem IsOutsideLinear.inner_comm (hf : L.IsOutsideLinear p h f) :
    L.IsOutsideLinear (p + 1) h
        (L.innerTotal' n ∘ₗ f - (-1 : ℚ) ^ p.val • f ∘ₗ L.innerTotal n) ∧
      L.IsOutsideLinear p (h + 1)
        (L.innerEdge' n ∘ₗ f - (-1 : ℚ) ^ h.val • f ∘ₗ L.innerEdge n) := by
  have hsgn : ∀ x : ZMod 2, (-1 : ℚ) ^ (x + 1).val = -1 * (-1) ^ x.val := fun x => by
    rw [neg_one_pow_val_succ, neg_one_mul]
  have hne : ∀ {c c'}, c' ∈ L.crossings c → L.crossings c ≠ none ∧ L.symm.crossings c' ≠ none :=
    fun {c c'} hc => ⟨fun h0 => Option.not_mem_none _
        (h0 ▸ hc : c' ∈ (none : Option (Fin D'.numCrossings))),
      fun h0 => Option.not_mem_none _ (h0 ▸ ((PEquiv.mem_iff_mem L.crossings).2 hc :
        c ∈ L.symm.crossings c') : c ∈ (none : Option (Fin D.numCrossings)))⟩
  -- composites of a skew pair with a commuting one
  have hcomp : ∀ {A : L.marking.Chain →ₗ[ℚ] L.marking.Chain}
      {A' : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain} {T : L.marking.Chain →ₗ[ℚ] L.marking.Chain}
      {T' : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain} {ε η s : ℚ},
      Skew f A A' ε → Skew T A A η → Skew T' A' A' η →
        Skew (T' ∘ₗ f - s • f ∘ₗ T) A A' (η * ε) :=
    fun {A A' T T' ε η s} hfA hT hT' => by
      have h₂ := (hfA.map_comp hT).map_smul s
      rw [mul_comm ε η] at h₂
      exact (hT'.map_comp hfA).map_sub h₂
  constructor
  · refine isOutsideLinear_of_skew (hsgn p) (one_mul _).symm (fun m m' hm v => ?_)
      (fun r r' hr => ?_) fun c c' hc => ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
      rw [hf.1 m m' hm, (L.inner_smul n _ v).1, hf.1 m m' hm,
        show L.innerTotal' n ((MvPolynomial.X m' : L.marking'.Ring) • f v) =
          (MvPolynomial.X m' : L.marking'.Ring) • L.innerTotal' n (f v) from
          (L.symm.inner_smul n _ _).1, smul_sub, smul_comm]
    · exact ⟨hcomp (hf.2.1 r r' hr).1 (L.skew_inner_row n hr).1.1
          (L.symm.skew_inner_row n (rowsMatch_symm hr)).1.1,
        hcomp (hf.2.1 r r' hr).2 (L.skew_inner_row n hr).2.1
          (L.symm.skew_inner_row n (rowsMatch_symm hr)).2.1⟩
    · exact ⟨hcomp (hf.2.2 c c' hc).1 (L.skew_inner_crossing n (hne hc).1).1.1
          (L.symm.skew_inner_crossing n (hne hc).2).1.1,
        hcomp (hf.2.2 c c' hc).2 (L.skew_inner_crossing n (hne hc).1).2.1
          (L.symm.skew_inner_crossing n (hne hc).2).2.1⟩
  · refine isOutsideLinear_of_skew (one_mul _).symm (hsgn h) (fun m m' hm v => ?_)
      (fun r r' hr => ?_) fun c c' hc => ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
      rw [hf.1 m m' hm, (L.inner_smul n _ v).2, hf.1 m m' hm,
        show L.innerEdge' n ((MvPolynomial.X m' : L.marking'.Ring) • f v) =
          (MvPolynomial.X m' : L.marking'.Ring) • L.innerEdge' n (f v) from
          (L.symm.inner_smul n _ _).2, smul_sub, smul_comm]
    · exact ⟨hcomp (hf.2.1 r r' hr).1 (L.skew_inner_row n hr).1.2
          (L.symm.skew_inner_row n (rowsMatch_symm hr)).1.2,
        hcomp (hf.2.1 r r' hr).2 (L.skew_inner_row n hr).2.2
          (L.symm.skew_inner_row n (rowsMatch_symm hr)).2.2⟩
    · exact ⟨hcomp (hf.2.2 c c' hc).1 (L.skew_inner_crossing n (hne hc).1).1.2
          (L.symm.skew_inner_crossing n (hne hc).2).1.2,
        hcomp (hf.2.2 c c' hc).2 (L.skew_inner_crossing n (hne hc).1).2.2
          (L.symm.skew_inner_crossing n (hne hc).2).2.2⟩

/-- A map linear over the outside commutes up to its sign with the factorizations if it does so
inside, on the chains free of the outside. -/
theorem IsOutsideLinear.totalDifferential_comp_iff (hf : L.IsOutsideLinear p h f) :
    L.marking'.totalDifferential n ∘ₗ f =
        (-1 : ℚ) ^ p.val • f ∘ₗ L.marking.totalDifferential n ↔
      ∀ v ∈ L.outerFree, L.innerTotal' n (f v) = (-1 : ℚ) ^ p.val • f (L.innerTotal n v) := by
  rw [← sub_eq_zero, hf.totalDifferential_comm]
  refine ⟨fun e v _ => ?_, fun e => ?_⟩
  · have e' := LinearMap.congr_fun e v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.zero_apply] at e'
    exact sub_eq_zero.1 e'
  · refine (hf.inner_comm n).1.ext_outerFree (isOutsideLinear_zero _ _ _) fun v hv => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.zero_apply]
    exact sub_eq_zero.2 (e v hv)

/-- The equation of a chain map with its homotopy holds if it holds inside, on the chains free of
the outside. -/
theorem IsOutsideLinear.edgeDifferential_comp_iff {K : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p 0 f) (hK : L.IsOutsideLinear (p + 1) 1 K) :
    L.marking'.edgeDifferential n ∘ₗ f - f ∘ₗ L.marking.edgeDifferential n =
        L.marking'.totalDifferential n ∘ₗ K +
          (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n ↔
      ∀ v ∈ L.outerFree, L.innerEdge' n (f v) - f (L.innerEdge n v) =
        L.innerTotal' n (K v) + (-1 : ℚ) ^ p.val • K (L.innerTotal n v) := by
  have hneg : ∀ (A Z : L.marking.Chain →ₗ[ℚ] L.marking'.Chain),
      A + (-1 : ℚ) ^ p.val • Z = A - (-1 : ℚ) ^ (p + 1).val • Z := fun A Z =>
    LinearMap.ext fun v => by simp [neg_one_pow_val_succ]
  have e₁ := hf.edgeDifferential_comm (n := n)
  have e₂ := hK.totalDifferential_comm (n := n)
  simp only [ZMod.val_zero, pow_zero, one_smul] at e₁
  rw [e₁, hneg, e₂]
  have l₁ := (hf.inner_comm n).2
  have l₂ := (hK.inner_comm n).1
  rw [zero_add, show (-1 : ℚ) ^ (0 : ZMod 2).val • f ∘ₗ L.innerEdge n = f ∘ₗ L.innerEdge n by
    simp] at l₁
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero] at l₂
  have hv : ∀ v, (L.innerTotal' n ∘ₗ K - (-1 : ℚ) ^ (p + 1).val • K ∘ₗ L.innerTotal n) v =
      L.innerTotal' n (K v) + (-1 : ℚ) ^ p.val • K (L.innerTotal n v) := fun v => by
    simp [neg_one_pow_val_succ, sub_neg_eq_add]
  exact ⟨fun e v _ => (LinearMap.congr_fun e v).trans (hv v), fun e => l₁.ext_outerFree l₂
    fun v hv' => (e v hv').trans (hv v).symm⟩

/-- The equation of a null-homotopic map holds if it holds inside, on the chains free of the
outside. -/
theorem IsOutsideLinear.nullHomotopy_iff {H K : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hf : L.IsOutsideLinear p 0 f) (hH : L.IsOutsideLinear p 1 H)
    (hK : L.IsOutsideLinear (p + 1) 0 K) :
    f = L.marking'.edgeDifferential n ∘ₗ H + H ∘ₗ L.marking.edgeDifferential n +
        (L.marking'.totalDifferential n ∘ₗ K +
          (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n) ↔
      ∀ v ∈ L.outerFree, f v = L.innerEdge' n (H v) + H (L.innerEdge n v) +
        (L.innerTotal' n (K v) + (-1 : ℚ) ^ p.val • K (L.innerTotal n v)) := by
  have hneg : ∀ (A Z : L.marking.Chain →ₗ[ℚ] L.marking'.Chain),
      A + (-1 : ℚ) ^ p.val • Z = A - (-1 : ℚ) ^ (p + 1).val • Z := fun A Z =>
    LinearMap.ext fun v => by simp [neg_one_pow_val_succ]
  have e₁ := hH.edgeDifferential_comm (n := n)
  have e₂ := hK.totalDifferential_comm (n := n)
  have hone : ∀ (A Z : L.marking.Chain →ₗ[ℚ] L.marking'.Chain),
      A - (-1 : ℚ) ^ (1 : ZMod 2).val • Z = A + Z := fun A Z =>
    LinearMap.ext fun v => by simp [ZMod.val_one]
  rw [hone, hone] at e₁
  rw [e₁, hneg, e₂]
  have l₁ := (hH.inner_comm n).2
  have l₂ := (hK.inner_comm n).1
  rw [show (1 : ZMod 2) + 1 = 0 from by decide] at l₁
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero] at l₂
  rw [hone] at l₁
  have hv : ∀ v, (L.innerEdge' n ∘ₗ H + H ∘ₗ L.innerEdge n +
      (L.innerTotal' n ∘ₗ K - (-1 : ℚ) ^ (p + 1).val • K ∘ₗ L.innerTotal n)) v =
      L.innerEdge' n (H v) + H (L.innerEdge n v) +
        (L.innerTotal' n (K v) + (-1 : ℚ) ^ p.val • K (L.innerTotal n v)) := fun v => by
    simp [neg_one_pow_val_succ, sub_neg_eq_add]
  exact ⟨fun e v _ => (LinearMap.congr_fun e v).trans (hv v), fun e => hf.ext_outerFree
    (l₁.add l₂) fun v hv' => (e v hv').trans (hv v).symm⟩

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
