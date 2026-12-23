import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Forget
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Operators

/-!
# Markings with more marks

A marking of a link diagram is refined by one with more marks on some edges and circles. Setting
each added mark equal to an old one and excluding the rows of the added arcs projects the cube of
the finer marking onto that of the coarser, compatibly with the differentials, with the operators
of the common rows and crossings and with the exclusion of all marks but one.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram}

/-- The marking `ν` has the marks of `μ` and more: each mark of `ν` is set equal to one of `μ` on
the same edge or circle, and then its arcs are those of `μ`, in the same order, and arcs from a
mark to itself. -/
structure Refinement (μ ν : LinkMarking D) where
  /-- A mark of the coarser marking among those of the finer. -/
  mark : μ.InternalMark → ν.InternalMark
  /-- The old mark to which a mark is set equal. -/
  retract : ν.InternalMark → μ.InternalMark
  retract_mark : ∀ m, retract (mark m) = m
  toMark_retract : ∀ x, μ.toMark (retract x) = ν.toMark x
  /-- The arc of the finer marking in place of one of the coarser. -/
  arc : Fin μ.arcs.length → Fin ν.arcs.length
  strictMono_arc : StrictMono arc
  slotVariable_retract : ∀ y, rename retract (ν.slotVariable y) = μ.slotVariable y
  arc_retract : ∀ j, rename retract (ν.arcs.get (arc j)).1 = (μ.arcs.get j).1 ∧
    rename retract (ν.arcs.get (arc j)).2 = (μ.arcs.get j).2
  arc_retract_of_notMem : ∀ j, j ∉ Set.range arc →
    rename retract (ν.arcs.get j).1 = rename retract (ν.arcs.get j).2
  arc_circleRow : ∀ hμ hν k, arc (μ.circleRow hμ k) = ν.circleRow hν k

namespace Refinement

variable {μ ν : LinkMarking D} (R : μ.Refinement ν) (n : ℕ)

/-- The row of the finer marking in place of one of the coarser. -/
def row : Fin μ.numRows ↪ Fin ν.numRows where
  toFun := Fin.append (Fin.castAdd _) (Fin.natAdd _ ∘ R.arc)
  inj' := by
    intro a b h
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => simpa using h
      | right b =>
        simp only [Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd,
          Function.comp_apply, Fin.val_natAdd] at h
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd,
          Function.comp_apply, Fin.val_natAdd] at h
        omega
      | right b =>
        simp only [Fin.append_right, Function.comp_apply, Fin.natAdd_inj] at h
        rw [R.strictMono_arc.injective h]

lemma row_castAdd (a : Fin (D.numCrossings * 2)) :
    R.row (Fin.castAdd _ a) = Fin.castAdd _ a :=
  Fin.append_left _ _ a

lemma row_natAdd (j : Fin μ.arcs.length) : R.row (Fin.natAdd _ j) = Fin.natAdd _ (R.arc j) :=
  Fin.append_right _ _ j

lemma strictMono_row : StrictMono R.row := by
  intro a b hab
  rw [Fin.lt_def] at hab ⊢
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => erw [R.row_castAdd, R.row_castAdd]; exact hab
    | right b =>
      erw [R.row_castAdd, R.row_natAdd]
      exact lt_of_lt_of_le a.2 (Nat.le_add_right _ _)
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hab
      omega
    | right b =>
      erw [R.row_natAdd, R.row_natAdd]
      simp only [Fin.val_natAdd] at hab ⊢
      exact Nat.add_lt_add_left (R.strictMono_arc (Fin.lt_def.2 (by omega))) _

lemma koszulSign_map_row {A : Type*} [CommRing A] (S : Finset (Fin μ.numRows))
    (r : Fin μ.numRows) : (koszulSign (S.map R.row) (R.row r) : A) = koszulSign S r := by
  rw [koszulSign, koszulSign, Finset.filter_map, Finset.card_map]
  exact congrArg _ (congrArg _ (Finset.filter_congr fun i _ => R.strictMono_row.lt_iff_lt))

lemma map_symmDiff_row (S : Finset (Fin μ.numRows)) (r : Fin μ.numRows) :
    (symmDiff S {r}).map R.row = symmDiff (S.map R.row) {R.row r} := by
  simp only [Finset.map_eq_image, Finset.image_symmDiff _ _ R.row.injective,
    Finset.image_singleton]

lemma retract_surjective : Function.Surjective R.retract := fun m => ⟨_, R.retract_mark m⟩

/-- Setting the added marks equal to old ones. -/
def retractRing : ν.Ring →+* μ.Ring := (rename R.retract).toRingHom

lemma retractRing_X (x : ν.InternalMark) : R.retractRing (X x) = X (R.retract x) :=
  rename_X _ x

lemma retractRing_rename_mark (f : μ.Ring) : R.retractRing (rename R.mark f) = f := by
  show rename R.retract (rename R.mark f) = f
  rw [rename_rename, show R.retract ∘ R.mark = id from funext R.retract_mark, rename_id_apply]

lemma retract_cornerVariable (c : Fin D.numCrossings) (k : Fin 4) :
    R.retractRing (ν.cornerVariable c k) = μ.cornerVariable c k :=
  R.slotVariable_retract _

variable (s : Finset (Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings))

lemma retract_first (r : Fin μ.numRows) :
    R.retractRing (ν.first n s (R.row r)) = μ.first n s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg R.retractRing ((congrArg (ν.first n s) (R.row_castAdd r)).trans
      (Fin.append_left _ _ r))).trans (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact Marking.map_crossingFirst R.retractRing n
      (R.retract_cornerVariable (finProdFinEquiv.symm r).1) _
  | right j =>
    refine (congrArg R.retractRing ((congrArg (ν.first n s) (R.row_natAdd j)).trans
      (Fin.append_right _ _ _))).trans (Eq.trans ?_ (Fin.append_right _ _ j).symm)
    rw [map_arcPolynomial]
    exact congrArg₂ (arcPolynomial n) (R.arc_retract j).1 (R.arc_retract j).2

lemma retract_second (r : Fin μ.numRows) :
    R.retractRing (ν.second s (R.row r)) = μ.second s r := by
  induction r using Fin.addCases with
  | left r =>
    refine (congrArg R.retractRing ((congrArg (ν.second s) (R.row_castAdd r)).trans
      (Fin.append_left _ _ r))).trans (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact Marking.map_crossingSecond R.retractRing
      (R.retract_cornerVariable (finProdFinEquiv.symm r).1) _
  | right j =>
    refine (congrArg R.retractRing ((congrArg (ν.second s) (R.row_natAdd j)).trans
      (Fin.append_right _ _ _))).trans (Eq.trans ?_ (Fin.append_right _ _ j).symm)
    rw [map_sub]
    exact congrArg₂ (· - ·) (R.arc_retract j).1 (R.arc_retract j).2

lemma retract_second_of_notMem (r : Fin ν.numRows) (hr : r ∉ Set.range R.row) :
    R.retractRing (ν.second s r) = 0 := by
  induction r using Fin.addCases with
  | left r => exact absurd ⟨_, R.row_castAdd r⟩ hr
  | right j =>
    refine (congrArg R.retractRing (Fin.append_right _ _ j)).trans ?_
    rw [map_sub, sub_eq_zero]
    exact R.arc_retract_of_notMem j fun ⟨i, hi⟩ => hr ⟨_, (R.row_natAdd i).trans (by rw [hi])⟩

lemma rowDegree_row (r : Fin μ.numRows) : ν.rowDegree n s (R.row r) = μ.rowDegree n s r := by
  induction r using Fin.addCases with
  | left r =>
    refine ((congrArg (ν.rowDegree n s) (R.row_castAdd r)).trans (Fin.append_left _ _ r)).trans
      (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    rfl
  | right j =>
    refine ((congrArg (ν.rowDegree n s) (R.row_natAdd j)).trans (Fin.append_right _ _ _)).trans
      (Eq.trans ?_ (Fin.append_right _ _ j).symm)
    rfl

/-! ### The projection -/

/-- The projection onto the cube of the coarser marking: the added marks are set equal to old ones
and the rows of the added arcs are left out. -/
def project : ν.Chain →ₗ[ℚ] μ.Chain where
  toFun v t S := R.retractRing (v t (S.map R.row))
  map_add' v w := by funext t S; simp
  map_smul' q v := by
    funext t S
    exact map_rat_smul R.retractRing.toAddMonoidHom q _

lemma project_apply (v : ν.Chain) (t : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    R.project v t S = R.retractRing (v t (S.map R.row)) :=
  rfl

lemma project_smul (P : ν.Ring) (v : ν.Chain) :
    R.project (P • v) = R.retractRing P • R.project v := by
  funext t S
  exact map_mul R.retractRing P _

lemma project_X_smul (x : ν.InternalMark) (v : ν.Chain) :
    R.project ((X x : ν.Ring) • v) = (X (R.retract x) : μ.Ring) • R.project v := by
  rw [R.project_smul, R.retractRing_X]

lemma project_rowUp (r : Fin μ.numRows) (v : ν.Chain) :
    R.project (ν.rowUp (R.row r) v) = μ.rowUp r (R.project v) := by
  funext t S
  simp only [R.project_apply, rowUp_apply_apply, Finset.mem_map' R.row]
  by_cases h : r ∈ S
  · rw [if_pos h, if_pos h, map_mul, R.koszulSign_map_row, R.map_symmDiff_row]
    simp [koszulSign, map_pow]
  · rw [if_neg h, if_neg h, map_zero]

lemma project_rowUp_of_notMem {r : Fin ν.numRows} (hr : r ∉ Set.range R.row) (v : ν.Chain) :
    R.project (ν.rowUp r v) = 0 := by
  funext t S
  have h : r ∉ S.map R.row := fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    exact hr ⟨i, hi⟩
  rw [R.project_apply, rowUp_apply_apply, if_neg h, map_zero]
  rfl

lemma project_rowDown (r : Fin μ.numRows) (v : ν.Chain) :
    R.project (ν.rowDown (R.row r) v) = μ.rowDown r (R.project v) := by
  funext t S
  simp only [R.project_apply, rowDown_apply_apply, Finset.mem_map' R.row]
  by_cases h : r ∈ S
  · rw [if_pos h, if_pos h, map_zero]
  · rw [if_neg h, if_neg h, map_mul, R.koszulSign_map_row, R.map_symmDiff_row]
    simp [koszulSign, map_pow]

lemma project_wideUp (c : Fin D.numCrossings) (v : ν.Chain) :
    R.project (ν.wideUp c v) = μ.wideUp c (R.project v) := by
  funext t S
  simp only [R.project_apply, wideUp_apply]
  by_cases h : c ∈ t
  · simp only [h, if_true, Pi.smul_apply, R.project_apply]
    exact map_rat_smul R.retractRing.toAddMonoidHom _ _
  · simp [h]

lemma project_wideDown (c : Fin D.numCrossings) (v : ν.Chain) :
    R.project (ν.wideDown c v) = μ.wideDown c (R.project v) := by
  funext t S
  simp only [R.project_apply, wideDown_apply]
  by_cases h : c ∈ t
  · simp [h]
  · simp only [h, if_false, Pi.smul_apply, R.project_apply]
    exact map_rat_smul R.retractRing.toAddMonoidHom _ _

lemma project_totalDifferential (v : ν.Chain) :
    R.project (ν.totalDifferential n v) = μ.totalDifferential n (R.project v) := by
  funext t S
  refine (map_koszulDifferential_map R.retractRing.toAddMonoidHom R.row R.strictMono_row
    (fun r hr x => ?_) (v t) S).trans ?_
  · show R.retractRing (_ * _) = 0
    rw [map_mul, R.retract_second_of_notMem t r hr, zero_mul]
  · show _ = (∑ i ∈ S, koszulSign (S.erase i) i * μ.first n t i *
        R.project v t (S.erase i)) +
      ∑ i ∈ Sᶜ, koszulSign S i * μ.second t i * R.project v t (insert i S)
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · show _ • R.retractRing (_ * _) = _
      rw [map_mul]
      erw [R.retract_first n t i]
      rw [koszulSign, zsmul_eq_mul, ← mul_assoc]
      push_cast
      rfl
    · show _ • R.retractRing (_ * _) = _
      rw [map_mul]
      erw [R.retract_second t i]
      rw [koszulSign, zsmul_eq_mul, ← mul_assoc]
      push_cast
      rfl

lemma project_edgeDifferential (v : ν.Chain) :
    R.project (ν.edgeDifferential n v) = μ.edgeDifferential n (R.project v) := by
  classical
  funext t
  have h : ∀ ρ : LinkMarking D, ∀ w : ρ.Chain, ρ.edgeDifferential n w t =
      ∑ c, if (c ∈ t ↔ D.isPositive c = false) then
        (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) t c : ℚ) •
          ρ.neighbourMap n t c (w (symmDiff t {c})) else 0 := fun ρ w => by
    show (∑ c, if (c ∈ t ↔ D.isPositive c = false) then _ else 0 : ρ.Chain →ₗ[ℚ] _) w = _
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by split <;> rfl
  funext S
  rw [R.project_apply, h, h, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ t ↔ D.isPositive c = false
  · rw [if_pos hc, if_pos hc, Pi.smul_apply, Pi.smul_apply]
    refine (map_rat_smul R.retractRing.toAddMonoidHom _ _).trans (congrArg _ ?_)
    exact PairMap.map_map_embedding R.retractRing R.row (fun d u => R.row_castAdd _) c
      (U' := if c ∈ t then
          chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
            (μ.cornerVariable c 3)
        else chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
            (μ.cornerVariable c 3)) (fun q => by
        by_cases h' : c ∈ t
        all_goals
          ext i j : 1
          simp only [Matrix.map_apply]
          first | erw [if_pos h', if_pos h'] | erw [if_neg h', if_neg h']
          fin_cases q <;> fin_cases i <;> fin_cases j <;>
            simp [chiZero, chiOne, map_crossCoeff, R.retract_cornerVariable])
      (v (symmDiff t {c})) S
  · rw [if_neg hc, if_neg hc]
    exact map_zero _

lemma project_mem_part {p : ZMod 2} {i j : ℤ} {v : ν.Chain} (hv : v ∈ ν.part n p i j) :
    R.project v ∈ μ.part n p i j := by
  intro t S a b hne
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero R.retract (v t (S.map R.row)) a
    fun h => hne (by
      show ((rename R.retract (v t (S.map R.row))).coeff a).coeff b = 0
      rw [h, MvPolynomial.coeff_zero])
  obtain ⟨h₁, h₂, h₃⟩ := hv t (S.map R.row) u b fun h => hu (MvPolynomial.ext _ _ fun b' => by
    rw [Subsingleton.elim b' b, h, MvPolynomial.coeff_zero])
  refine ⟨by rwa [Finset.card_map] at h₁, h₂, ?_⟩
  rw [Finset.sum_map, Finset.card_map] at *
  rw [Finsupp.degree_mapDomain, Finset.sum_congr rfl fun r _ => (R.rowDegree_row n t r).symm]
  exact h₃

variable (hμ : ∀ k, 0 < μ.circleMarks k) (hν : ∀ k, 0 < ν.circleMarks k)

lemma collapse_retract (f : ν.Ring) : μ.collapse (R.retractRing f) = ν.collapse f := by
  suffices h : μ.collapse.comp R.retractRing = ν.collapse from RingHom.congr_fun h f
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
  · obtain ⟨q, rfl⟩ := MvPolynomial.C_surjective (Fin 0) r
    simp [collapse, retractRing]
  · rw [RingHom.comp_apply, R.retractRing_X, collapse_X, collapse_X, R.toMark_retract]

lemma row_keptRow (r : Fin (numRows D)) : R.row (μ.keptRow hμ r) = ν.keptRow hν r := by
  induction r using Fin.addCases with
  | left r =>
    exact (congrArg R.row (Fin.append_left _ _ r)).trans
      ((R.row_castAdd r).trans (Fin.append_left _ _ r).symm)
  | right k =>
    rw [μ.keptRow_natAdd hμ, ν.keptRow_natAdd hν, R.row_natAdd, R.arc_circleRow hμ hν]

lemma forget_project (v : ν.Chain) : μ.forget hμ (R.project v) = ν.forget hν v := by
  funext t S
  show μ.collapse (R.retractRing (v t ((S.image (μ.keptRow hμ)).map R.row))) =
    ν.collapse (v t (S.image (ν.keptRow hν)))
  rw [R.collapse_retract, Finset.map_eq_image, Finset.image_image]
  congr 2
  exact Finset.image_congr fun r _ => R.row_keptRow hμ hν r

/-! ### The lift -/

open scoped Classical in
/-- A chain of the coarser marking as one of the finer, with no added mark and no added row. -/
def lift : μ.Chain →ₗ[ℚ] ν.Chain where
  toFun u t T := if ↑T ⊆ Set.range R.row then
    rename R.mark (u t (T.preimage R.row R.row.injective.injOn)) else 0
  map_add' v w := by funext t T; by_cases h : ↑T ⊆ Set.range R.row <;> simp [h]
  map_smul' q v := by
    funext t T
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · exact map_rat_smul (rename R.mark : μ.Ring →ₐ[_] _).toRingHom.toAddMonoidHom q _
    · rw [smul_zero]

open scoped Classical in
lemma lift_map (u : μ.Chain) (t : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) :
    R.lift u t (S.map R.row) = rename R.mark (u t S) := by
  show (if _ then _ else _) = _
  rw [if_pos (by simp)]
  simp [Finset.preimage_map]

lemma project_lift (u : μ.Chain) : R.project (R.lift u) = u := by
  funext t S
  rw [R.project_apply, R.lift_map, R.retractRing_rename_mark]

lemma project_surjective : Function.Surjective R.project := fun u => ⟨_, R.project_lift u⟩

open scoped Classical in
lemma lift_smul (P : μ.Ring) (u : μ.Chain) : R.lift (P • u) = rename R.mark P • R.lift u := by
  funext t T
  show (if _ then rename R.mark (P * _) else 0) = rename R.mark P * if _ then _ else 0
  split <;> simp

lemma lift_X_smul (m : μ.InternalMark) (u : μ.Chain) :
    R.lift ((X m : μ.Ring) • u) = (X (R.mark m) : ν.Ring) • R.lift u := by
  rw [R.lift_smul, rename_X]

lemma exists_map_row_eq {T : Finset (Fin ν.numRows)} (hT : ↑T ⊆ Set.range R.row) :
    ∃ S : Finset (Fin μ.numRows), S.map R.row = T := by
  classical
  exact ⟨T.preimage R.row R.row.injective.injOn, by
    rw [Finset.map_eq_image, Finset.image_preimage, Finset.filter_true_of_mem hT]⟩

open scoped Classical in
lemma lift_apply_of_not_subset (u : μ.Chain) (t : Finset (Fin D.numCrossings))
    {T : Finset (Fin ν.numRows)} (hT : ¬↑T ⊆ Set.range R.row) : R.lift u t T = 0 :=
  if_neg hT

open scoped Classical in
lemma lift_single (t : Finset (Fin D.numCrossings)) (S : Finset (Fin μ.numRows)) (P : μ.Ring) :
    R.lift (Pi.single t (Pi.single S P)) =
      Pi.single t (Pi.single (S.map R.row) (rename R.mark P)) := by
  funext t' T
  by_cases hT : ↑T ⊆ Set.range R.row
  · obtain ⟨S', rfl⟩ := R.exists_map_row_eq hT
    rw [R.lift_map]
    by_cases h : t' = t
    · subst h
      by_cases h' : S' = S
      · subst h'; simp
      · simp [h', Finset.map_inj]
    · simp [h]
  · rw [R.lift_apply_of_not_subset _ _ hT]
    by_cases h : t' = t
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_of_ne]
      rintro rfl
      exact hT (by simp)
    · simp [h]

lemma lift_rowUp (r : Fin μ.numRows) (u : μ.Chain) :
    R.lift (μ.rowUp r u) = ν.rowUp (R.row r) (R.lift u) := by
  funext t T
  rw [rowUp_apply_apply]
  by_cases hT : ↑T ⊆ Set.range R.row
  · obtain ⟨S, rfl⟩ := R.exists_map_row_eq hT
    rw [R.lift_map, rowUp_apply_apply]
    by_cases h : r ∈ S
    · rw [if_pos h, if_pos (Finset.mem_map_of_mem _ h), R.koszulSign_map_row,
        ← R.map_symmDiff_row, R.lift_map, map_mul]
      simp [koszulSign, map_pow]
    · rw [if_neg h, if_neg (by simpa using h), map_zero]
  · rw [R.lift_apply_of_not_subset _ _ hT]
    split
    · next h =>
      rw [R.lift_apply_of_not_subset, mul_zero]
      refine fun h' => hT fun x hx => ?_
      by_cases hx' : x = R.row r
      · exact ⟨r, hx'.symm⟩
      · exact h' (Finset.mem_coe.2 (Finset.mem_symmDiff.2 (Or.inl ⟨hx, by simpa using hx'⟩)))
    · rfl

lemma lift_wideUp (c : Fin D.numCrossings) (u : μ.Chain) :
    R.lift (μ.wideUp c u) = ν.wideUp c (R.lift u) := by
  funext t T
  by_cases hT : ↑T ⊆ Set.range R.row
  · obtain ⟨S, rfl⟩ := R.exists_map_row_eq hT
    rw [R.lift_map, wideUp_apply, wideUp_apply]
    by_cases h : c ∈ t
    · simp only [h, if_true, Pi.smul_apply, R.lift_map]
      exact map_rat_smul (rename R.mark : μ.Ring →ₐ[_] _).toRingHom.toAddMonoidHom _ _
    · simp [h]
  · rw [R.lift_apply_of_not_subset _ _ hT, wideUp_apply]
    by_cases h : c ∈ t
    · simp [h, R.lift_apply_of_not_subset _ _ hT]
    · simp [h]

open scoped Classical in
lemma lift_mem_part {p : ZMod 2} {i j : ℤ} {u : μ.Chain} (hu : u ∈ μ.part n p i j) :
    R.lift u ∈ ν.part n p i j := by
  intro t T a b hne
  change ((if ↑T ⊆ Set.range R.row then _ else (0 : ν.Ring)).coeff a).coeff b ≠ 0 at hne
  split at hne
  · next hT =>
    obtain ⟨S, rfl⟩ := R.exists_map_row_eq hT
    rw [Finset.preimage_map] at hne
    obtain ⟨c, rfl, hc⟩ := coeff_rename_ne_zero R.mark (u t S) a
      fun h => hne (by rw [h, MvPolynomial.coeff_zero])
    obtain ⟨h₁, h₂, h₃⟩ := hu t S c b fun h => hc (MvPolynomial.ext _ _ fun b' => by
      rw [Subsingleton.elim b' b, h, MvPolynomial.coeff_zero])
    refine ⟨by rwa [Finset.card_map], h₂, ?_⟩
    rw [Finsupp.degree_mapDomain, Finset.sum_map,
      Finset.sum_congr rfl fun r _ => R.rowDegree_row n t r]
    exact h₃
  · simp at hne

end Refinement

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky

end
