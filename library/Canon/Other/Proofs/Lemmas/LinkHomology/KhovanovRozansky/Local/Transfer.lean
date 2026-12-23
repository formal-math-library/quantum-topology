import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.OutsideLinear

/-!
# Transfer of maps along marks added outside

Where marks are added outside the disc of a replacement, a map linear over the finer outside has
exactly one map of the coarser that commutes with it and the projections. It is linear over the
coarser outside, chain maps go to chain maps, null maps to null maps, and both induce the same
maps in homology.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram}

/-- The replacement `M` is `L` with marks added outside: the new marks and arcs are matched, and
the matching of the old ones is kept. -/
structure Refinement (L M : DiagramMatching D D') where
  /-- The finer marking of the first diagram. -/
  left : L.marking.Refinement M.marking
  /-- The finer marking of the second diagram. -/
  right : L.marking'.Refinement M.marking'
  crossings_eq : M.crossings = L.crossings
  mark_mem : ∀ m m', m' ∈ L.marks m → right.mark m' ∈ M.marks (left.mark m)
  retract_mem : ∀ x x', x' ∈ M.marks x → right.retract x' ∈ L.marks (left.retract x)
  mem_range_mark : ∀ x, M.marks x = none → x ∈ Set.range left.mark
  mem_range_mark' : ∀ x', M.marks.symm x' = none → x' ∈ Set.range right.mark
  arc_mem : ∀ j j', j' ∈ L.arcs j → right.arc j' ∈ M.arcs (left.arc j)
  arc_eq_none : ∀ j, L.arcs j = none → M.arcs (left.arc j) = none
  arc_eq_none' : ∀ j', L.arcs.symm j' = none → M.arcs.symm (right.arc j') = none
  exists_arc_mem : ∀ j, j ∉ Set.range left.arc → ∃ j', j' ∉ Set.range right.arc ∧ j' ∈ M.arcs j
  exists_arc_mem' : ∀ j', j' ∉ Set.range right.arc → ∃ j, j ∉ Set.range left.arc ∧ j' ∈ M.arcs j
  slotVariable_mark : ∀ c k, L.crossings c = none →
    M.marking.slotVariable (c, k) = rename left.mark (L.marking.slotVariable (c, k))
  slotVariable_mark' : ∀ c k, L.crossings.symm c = none →
    M.marking'.slotVariable (c, k) = rename right.mark (L.marking'.slotVariable (c, k))
  arcs_get_mark : ∀ j, L.arcs j = none → M.marking.arcs.get (left.arc j) =
    Prod.map (rename left.mark) (rename left.mark) (L.marking.arcs.get j)
  arcs_get_mark' : ∀ j, L.arcs.symm j = none → M.marking'.arcs.get (right.arc j) =
    Prod.map (rename right.mark) (rename right.mark) (L.marking'.arcs.get j)

namespace Refinement

variable {L M : DiagramMatching D D'} (R : L.Refinement M) {n : ℕ} {p h : ZMod 2} {q : ℤ}
  {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- The refinement read from the second diagram to the first. -/
def symm : L.symm.Refinement M.symm where
  left := R.right
  right := R.left
  crossings_eq := congrArg PEquiv.symm R.crossings_eq
  mark_mem m m' h := (PEquiv.mem_iff_mem _).2 (R.mark_mem m' m ((PEquiv.mem_iff_mem _).1 h))
  retract_mem x x' h := (PEquiv.mem_iff_mem _).2 (R.retract_mem x' x ((PEquiv.mem_iff_mem _).1 h))
  mem_range_mark := R.mem_range_mark'
  mem_range_mark' := R.mem_range_mark
  arc_mem j j' h := (PEquiv.mem_iff_mem _).2 (R.arc_mem j' j ((PEquiv.mem_iff_mem _).1 h))
  arc_eq_none := R.arc_eq_none'
  arc_eq_none' := R.arc_eq_none
  exists_arc_mem j hj :=
    have ⟨i, hi, h⟩ := R.exists_arc_mem' j hj
    ⟨i, hi, (PEquiv.mem_iff_mem _).2 h⟩
  exists_arc_mem' j hj :=
    have ⟨i, hi, h⟩ := R.exists_arc_mem j hj
    ⟨i, hi, (PEquiv.mem_iff_mem _).2 h⟩
  slotVariable_mark := R.slotVariable_mark'
  slotVariable_mark' := R.slotVariable_mark
  arcs_get_mark := R.arcs_get_mark'
  arcs_get_mark' := R.arcs_get_mark

lemma rowsMatch_row {r : Fin L.marking.numRows} {r' : Fin L.marking'.numRows}
    (h : L.RowsMatch r r') : M.RowsMatch (R.left.row r) (R.right.row r') := by
  rcases h with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
  · exact .inl ⟨c, c', t, R.crossings_eq ▸ hc, R.left.row_castAdd _, R.right.row_castAdd _⟩
  · exact .inr ⟨_, _, R.arc_mem j j' hj, R.left.row_natAdd _, R.right.row_natAdd _⟩

lemma rowsMatch_cases {x : Fin M.marking.numRows} {x' : Fin M.marking'.numRows}
    (h : M.RowsMatch x x') :
    (∃ r r', L.RowsMatch r r' ∧ R.left.row r = x ∧ R.right.row r' = x') ∨
      (x ∉ Set.range R.left.row ∧ x' ∉ Set.range R.right.row) := by
  rcases h with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
  · exact .inl ⟨_, _, .inl ⟨c, c', t, R.crossings_eq ▸ hc, rfl, rfl⟩,
      R.left.row_castAdd _, R.right.row_castAdd _⟩
  · by_cases hjr : j ∈ Set.range R.left.arc
    · obtain ⟨i, rfl⟩ := hjr
      rcases hi : L.arcs i with _ | i'
      · rw [Option.mem_def, R.arc_eq_none i hi] at hj
        cases hj
      · obtain rfl := Option.mem_unique hj (R.arc_mem i i' hi)
        exact .inl ⟨_, _, .inr ⟨i, i', hi, rfl, rfl⟩, R.left.row_natAdd _, R.right.row_natAdd _⟩
    · obtain ⟨i', hi', hi⟩ := R.exists_arc_mem j hjr
      obtain rfl := Option.mem_unique hj hi
      refine .inr ⟨?_, ?_⟩ <;> rintro ⟨r, hr⟩ <;> induction r using Fin.addCases
      · erw [R.left.row_castAdd, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hr
        exact absurd hr (Nat.ne_of_lt ((Fin.isLt _).trans_le (Nat.le_add_right _ _)))
      · erw [R.left.row_natAdd, Fin.natAdd_inj] at hr
        exact hjr ⟨_, hr⟩
      · erw [R.right.row_castAdd, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hr
        exact absurd hr (Nat.ne_of_lt ((Fin.isLt _).trans_le (Nat.le_add_right _ _)))
      · erw [R.right.row_natAdd, Fin.natAdd_inj] at hr
        exact hi' ⟨_, hr⟩

lemma exists_map_row_eq_of_outerFree {v : M.marking.Chain} (hv : v ∈ M.outerFree)
    (t : Finset (Fin D.numCrossings)) {T : Finset (Fin M.marking.numRows)} (hT : v t T ≠ 0) :
    ∃ S : Finset (Fin L.marking.numRows), S.map R.left.row = T := by
  refine R.left.exists_map_row_eq fun x hx => ?_
  by_contra hxr
  induction x using Fin.addCases with
  | left a => exact hxr ⟨_, R.left.row_castAdd a⟩
  | right j =>
    obtain ⟨j', -, hj⟩ := R.exists_arc_mem j fun ⟨i, hi⟩ =>
      hxr ⟨_, (R.left.row_natAdd i).trans (by rw [hi])⟩
    exact hT (hv t T (.inr ⟨_, hx, _, .inr ⟨j, j', hj, rfl, rfl⟩⟩))

/-- The map of the coarser replacement that belongs to one of the finer. -/
def down (g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain) :
    L.marking.Chain →ₗ[ℚ] L.marking'.Chain :=
  R.right.project ∘ₗ g ∘ₗ R.left.lift

lemma down_apply (g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain) (u : L.marking.Chain) :
    R.down g u = R.right.project (g (R.left.lift u)) :=
  rfl

lemma down_smul (hg : M.IsOutsideLinear p h g) {m : L.marking.InternalMark}
    {m' : L.marking'.InternalMark} (hm : m' ∈ L.marks m) (u : L.marking.Chain) :
    R.down g ((X m : L.marking.Ring) • u) = (X m' : L.marking'.Ring) • R.down g u := by
  rw [R.down_apply, R.left.lift_X_smul, hg.1 _ _ (R.mark_mem m m' hm), R.right.project_X_smul,
    R.right.retract_mark, R.down_apply]

lemma project_apply_smul_lift (hg : M.IsOutsideLinear p h g) (P : M.marking.Ring) :
    ∀ u, R.right.project (g (P • R.left.lift u)) = R.down g (R.left.retractRing P • u) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro u
    obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective (Fin 0) a
    have h₁ : ∀ {σ : Type} {ι : Type} (w : ι → MvPolynomial σ (MvPolynomial (Fin 0) ℚ)),
        (C (C r) : MvPolynomial σ (MvPolynomial (Fin 0) ℚ)) • w = r • w := fun w =>
            funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
      rfl
    rw [show R.left.retractRing (C (C r)) = C (C r) from rename_C _ _]
    rw [show (C (C r) : M.marking.Ring) • R.left.lift u = r • R.left.lift u from
        funext fun t => h₁ _,
      show (C (C r) : L.marking.Ring) • u = r • u from funext fun t => h₁ _,
      map_smul, map_smul, map_smul]
    rfl
  | add P Q hP hQ =>
    intro u
    rw [add_smul, map_add, map_add, map_add, hP, hQ, add_smul, map_add]
  | mul_X P x hP =>
    intro u
    rcases hx : M.marks x with _ | x'
    · obtain ⟨m, rfl⟩ := R.mem_range_mark x hx
      rw [mul_smul, ← R.left.lift_X_smul, hP, map_mul, R.left.retractRing_X, R.left.retract_mark,
        mul_smul]
    · rw [mul_comm, mul_smul, hg.1 x x' hx, R.right.project_X_smul, hP, map_mul,
        R.left.retractRing_X, mul_smul, R.down_smul hg (R.retract_mem x x' hx)]

/-- The map of the coarser replacement commutes with the finer and the projections. -/
theorem project_comp (hg : M.IsOutsideLinear p h g) :
    R.right.project ∘ₗ g = R.down g ∘ₗ R.left.project := by
  classical
  have := Fintype.ofFinite M.OuterIndex
  have hs := fun i => (hg.skew i).1
  let E : M.OuterIndex → Module.End ℚ L.marking'.Chain := fun i =>
    R.right.project ∘ₗ M.upperTarget i ∘ₗ R.right.lift
  have hE : ∀ i w, R.right.project (M.upperTarget i w) = E i (R.right.project w) := by
    rintro (⟨⟨x, x'⟩, hx⟩ | ⟨⟨c, c'⟩, hc⟩) w
    · rcases R.rowsMatch_cases hx with ⟨r, r', -, rfl, rfl⟩ | ⟨-, hx'⟩
      · show R.right.project (M.marking'.rowUp (R.right.row r') w) =
          R.right.project (M.marking'.rowUp (R.right.row r') _)
        rw [R.right.project_rowUp, R.right.project_rowUp, R.right.project_lift]
      · exact (R.right.project_rowUp_of_notMem hx' w).trans
          (R.right.project_rowUp_of_notMem hx' _).symm
    · show R.right.project (M.marking'.wideUp c' w) = R.right.project (M.marking'.wideUp c' _)
      rw [R.right.project_wideUp, R.right.project_wideUp, R.right.project_lift]
  refine M.isFermionFamily_source.ext_of_skew (up' := E) (ε := M.mapSign p h)
    (fun i => .of_apply fun v => ?_) (fun i => .of_apply fun v => ?_) fun v hv => ?_
  · show R.right.project (g (M.upperSource i v)) = _
    rw [(hs i).apply, map_smul, hE]
    rfl
  · show R.right.project (g (R.left.lift (R.left.project (M.upperSource i v)))) = _
    have key : R.left.lift (R.left.project (M.upperSource i v)) = 0 ∧
          (∀ w, E i w = 0) ∨
        R.left.lift (R.left.project (M.upperSource i v)) =
          M.upperSource i (R.left.lift (R.left.project v)) := by
      rcases i with ⟨⟨x, x'⟩, hx⟩ | ⟨⟨c, c'⟩, hc⟩
      · rcases R.rowsMatch_cases hx with ⟨r, r', -, rfl, rfl⟩ | ⟨hx₁, hx'⟩
        · right
          show R.left.lift (R.left.project (M.marking.rowUp (R.left.row r) v)) = _
          rw [R.left.project_rowUp, R.left.lift_rowUp]
          rfl
        · left
          refine ⟨?_, fun w => R.right.project_rowUp_of_notMem hx' _⟩
          show R.left.lift (R.left.project (M.marking.rowUp x v)) = 0
          rw [R.left.project_rowUp_of_notMem hx₁, map_zero]
      · right
        show R.left.lift (R.left.project (M.marking.wideUp c v)) = _
        rw [R.left.project_wideUp, R.left.lift_wideUp]
        rfl
    rcases key with ⟨e, e'⟩ | e
    · rw [e, map_zero, map_zero]
      show (0 : L.marking'.Chain) = _ • E i _
      rw [e', smul_zero]
    · rw [e, (hs i).apply, map_smul, hE]
      rfl
  · have hv' := (M.mem_outerFree_iff v).2 hv
    rw [← Finset.univ_sum_single v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.univ_sum_single (v t),
      show Pi.single t (∑ T, Pi.single T (v t T)) =
        ∑ T, (Pi.single t (Pi.single T (v t T)) : M.marking.Chain) from
        map_sum (AddMonoidHom.single (fun _ => Finset (Fin M.marking.numRows) → M.marking.Ring) t)
          _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : v t T = 0
    · simp [hT]
    obtain ⟨S, rfl⟩ := R.exists_map_row_eq_of_outerFree hv' t hT
    have e : (Pi.single t (Pi.single (S.map R.left.row) (v t (S.map R.left.row))) :
        M.marking.Chain) =
        (v t (S.map R.left.row)) • R.left.lift (Pi.single t (Pi.single S 1)) := by
      rw [R.left.lift_single, map_one, ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e]
    show R.right.project (g _) = R.down g (R.left.project _)
    rw [R.left.project_smul, R.left.project_lift]
    exact R.project_apply_smul_lift hg _ _

variable {R}

lemma down_project (hg : M.IsOutsideLinear p h g) (v : M.marking.Chain) :
    R.down g (R.left.project v) = R.right.project (g v) :=
  (LinearMap.congr_fun (R.project_comp hg) v).symm

variable (R)

/-- The map of the coarser replacement is linear over its outside. -/
theorem isOutsideLinear_down (hg : M.IsOutsideLinear p h g) :
    L.IsOutsideLinear p h (R.down g) := by
  refine ⟨fun m m' hm u => R.down_smul hg hm u, fun r r' hr => ⟨?_, ?_⟩, fun c c' hc => ⟨?_, ?_⟩⟩
  all_goals
    refine LinearMap.ext fun u => ?_
    obtain ⟨v, rfl⟩ := R.left.project_surjective u
    show R.down g _ = (-1 : ℚ) ^ _ • _
  · rw [← R.left.project_rowUp, down_project hg,
      show g (M.marking.rowUp (R.left.row r) v) = (-1 : ℚ) ^ _ • M.marking'.rowUp
          (R.right.row r') (g v) from
        LinearMap.congr_fun (hg.2.1 _ _ (R.rowsMatch_row hr)).1 v,
      map_smul, R.right.project_rowUp, ← down_project hg]
    rfl
  · rw [← R.left.project_rowDown, down_project hg,
      show g (M.marking.rowDown (R.left.row r) v) = (-1 : ℚ) ^ _ • M.marking'.rowDown
          (R.right.row r') (g v) from
        LinearMap.congr_fun (hg.2.1 _ _ (R.rowsMatch_row hr)).2 v,
      map_smul, R.right.project_rowDown, ← down_project hg]
    rfl
  · rw [← R.left.project_wideUp, down_project hg,
      show g (M.marking.wideUp c v) = (-1 : ℚ) ^ _ • M.marking'.wideUp c' (g v) from
        LinearMap.congr_fun (hg.2.2 c c' (R.crossings_eq ▸ hc)).1 v,
      map_smul, R.right.project_wideUp, ← down_project hg]
    rfl
  · rw [← R.left.project_wideDown, down_project hg,
      show g (M.marking.wideDown c v) = (-1 : ℚ) ^ _ • M.marking'.wideDown c' (g v) from
        LinearMap.congr_fun (hg.2.2 c c' (R.crossings_eq ▸ hc)).2 v,
      map_smul, R.right.project_wideDown, ← down_project hg]
    rfl

lemma isHomogeneous_down {h q : ℤ} (hg : M.IsHomogeneous n p h q g) :
    L.IsHomogeneous n p h q (R.down g) := fun p₀ i j _ hu =>
  R.right.project_mem_part n (hg p₀ i j (R.left.lift_mem_part n hu))

/-- Chain maps of the finer replacement give chain maps of the coarser. -/
theorem isChainMap_down (hg : M.IsChainMap n p q g) : L.IsChainMap n p q (R.down g) := by
  obtain ⟨h₁, h₂, h₃, K, k₁, k₂, k₃⟩ := hg
  refine ⟨R.isOutsideLinear_down h₁, R.isHomogeneous_down h₂, LinearMap.ext fun u => ?_,
    R.down K, R.isOutsideLinear_down k₁, R.isHomogeneous_down k₂, LinearMap.ext fun u => ?_⟩
  all_goals obtain ⟨v, rfl⟩ := R.left.project_surjective u
  · show L.marking'.totalDifferential n (R.down g (R.left.project v)) =
      (-1 : ℚ) ^ p.val • R.down g (L.marking.totalDifferential n (R.left.project v))
    rw [down_project h₁, ← R.left.project_totalDifferential, down_project h₁,
      ← R.right.project_totalDifferential, ← map_smul]
    exact congrArg _ (LinearMap.congr_fun h₃ v)
  · show L.marking'.edgeDifferential n (R.down g (R.left.project v)) -
        R.down g (L.marking.edgeDifferential n (R.left.project v)) =
      L.marking'.totalDifferential n (R.down K (R.left.project v)) +
        (-1 : ℚ) ^ p.val • R.down K (L.marking.totalDifferential n (R.left.project v))
    rw [down_project h₁, ← R.left.project_edgeDifferential, down_project h₁, down_project k₁,
      ← R.left.project_totalDifferential, down_project k₁, ← R.right.project_edgeDifferential,
      ← R.right.project_totalDifferential, ← map_sub, ← map_smul, ← map_add]
    exact congrArg _ (LinearMap.congr_fun k₃ v)

/-- Null maps of the finer replacement give null maps of the coarser. -/
theorem isNullHomotopic_down (hg : M.IsNullHomotopic n p q g) :
    L.IsNullHomotopic n p q (R.down g) := by
  obtain ⟨h, K, h₁, h₂, h₃, k₁, k₂, rfl⟩ := hg
  refine ⟨R.down h, R.down K, R.isOutsideLinear_down h₁, R.isHomogeneous_down h₂,
    LinearMap.ext fun u => ?_, R.isOutsideLinear_down k₁, R.isHomogeneous_down k₂,
    LinearMap.ext fun u => ?_⟩
  · obtain ⟨v, rfl⟩ := R.left.project_surjective u
    show L.marking'.totalDifferential n (R.down h (R.left.project v)) =
      (-1 : ℚ) ^ p.val • R.down h (L.marking.totalDifferential n (R.left.project v))
    rw [down_project h₁, ← R.left.project_totalDifferential, down_project h₁,
      ← R.right.project_totalDifferential, ← map_smul]
    exact congrArg _ (LinearMap.congr_fun h₃ v)
  · have e : ∀ u', L.marking.edgeDifferential n u' =
        R.left.project (M.marking.edgeDifferential n (R.left.lift u')) := fun u' => by
      rw [R.left.project_edgeDifferential, R.left.project_lift]
    have e' : ∀ u', L.marking.totalDifferential n u' =
        R.left.project (M.marking.totalDifferential n (R.left.lift u')) := fun u' => by
      rw [R.left.project_totalDifferential, R.left.project_lift]
    show R.right.project _ = L.marking'.edgeDifferential n (R.down h u) +
        R.down h (L.marking.edgeDifferential n u) +
      (L.marking'.totalDifferential n (R.down K u) +
        (-1 : ℚ) ^ p.val • R.down K (L.marking.totalDifferential n u))
    rw [e, e', down_project h₁, down_project k₁, R.down_apply, R.down_apply,
      ← R.right.project_edgeDifferential, ← R.right.project_totalDifferential, ← map_smul,
      ← map_add, ← map_add, ← map_add]
    rfl

/-- A map induced on the finer markings is induced on the coarser. -/
theorem induces_down (hg : M.IsOutsideLinear p h g) {φ : GradedMap n D D'}
    (hφ : M.Induces n q g φ) : L.Induces n q (R.down g) φ := by
  refine ⟨hφ.1, fun i j w => ?_⟩
  obtain ⟨v, hv, hw, hd, ⟨z, hz⟩, hmem, heq⟩ := hφ.2 i j w
  have e : L.marking'.forget L.circleMarks_pos' (R.down g (R.left.project v)) =
      M.marking'.forget M.circleMarks_pos' (g v) := by
    rw [down_project hg, R.right.forget_project]
  refine ⟨R.left.project v, R.left.project_mem_part n hv, ?_, ?_,
    ⟨R.left.project z, ?_⟩, e ▸ hmem, heq.trans (congrArg _ (Subtype.ext e.symm))⟩
  · rw [R.left.forget_project]
    exact hw
  · rw [← R.left.project_totalDifferential, hd, map_zero]
  · rw [← R.left.project_totalDifferential, hz, R.left.project_edgeDifferential]

end Refinement

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
