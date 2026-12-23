import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Transfer
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Maps extend to markings with more marks outside

A map linear over the outside of a replacement is the map that belongs to exactly one map of each
refinement that is linear over its outside and adds no mark to the inside: on the chains with no
added mark and no added row the latter is the former.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} (R : L.Refinement M) {p h : ZMod 2}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g g' : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- The map `g` extends `f`: on the lifted chains free of the outside it is `f`, lifted. -/
def Extends (g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain)
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  ∀ u ∈ L.outerFree, g (R.left.lift u) = R.right.lift (f u)

lemma lift_mem_outerFree {u : L.marking.Chain} (hu : u ∈ L.outerFree) :
    R.left.lift u ∈ M.outerFree := by
  intro t T h
  by_cases hT : ↑T ⊆ Set.range R.left.row
  · obtain ⟨S, rfl⟩ := R.left.exists_map_row_eq hT
    rw [R.left.lift_map, hu t S ?_, map_zero]
    rcases h with ⟨c, hc, hne⟩ | ⟨x, hx, x', hxx⟩
    · exact .inl ⟨c, hc, R.crossings_eq ▸ hne⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hx
      rcases R.rowsMatch_cases hxx with ⟨r₁, r₁', hrr, e, -⟩ | ⟨h', -⟩
      · exact .inr ⟨r, hr, r₁', R.left.row.injective e ▸ hrr⟩
      · exact absurd ⟨r, rfl⟩ h'
  · exact R.left.lift_apply_of_not_subset _ _ hT

/-- A mark outside stays outside and one inside is an old mark. -/
lemma exists_eq_mark_of_none {x : M.marking.InternalMark} (hx : M.marks x = none) :
    ∃ m, R.left.mark m = x ∧ L.marks m = none := by
  obtain ⟨m, rfl⟩ := R.mem_range_mark x hx
  refine ⟨m, rfl, ?_⟩
  rcases hm : L.marks m with _ | m'
  · rfl
  · rw [R.mark_mem m m' hm] at hx
    cases hx

/-- Chains free of the finer outside are combinations, by the marks outside, of lifted chains free
of the coarser outside. -/
lemma eq_of_eq_on_lift {W : Type*} [AddCommGroup W] [Module ℚ W]
    {a b : M.marking.Chain →ₗ[ℚ] W} (A : M.marking.InternalMark → W →ₗ[ℚ] W)
    (ha : ∀ x x', x' ∈ M.marks x → ∀ v ∈ M.outerFree,
      a ((X x : M.marking.Ring) • v) = A x (a v))
    (hb : ∀ x x', x' ∈ M.marks x → ∀ v ∈ M.outerFree,
      b ((X x : M.marking.Ring) • v) = A x (b v))
    (hab : ∀ u ∈ L.outerFree, a (R.left.lift u) = b (R.left.lift u))
    {v : M.marking.Chain} (hv : v ∈ M.outerFree) : a v = b v := by
  classical
  have key : ∀ P : M.marking.Ring, ∀ u ∈ L.outerFree,
      a (P • R.left.lift u) = b (P • R.left.lift u) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      intro u hu
      obtain ⟨q, rfl⟩ := MvPolynomial.C_surjective (Fin 0) r
      have e : (C (C q) : M.marking.Ring) • R.left.lift u = q • R.left.lift u :=
        funext fun t => funext fun T => by
          rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            Algebra.smul_def]
          rfl
      rw [e, map_smul, map_smul, hab u hu]
    | add P Q hP hQ =>
      intro u hu
      rw [add_smul, map_add, map_add, hP u hu, hQ u hu]
    | mul_X P x hP =>
      intro u hu
      rcases hx : M.marks x with _ | x'
      · obtain ⟨m, rfl, -⟩ := R.exists_eq_mark_of_none hx
        rw [mul_smul, ← R.left.lift_X_smul]
        exact hP _ (L.outerFree.smul_mem _ hu)
      · rw [mul_comm, mul_smul,
          ha x x' hx _ (M.outerFree.smul_mem P (R.lift_mem_outerFree hu)),
          hb x x' hx _ (M.outerFree.smul_mem P (R.lift_mem_outerFree hu)), hP u hu]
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
  obtain ⟨S, rfl⟩ := R.exists_map_row_eq_of_outerFree hv t hT
  rw [show (Pi.single t (Pi.single (S.map R.left.row) (v t (S.map R.left.row))) :
      M.marking.Chain) =
      v t (S.map R.left.row) • R.left.lift (Pi.single t (Pi.single S 1)) by
    rw [R.left.lift_single, map_one, ← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, mul_one]]
  refine key _ _ fun t' S' h => ?_
  by_cases ht : t' = t
  · subst ht
    rw [Pi.single_eq_same, Pi.single_eq_of_ne]
    rintro rfl
    refine hT (hv t' _ ?_)
    rcases h with ⟨c, hc, hne⟩ | ⟨r, hr, r', hrr⟩
    · exact .inl ⟨c, hc, R.crossings_eq.symm ▸ hne⟩
    · exact .inr ⟨_, Finset.mem_map_of_mem _ hr, _, R.rowsMatch_row hrr⟩
  · simp [ht]

variable {R}

/-- There is only one extension of a map. -/
theorem Extends.unique (hg : M.IsOutsideLinear p h g) (hg' : M.IsOutsideLinear p h g')
    (he : R.Extends g f) (he' : R.Extends g' f) : g = g' := by
  classical
  refine hg.ext_outerFree hg' fun v hv => R.eq_of_eq_on_lift
    (fun x => (M.marks x).elim 0 fun x' =>
      DistribSMul.toLinearMap ℚ M.marking'.Chain (X x' : M.marking'.Ring))
    (fun x x' hx v _ => ?_) (fun x x' hx v _ => ?_)
    (fun u hu => (he u hu).trans (he' u hu).symm) hv
  · rw [show M.marks x = some x' from hx]
    exact hg.1 x x' hx v
  · rw [show M.marks x = some x' from hx]
    exact hg'.1 x x' hx v

/-- The map that belongs to an extension is the one extended. -/
theorem Extends.down_eq (hg : M.IsOutsideLinear p h g) (hf : L.IsOutsideLinear p h f)
    (he : R.Extends g f) : R.down g = f :=
  (R.isOutsideLinear_down hg).ext_outerFree hf fun u hu => by
    rw [R.down_apply, he u hu, R.right.project_lift]

variable (R)

variable (f)

/-- The value of the extension at a product of outside marks of the second diagram and marks of
the coarser marking of the first: the former times the lifted value of `f` at the latter times a
chain. -/
def extensionKernel :
    MvPolynomial (M.marking'.InternalMark ⊕ L.marking.InternalMark) ℚ →ₗ[ℚ]
      L.marking.Chain →ₗ[ℚ] M.marking'.Chain :=
  (basisMonomials _ ℚ).constr ℚ fun a =>
    DistribSMul.toLinearMap ℚ M.marking'.Chain
        (monomial (a.comapDomain Sum.inl Sum.inl_injective.injOn) 1 : M.marking'.Ring) ∘ₗ
      R.right.lift ∘ₗ f ∘ₗ
      DistribSMul.toLinearMap ℚ L.marking.Chain
        (monomial (a.comapDomain Sum.inr Sum.inr_injective.injOn) 1 : L.marking.Ring)

lemma extensionKernel_monomial (a : M.marking'.InternalMark ⊕ L.marking.InternalMark →₀ ℕ)
    (u : L.marking.Chain) :
    R.extensionKernel f (monomial a 1) u =
      (monomial (a.comapDomain Sum.inl Sum.inl_injective.injOn) 1 : M.marking'.Ring) •
        R.right.lift (f ((monomial (a.comapDomain Sum.inr Sum.inr_injective.injOn) 1 :
          L.marking.Ring) • u)) := by
  rw [extensionKernel, show monomial a (1 : ℚ) = basisMonomials _ ℚ a from
    (congrFun (coe_basisMonomials ..) a).symm, Module.Basis.constr_basis]
  rfl

lemma extensionKernel_one (u : L.marking.Chain) :
    R.extensionKernel f 1 u = R.right.lift (f u) := by
  rw [show (1 : MvPolynomial _ ℚ) = monomial 0 1 from rfl, extensionKernel_monomial]
  simp

lemma extensionKernel_inl_mul (x' : M.marking'.InternalMark)
    (P : MvPolynomial (M.marking'.InternalMark ⊕ L.marking.InternalMark) ℚ) (u : L.marking.Chain) :
    R.extensionKernel f (X (.inl x') * P) u =
      (X x' : M.marking'.Ring) • R.extensionKernel f P u := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [show monomial a c = c • monomial a 1 by rw [smul_monomial, smul_eq_mul, mul_one],
      mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_comm (X x' : M.marking'.Ring) c]
    congr 1
    rw [X, monomial_mul, one_mul, extensionKernel_monomial, extensionKernel_monomial, smul_smul]
    congr 1
    · rw [X, monomial_mul, one_mul]
      refine congrArg (fun b => (monomial b) (1 : MvPolynomial (Fin 0) ℚ)) (Finsupp.ext fun y => ?_)
      by_cases hy : y = x' <;> simp [hy]
    · refine congrArg (fun b => R.right.lift
        (f ((monomial b (1 : MvPolynomial (Fin 0) ℚ) : L.marking.Ring) • u)))
            (Finsupp.ext fun m => ?_)
      simp
  | add P Q hP hQ => rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      smul_add, hP, hQ]

lemma extensionKernel_mul_inr (m : L.marking.InternalMark)
    (P : MvPolynomial (M.marking'.InternalMark ⊕ L.marking.InternalMark) ℚ) (u : L.marking.Chain) :
    R.extensionKernel f (P * X (.inr m)) u =
      R.extensionKernel f P ((X m : L.marking.Ring) • u) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [show monomial a c = c • monomial a 1 by rw [smul_monomial, smul_eq_mul, mul_one],
      smul_mul_assoc, LinearMap.map_smul (R.extensionKernel f),
      LinearMap.map_smul (R.extensionKernel f), LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    rw [X, monomial_mul, one_mul, extensionKernel_monomial, extensionKernel_monomial, smul_smul]
    congr 1
    · refine congrArg (fun b => (monomial b) (1 : MvPolynomial (Fin 0) ℚ)) (Finsupp.ext fun y => ?_)
      simp
    · rw [X, monomial_mul, one_mul]
      refine congrArg (fun b => R.right.lift
        (f ((monomial b (1 : MvPolynomial (Fin 0) ℚ) : L.marking.Ring) • u)))
            (Finsupp.ext fun y => ?_)
      by_cases hy : y = m <;> simp [hy]
  | add P Q hP hQ => rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hP, hQ]

variable {f}

/-- A polynomial in the marks of the finer marking of the first diagram with the marks outside
read in the second diagram and those inside in the coarser marking. -/
def splitMarks :
    M.marking.Ring →+* MvPolynomial (M.marking'.InternalMark ⊕ L.marking.InternalMark) ℚ :=
  eval₂Hom (C.comp constantCoeff) fun x =>
    (M.marks x).elim (X (.inr (R.left.retract x))) fun x' => X (.inl x')

lemma splitMarks_X_of_mem {x : M.marking.InternalMark} {x' : M.marking'.InternalMark}
    (hx : x' ∈ M.marks x) : R.splitMarks (X x) = X (.inl x') := by
  simp [splitMarks, show M.marks x = some x' from hx]

lemma splitMarks_X_mark_of_none {m : L.marking.InternalMark} (hm : L.marks m = none) :
    R.splitMarks (X (R.left.mark m)) = X (.inr m) := by
  rcases hx : M.marks (R.left.mark m) with _ | x'
  · simp [splitMarks, hx, R.left.retract_mark]
  · have := R.retract_mem _ x' hx
    rw [R.left.retract_mark, Option.mem_def, hm] at this
    cases this

lemma splitMarks_C_mul (q : ℚ) (P : M.marking.Ring) :
    R.splitMarks (C (C q) * P) = q • R.splitMarks P := by
  rw [map_mul, smul_eq_C_mul]
  simp [splitMarks]

variable (f)

/-- The extension on the chains free of the outside. -/
def extensionMap : M.marking.Chain →ₗ[ℚ] M.marking'.Chain where
  toFun v := ∑ t, ∑ S : Finset (Fin L.marking.numRows),
    R.extensionKernel f (R.splitMarks (v t (S.map R.left.row))) (Pi.single t (Pi.single S 1))
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' q v := by
    simp only [Pi.smul_apply,
      show ∀ x, R.splitMarks (q • x) = q • R.splitMarks x from
        map_rat_smul R.splitMarks.toAddMonoidHom q,
      map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

variable {f}

lemma extensionKernel_splitMarks_rename (hf : L.IsOutsideLinear p h f) (P : L.marking.Ring) :
    ∀ w, R.extensionKernel f (R.splitMarks (rename R.left.mark P)) w =
      R.right.lift (f (P • w)) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    intro w
    obtain ⟨q, rfl⟩ := MvPolynomial.C_surjective (Fin 0) r
    have e : (C (C q) : L.marking.Ring) • w = q • w := funext fun t => funext fun T => by
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        Algebra.smul_def]
      rfl
    rw [rename_C, ← mul_one (C (C q) : M.marking.Ring), R.splitMarks_C_mul, map_one, map_smul,
      LinearMap.smul_apply, extensionKernel_one, e, map_smul, map_smul]
  | add P Q hP hQ =>
    intro w
    simp only [map_add, LinearMap.add_apply, hP, hQ, add_smul]
  | mul_X P m hP =>
    intro w
    rw [map_mul (rename R.left.mark), rename_X, map_mul R.splitMarks, mul_smul]
    rcases hm : L.marks m with _ | m'
    · rw [R.splitMarks_X_mark_of_none hm, extensionKernel_mul_inr, hP]
    · rw [R.splitMarks_X_of_mem (R.mark_mem m m' hm), mul_comm, extensionKernel_inl_mul, hP,
        smul_comm P, hf.1 m m' hm, R.right.lift_X_smul]

lemma extensionMap_lift (hf : L.IsOutsideLinear p h f) (u : L.marking.Chain) :
    R.extensionMap f (R.left.lift u) = R.right.lift (f u) := by
  classical
  show (∑ t, ∑ S : Finset _,
    R.extensionKernel f (R.splitMarks (R.left.lift u t (S.map R.left.row))) _) = _
  simp only [R.left.lift_map, R.extensionKernel_splitMarks_rename hf, ← map_sum]
  congr 2
  simp only [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [← Finset.univ_sum_single u]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (map_sum (AddMonoidHom.single
    (fun _ => Finset (Fin L.marking.numRows) → L.marking.Ring) t) _ _).symm.trans
    (congrArg _ (Finset.univ_sum_single (u t)))

lemma extensionMap_X_smul {x : M.marking.InternalMark} {x' : M.marking'.InternalMark}
    (hx : x' ∈ M.marks x) (v : M.marking.Chain) :
    R.extensionMap f ((X x : M.marking.Ring) • v) =
      (X x' : M.marking'.Ring) • R.extensionMap f v := by
  simp only [extensionMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, map_mul,
    R.splitMarks_X_of_mem hx, extensionKernel_inl_mul, Finset.smul_sum]

lemma extensionMap_mem_outerFree (hf : L.IsOutsideLinear p h f) {v : M.marking.Chain}
    (hv : v ∈ M.outerFree) : R.extensionMap f v ∈ M.symm.outerFree := by
  classical
  simp only [extensionMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun S _ => ?_
  by_cases h : (∃ c ∈ t, L.crossings c ≠ none) ∨ ∃ r ∈ S, ∃ r', L.RowsMatch r r'
  · rw [hv t _ (h.imp (fun ⟨c, hc, hne⟩ => ⟨c, hc, R.crossings_eq.symm ▸ hne⟩)
      fun ⟨r, hr, r', hrr⟩ => ⟨_, Finset.mem_map_of_mem _ hr, _, R.rowsMatch_row hrr⟩),
      map_zero, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · have hδ : (Pi.single t (Pi.single S 1) : L.marking.Chain) ∈ L.outerFree := fun t' S' h' => by
      by_cases ht : t' = t
      · subst ht
        rw [Pi.single_eq_same, Pi.single_eq_of_ne]
        rintro rfl
        exact h h'
      · simp [ht]
    generalize R.splitMarks (v t (S.map R.left.row)) = P
    induction P using MvPolynomial.induction_on' with
    | monomial a c =>
      rw [show monomial a c = c • monomial a 1 by rw [smul_monomial, smul_eq_mul, mul_one],
        map_smul, LinearMap.smul_apply, extensionKernel_monomial]
      exact fun t' T' h' => (congrArg (c • ·) ((M.symm.outerFree.smul_mem _
        (R.symm.lift_mem_outerFree (hf.apply_mem (L.outerFree.smul_mem _ hδ)))) t' T' h')).trans
          (smul_zero c)
    | add P Q hP hQ =>
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hP hQ

/-- Every map linear over the outside extends. -/
theorem exists_extends (hf : L.IsOutsideLinear p h f) :
    ∃ g, M.IsOutsideLinear p h g ∧ R.Extends g f := by
  obtain ⟨g, hg, hgg⟩ := M.exists_isOutsideLinear p h (R.extensionMap f)
    (fun x x' hx v _ => R.extensionMap_X_smul hx v) fun v hv => R.extensionMap_mem_outerFree hf hv
  exact ⟨g, hg, fun u hu => (hgg _ (R.lift_mem_outerFree hu)).trans (R.extensionMap_lift hf u)⟩

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

end
