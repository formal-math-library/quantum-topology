/-
The root datum of the group of complex two by two matrices of determinant one.
-/
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraExamples

/-!
# The root datum of `SL₂`

The maps that identify the root datum of `SL₂`, with weight lattice `ℤ` and simple root `2`, with
that of the group of matrices: the weight `1` is the first diagonal entry.
-/

open LinearAlgebraicGroup QuantumGroup ReductiveDatum
open scoped Topology

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published5.GroupRootDatum

/-- The group of the matrices of determinant one. -/
abbrev slTwo : Subgroup (GL (Fin 2) ℂ) := Matrix.GeneralLinearGroup.det.ker

/-- Its diagonal matrices. -/
def slTwoTorus : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag ∧ g ∈ slTwo}
  mul_mem' := fun ha hb => ⟨isDiag_mul_of_isDiag ha.1 hb.1, mul_mem ha.2 hb.2⟩
  one_mem' := ⟨Matrix.isDiag_one, one_mem _⟩
  inv_mem' := fun ha => ⟨isDiag_inv_of_isDiag ha.1, inv_mem ha.2⟩

/-- The diagonal matrices of determinant one are Zariski closed. -/
theorem isClosed_slTwoTorus :
    IsClosed[zariskiTopology (Fin 2) ℂ] (slTwoTorus : Set (GL (Fin 2) ℂ)) := by
  have h := isClosed_zariski_setOf_forall_eq_zero (n := Fin 2)
    (fun (k : Fin 3) (g : GL (Fin 2) ℂ) => ![(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
      (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (g : Matrix (Fin 2) (Fin 2) ℂ).det - 1] k) fun k => by
    fin_cases k
    · exact entry_mem_regularFunctions ℂ 0 1
    · exact entry_mem_regularFunctions ℂ 1 0
    · exact sub_mem (det_mem_regularFunctions ℂ) (one_mem _)
  convert h using 1
  ext g
  constructor
  · rintro ⟨hd, hg⟩ k
    fin_cases k
    · exact hd (by decide)
    · exact hd (by decide)
    · exact sub_eq_zero.2 (congrArg Units.val hg)
  · intro hg
    refine ⟨fun i j hij => ?_, Units.ext (sub_eq_zero.1 (hg 2))⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hg 0
    · exact hg 1
    · exact absurd rfl hij

/-- The Lie algebra of the matrices of determinant one consists of the matrices of trace zero. -/
theorem mem_lieAlgebra_slTwo_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ lieAlgebra slTwo ↔ X.trace = 0 := by
  have hm : matrices slTwo =
      MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ) := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact congrArg Units.val hg
    · intro hA
      have hA : A.det = 1 := hA
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A (hA ▸ one_ne_zero), Units.ext hA, rfl⟩
  constructor
  · intro hX
    let K : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
      { LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) with
        lie_mem' := fun {Y Z} _ _ => by
          change (Y * Z - Z * Y).trace = 0
          rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] }
    exact (LieSubalgebra.lieSpan_le.2 fun Y hY => by
      rw [hm] at hY
      exact (Gauge.mem_lieAlgebra_mker_det_fin_two_iff Y).1 hY : lieAlgebra slTwo ≤ K) hX
  · intro hX
    refine LieSubalgebra.subset_lieSpan ?_
    rw [hm]
    exact (Gauge.mem_lieAlgebra_mker_det_fin_two_iff X).2 hX

/-- A diagonal matrix of trace zero lies in the Lie algebra of the diagonal matrices of determinant
one. -/
theorem diagonal_mem_lieAlgebra_slTwoTorus (c : ℂ) : !![c, 0; 0, -c] ∈ lieAlgebra slTwoTorus := by
  refine LieSubalgebra.subset_lieSpan fun t => ?_
  have h0 : (t • !![c, 0; 0, -c] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![t • c, -(t • c)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : NormedSpace.exp (t • !![c, 0; 0, -c] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (NormedSpace.exp ![t • c, -(t • c)]) := by
    rw [h0, Matrix.exp_diagonal]
  have h2 : (NormedSpace.exp (t • !![c, 0; 0, -c] : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
    rw [Gauge.det_exp_fin_two, h0]
    simp
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (h2 ▸ one_ne_zero), ⟨?_, Units.ext h2⟩, rfl⟩
  exact (congrArg Matrix.IsDiag h1).mpr (Matrix.isDiag_diagonal _)

/-- The elements of the Lie algebra of the torus are diagonal. -/
theorem isDiag_slTwoTorus (H : lieSubalgebra slTwo slTwoTorus) :
    ((H : lieAlgebra slTwo) : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
  simpa using isDiag_conj_of_mem_lieAlgebra (P := 1) isClosed_slTwoTorus
    (fun t ht => by simpa using ht.1) (coe_mem_lieAlgebra H)

/-- A diagonal entry as a linear form on the Lie algebra of the torus. -/
def slTwoEntry (i : Fin 2) : Module.Dual ℂ (lieSubalgebra slTwo slTwoTorus) :=
  (Matrix.entryLinearMap ℂ ℂ i i).comp
    ((lieAlgebra slTwo).toSubmodule.subtype.comp
      (lieSubalgebra slTwo slTwoTorus).toSubmodule.subtype)

/-- The value of an entry. -/
theorem slTwoEntry_apply (i : Fin 2) (H : lieSubalgebra slTwo slTwoTorus) :
    slTwoEntry i H = ((H : lieAlgebra slTwo) : Matrix (Fin 2) (Fin 2) ℂ) i i :=
  rfl

/-- The element of the Lie algebra of the torus with diagonal entries `c` and `-c`. -/
def slTwoCoroot (c : ℂ) : lieSubalgebra slTwo slTwoTorus :=
  ⟨⟨!![c, 0; 0, -c], (mem_lieAlgebra_slTwo_iff _).2 (by simp [Matrix.trace_fin_two])⟩,
    diagonal_mem_lieAlgebra_slTwoTorus c⟩

/-- The matrix of a multiple of the coroot. -/
theorem coe_slTwoCoroot (c : ℂ) :
    ((slTwoCoroot c : lieAlgebra slTwo) : Matrix (Fin 2) (Fin 2) ℂ) = !![c, 0; 0, -c] :=
  rfl

/-- Every element of the Lie algebra of the torus is a multiple of the coroot. -/
theorem eq_slTwoCoroot (H : lieSubalgebra slTwo slTwoTorus) : H = slTwoCoroot (slTwoEntry 0 H) := by
  have hd := isDiag_slTwoTorus H
  have ht := (mem_lieAlgebra_slTwo_iff _).1 (H : lieAlgebra slTwo).2
  rw [Matrix.trace_fin_two] at ht
  refine Subtype.ext (Subtype.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hd (by decide)
  · exact hd (by decide)
  · exact eq_neg_of_add_eq_zero_right ht

/-- The weight `m` of `SL₂`: `m` times the first diagonal entry. -/
def slTwoWeight : ℤ →+ Module.Dual ℂ (lieSubalgebra slTwo slTwoTorus) :=
  zmultiplesHom _ (slTwoEntry 0)

/-- The value of a weight. -/
theorem slTwoWeight_apply (m : ℤ) (H : lieSubalgebra slTwo slTwoTorus) :
    slTwoWeight m H = m * slTwoEntry 0 H := by
  rw [slTwoWeight, zmultiplesHom_apply, LinearMap.smul_apply, zsmul_eq_mul]

/-- The weights are the characters. -/
theorem range_slTwoWeight : slTwoWeight.range = characterLattice slTwo slTwoTorus := by
  have hP : ∀ t ∈ slTwoTorus, ((1 * t * 1⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).IsDiag :=
    fun t ht => by simpa using ht.1
  have h0 : torusWeight slTwo slTwoTorus 1 0 = slTwoEntry 0 := LinearMap.ext fun H => by
    rw [torusWeight_apply, diagEntry_apply, slTwoEntry_apply]
    simp
  have h1 : torusWeight slTwo slTwoTorus 1 1 = -slTwoEntry 0 := LinearMap.ext fun H => by
    rw [torusWeight_apply, diagEntry_apply, eq_slTwoCoroot H, LinearMap.neg_apply, coe_slTwoCoroot,
      slTwoEntry_apply 0 (slTwoCoroot _), coe_slTwoCoroot]
    simp
  ext l
  constructor
  · rintro ⟨m, rfl⟩
    exact zsmul_mem (h0 ▸ torusWeight_mem_characterLattice slTwo hP isClosed_slTwoTorus 0) m
  · intro hl
    obtain ⟨k, rfl⟩ := exists_eq_sum_torusWeight slTwo hP isClosed_slTwoTorus hl
    refine ⟨k 0 - k 1, ?_⟩
    rw [Fin.sum_univ_two, h0, h1, slTwoWeight, zmultiplesHom_apply, sub_smul, smul_neg,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, sub_eq_add_neg]

/-- The Lie algebra of the root datum, as matrices of trace zero. -/
def slTwoHom : sl2.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra slTwo :=
  { toFun := fun x => ⟨lieAlgebra.sl2Rep ℂ x,
      (mem_lieAlgebra_slTwo_iff _).2 (lieAlgebra.trace_sl2Rep ℂ x)⟩
    map_add' := fun x y => Subtype.ext (map_add _ x y)
    map_smul' := fun c x => Subtype.ext (map_smul _ c x)
    map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie _ x y) }

/-- The matrix of an element of the Lie algebra. -/
theorem coe_slTwoHom (x : sl2.lieAlgebra ℂ) :
    (slTwoHom x : Matrix (Fin 2) (Fin 2) ℂ) = lieAlgebra.sl2Rep ℂ x :=
  rfl

/-- The map of Lie algebras is bijective. -/
theorem bijective_slTwoHom : Function.Bijective slTwoHom := by
  refine ⟨fun x y h => lieAlgebra.sl2Rep_injective ℂ (congrArg Subtype.val h), fun X => ?_⟩
  have ht := (mem_lieAlgebra_slTwo_iff _).1 X.2
  rw [Matrix.trace_fin_two] at ht
  refine ⟨(X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • lieAlgebra.e sl2 ℂ 0 +
    (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • lieAlgebra.f sl2 ℂ 0 +
    (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ),
    Subtype.ext ?_⟩
  rw [coe_slTwoHom, map_add, map_add, map_smul, map_smul, map_smul, lieAlgebra.sl2Rep_e,
    lieAlgebra.sl2Rep_f, lieAlgebra.sl2Rep_h]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · simpa using (eq_neg_of_add_eq_zero_right ht).symm

/-- The trace form on the matrices of trace zero. -/
def slTwoForm : LinearMap.BilinForm ℂ (lieAlgebra slTwo) :=
  ((LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).compr₂
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).compl₁₂ (lieAlgebra slTwo).toSubmodule.subtype
      (lieAlgebra slTwo).toSubmodule.subtype

/-- The value of the trace form. -/
theorem slTwoForm_apply (X Y : lieAlgebra slTwo) :
    slTwoForm X Y = ((X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ)).trace :=
  rfl

/-- The trace form on the Lie algebra of the torus. -/
theorem slTwoForm_coroot (c : ℂ) (H : lieSubalgebra slTwo slTwoTorus) :
    slTwoForm (slTwoCoroot c) H = 2 * c * slTwoEntry 0 H := by
  conv_lhs => rw [eq_slTwoCoroot H]
  rw [slTwoForm_apply, coe_slTwoCoroot, coe_slTwoCoroot]
  simp [Matrix.trace_fin_two]
  ring

/-- The trace form identifies the Lie algebra of the torus with its dual. -/
theorem bijective_slTwoForm : Function.Bijective (slTwoForm.compl₁₂
    ((lieSubalgebra slTwo slTwoTorus).incl : lieSubalgebra slTwo slTwoTorus →ₗ[ℂ] lieAlgebra slTwo)
    ((lieSubalgebra slTwo slTwoTorus).incl :
      lieSubalgebra slTwo slTwoTorus →ₗ[ℂ] lieAlgebra slTwo)) := by
  have : FiniteDimensional ℂ (lieSubalgebra slTwo slTwoTorus) :=
    inferInstanceAs (Module.Finite ℂ (lieSubalgebra slTwo slTwoTorus).toSubmodule)
  have hinj : Function.Injective (slTwoForm.compl₁₂
      ((lieSubalgebra slTwo slTwoTorus).incl :
        lieSubalgebra slTwo slTwoTorus →ₗ[ℂ] lieAlgebra slTwo)
      ((lieSubalgebra slTwo slTwoTorus).incl :
        lieSubalgebra slTwo slTwoTorus →ₗ[ℂ] lieAlgebra slTwo)) := by
    refine (injective_iff_map_eq_zero _).2 fun H hH => ?_
    have h : slTwoForm (H : lieAlgebra slTwo) (slTwoCoroot 1 : lieAlgebra slTwo) = 0 :=
      LinearMap.congr_fun hH (slTwoCoroot 1)
    rw [eq_slTwoCoroot H, slTwoForm_coroot] at h
    have h0 : slTwoEntry 0 H = 0 := by
      simpa [slTwoEntry_apply, coe_slTwoCoroot] using h
    rw [eq_slTwoCoroot H, h0]
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_slTwoCoroot]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- **The form on the weights of `SL₂`**: half the product. -/
theorem dualForm_slTwoWeight (x y : ℤ) :
    (lieSubalgebra slTwo slTwoTorus).dualForm slTwoForm (slTwoWeight x) (slTwoWeight y) =
      x * y / 2 := by
  rw [LieSubalgebra.dualForm_eq_apply_of_forall_apply_eq _ bijective_slTwoForm
    (x := slTwoCoroot (x / 2)) (y := slTwoCoroot (y / 2))
    (fun H => by rw [slTwoForm_coroot, slTwoWeight_apply]; ring)
    (fun H => by rw [slTwoForm_coroot, slTwoWeight_apply]; ring), slTwoForm_coroot]
  simp [slTwoEntry_apply, coe_slTwoCoroot]
  ring

/-- Half the product, as a form on the integers. -/
def halfMul : ℤ →+ ℤ →+ ℂ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x * y / 2 : ℂ)) fun y z => by
    push_cast; ring) fun x y => by
    ext
    simp
    ring

/-- The value of half the product. -/
theorem halfMul_apply (x y : ℤ) : halfMul x y = x * y / 2 :=
  rfl

/-- The matrix of trace zero of an element of the Lie algebra of `SL₂`, from its three entries. -/
def slTwoMatrix (a b c : ℂ) : lieAlgebra slTwo :=
  ⟨!![a, b; c, -a], (mem_lieAlgebra_slTwo_iff _).2 (by simp [Matrix.trace_fin_two])⟩

/-- The entries of such a matrix. -/
theorem coe_slTwoMatrix (a b c : ℂ) :
    (slTwoMatrix a b c : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, -a] :=
  rfl

/-- Every matrix of trace zero has this form. -/
theorem eq_slTwoMatrix (X : lieAlgebra slTwo) :
    X = slTwoMatrix ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have ht := (mem_lieAlgebra_slTwo_iff _).1 X.2
  rw [Matrix.trace_fin_two] at ht
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact eq_neg_of_add_eq_zero_right ht

/-- The bracket of two matrices of trace zero. -/
theorem lie_slTwoMatrix (a b c a' b' c' : ℂ) :
    ⁅slTwoMatrix a b c, slTwoMatrix a' b' c'⁆ =
      slTwoMatrix (b * c' - b' * c) (2 * (a * b' - a' * b)) (2 * (c * a' - c' * a)) := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, coe_slTwoMatrix, coe_slTwoMatrix, coe_slTwoMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The sum of two matrices of trace zero. -/
theorem slTwoMatrix_add (a b c a' b' c' : ℂ) :
    slTwoMatrix a b c + slTwoMatrix a' b' c' = slTwoMatrix (a + a') (b + b') (c + c') := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoMatrix, add_comm]

/-- A multiple of a matrix of trace zero. -/
theorem smul_slTwoMatrix (k a b c : ℂ) :
    k • slTwoMatrix a b c = slTwoMatrix (k * a) (k * b) (k * c) := by
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slTwoMatrix]

/-- The matrix zero. -/
theorem slTwoMatrix_zero : slTwoMatrix 0 0 0 = 0 := by
  rw [← zero_smul ℂ (slTwoMatrix 0 0 0), smul_slTwoMatrix, zero_mul]

/-- The Lie algebra of the root datum of `PGL₂` is that of `SL₂` too: a coweight `μ` goes to half
the multiple `μ 1` of the coroot. -/
def pglTwoHom : pgl2.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra slTwo :=
  lieAlgebra.lift pgl2
    (AddMonoidHom.mk' (fun μ => slTwoMatrix (μ 1 / 2) 0 0) fun μ ν => by
      rw [slTwoMatrix_add, add_zero, AddMonoidHom.add_apply, Int.cast_add, add_div])
    (fun _ => slTwoMatrix 0 1 0) (fun _ => slTwoMatrix 0 0 1)
    (fun μ ν => by
      change ⁅slTwoMatrix (μ 1 / 2) 0 0, slTwoMatrix (ν 1 / 2) 0 0⁆ = 0
      rw [lie_slTwoMatrix, ← slTwoMatrix_zero]
      congr 1 <;> ring)
    (fun μ i => by
      change ⁅slTwoMatrix (μ 1 / 2) 0 0, slTwoMatrix 0 1 0⁆ = (μ 1 : ℂ) • slTwoMatrix 0 1 0
      rw [lie_slTwoMatrix, smul_slTwoMatrix]
      congr 1 <;> ring)
    (fun μ i => by
      change ⁅slTwoMatrix (μ 1 / 2) 0 0, slTwoMatrix 0 0 1⁆ = -((μ 1 : ℂ) • slTwoMatrix 0 0 1)
      rw [lie_slTwoMatrix, ← neg_smul, smul_slTwoMatrix]
      congr 1 <;> ring)
    (fun i => by
      change ⁅slTwoMatrix 0 1 0, slTwoMatrix 0 0 1⁆ = slTwoMatrix (((2 * 1 : ℤ) : ℂ) / 2) 0 0
      rw [lie_slTwoMatrix]
      congr 1 <;> norm_num)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

/-- The image of a coweight of `PGL₂`. -/
theorem pglTwoHom_h (μ : ℤ →+ ℤ) :
    pglTwoHom (lieAlgebra.h pgl2 ℂ μ) = slTwoMatrix (μ 1 / 2) 0 0 :=
  lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ μ

/-- The map of the Lie algebra of `PGL₂` is bijective. -/
theorem bijective_pglTwoHom : Function.Bijective pglTwoHom := by
  have he : pglTwoHom (lieAlgebra.e pgl2 ℂ 0) = slTwoMatrix 0 1 0 :=
    lieAlgebra.lift_e _ _ _ _ _ _ _ _ _ _ 0
  have hf : pglTwoHom (lieAlgebra.f pgl2 ℂ 0) = slTwoMatrix 0 0 1 :=
    lieAlgebra.lift_f _ _ _ _ _ _ _ _ _ _ 0
  have hval : ∀ a b c : ℂ, pglTwoHom (a • lieAlgebra.e pgl2 ℂ 0 + b • lieAlgebra.f pgl2 ℂ 0 +
      c • lieAlgebra.h pgl2 ℂ (AddMonoidHom.id ℤ)) = slTwoMatrix (c / 2) a b := fun a b c => by
    rw [map_add, map_add, map_smul, map_smul, map_smul, he, hf, pglTwoHom_h, smul_slTwoMatrix,
      smul_slTwoMatrix, smul_slTwoMatrix, slTwoMatrix_add, slTwoMatrix_add]
    congr 1 <;> simp [div_eq_mul_inv]
  have hh : ∀ μ : ℤ →+ ℤ, lieAlgebra.h pgl2 ℂ μ =
      (μ 1 : ℂ) • lieAlgebra.h pgl2 ℂ (AddMonoidHom.id ℤ) := fun μ => by
    rw [← lieAlgebra.h_zsmul]
    congr 1
    ext
    simp
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hmem : x ∈ Submodule.span ℂ {lieAlgebra.e pgl2 ℂ 0, lieAlgebra.f pgl2 ℂ 0,
        lieAlgebra.h pgl2 ℂ (AddMonoidHom.id ℤ)} := by
      refine Submodule.span_le.2 ?_
        ((lieAlgebra.span_rankOne pgl2 ℂ).ge (Submodule.mem_top (x := x)))
      rintro y ((rfl | rfl) | ⟨ν, rfl⟩)
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
      · rw [hh ν]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl)))
    obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.1 hmem
    have h0 := congrArg Subtype.val ((hval a b c).symm.trans hx)
    have ha := congrFun (congrFun h0 0) 1
    have hb := congrFun (congrFun h0 1) 0
    have hc := congrFun (congrFun h0 0) 0
    simp [coe_slTwoMatrix] at ha hb hc
    rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  · intro X
    refine ⟨_, (hval ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      (2 * (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0)).trans ?_⟩
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (eq_slTwoMatrix X).symm

/-- The Lie algebra of a torus of dimension one, as the diagonal matrices of trace zero. -/
def torusHom : (torus ℤ).lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra slTwo :=
  lieAlgebra.lift (torus ℤ)
    (AddMonoidHom.mk' (fun μ => slTwoMatrix (μ 1) 0 0) fun μ ν => by
      rw [slTwoMatrix_add, add_zero, AddMonoidHom.add_apply, Int.cast_add])
    Fin.elim0 Fin.elim0
    (fun μ ν => by
      change ⁅slTwoMatrix (μ 1) 0 0, slTwoMatrix (ν 1) 0 0⁆ = 0
      rw [lie_slTwoMatrix, ← slTwoMatrix_zero]
      congr 1 <;> ring)
    (fun _ i => i.elim0) (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)

/-- The image of a coweight of the torus. -/
theorem torusHom_h (μ : ℤ →+ ℤ) :
    torusHom (lieAlgebra.h (torus ℤ) ℂ μ) = slTwoMatrix (μ 1) 0 0 :=
  lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ μ

/-- The map of the Lie algebra of the torus is injective. -/
theorem injective_torusHom : Function.Injective torusHom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have htop : Submodule.span ℂ {lieAlgebra.h (torus ℤ) ℂ (AddMonoidHom.id ℤ)} = ⊤ := by
    refine lieAlgebra.eq_top_of_lie_mem (torus ℤ) ℂ _ (fun μ => ?_) (fun i => i.elim0)
      (fun i => i.elim0) (fun μ z _ => ?_) (fun i => i.elim0) fun i => i.elim0
    · rw [show lieAlgebra.h (torus ℤ) ℂ μ =
        (μ 1 : ℂ) • lieAlgebra.h (torus ℤ) ℂ (AddMonoidHom.id ℤ) by
          rw [← lieAlgebra.h_zsmul]
          congr 1
          ext
          simp]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [lieAlgebra.torus_lie]
      exact zero_mem _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (htop.ge (Submodule.mem_top (x := x)))
  rw [map_smul, torusHom_h, smul_slTwoMatrix] at hx
  have h0 := congrFun (congrFun (congrArg Subtype.val hx) 0) 0
  simp [coe_slTwoMatrix] at h0
  rw [h0, zero_smul]

end Published5.GroupRootDatum
