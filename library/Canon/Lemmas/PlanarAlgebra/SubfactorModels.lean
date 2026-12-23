/-
Complex models that separate the conditions on subfactor planar algebras.
-/
import Canon.Lemmas.PlanarAlgebra.StarModels

/-!
# Models that separate the conditions on subfactor planar algebras

* `StarModels.dualC`: the degenerate model `StarModels.dual` over the complex numbers, with
  conjugate transposes as adjoints.  It is a spherical planar algebra of finite dimension, its
  presenting maps respect the reflection of tangles and its closures have non-negative values on
  `y* y`, but it is degenerate.
* `StarModels.swapped_isSpherical`: the model with a twisted adjoint is spherical.
-/

namespace PlanarAlgebraB

open WordCalc

namespace StarModels

open scoped DualNumber

/-- The twisted model is spherical. -/
theorem swapped_isSpherical : swapped.IsSpherical := by
  intro s T
  rw [swapped_partitionFunction, swapped_partitionFunction]
  exact Tensor.Z_closeRight_eq_Z_closeLeft _ s T

/-- The two closures of a tangle on one string have one value in the real model. -/
theorem closedHom_closeRight_eq (s : Bool) (T : TangleB DualLabel s 1 1) :
    Tensor.closedHom dualMatrix s T.closeRight = Tensor.closedHom dualMatrix (!s) T.closeLeft := by
  refine (Tensor.Z_of dualMatrix s T.closeRight).symm.trans ?_
  exact (Tensor.Z_closeRight_eq_Z_closeLeft dualMatrix s T).trans (Tensor.Z_of dualMatrix _ _)

/-- A homomorphism of rings on both coordinates of the dual numbers. -/
noncomputable def dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    R[ε] →+* S[ε] where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

/-- The real coordinate of the image. -/
@[simp]
theorem fst_dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R[ε]) :
    (dualMap f x).fst = f x.fst := by
  simp [dualMap]

/-- The infinitesimal coordinate of the image. -/
@[simp]
theorem snd_dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R[ε]) :
    (dualMap f x).snd = f x.snd := by
  simp [dualMap]

/-- The dual numbers with real coordinates as dual numbers with complex coordinates. -/
noncomputable def ofRealDual : ℝ[ε] →+* ℂ[ε] :=
  dualMap Complex.ofRealHom

/-- The conjugation of both coordinates. -/
noncomputable def conjDual : ℂ[ε] →+* ℂ[ε] :=
  dualMap (starRingEnd ℂ)

/-- The conjugation fixes real coordinates. -/
theorem conjDual_ofRealDual (x : ℝ[ε]) : conjDual (ofRealDual x) = ofRealDual x :=
  TrivSqZeroExt.ext (by simp [conjDual, ofRealDual]) (by simp [conjDual, ofRealDual])

/-- Conjugating twice changes nothing. -/
theorem conjDual_conjDual (x : ℂ[ε]) : conjDual (conjDual x) = x :=
  TrivSqZeroExt.ext (by simp [conjDual]) (by simp [conjDual])

/-- The conjugation is conjugate linear. -/
theorem conjDual_smul (c : ℂ) (x : ℂ[ε]) : conjDual (c • x) = star c • conjDual x :=
  TrivSqZeroExt.ext (by simp [conjDual]) (by simp [conjDual])

/-- The matrix of the label, with complex coordinates. -/
noncomputable def dualMatrixC (k : ℕ) (x : DualLabel k) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ[ε] :=
  (dualMatrix k x).map ofRealDual

/-- The complex evaluation of a tangle is the real one with complex coordinates. -/
theorem eval_dualMatrixC {s : Bool} {a b : ℕ} (T : TangleB DualLabel s a b) :
    Tensor.eval dualMatrixC T = (Tensor.eval dualMatrix T).map ofRealDual := by
  ext1 α β
  exact Tensor.eval_map (π := Equiv.refl Bool) (φ := ofRealDual) dualMatrix dualMatrixC
    (fun _ _ _ _ => rfl) T α β

/-- The evaluation of complex combinations of tangles. -/
noncomputable def dualEvalC (k : ℕ) :
    MonoidAlgebra ℂ (TangleB DualLabel false k k) →ₐ[ℂ]
      Matrix (Fin k → Bool) (Fin k → Bool) ℂ[ε] :=
  MonoidAlgebra.lift ℂ _ _ (Tensor.evalHom dualMatrixC false k)

/-- The evaluation of a multiple of a tangle. -/
theorem dualEvalC_single (k : ℕ) (T : TangleB DualLabel false k k) (c : ℂ) :
    dualEvalC k (MonoidAlgebra.single T c) = c • Tensor.eval dualMatrixC T :=
  MonoidAlgebra.lift_single _ _ _

/-- The levels: the complex algebras of values of combinations of tangles. -/
def DualLevelC (k : ℕ) : Type :=
  ↥(dualEvalC k).range

/-- A level is a ring. -/
noncomputable instance (k : ℕ) : Ring (DualLevelC k) :=
  inferInstanceAs (Ring ↥(dualEvalC k).range)

/-- A level is a complex algebra. -/
noncomputable instance (k : ℕ) : Algebra ℂ (DualLevelC k) :=
  inferInstanceAs (Algebra ℂ ↥(dualEvalC k).range)

/-- The conjugate transpose of a matrix of dual numbers. -/
noncomputable def dualAdjoint {n : Type*} (M : Matrix n n ℂ[ε]) : Matrix n n ℂ[ε] :=
  (M.map conjDual).transpose

/-- The conjugate transpose is additive. -/
theorem dualAdjoint_add {n : Type*} (M N : Matrix n n ℂ[ε]) :
    dualAdjoint (M + N) = dualAdjoint M + dualAdjoint N :=
  Matrix.ext fun i j => map_add conjDual (M j i) (N j i)

/-- The conjugate transpose is conjugate linear. -/
theorem dualAdjoint_smul {n : Type*} (c : ℂ) (M : Matrix n n ℂ[ε]) :
    dualAdjoint (c • M) = star c • dualAdjoint M :=
  Matrix.ext fun i j => conjDual_smul c (M j i)

/-- The conjugate transpose reverses products. -/
theorem dualAdjoint_mul {n : Type*} [Fintype n] (M N : Matrix n n ℂ[ε]) :
    dualAdjoint (M * N) = dualAdjoint N * dualAdjoint M := by
  rw [dualAdjoint, dualAdjoint, dualAdjoint, Matrix.map_mul, Matrix.transpose_mul]

/-- The reflected list evaluates to the conjugate transpose. -/
theorem eval_adjWord_dualC {s : Bool} {a : ℕ} {w : List (Slice DualLabel)}
    (h : Valid s a w a) (h' : Valid s a (WordCalc.adjWord (fun _ x => x) w) a) :
    Tensor.eval dualMatrixC (TangleB.ofWord _ h') =
      dualAdjoint (Tensor.eval dualMatrixC (TangleB.ofWord w h)) := by
  rw [eval_dualMatrixC, eval_dualMatrixC, Tensor.eval_ofWord, Tensor.eval_ofWord,
    toMat_adjWord_dual h, dualAdjoint]
  ext1 α β
  exact (conjDual_ofRealDual _).symm

/-- The adjoint of a value is a value. -/
theorem dualAdjoint_mem_range {k : ℕ} {M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ[ε]}
    (hM : M ∈ (dualEvalC k).range) : dualAdjoint M ∈ (dualEvalC k).range := by
  obtain ⟨x, rfl⟩ := hM
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    convert zero_mem (dualEvalC k).range
    ext1 α β
    simp [dualAdjoint]
  | add f g hf hg =>
    change dualAdjoint (dualEvalC k (f + g)) ∈ _
    rw [map_add, dualAdjoint_add]
    exact add_mem hf hg
  | single T c =>
    obtain ⟨w, hw⟩ := T
    refine ⟨MonoidAlgebra.single (TangleB.ofWord _ (hw.adjWord fun _ x => x)) (star c), ?_⟩
    show dualEvalC k (MonoidAlgebra.single _ (star c)) =
      dualAdjoint (dualEvalC k (MonoidAlgebra.single (TangleB.ofWord w hw) c))
    rw [dualEvalC_single, dualEvalC_single, dualAdjoint_smul, eval_adjWord_dualC hw]

/-- The adjoint of a value is its conjugate transpose. -/
noncomputable instance (k : ℕ) : StarRing (DualLevelC k) where
  star M := ⟨dualAdjoint M.1, dualAdjoint_mem_range M.2⟩
  star_involutive M := Subtype.ext (Matrix.ext fun α β => conjDual_conjDual (M.1 α β))
  star_mul M N := Subtype.ext (dualAdjoint_mul M.1 N.1)
  star_add M N := Subtype.ext (dualAdjoint_add M.1 N.1)

/-- The adjoint is conjugate linear. -/
instance (k : ℕ) : StarModule ℂ (DualLevelC k) where
  star_smul c M := Subtype.ext (dualAdjoint_smul c M.1)

/-- One more string extends the value by an untouched point. -/
theorem dualEvalC_addStrand (k : ℕ) (x : MonoidAlgebra ℂ (TangleB DualLabel false k k)) :
    dualEvalC (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand x) =
      inclMat ℂ[ε] Bool k (dualEvalC k x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, dualEvalC_single, dualEvalC_single,
      ← algebraMap_smul ℂ[ε] c (Tensor.eval dualMatrixC T), map_smul, algebraMap_smul,
      Tensor.eval_addStrand]
    rfl

/-- The inclusion of the levels. -/
noncomputable def dualInclC (k : ℕ) : DualLevelC k →ₐ[ℂ] DualLevelC (k + 1) :=
  (((inclMat ℂ[ε] Bool k).restrictScalars ℂ).comp (dualEvalC k).range.val).codRestrict
    (dualEvalC (k + 1)).range fun M => by
      obtain ⟨x, hx⟩ := M.2
      exact ⟨MonoidAlgebra.mapDomain TangleB.addStrand x,
        (dualEvalC_addStrand k x).trans (congrArg _ hx)⟩

/-- An annular tangle acts linearly on the values. -/
theorem dualEvalC_mapDomain_act {j k : ℕ} (A : AnnularTangle DualLabel j k)
    (x : MonoidAlgebra ℂ (TangleB DualLabel false j j)) :
    dualEvalC k (MonoidAlgebra.mapDomain A.act x) =
      Tensor.annular dualMatrixC A (dualEvalC j x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, dualEvalC_single, dualEvalC_single,
      LinearMap.map_smul_of_tower, Tensor.eval_act]

/-- The complex degenerate model. -/
noncomputable def dualC : Presentation ℂ DualLabel DualLevelC dualInclC where
  toFun k := (dualEvalC k).rangeRestrict
  surjective k := (dualEvalC k).rangeRestrict_surjective
  incl_injective k M N h := Subtype.ext (inclMat_injective k (congrArg Subtype.val h))
  map_addStrand k T := Subtype.ext (by
    show dualEvalC (k + 1) (MonoidAlgebra.of ℂ _ T.addStrand) =
      inclMat ℂ[ε] Bool k (dualEvalC k (MonoidAlgebra.of ℂ _ T))
    rw [← dualEvalC_addStrand, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single])
  annular j k A x h := Subtype.ext (by
    have h' : dualEvalC j x = 0 := congrArg Subtype.val h
    show dualEvalC k (MonoidAlgebra.mapDomain A.act x) = 0
    rw [dualEvalC_mapDomain_act, h', map_zero])

/-- The real values of closed networks, as complex numbers. -/
noncomputable def closedValue (s : Bool) : TangleB DualLabel s 0 0 →* ℂ :=
  (Complex.ofRealHom.toMonoidHom.comp (TrivSqZeroExt.fstHom ℝ ℝ ℝ).toMonoidHom).comp
    (Tensor.closedHom dualMatrix s)

/-- The value of a combination of closed networks. -/
noncomputable def dualValueC (s : Bool) : MonoidAlgebra ℂ (TangleB DualLabel s 0 0) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ _ _ (closedValue s)

/-- The value of a multiple of a closed network. -/
theorem dualValueC_single (s : Bool) (T : TangleB DualLabel s 0 0) (c : ℂ) :
    dualValueC s (MonoidAlgebra.single T c) =
      c * ((Tensor.closedHom dualMatrix s T).fst : ℂ) :=
  MonoidAlgebra.lift_single _ _ _

/-- A closed network has no infinitesimal part, with complex coordinates too. -/
theorem ofRealDual_closedHom {s : Bool} (T : TangleB DualLabel s 0 0) :
    ofRealDual (Tensor.closedHom dualMatrix s T) =
      algebraMap ℂ ℂ[ε] ((Tensor.closedHom dualMatrix s T).fst : ℂ) := by
  rw [TrivSqZeroExt.algebraMap_eq_inl]
  exact TrivSqZeroExt.ext (by simp [ofRealDual]) (by simp [ofRealDual, snd_eval_closed])

/-- A complex number as an element of a level. -/
theorem coe_algebraMapC (k : ℕ) (c : ℂ) :
    (algebraMap ℂ (DualLevelC k) c).1 =
      algebraMap ℂ[ε] (Matrix (Fin k → Bool) (Fin k → Bool) ℂ[ε]) (algebraMap ℂ ℂ[ε] c) :=
  rfl

/-- A closed network presents its value. -/
theorem dualC_toFun_zero (x : MonoidAlgebra ℂ (TangleB DualLabel false 0 0)) :
    dualC.toFun 0 x = algebraMap ℂ (DualLevelC 0) (dualValueC false x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single T c =>
    refine Subtype.ext ?_
    rw [coe_algebraMapC, dualValueC_single]
    show dualEvalC 0 (MonoidAlgebra.single T c) = _
    rw [dualEvalC_single, eval_dualMatrixC]
    ext1 α β
    rw [Matrix.smul_apply, Matrix.map_apply, ← closedHom_eq T α β, ofRealDual_closedHom,
      Subsingleton.elim α β, Matrix.algebraMap_matrix_apply, if_pos rfl, map_mul, Algebra.smul_def]
    rfl

/-- A closed network on the right of a string presents its value. -/
theorem dualC_toFun_one (x : MonoidAlgebra ℂ (TangleB DualLabel true 0 0)) :
    dualC.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      algebraMap ℂ (DualLevelC 1) (dualValueC true x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, hf, hg]
  | single T c =>
    refine Subtype.ext ?_
    rw [coe_algebraMapC, dualValueC_single, MonoidAlgebra.mapDomain_single]
    show dualEvalC 1 (MonoidAlgebra.single _ c) = _
    rw [dualEvalC_single, Tensor.eval_addStrandLeft, addStrandLeftMat_eq_smul_one,
      eval_dualMatrixC, Algebra.algebraMap_eq_smul_one, map_mul, ← smul_assoc]
    congr 1
    rw [Matrix.map_apply, ← closedHom_eq T _ _, ofRealDual_closedHom, Algebra.smul_def]

/-- The complex numbers embed into the levels. -/
theorem dualC_algebraMap_injective (k : ℕ) :
    Function.Injective (algebraMap ℂ (DualLevelC k)) := by
  intro c d h
  have h1 := congrFun (congrFun (congrArg Subtype.val h) fun _ => true) fun _ => true
  rw [coe_algebraMapC, coe_algebraMapC, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply, if_pos rfl, if_pos rfl] at h1
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.fst h1

/-- The partition function of the model is the value. -/
theorem dualC_partitionFunction (s : Bool) (x : MonoidAlgebra ℂ (TangleB DualLabel s 0 0)) :
    dualC.partitionFunction s x = dualValueC s x := by
  cases s
  · have hex : ∃! c : ℂ, algebraMap ℂ (DualLevelC 0) c = dualC.toFun 0 x :=
      ⟨_, (dualC_toFun_zero x).symm,
        fun d hd => dualC_algebraMap_injective 0 (hd.trans (dualC_toFun_zero x))⟩
    rw [Presentation.partitionFunction, dif_pos hex]
    exact dualC_algebraMap_injective 0 (hex.exists.choose_spec.trans (dualC_toFun_zero x))
  · have hex : ∃! c : ℂ, algebraMap ℂ (DualLevelC 1) c =
        dualC.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) :=
      ⟨_, (dualC_toFun_one x).symm,
        fun d hd => dualC_algebraMap_injective 1 (hd.trans (dualC_toFun_one x))⟩
    rw [Presentation.partitionFunction, dif_pos hex]
    exact dualC_algebraMap_injective 1 (hex.exists.choose_spec.trans (dualC_toFun_one x))

/-- The complex degenerate model is spherical. -/
theorem dualC_isSpherical : dualC.IsSpherical := by
  intro s T
  rw [dualC_partitionFunction, dualC_partitionFunction, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply, dualValueC_single, dualValueC_single, closedHom_closeRight_eq]

/-- The straight tangles on one string present scalars. -/
theorem dualC_straight_one_one : dualC.straight 1 1 = ⊥ := by
  refine le_bot_iff.mp (Algebra.adjoin_le ?_)
  rintro y ⟨w, h, hpass, rfl⟩
  obtain ⟨c, hc⟩ := Tensor.exists_eval_eq_smul_one_of_straight dualMatrix h hpass
  have hsnd : c.snd = 0 := by
    have e := congrArg TrivSqZeroExt.snd
      (eval_not (TangleB.ofWord w h) (fun _ => true) fun _ => true)
    rw [TrivSqZeroExt.snd_map, hc] at e
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
    have e' : c.snd = -c.snd := e
    linarith
  refine Algebra.mem_bot.mpr ⟨(c.fst : ℂ), Subtype.ext ?_⟩
  rw [coe_algebraMapC]
  show algebraMap ℂ[ε] _ _ = dualEvalC 1 (MonoidAlgebra.single (TangleB.ofWord w h) 1)
  rw [dualEvalC_single, one_smul, eval_dualMatrixC, hc]
  have e : ofRealDual c = algebraMap ℂ ℂ[ε] (c.fst : ℂ) := by
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    exact TrivSqZeroExt.ext (by simp [ofRealDual]) (by simp [ofRealDual, hsnd])
  ext1 α β
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply, ← e]
  split_ifs <;> simp

/-- The complex degenerate model is a planar algebra. -/
theorem dualC_isPlanar : dualC.IsPlanar := by
  have h1 : ∀ k, Nontrivial (DualLevelC k) := fun k => ⟨⟨1, 0, fun h => one_ne_zero
    (dualC_algebraMap_injective k ((map_one _).trans (h.trans (map_zero _).symm)))⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1 0
    refine finrank_eq_one (1 : DualLevelC 0) one_ne_zero fun y => ?_
    obtain ⟨x, rfl⟩ := dualC.surjective 0 y
    exact ⟨dualValueC false x,
      (Algebra.algebraMap_eq_smul_one _).symm.trans (dualC_toFun_zero x).symm⟩
  · have := h1 1
    rw [dualC_straight_one_one]
    exact Subalgebra.finrank_bot
  · rw [dualC_toFun_zero, MonoidAlgebra.of_apply, dualValueC_single, one_mul, fst_loop]
    exact fun h => two_ne_zero (α := ℂ) <| by
      simpa using dualC_algebraMap_injective 0 (h.trans (map_zero _).symm)
  · have e : MonoidAlgebra.of ℂ (TangleB DualLabel false 1 1)
        (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB DualLabel true 1 1))) =
        MonoidAlgebra.mapDomain TangleB.addStrandLeft
          (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB DualLabel true 1 1))) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [e, dualC_toFun_one, MonoidAlgebra.of_apply, dualValueC_single, one_mul, fst_loop]
    exact fun h => two_ne_zero (α := ℂ) <| by
      simpa using dualC_algebraMap_injective 1 (h.trans (map_zero _).symm)

/-- The levels are finite-dimensional. -/
theorem dualC_finite (k : ℕ) : Module.Finite ℂ (DualLevelC k) := by
  have h1 : Module.Finite ℂ ℂ[ε] := inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))
  have h2 : Module.Finite ℂ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ[ε]) :=
    inferInstanceAs (Module.Finite ℂ ((Fin k → Bool) → (Fin k → Bool) → ℂ[ε]))
  exact Module.Finite.of_injective (dualEvalC k).range.val.toLinearMap Subtype.val_injective

/-- The presenting maps take a reflected list of slices to the adjoint. -/
theorem dualC_toFun_adjWord {k : ℕ} (w : List (Slice DualLabel)) (h : Valid false k w k)
    (h' : Valid false k (WordCalc.adjWord (fun _ x => x) w) k) :
    dualC.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord _ h')) =
      star (dualC.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord w h))) := by
  refine Subtype.ext ?_
  show dualEvalC k (MonoidAlgebra.single _ 1) = dualAdjoint (dualEvalC k (MonoidAlgebra.single _ 1))
  rw [dualEvalC_single, dualEvalC_single, one_smul, one_smul, eval_adjWord_dualC h]

/-- If `z` presents the adjoint of what `x` presents, the left closure of `z * x` has a
non-negative value. -/
theorem dualC_positive (k : ℕ) (x z : MonoidAlgebra ℂ (TangleB DualLabel false k k))
    (h : dualC.toFun k z = star (dualC.toFun k x)) :
    ∃ r : ℝ, 0 ≤ r ∧ dualC.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (z * x)) = (r : ℂ) := by
  have key : ∀ y : MonoidAlgebra ℂ (TangleB DualLabel false k k),
      dualValueC (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) =
        TrivSqZeroExt.fst (Matrix.trace (dualEvalC k y)) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg =>
      rw [MonoidAlgebra.mapDomain_add, map_add, map_add, Matrix.trace_add, TrivSqZeroExt.fst_add,
        hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, dualEvalC_single, dualValueC_single,
        closedHom_eq _ default default, Tensor.eval_closureLeft, eval_dualMatrixC,
        Matrix.trace_smul, TrivSqZeroExt.fst_smul, smul_eq_mul, Matrix.trace, Matrix.trace,
        TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_sum, Complex.ofReal_sum]
      simp [ofRealDual]
  refine ⟨∑ i, ∑ j, Complex.normSq (dualEvalC k x j i).fst,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _, ?_⟩
  have h' : dualEvalC k z = dualAdjoint (dualEvalC k x) := congrArg Subtype.val h
  rw [dualC_partitionFunction, key, map_mul, h', Matrix.trace, TrivSqZeroExt.fst_sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, TrivSqZeroExt.fst_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TrivSqZeroExt.fst_mul, Complex.normSq_eq_conj_mul_self]
  simp [dualAdjoint, conjDual]

/-- The model is degenerate: its box is not zero and all closures of it vanish. -/
theorem dualC_not_isNondegenerate : ¬ dualC.IsNondegenerate := by
  intro h
  have hb := h 1 (MonoidAlgebra.of ℂ _ (TangleB.box dualLabel)) fun A => by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, dualC_toFun_zero,
      dualValueC_single, one_mul, closedHom_eq _ default default, Tensor.eval_act, Tensor.eval_box,
      dualMatrix, map_smul, Matrix.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul,
      DualNumber.fst_eps, zero_mul, Complex.ofReal_zero, map_zero]
  have h1 := congrFun (congrFun (congrArg Subtype.val hb) fun _ => true) fun _ => true
  change dualEvalC 1 (MonoidAlgebra.of ℂ _ _) (fun _ => true) (fun _ => true) = 0 at h1
  rw [MonoidAlgebra.of_apply, dualEvalC_single, one_smul, Tensor.eval_box] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp [dualMatrixC, ofRealDual, dualMatrix, colourSign, TrivSqZeroExt.algebraMap_eq_inl] at h2

end StarModels

end PlanarAlgebraB
