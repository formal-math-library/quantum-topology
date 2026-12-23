import Canon.Lemmas.Published5.TracialVector
import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Published5.StringAlgebra

/-!
# The trace of a string algebra
-/

open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace Published5.PointedGraph

open PathSystem

variable {L : PointedGraph}

theorem toCLM_vacuum {R : PathSystem L} (x : L.paths.intertwiners R) :
    toCLM x L.vacuum = vector x :=
  (toCLM_vector x _).trans (congrArg vector (Subtype.ext (funext fun n => funext fun w =>
    Matrix.mul_one (x.1 n w))))

theorem toCLM_mem (a : L.Strings) : toCLM a ∈ L.stringAlgebra :=
  VonNeumannAlgebra.subset_generated _ ⟨a, rfl⟩

theorem star_toCLM (a : L.Strings) : star
    (⟨toCLM a, toCLM_mem a⟩ : L.stringAlgebra.toStarSubalgebra) =
    ⟨toCLM (dagger a), toCLM_mem _⟩ :=
  Subtype.ext (adjoint_toCLM a)

variable (L) in
/-- The operators of multiplication by strings from the left. -/
def stringOperators : StarSubalgebra ℂ (L.paths.Space →L[ℂ] L.paths.Space) where
  carrier := Set.range fun a : L.Strings => toCLM a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨comp a b, toCLM_comp a b⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  algebraMap_mem' r := ⟨r • PathSystem.id L.paths, by
    rw [Algebra.algebraMap_eq_smul_one, ← toCLM_id]
    exact map_smul _ _ _⟩
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨dagger a, (adjoint_toCLM a).symm⟩

theorem inner_vacuum_comm (a b : L.Strings) : ⟪L.vacuum, (toCLM a * toCLM b) L.vacuum⟫_ℂ =
    ⟪L.vacuum, (toCLM b * toCLM a) L.vacuum⟫_ℂ := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← toCLM_comp, ← toCLM_comp,
    toCLM_vacuum, toCLM_vacuum]
  obtain ⟨n, h1, h2⟩ := ((inner_vector (PathSystem.id L.paths) (comp a b)).and
    (inner_vector (PathSystem.id L.paths) (comp b a))).exists
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h : ∀ c : L.Strings, (stringTrace n fun w => ((PathSystem.id L.paths).1 n w)ᴴ * c.1 n w) =
      stringTrace n (c.1 n) := fun c => congrArg (stringTrace n) (funext fun w => by
    show (1 : Matrix (L.paths.path n w) (L.paths.path n w) ℂ)ᴴ * c.1 n w = c.1 n w
    rw [Matrix.conjTranspose_one, Matrix.one_mul])
  rw [h, h]
  exact stringTrace_mul_comm n (a.1 n) (b.1 n)

theorem stringAlgebra_le : L.stringAlgebra ≤ VonNeumannAlgebra.bicommutant L.stringOperators :=
  VonNeumannAlgebra.generated_le fun _ ⟨a, ha⟩ => VonNeumannAlgebra.mem_bicommutant_of_mem ⟨a, ha⟩

variable (L) in
/-- The unit is a cyclic and separating vector for the string algebra. -/
theorem isCyclicSeparating : TomitaTakesaki.IsCyclicSeparating L.stringAlgebra L.vacuum := by
  have hd : Dense {v : L.paths.Space | ∃ a ∈ L.stringOperators, v = a L.vacuum} := by
    refine (dense_range_vector L.paths).mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (toCLM_vacuum a).symm⟩
  refine .of_separating (hd.mono ?_) fun x hx h => ?_
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, toCLM_mem a, rfl⟩
  · refine VonNeumannAlgebra.eq_zero_of_apply_eq_zero (A := L.stringOperators) hd ?_
      (stringAlgebra_le hx) h
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact inner_vacuum_comm a b

/-- The unit defines a trace of the string algebra. -/
theorem inner_vacuum_apply_comm (x : L.paths.Space →L[ℂ] L.paths.Space) (hx : x ∈ L.stringAlgebra)
    (y : L.paths.Space →L[ℂ] L.paths.Space) (hy : y ∈ L.stringAlgebra) :
    ⟪L.vacuum, x (y L.vacuum)⟫_ℂ = ⟪L.vacuum, y (x L.vacuum)⟫_ℂ := by
  refine VonNeumannAlgebra.inner_mul_comm_of_mem_bicommutant (A := L.stringOperators) ?_
    (stringAlgebra_le hx) (stringAlgebra_le hy)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact inner_vacuum_comm a b

theorem conjugation_vector (a : L.Strings) :
    L.isCyclicSeparating.standardForm.J (vector a) = vector (dagger a) := by
  have h := L.isCyclicSeparating.J_apply_of_trace inner_vacuum_apply_comm (toCLM_mem a)
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_toCLM, toCLM_vacuum, toCLM_vacuum] at h
  exact h

variable (L) in
theorem closure_positive_eq : closure {v | ∃ x ∈ L.stringAlgebra, 0 ≤ x ∧ x L.vacuum = v} =
    L.isCyclicSeparating.standardForm.cone := by
  have h1 {a : L.paths.Space →L[ℂ] L.paths.Space} (ha : a ∈ L.stringAlgebra) :
      a (L.isCyclicSeparating.subspace.J (a L.vacuum)) = a (star a L.vacuum) :=
    congrArg a (L.isCyclicSeparating.J_apply_of_trace inner_vacuum_apply_comm ha)
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (convexHull_min ?_ ?_))
  · rintro _ ⟨x, hx, h0, rfl⟩
    have h2 := (ContinuousLinearMap.nonneg_iff_isPositive x).1 h0
    suffices h : ∀ η ∈ L.isCyclicSeparating.standardForm.cone, 0 ≤ ⟪x L.vacuum, η⟫_ℂ by
      exact L.isCyclicSeparating.standardForm.cone_eq.ge h
    refine fun η hη => closure_minimal (s := convexHull ℝ L.isCyclicSeparating.coneGenerators)
      (t := {η | 0 ≤ ⟪x L.vacuum, η⟫_ℂ}) (convexHull_min ?_ ?_)
      (isClosed_le continuous_const (continuous_const.inner continuous_id)) hη
    · rintro _ ⟨a, ha, rfl⟩
      rw [Set.mem_ofPred_eq, h1 ha, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, h2.isSelfAdjoint.star_eq]
      refine (h2.inner_nonneg_right (a L.vacuum)).trans_eq ?_
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      exact inner_vacuum_apply_comm (star a) (star_mem ha) (x * a) (mul_mem hx ha)
    · intro η hη η' hη' s t hs ht _
      rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right_eq_smul, inner_smul_right_eq_smul]
      exact add_nonneg (smul_nonneg hs hη) (smul_nonneg ht hη')
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a * star a, mul_mem ha (star_mem ha), mul_star_self_nonneg a, (h1 ha).symm⟩
  · rintro _ ⟨x, hx, hx0, rfl⟩ _ ⟨y, hy, hy0, rfl⟩ s t hs ht -
    exact ⟨(s : ℂ) • x + (t : ℂ) • y, add_mem (VonNeumannAlgebra.smul_mem _ _ hx)
      (VonNeumannAlgebra.smul_mem _ _ hy), add_nonneg (smul_nonneg (by exact_mod_cast hs) hx0)
        (smul_nonneg (by exact_mod_cast ht) hy0), rfl⟩

end Published5.PointedGraph
