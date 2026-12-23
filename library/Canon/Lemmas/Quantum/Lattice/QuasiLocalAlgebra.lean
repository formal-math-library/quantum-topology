/-
Existence of quasi-local algebras.
-/
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# The quasi-local algebra exists

The operators of the finite volumes act compatibly on the square-summable functions of the
configurations of the whole system that differ from the zero configuration at finitely many sites,
and the closure of the union of their images is a quasi-local algebra.

* `Quantum.Lattice.configRep`: the representation of one volume.
* `Quantum.Lattice.exists_isQuasiLocalAlgebra`: existence.
-/

open Set
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace Quantum.Lattice

variable {V : Type*} (d : V → ℕ)

/-- The configurations that are zero away from finitely many sites. -/
def FiniteConfig : Type _ := {σ : ∀ x, Fin (d x) // {x | (σ x : ℕ) ≠ 0}.Finite}

variable {d} [DecidableEq V]

/-- The restriction of a configuration to a finite set of sites. -/
def FiniteConfig.restrict (X : Finset V) (σ : FiniteConfig d) : ∀ x : X, Fin (d x) :=
  fun x => σ.1 x

/-- A configuration changed to `u` on the sites of `X`. -/
def FiniteConfig.update {X : Finset V} (σ : FiniteConfig d) (u : ∀ x : X, Fin (d x)) :
    FiniteConfig d :=
  ⟨fun y => if h : y ∈ X then u ⟨y, h⟩ else σ.1 y, (σ.2.union X.finite_toSet).subset fun y hy => by
    by_cases h : y ∈ X
    · exact Or.inr h
    · exact Or.inl (by simpa [dif_neg h] using hy)⟩

variable {X : Finset V}

/-- A changed configuration has the new values on the set. -/
@[simp]
theorem FiniteConfig.restrict_update (σ : FiniteConfig d) (u : ∀ x : X, Fin (d x)) :
    (σ.update u).restrict X = u :=
  funext fun x => dif_pos x.2

/-- A later change on the same set overrides an earlier one. -/
@[simp]
theorem FiniteConfig.update_update (σ : FiniteConfig d) (u w : ∀ x : X, Fin (d x)) :
    (σ.update u).update w = σ.update w :=
  Subtype.ext (funext fun y => by by_cases h : y ∈ X <;> simp [FiniteConfig.update, h])

/-- Changing a configuration to its own values does nothing. -/
@[simp]
theorem FiniteConfig.update_restrict (σ : FiniteConfig d) : σ.update (σ.restrict X) = σ :=
  Subtype.ext (funext fun y => by
    by_cases h : y ∈ X <;> simp [FiniteConfig.update, FiniteConfig.restrict])

/-- A changed configuration equals another one exactly when the latter has the new values on the
set and agrees with the original one off it. -/
theorem FiniteConfig.update_eq_iff (σ τ : FiniteConfig d) (u : ∀ x : X, Fin (d x)) :
    σ.update u = τ ↔ u = τ.restrict X ∧ ∀ y, y ∉ X → σ.1 y = τ.1 y := by
  constructor
  · rintro rfl
    exact ⟨(σ.restrict_update u).symm, fun y hy => by simp [FiniteConfig.update, hy]⟩
  · rintro ⟨rfl, h⟩
    refine Subtype.ext (funext fun y => ?_)
    by_cases hy : y ∈ X
    · simp [FiniteConfig.update, FiniteConfig.restrict, hy]
    · simp [FiniteConfig.update, hy, h y hy]

/-- The matrix of a volume operator in the basis of configurations. -/
noncomputable def opMatrix (a : VolumeOp d X) :
    Matrix (∀ x : X, Fin (d x)) (∀ x : X, Fin (d x)) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm a

/-- The action of a volume operator on functions of configurations. -/
noncomputable def configAction (a : VolumeOp d X) (f : FiniteConfig d → ℂ) (σ : FiniteConfig d) :
    ℂ :=
  ∑ u, opMatrix a (σ.restrict X) u * f (σ.update u)

/-- The bound of the action of a volume operator. -/
noncomputable def configBound (a : VolumeOp d X) : ℝ :=
  Real.sqrt ((∑ v, ∑ u, ‖opMatrix a v u‖ ^ 2) * Fintype.card (∀ x : X, Fin (d x)))

/-- The action is bounded on finite sums of squares. -/
theorem sum_norm_configAction_sq_le (a : VolumeOp d X) (f : lp (fun _ : FiniteConfig d => ℂ) 2)
    (s : Finset (FiniteConfig d)) :
    ∑ σ ∈ s, ‖configAction a f σ‖ ^ 2 ≤ (configBound a * ‖f‖) ^ 2 := by
  classical
  rw [mul_pow, configBound, Real.sq_sqrt (by positivity)]
  have h2 : ∀ t : Finset (FiniteConfig d), ∑ σ ∈ t, ‖f σ‖ ^ 2 ≤ ‖f‖ ^ 2 := fun t => by
    simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by simp) f t
  rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ => Finset.mem_univ (σ.restrict X)),
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  set K := ∑ u, ‖opMatrix a v u‖ ^ 2
  set t := s.filter fun σ => σ.restrict X = v
  calc ∑ σ ∈ t, ‖configAction a f σ‖ ^ 2
      ≤ ∑ σ ∈ t, K * ∑ u, ‖f (σ.update u)‖ ^ 2 := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        rw [configAction, (Finset.mem_filter.1 hσ).2]
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun u _ => norm_mul _ _)) 2).trans ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = K * ∑ u, ∑ σ ∈ t, ‖f (σ.update u)‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ K * ∑ _u : (∀ x : X, Fin (d x)), ‖f‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
        refine (Finset.sum_image (f := fun σ => ‖f σ‖ ^ 2)
          (g := fun σ : FiniteConfig d => σ.update u) ?_).symm.trans_le (h2 _)
        · intro σ hσ σ' hσ' h
          have hr : σ.restrict X = σ'.restrict X :=
            (Finset.mem_filter.1 hσ).2.trans (Finset.mem_filter.1 hσ').2.symm
          rw [← σ.update_restrict (X := X), ← σ'.update_restrict (X := X), ← hr]
          simpa using congrArg (fun τ => FiniteConfig.update τ (σ.restrict X)) h
    _ = K * Fintype.card (∀ x : X, Fin (d x)) * ‖f‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The operator of a volume on the square-summable functions of configurations. -/
noncomputable def configOp (a : VolumeOp d X) :
    lp (fun _ : FiniteConfig d => ℂ) 2 →L[ℂ] lp (fun _ : FiniteConfig d => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨configAction a f, memℓp_gen' fun s => by
        simpa using sum_norm_configAction_sq_le a f s⟩
      map_add' := fun f g => lp.ext (funext fun σ => by
        simp [configAction, mul_add, Finset.sum_add_distrib]
        rfl)
      map_smul' := fun c f => lp.ext (funext fun σ => by
        simp [configAction, Finset.mul_sum, mul_left_comm c]) }
    (configBound a) fun f => by
      refine lp.norm_le_of_forall_sum_le (C := configBound a * ‖f‖) (by simp)
        (by unfold configBound; positivity) fun s => ?_
      simpa using sum_norm_configAction_sq_le a f s

/-- The values of the operator. -/
@[simp]
theorem configOp_apply (a : VolumeOp d X) (f : lp (fun _ : FiniteConfig d => ℂ) 2)
    (σ : FiniteConfig d) : configOp a f σ = configAction a f σ := rfl

open Classical in
/-- The matrix elements of the operator. -/
theorem configOp_apply_single (a : VolumeOp d X) (σ τ : FiniteConfig d) :
    configOp a (lp.single 2 τ 1) σ =
      if ∀ y, y ∉ X → σ.1 y = τ.1 y then opMatrix a (σ.restrict X) (τ.restrict X) else 0 := by
  simp only [configOp_apply, configAction, lp.single_apply, Pi.single_apply,
    FiniteConfig.update_eq_iff, mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_ite_eq' Finset.univ (τ.restrict X)]
  simp

open Classical in
/-- Bounded operators on square-summable functions are determined by their matrix elements. -/
theorem clm_ext_single {α : Type*} {T S : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2}
    (h : ∀ σ τ, T (lp.single 2 τ 1) σ = S (lp.single 2 τ 1) σ) : T = S := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hf : HasSum (fun i => lp.single 2 i (f i)) f := lp.hasSum_single (by simp) f
  refine (hf.map T T.continuous).unique ((hf.map S S.continuous).congr_fun fun i => ?_)
  show T (lp.single 2 i (f i)) = S (lp.single 2 i (f i))
  rw [show lp.single 2 i (f i) = f i • lp.single (E := fun _ : α => ℂ) 2 i (1 : ℂ) by
    rw [← lp.single_smul]; simp, map_smul, map_smul]
  exact congrArg (f i • ·) (lp.ext (funext fun σ => h σ i))

/-- The representation of the operators of one volume. -/
noncomputable def configRep (X : Finset V) :
    VolumeOp d X →⋆ₐ[ℂ] (lp (fun _ : FiniteConfig d => ℂ) 2 →L[ℂ]
      lp (fun _ : FiniteConfig d => ℂ) 2) where
  toFun := configOp
  map_one' := ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by
    simp [configAction, opMatrix, Matrix.one_apply])
  map_mul' a b := ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by
    simp only [mul_apply_eq_comp, configOp_apply, configAction, FiniteConfig.restrict_update,
      FiniteConfig.update_update, opMatrix, map_mul, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm)
  map_zero' := ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by
    simp [configAction, opMatrix])
  map_add' a b := ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by
    simp [configAction, opMatrix, add_mul, Finset.sum_add_distrib])
  commutes' r := ContinuousLinearMap.ext fun f => lp.ext (funext fun σ => by
    simp [configAction, opMatrix, Algebra.algebraMap_eq_smul_one, Matrix.one_apply])
  map_star' a := by
    classical
    refine clm_ext_single fun σ τ => ?_
    have h := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : FiniteConfig d => ℂ) σ (1 : ℂ)
      (star (configOp a) (lp.single 2 τ 1))
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, one_mul] at h
    show configOp (star a) (lp.single 2 τ 1) σ = star (configOp a) (lp.single 2 τ 1) σ
    rw [ContinuousLinearMap.star_eq_adjoint (configOp a), ← h, configOp_apply_single,
      configOp_apply_single, show opMatrix (star a) = star (opMatrix a) from
        (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm.map_star' a,
      Matrix.star_apply]
    by_cases hσ : ∀ y, y ∉ X → σ.1 y = τ.1 y
    · rw [if_pos hσ, if_pos fun y hy => (hσ y hy).symm]
      rfl
    · rw [if_neg hσ, if_neg fun h' => hσ fun y hy => (h' y hy).symm, map_zero]

/-- The representations of the volumes are compatible with their inclusions. -/
theorem configRep_includeOp {Λ : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X) :
    configRep Λ (includeOp h a) = configRep X a := by
  classical
  refine clm_ext_single fun σ τ => ?_
  show configOp (includeOp h a) (lp.single 2 τ 1) σ = configOp a (lp.single 2 τ 1) σ
  rw [configOp_apply_single, configOp_apply_single, opMatrix, includeOp, localOpOn,
    StarAlgEquiv.symm_apply_apply]
  simp only [Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← ite_and]
  refine if_congr ⟨fun hh y hy => ?_, fun hh => ⟨fun y hy => hh y fun hyX => hy (h hyX),
    fun i hi => hh i.1 hi⟩⟩ rfl rfl
  by_cases hyΛ : y ∈ Λ
  · exact hh.2 ⟨y, hyΛ⟩ hy
  · exact hh.1 y hyΛ

/-- The configuration extending one on a finite set by zero. -/
def FiniteConfig.extend (hd : ∀ x, 1 ≤ d x) (u : ∀ x : X, Fin (d x)) :
    FiniteConfig d :=
  FiniteConfig.update ⟨fun x => ⟨0, hd x⟩, by simp⟩ u

/-- The representation of a volume is faithful when no local space is zero. -/
theorem configRep_injective (hd : ∀ x, 1 ≤ d x) (X : Finset V) :
    Function.Injective (configRep (d := d) X) := by
  classical
  intro a b hab
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun u v => ?_)
  have h := congrArg (fun T => T (lp.single 2 (FiniteConfig.extend hd v) 1)
    (FiniteConfig.extend hd u)) hab
  change configOp a _ _ = configOp b _ _ at h
  have hoff : ∀ y, y ∉ X →
      (FiniteConfig.extend hd u).1 y = (FiniteConfig.extend hd v).1 y := fun y hy => by
    simp [FiniteConfig.extend, FiniteConfig.update, hy]
  rw [configOp_apply_single, configOp_apply_single, if_pos hoff, if_pos hoff] at h
  have e : ∀ w : ∀ x : X, Fin (d x), (FiniteConfig.extend hd w).restrict X = w := fun w =>
    FiniteConfig.restrict_update _ w
  rw [e, e] at h
  exact h

/-- **A quasi-local algebra exists** for local spaces none of which is zero. -/
theorem exists_isQuasiLocalAlgebra {V : Type} [DecidableEq V] (d : V → ℕ) (hd : ∀ x, 1 ≤ d x) :
    ∃ (A : Type) (_ : CStarAlgebra A) (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A),
      IsQuasiLocalAlgebra d ι := by
  classical
  set B := lp (fun _ : FiniteConfig d => ℂ) 2 →L[ℂ] lp (fun _ : FiniteConfig d => ℂ) 2
  set S : Finset V → StarSubalgebra ℂ B := fun X => (configRep X).range
  have hdir : Directed (· ≤ ·) S := fun X Y => by
    refine ⟨X ∪ Y, ?_, ?_⟩ <;> rintro _ ⟨a, rfl⟩
    · exact ⟨includeOp Finset.subset_union_left a, configRep_includeOp _ a⟩
    · exact ⟨includeOp Finset.subset_union_right a, configRep_includeOp _ a⟩
  set T : StarSubalgebra ℂ B :=
    { carrier := ⋃ X, Set.range (configRep (d := d) X)
      one_mem' := mem_iUnion.2 ⟨∅, 1, map_one _⟩
      zero_mem' := mem_iUnion.2 ⟨∅, 0, map_zero _⟩
      algebraMap_mem' := fun r => mem_iUnion.2 ⟨∅, algebraMap _ _ r, AlgHomClass.commutes _ r⟩
      mul_mem' := fun ha hb => by
        obtain ⟨X, hX⟩ := mem_iUnion.1 ha
        obtain ⟨Y, hY⟩ := mem_iUnion.1 hb
        obtain ⟨Z, hXZ, hYZ⟩ := hdir X Y
        exact mem_iUnion.2 ⟨Z, mul_mem (hXZ hX) (hYZ hY)⟩
      add_mem' := fun ha hb => by
        obtain ⟨X, hX⟩ := mem_iUnion.1 ha
        obtain ⟨Y, hY⟩ := mem_iUnion.1 hb
        obtain ⟨Z, hXZ, hYZ⟩ := hdir X Y
        exact mem_iUnion.2 ⟨Z, add_mem (hXZ hX) (hYZ hY)⟩
      star_mem' := fun ha => by
        obtain ⟨X, a, rfl⟩ := mem_iUnion.1 ha
        exact mem_iUnion.2 ⟨X, star a, map_star _ _⟩ }
  have : IsClosed (T.topologicalClosure : Set B) := T.isClosed_topologicalClosure
  refine ⟨T.topologicalClosure, StarSubalgebra.cstarAlgebra _,
    fun X => (configRep X).codRestrict _ fun a =>
      T.le_topologicalClosure (mem_iUnion.2 ⟨X, a, rfl⟩), fun X a b h => ?_, fun h a => ?_, ?_⟩
  · exact configRep_injective hd X (congrArg Subtype.val h)
  · exact Subtype.ext (configRep_includeOp h a)
  · rw [Subtype.dense_iff]
    refine (StarSubalgebra.topologicalClosure_coe T).le.trans (closure_mono fun b hb => ?_)
    obtain ⟨X, a, rfl⟩ := mem_iUnion.1 hb
    exact ⟨_, mem_iUnion.2 ⟨X, a, rfl⟩, rfl⟩

end Quantum.Lattice
