/-
The algebra of differential operators between bundles.
-/
import Canon.Geometry.Manifold.DifferentialOperator
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.Module

/-!
# The algebra of differential operators

* `Manifold.IsDifferentialOperator.mono`, `.add`, `.const_smul`: the operators of order at most
  `m` form an increasing family of submodules.
* `Manifold.IsDifferentialOperator.comp`: orders add under composition.
* `Manifold.isDifferentialOperator_zero_iff`: order zero means commuting with smooth functions.
* `Manifold.isDifferentialOperator_id`, `Manifold.isDifferentialOperator_smulFun`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]
  {U : M → Type*} [TopologicalSpace (TotalSpace G U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module 𝕜 (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle G U] [VectorBundle 𝕜 G U]
  {D D₁ D₂ : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W} {m : ℕ}

/-- An operator has order zero exactly when it commutes with multiplication by smooth
functions. -/
theorem isDifferentialOperator_zero_iff :
    IsDifferentialOperator 0 D ↔ ∀ (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) s x,
      (D (contMDiffSections.smulFun f s)).1 x = (f x : 𝕜) • (D s).1 x := by
  constructor
  · intro h f s x
    have h' := congrArg (fun A : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W =>
      (A s).1 x) (h f)
    simpa [commutatorFun, sub_eq_zero] using h'
  · intro h f
    refine LinearMap.ext fun s => Subtype.ext (funext fun x => ?_)
    simp [commutatorFun, h f s x]

/-- The zero operator commutes with every function. -/
theorem commutatorFun_zero (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    commutatorFun (0 : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) f = 0 := by
  refine LinearMap.ext fun s => ?_
  simp [commutatorFun]

/-- An operator of order at most `m` is one of order at most `m + 1`. -/
theorem IsDifferentialOperator.succ (h : IsDifferentialOperator m D) :
    IsDifferentialOperator (m + 1) D := by
  induction m generalizing D with
  | zero =>
    intro f g
    rw [h f]
    exact commutatorFun_zero g
  | succ m ih => exact fun f => ih (h f)

/-- An operator of order at most `m` is one of every larger order. -/
theorem IsDifferentialOperator.mono {m' : ℕ} (hm : m ≤ m') (h : IsDifferentialOperator m D) :
    IsDifferentialOperator m' D :=
  Nat.le_induction h (fun _ _ ih => ih.succ) m' hm

/-- The sum of two operators of order at most `m` has order at most `m`. -/
theorem IsDifferentialOperator.add (h₁ : IsDifferentialOperator m D₁)
    (h₂ : IsDifferentialOperator m D₂) : IsDifferentialOperator m (D₁ + D₂) := by
  have hc : ∀ (A B : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) f,
      commutatorFun (A + B) f = commutatorFun A f + commutatorFun B f := by
    intro A B f
    simp only [commutatorFun, LinearMap.add_comp, LinearMap.comp_add]
    abel
  induction m generalizing D₁ D₂ with
  | zero => exact fun f => by rw [hc, h₁ f, h₂ f, add_zero]
  | succ m ih => exact fun f => by rw [hc]; exact ih (h₁ f) (h₂ f)

/-- A scalar multiple of an operator of order at most `m` has order at most `m`. -/
theorem IsDifferentialOperator.const_smul (c : 𝕜) (h : IsDifferentialOperator m D) :
    IsDifferentialOperator m (c • D) := by
  have hc : ∀ (A : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) f,
      commutatorFun (c • A) f = c • commutatorFun A f := by
    intro A f
    refine LinearMap.ext fun s => Subtype.ext (funext fun x => ?_)
    simp [commutatorFun, smul_sub]
  induction m generalizing D with
  | zero => exact fun f => by rw [hc, h f, smul_zero]
  | succ m ih => exact fun f => by rw [hc]; exact ih (h f)

/-- The Leibniz rule of commutators for a composition. -/
theorem commutatorFun_comp (A : contMDiffSections I 𝕜 F' W →ₗ[𝕜] contMDiffSections I 𝕜 G U)
    (B : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    commutatorFun (A ∘ₗ B) f = commutatorFun A f ∘ₗ B + A ∘ₗ commutatorFun B f := by
  simp only [commutatorFun, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  abel

/-- The composition of operators of orders at most `a` and `b` has order at most `a + b`. -/
theorem IsDifferentialOperator.comp {a b : ℕ}
    {A : contMDiffSections I 𝕜 F' W →ₗ[𝕜] contMDiffSections I 𝕜 G U}
    {B : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}
    (hA : IsDifferentialOperator a A) (hB : IsDifferentialOperator b B) :
    IsDifferentialOperator (a + b) (A ∘ₗ B) := by
  induction a generalizing b A B with
  | zero =>
    induction b generalizing B with
    | zero => exact fun f => by rw [commutatorFun_comp, hA f, hB f]; simp
    | succ b ih =>
      rw [Nat.zero_add] at ih ⊢
      intro f
      rw [commutatorFun_comp, hA f, LinearMap.zero_comp, zero_add]
      simpa using ih (hB f)
  | succ a iha =>
    induction b generalizing B with
    | zero =>
      intro f
      rw [commutatorFun_comp, hB f, LinearMap.comp_zero, add_zero]
      simpa using iha (hA f) hB
    | succ b ihb =>
      intro f
      rw [commutatorFun_comp]
      refine IsDifferentialOperator.add ?_ (ihb (hB f))
      exact (iha (hA f) hB).mono (le_of_eq (show a + (b + 1) = a + 1 + b by omega))

/-- A differential operator is local: `D s` vanishes wherever `s` vanishes near the point. -/
theorem IsDifferentialOperator.apply_eq_zero_of_eventuallyEq [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] (h : IsDifferentialOperator m D) {s : contMDiffSections I 𝕜 F V} {x : M}
    (hs : ∀ᶠ y in nhds x, s.1 y = 0) : (D s).1 x = 0 := by
  obtain ⟨φ, hφx, hφ⟩ : ∃ φ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, φ x = 1 ∧ ∀ y, s.1 y = 0 ∨ φ y = 0 := by
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hs
    refine ⟨⟨b, b.contMDiff⟩, b.eq_one, fun y => ?_⟩
    by_cases hy : y ∈ tsupport b
    · exact Or.inl (hb hy)
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hy)
  have hφs : contMDiffSections.smulFun φ s = 0 := by
    refine Subtype.ext (funext fun y => ?_)
    rcases hφ y with h0 | h0 <;> simp [h0]
  induction m generalizing D with
  | zero =>
    have h' := isDifferentialOperator_zero_iff.1 h φ s x
    rw [hφs, map_zero] at h'
    simpa [hφx] using h'.symm
  | succ m ih =>
    have h' := ih (h φ)
    simpa [commutatorFun, hφs, hφx] using h'

/-- Multiplication by a smooth real function has order zero. -/
theorem isDifferentialOperator_smulFun (g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsDifferentialOperator 0 (contMDiffSections.smulFun (𝕜 := 𝕜) (F := F) (V := V) g) :=
  isDifferentialOperator_zero_iff.2 fun f s x => by
    rw [contMDiffSections.smulFun_apply, contMDiffSections.smulFun_apply, contMDiffSections.smulFun_apply]
    exact smul_comm (g x : 𝕜) (f x : 𝕜) (s.1 x)

/-- The identity has order zero. -/
theorem isDifferentialOperator_id :
    IsDifferentialOperator 0
      (LinearMap.id : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F V) :=
  isDifferentialOperator_zero_iff.2 fun _ _ _ => rfl

end Manifold
