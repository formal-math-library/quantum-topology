/-
Families of subspaces with piecewise rational projectors.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.PiecewiseRational

/-!
# Rational families of subspaces

A family of subspaces over real coordinates is rational when the entries of its projectors are
piecewise rational.  As the ranges and kernels of rational matrices form rational families, these
families are closed under images, preimages, finite suprema and infima, and tuples.

## Main definitions

* `SkeinStructure.PlaneCurve.IsRationalFamily`.

## Main results

* `SkeinStructure.PlaneCurve.IsRationalFamily.map`,
  `SkeinStructure.PlaneCurve.IsRationalFamily.comap`.
* `SkeinStructure.PlaneCurve.IsRationalFamily.iSup`,
  `SkeinStructure.PlaneCurve.IsRationalFamily.iInf`,
  `SkeinStructure.PlaneCurve.IsRationalFamily.tuple`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {σ β ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The projectors of the subspaces `Φ x` have piecewise rational entries on `X`. -/
def IsRationalFamily (Φ : (σ → ℝ) → Submodule ℂ (ι → ℂ)) (X : Set (σ → ℝ)) : Prop :=
  ∀ a b, IsPiecewiseRationalOn (fun x => toMatrix (subspaceCoord (Φ x)) a b) X

namespace IsRationalFamily

variable {Φ Ψ : (σ → ℝ) → Submodule ℂ (ι → ℂ)} {X : Set (σ → ℝ)}

/-- A family equal to a rational one on the set is rational. -/
theorem congr (h : IsRationalFamily Φ X) (he : EqOn Ψ Φ X) : IsRationalFamily Ψ X := fun a b =>
  (h a b).congr fun _ hx => congrArg (fun W => toMatrix (subspaceCoord W) a b) (he hx)

/-- Rationality of families passes to subsets. -/
theorem mono (h : IsRationalFamily Φ X) {Y : Set (σ → ℝ)} (hY : Y ⊆ X) : IsRationalFamily Φ Y :=
  fun a b => (h a b).mono hY

/-- A constant family is rational. -/
theorem const (W : Submodule ℂ (ι → ℂ)) (X : Set (σ → ℝ)) : IsRationalFamily (fun _ => W) X :=
  fun _ _ => IsPiecewiseRationalOn.const _ X

/-- The tautological family. -/
theorem of_coord_eq {Φ : (ι × ι × Bool → ℝ) → Submodule ℂ (ι → ℂ)}
    {X : Set (ι × ι × Bool → ℝ)} (h : ∀ x ∈ X, subspaceCoord (Φ x) = x) :
    IsRationalFamily Φ X := fun a b =>
  (IsRationalOn.coord X (a, b, false) (a, b, true)).isPiecewiseRationalOn.congr fun x hx => by
    show toMatrix (subspaceCoord (Φ x)) a b = _
    rw [h x hx]
    rfl

/-- The ranges of a piecewise rational matrix form a rational family. -/
theorem of_range (hX : IsConstructible X) {M : (σ → ℝ) → Matrix ι κ ℂ}
    (hM : ∀ i k, IsPiecewiseRationalOn (fun x => M x i k) X)
    (h : ∀ x ∈ X, LinearMap.range (M x).toLin' = Φ x) : IsRationalFamily Φ X := fun a b => by
  refine ((IsPiecewiseRationalOn.const ((1 : Matrix ι ι ℂ) a b) X).sub
    (isPiecewiseRationalOn_kernelProjector hX (M := fun x => (M x)ᴴ) (fun i k => ?_) a b)).congr
      fun x hx => ?_
  · obtain ⟨N, S, hS, hc, hr⟩ := hM k i
    exact ⟨N, S, hS, hc, fun m => (hr m).conj⟩
  · show toMatrix (subspaceCoord (Φ x)) a b = _
    rw [← h x hx, subspaceCoord_range, toMatrix_matrixCoord]
    rfl

omit [DecidableEq κ] in
/-- The kernels of a piecewise rational matrix form a rational family. -/
theorem of_ker (hX : IsConstructible X) {M : (σ → ℝ) → Matrix κ ι ℂ}
    (hM : ∀ i k, IsPiecewiseRationalOn (fun x => M x i k) X)
    (h : ∀ x ∈ X, LinearMap.ker (M x).toLin' = Φ x) : IsRationalFamily Φ X := fun a b =>
  (isPiecewiseRationalOn_kernelProjector hX hM a b).congr fun x hx => by
    show toMatrix (subspaceCoord (Φ x)) a b = _
    rw [← h x hx, subspaceCoord_ker, toMatrix_matrixCoord]

/-- Images under piecewise rational matrices. -/
theorem map (h : IsRationalFamily Φ X) (hX : IsConstructible X) {A : (σ → ℝ) → Matrix κ ι ℂ}
    (hA : ∀ i k, IsPiecewiseRationalOn (fun x => A x i k) X) :
    IsRationalFamily (fun x => (Φ x).map (A x).toLin') X :=
  of_range hX (isPiecewiseRationalOn_mul_apply hA h) fun x _ => by
    rw [Matrix.toLin'_mul, LinearMap.range_comp, range_toMatrix_subspaceCoord]

/-- The image under a fixed linear map. -/
theorem map_const (h : IsRationalFamily Φ X) (hX : IsConstructible X)
    (T : (ι → ℂ) →ₗ[ℂ] κ → ℂ) : IsRationalFamily (fun x => (Φ x).map T) X := by
  simpa using h.map hX (A := fun _ => LinearMap.toMatrix' T)
    fun i k => IsPiecewiseRationalOn.const _ X

/-- Preimages under piecewise rational matrices. -/
theorem comap {Φ : (σ → ℝ) → Submodule ℂ (κ → ℂ)} (h : IsRationalFamily Φ X)
    (hX : IsConstructible X) {A : (σ → ℝ) → Matrix κ ι ℂ}
    (hA : ∀ i k, IsPiecewiseRationalOn (fun x => A x i k) X) :
    IsRationalFamily (fun x => (Φ x).comap (A x).toLin') X :=
  of_ker hX (isPiecewiseRationalOn_mul_apply
      (A := fun x => 1 - toMatrix (subspaceCoord (Φ x)))
      (fun i k => (IsPiecewiseRationalOn.const ((1 : Matrix κ κ ℂ) i k) X).sub (h i k)) hA)
    fun x _ => by
      rw [Matrix.toLin'_mul, LinearMap.ker_comp, ker_one_sub_toMatrix_subspaceCoord]

/-- The preimage under a fixed linear map. -/
theorem comap_const {Φ : (σ → ℝ) → Submodule ℂ (κ → ℂ)} (h : IsRationalFamily Φ X)
    (hX : IsConstructible X) (T : (ι → ℂ) →ₗ[ℂ] κ → ℂ) :
    IsRationalFamily (fun x => (Φ x).comap T) X := by
  simpa using h.comap hX (A := fun _ => LinearMap.toMatrix' T)
    fun i k => IsPiecewiseRationalOn.const _ X

variable [Fintype β]

/-- Finite suprema. -/
theorem iSup {Φ : β → (σ → ℝ) → Submodule ℂ (ι → ℂ)} (h : ∀ a, IsRationalFamily (Φ a) X)
    (hX : IsConstructible X) : IsRationalFamily (fun x => ⨆ a, Φ a x) X := by
  classical
  refine of_range hX (M := fun x => Matrix.of fun i (t : β × ι) =>
    toMatrix (subspaceCoord (Φ t.1 x)) i t.2) (fun i t => h t.1 i t.2) fun x _ => ?_
  have happ : ∀ v : β × ι → ℂ, (Matrix.of fun i (t : β × ι) =>
      toMatrix (subspaceCoord (Φ t.1 x)) i t.2).toLin' v =
        ∑ a, toMatrix (subspaceCoord (Φ a x)) *ᵥ fun k => v (a, k) := fun v => funext fun i => by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine le_antisymm ?_ (iSup_le fun a w hw => ⟨fun t => if t.1 = a then w t.2 else 0, ?_⟩)
  · rintro _ ⟨v, rfl⟩
    rw [happ]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.mem_iSup_of_mem a (toMatrix_subspaceCoord_mulVec_mem _ _)
  · rw [happ, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · simpa using (toMatrix_subspaceCoord_mulVec_eq_self_iff _ w).2 hw
    · simp only [if_neg hb]
      exact Matrix.mulVec_zero _

/-- Finite infima. -/
theorem iInf {Φ : β → (σ → ℝ) → Submodule ℂ (ι → ℂ)} (h : ∀ a, IsRationalFamily (Φ a) X)
    (hX : IsConstructible X) : IsRationalFamily (fun x => ⨅ a, Φ a x) X := by
  classical
  refine of_ker hX (M := fun x => Matrix.of fun (t : β × ι) k =>
      (1 - toMatrix (subspaceCoord (Φ t.1 x)) : Matrix ι ι ℂ) t.2 k)
    (fun t k => (IsPiecewiseRationalOn.const ((1 : Matrix ι ι ℂ) t.2 k) X).sub (h t.1 t.2 k))
    fun x _ => ?_
  have hker : ∀ a v, v ∈ Φ a x ↔
      (1 - toMatrix (subspaceCoord (Φ a x)) : Matrix ι ι ℂ) *ᵥ v = 0 := fun a v => by
    conv_lhs => rw [← ker_one_sub_toMatrix_subspaceCoord (Φ a x)]
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_iInf, hker, Matrix.toLin'_apply]
  exact ⟨fun hv a => funext fun i => congrFun hv (a, i), fun hv => funext fun t =>
    congrFun (hv t.1) t.2⟩

/-- The infimum of two families. -/
theorem inf (hΦ : IsRationalFamily Φ X) (hΨ : IsRationalFamily Ψ X) (hX : IsConstructible X) :
    IsRationalFamily (fun x => Φ x ⊓ Ψ x) X := by
  simpa [iInf_bool_eq, cond] using IsRationalFamily.iInf (Φ := fun b => cond b Φ Ψ)
    (fun b => by cases b <;> assumption) hX

/-- Tuples. -/
theorem tuple [DecidableEq β] {Φ : β → (σ → ℝ) → Submodule ℂ (ι → ℂ)}
    (h : ∀ a, IsRationalFamily (Φ a) X) (hX : IsConstructible X) :
    IsRationalFamily (fun x => tupleSubspace fun a => Φ a x) X :=
  IsRationalFamily.iInf (fun a => (h a).comap_const hX _) hX

/-- A rational family read in some of the coordinates. -/
theorem comp_coordMap {τ : Type} (h : IsRationalFamily Φ X) (s : σ → τ) :
    IsRationalFamily (fun z => Φ (z ∘ s)) {z : τ → ℝ | z ∘ s ∈ X} := fun a b =>
  IsPiecewiseRationalOn.comp_coordMap (h a b) s

omit [Fintype β] in
/-- A piecewise rational function of a rational family is piecewise rational. -/
theorem comp {φ : (ι × ι × Bool → ℝ) → ℂ} {Y : Set (ι × ι × Bool → ℝ)}
    (h : IsRationalFamily Φ X) (hX : IsConstructible X) (hφ : IsPiecewiseRationalOn φ Y)
    (hm : ∀ x ∈ X, subspaceCoord (Φ x) ∈ Y) :
    IsPiecewiseRationalOn (fun x => φ (subspaceCoord (Φ x))) X := by
  simpa only [matrixCoord_toMatrix] using
    hφ.comp_matrixCoord hX h fun x hx => by rw [matrixCoord_toMatrix]; exact hm x hx

omit [Fintype β] in
/-- The coordinates of a rational family are piecewise rational. -/
theorem coord_apply (h : IsRationalFamily Φ X) (t : ι × ι × Bool) :
    IsPiecewiseRationalOn (fun x => (subspaceCoord (Φ x) t : ℂ)) X := by
  simpa only [matrixCoord_toMatrix] using IsPiecewiseRationalOn.matrixCoord_apply h t

end IsRationalFamily

end SkeinStructure.PlaneCurve

end
