/-
Propagator kernels read along the lifts of developed flat bundles.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Laplacian
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DevelopmentCover
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FibreValue
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.KernelCover

/-!
# Lifted propagator kernels

The propagator kernel of a developed flat bundle is read at pairs of points of the sphere, with
vectors and indices in the right-invariant frame.  For Berger metrics it is invariant under right
translations, and the kernel for a group is a sum over its cosets of that for a subgroup.

## Main results

* `StatementNotions.Berger.IsDevelopment.liftKernel_eq_sum`: the sum over the cosets.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP}
  {Γ : Subgroup S3} {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}

/-- The kernel at two points of the sphere, on vectors and indices in the right-invariant frame. -/
def liftKernel (π : S3 → M) (σ : S3 → P.E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
    (x y : S3) (a : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  L (σ x) (σ y) (fun j => (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (a j).1),
    mfderiv (𝓡 3) (𝓡 3) π y (rightFrame y (a j).2)))
    (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ)

section Equivariance

variable (heq : ∀ (a b : S3) (p q : P.E) (v : Fin 2 → E₃ × E₃) (ξ ζ : E₃),
  L (op a • p) (op b • q) v ξ ζ =
    L p q v (LieGroup.adjoint (𝓡 3) S3 a ξ) (LieGroup.adjoint (𝓡 3) S3 b ζ))
include heq

omit [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- A kernel at a translate of the second point. -/
theorem kernel_op_smul_right (b : S3) (p q : P.E) (v : Fin 2 → E₃ × E₃) (ξ ζ : E₃) :
    L p (op b • q) v (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ) =
      L p q v (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) (turn b ζ)) := by
  have h := heq 1 b p q v (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ)
  rw [op_one_smul, adjoint_rightFrame, adjoint_rightFrame, turn_one] at h
  exact h

omit [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- A kernel at a translate of the first point. -/
theorem kernel_op_smul_left (b : S3) (p q : P.E) (v : Fin 2 → E₃ × E₃) (ξ ζ : E₃) :
    L (op b • p) q v (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ) =
      L p q v (rightFrame (1 : S3) (turn b ξ)) (rightFrame (1 : S3) ζ) := by
  have h := heq b 1 p q v (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ)
  rw [op_one_smul, adjoint_rightFrame, adjoint_rightFrame, turn_one] at h
  exact h

/-- **Left multiplication of the second point** by an element of the group. -/
theorem IsDevelopment.liftKernel_mul_right (hd : IsDevelopment Θ Γ ρ π σ) {γ : S3} (hγ : γ ∈ Γ)
    (x y : S3) (a : Fin 2 → E₃ × E₃) (ξ ζ : E₃) :
    liftKernel π σ L x (γ * y) (fun j => ((a j).1, turn γ (a j).2)) ξ ζ =
      liftKernel π σ L x y a ξ (turn (ρ γ)⁻¹ ζ) := by
  unfold liftKernel
  rw [hd.smul γ hγ, kernel_op_smul_right heq]
  refine congrArg (fun v : Fin 2 → E₃ × E₃ => L (σ x) (σ y) v _ _) (funext fun j => ?_)
  refine Prod.ext rfl ?_
  show (mfderiv (𝓡 3) (𝓡 3) π (γ * y) (rightFrame (γ * y) (turn γ (a j).2)) : E₃) = _
  rw [← mfderiv_mul_left_rightFrame]
  exact hd.mfderiv_mul hγ y _

/-- **Left multiplication of the first point** by an element of the group. -/
theorem IsDevelopment.liftKernel_mul_left (hd : IsDevelopment Θ Γ ρ π σ) {γ : S3} (hγ : γ ∈ Γ)
    (x y : S3) (a : Fin 2 → E₃ × E₃) (ξ ζ : E₃) :
    liftKernel π σ L (γ * x) y (fun j => (turn γ (a j).1, (a j).2)) ξ ζ =
      liftKernel π σ L x y a (turn (ρ γ)⁻¹ ξ) ζ := by
  unfold liftKernel
  rw [hd.smul γ hγ, kernel_op_smul_left heq]
  refine congrArg (fun v : Fin 2 → E₃ × E₃ => L (σ x) (σ y) v _ _) (funext fun j => ?_)
  refine Prod.ext ?_ rfl
  show (mfderiv (𝓡 3) (𝓡 3) π (γ * x) (rightFrame (γ * x) (turn γ (a j).1)) : E₃) = _
  rw [← mfderiv_mul_left_rightFrame]
  exact hd.mfderiv_mul hγ x _

end Equivariance

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle S3 N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) (𝓡 3) I''} {Θ' : Q.flatConnections (𝓡 3) I'' hQ}
  {Γ' : Subgroup S3} {ρ' : S3 → S3} {π' : S3 → N} {σ' : S3 → Q.E}
  {L' : Q.E → Q.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : N => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ' : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A map over a right translation keeps the coordinates in the right-invariant frame. -/
theorem mfderiv_rightFrame_of_mul_right (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π)
    (hπ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π') {φ : M → N}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) {w : S3} (h : ∀ x, φ (π x) = π' (x * w)) (x : S3)
    (a : E₃) :
    (mfderiv (𝓡 3) (𝓡 3) φ (π x) (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a)) : E₃) =
      (mfderiv (𝓡 3) (𝓡 3) π' (x * w) (rightFrame (x * w) a) : E₃) := by
  have h1 := mfderiv_comp x (hφ.mdifferentiable (by simp) (π x)) (hπ.mdifferentiable (by simp) x)
  have h2 := mfderiv_comp (f := fun y => y * w) x (hπ'.mdifferentiable (by simp) (x * w))
    ((contMDiff_mul_right (I := 𝓡 3) (n := ∞) (a := w) x).mdifferentiableAt (by simp))
  have h3 : (mfderiv (𝓡 3) (𝓡 3) (φ ∘ π) x (rightFrame x a) : E₃) =
      (mfderiv (𝓡 3) (𝓡 3) (π' ∘ fun y => y * w) x (rightFrame x a) : E₃) :=
    congrArg (fun f : S3 → N => (mfderiv (𝓡 3) (𝓡 3) f x (rightFrame x a) : E₃)) (funext h)
  rw [h1, h2] at h3
  refine h3.trans ?_
  rw [← mfderiv_mul_right_rightFrame]
  rfl

section Isometry

variable (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π) (hsurj : Function.Surjective π)
  (hπ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π') {t : ℝ} (hτ : IsOrthonormalFraming g o τ)
  (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
  (hτ' : IsOrthonormalFraming g' o' τ')
  (hτπ' : ∀ x a, τ' (π' x) a = mfderiv (𝓡 3) (𝓡 3) π' x (rightFrame x (shrink t (turn x a))))
  {φ : M → N} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) {w : S3} (h : ∀ x, φ (π x) = π' (x * w))

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
include hπ hπ' hτπ hτπ' hφ h in
/-- A map over a right translation turns the framings. -/
theorem mfderiv_framing_of_mul_right (x : S3) (a : E₃) :
    mfderiv (𝓡 3) (𝓡 3) φ (π x) (τ (π x) a) = τ' (φ (π x)) (turn w⁻¹ a) := by
  have h1 : (τ' (φ (π x)) (turn w⁻¹ a) : E₃) = (τ' (π' (x * w)) (turn w⁻¹ a) : E₃) :=
    congrArg (fun m => (τ' m (turn w⁻¹ a) : E₃)) (h x)
  refine Eq.trans ?_ h1.symm
  rw [hτπ, hτπ', ← turn_mul, mul_inv_cancel_right]
  exact mfderiv_rightFrame_of_mul_right hπ hπ' hφ h x _

include hπ hsurj hπ' hτ hτπ hτ' hτπ' hφ h in
/-- A map over a right translation is an isometry. -/
theorem inner_mfderiv_of_mul_right (m : M) (v u : TangentSpace (𝓡 3) m) :
    g'.inner (φ m) (mfderiv (𝓡 3) (𝓡 3) φ m v) (mfderiv (𝓡 3) (𝓡 3) φ m u) = g.inner m v u := by
  obtain ⟨x, rfl⟩ := hsurj m
  obtain ⟨a, rfl⟩ := (τ (π x)).surjective v
  obtain ⟨b, rfl⟩ := (τ (π x)).surjective u
  rw [mfderiv_framing_of_mul_right hπ hπ' hτπ hτπ' hφ h,
    mfderiv_framing_of_mul_right hπ hπ' hτπ hτπ' hφ h, hτ.inner, hτ'.inner]
  exact (turnEquiv w⁻¹).inner_map_map a b

include hπ hsurj hπ' hτ hτπ hτ' hτπ' hφ h in
/-- A map over a right translation preserves orientation. -/
theorem preserves_of_mul_right : o.Preserves o' φ := by
  intro m
  obtain ⟨x, rfl⟩ := hsurj m
  refine ⟨(τ (π x)).symm.trans ((turnEquiv w⁻¹).toLinearEquiv.trans (τ' (φ (π x)))),
    fun v => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (τ (π x)).surjective v
    rw [mfderiv_framing_of_mul_right hπ hπ' hτπ hτπ' hφ h]
    show τ' (φ (π x)) (turn w⁻¹ ((τ (π x)).symm (τ (π x) a))) = _
    rw [LinearEquiv.symm_apply_apply]
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : _root_.Orientation ℝ E₃ (Fin (finrank ℝ E₃)),
        x₀ = (Manifold.Orientation.euclidean 3).toFun 0 := ⟨_, rfl⟩
    have h1 : _root_.Orientation.congr (τ (π x)) x₀ = o.toFun (π x) :=
      (_root_.Orientation.reindex_finCongr_rfl (R := ℝ) (V := E₃) rfl _).trans
        (by rw [hx₀]; exact hτ.positive (π x))
    have h2 : _root_.Orientation.congr (τ' (φ (π x))) x₀ = o'.toFun (φ (π x)) :=
      (_root_.Orientation.reindex_finCongr_rfl (R := ℝ) (V := E₃) rfl _).trans
        (by rw [hx₀]; exact hτ'.positive (φ (π x)))
    have h3 : _root_.Orientation.congr (turnEquiv w⁻¹).toLinearEquiv x₀ = x₀ := by
      rw [_root_.Orientation.congr_self]
      exact (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2
        ((det_turn w⁻¹).symm ▸ one_pos)
    rw [← h1, ← h2]
    refine (_root_.Orientation.congr_trans_apply (τ (π x)).symm
      ((turnEquiv w⁻¹).toLinearEquiv.trans (τ' (φ (π x)))) _).trans ?_
    rw [← _root_.Orientation.congr_symm, Equiv.symm_apply_apply,
      _root_.Orientation.congr_trans_apply, h3]

end Isometry

/-- Right translations are diffeomorphisms. -/
theorem isLocalDiffeomorph_mul_right (w : S3) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : S3 => x * w :=
  Diffeomorph.isLocalDiffeomorph (⟨Equiv.mulRight w, contMDiff_mul_right, contMDiff_mul_right⟩ :
    S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)

/-- **The lifted kernel of a group from that of a subgroup.**  For Berger metrics, the kernel of a
flat bundle at right translates of two points is the sum over the cosets of a subgroup of the
kernel of the flat bundle for the subgroup. -/
theorem IsDevelopment.liftKernel_eq_sum [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
    (hd : IsDevelopment Θ Γ ρ π σ) (hd' : IsDevelopment Θ' Γ' ρ' π' σ') {t : ℝ}
    (hτ : IsOrthonormalFraming g o τ)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (hτ' : IsOrthonormalFraming g' o' τ')
    (hτπ' : ∀ x a, τ' (π' x) a = mfderiv (𝓡 3) (𝓡 3) π' x (rightFrame x (shrink t (turn x a))))
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsPropagatorKernel Θ g o B L)
    (hL' : IsPropagatorKernel Θ' g' o' B L') (hΘ' : IsAcyclic Θ') (hΓ : Γ ≤ Γ')
    (hρ : ∀ γ ∈ Γ, ρ' γ = ρ γ) {ι : Type*} [Fintype ι] {r : ι → S3} (hr : ∀ i, r i ∈ Γ')
    (hr' : ∀ γ ∈ Γ', ∃! i, γ * (r i)⁻¹ ∈ Γ) (w x y : S3) (hxy : π' (x * w) ≠ π' (y * w))
    (a : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    liftKernel π' σ' L' (x * w) (y * w) a ξ ζ =
      ∑ i, liftKernel π σ L x (r i * y) (fun j => ((a j).1, turn (r i) (a j).2)) ξ
        (turn (ρ' (r i)) ζ) := by
  obtain ⟨φ, Φ, hc, hφ, hΦ⟩ := hd.exists_isConnectionCover hd' (isLocalDiffeomorph_mul_right w)
    fun γ hγ x => ⟨γ, hΓ hγ, mul_assoc _ _ _, hρ γ hγ⟩
  have hπ := hd.isLocalDiffeomorph
  have hπ' := hd'.isLocalDiffeomorph
  have hφ' := hc.isLocalDiffeomorph
  have hmul : ∀ i, π' (r i * y * w) = π' (y * w) := fun i =>
    ((hd'.eq_iff _ _).2 ⟨r i, hr i, mul_assoc _ _ _⟩).symm
  have hmem : ∀ i, π (r i * y) ∈ φ ⁻¹' {Q.proj (σ' (y * w))} := fun i => by
    rw [mem_preimage, hφ, hd'.proj]
    exact hmul i
  have hbij : Function.Bijective fun i =>
      (⟨π (r i * y), hmem i⟩ : φ ⁻¹' {Q.proj (σ' (y * w))}) := by
    refine ⟨fun i j hij => ?_, fun ⟨m, hm⟩ => ?_⟩
    · obtain ⟨γ, hγ, h⟩ := (hd.eq_iff _ _).1 (congrArg Subtype.val hij)
      have h1 : r j * (r i)⁻¹ = γ := by
        rw [← mul_assoc] at h
        rw [mul_right_cancel h, mul_inv_cancel_right]
      obtain ⟨k, -, hk⟩ := hr' (r j) (hr j)
      have h2 : r j * (r j)⁻¹ ∈ Γ := by rw [mul_inv_cancel]; exact Γ.one_mem
      exact (hk i (h1.symm ▸ hγ : r j * (r i)⁻¹ ∈ Γ)).trans (hk j h2).symm
    · obtain ⟨z, rfl⟩ := hd.surjective m
      rw [mem_preimage, hφ, hd'.proj] at hm
      obtain ⟨γ', hγ', h⟩ := (hd'.eq_iff _ _).1 (Eq.symm hm)
      have h1 : z = γ' * y := by
        rw [← mul_assoc] at h
        exact mul_right_cancel h
      obtain ⟨i, hi, -⟩ := hr' γ' hγ'
      refine ⟨i, Subtype.ext ((hd.eq_iff _ _).2 ⟨_, hi, ?_⟩)⟩
      rw [h1]
      group
  let e : ι ≃ φ ⁻¹' {Q.proj (σ' (y * w))} := Equiv.ofBijective _ hbij
  have he : ∀ m, π (r (e.symm m) * y) = m := fun m => congrArg Subtype.val (e.apply_symm_apply m)
  have h1 := hc.kernel_eq_finsum (inner_mfderiv_of_mul_right hπ hd.surjective hπ' hτ hτπ hτ' hτπ'
      hφ' hφ) (preserves_of_mul_right hπ hd.surjective hπ' hτ hτπ hτ' hτπ' hφ' hφ) hL hL'
    (fun n ψ hψ => (existsUnique_isTwistedLaplacian
      ⟨LinearMap.BilinForm.isSymm_iff.2 hL.1.1, hL.1.2⟩ hΘ' hψ).exists)
    (p := σ x) (q' := σ' (y * w)) (by rwa [hd.proj, hφ, hd'.proj])
    ⟨_, hmem (hr' 1 Γ'.one_mem).choose⟩
    (q := fun m => op (ρ' (r (e.symm m))) • σ (r (e.symm m) * y))
    (fun m => by rw [P.proj_smul, hd.proj, he])
    (fun m => by
      rw [hc.smul, hΦ, mul_assoc, hd'.smul _ (hr _), op_smul_op_smul, inv_mul_cancel, op_one_smul])
    (u := fun j => (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (a j).1),
      mfderiv (𝓡 3) (𝓡 3) π' (y * w) (rightFrame (y * w) (a j).2)))
    (w := fun m j => mfderiv (𝓡 3) (𝓡 3) π (r (e.symm m) * y)
      (rightFrame (r (e.symm m) * y) (turn (r (e.symm m)) (a j).2)))
    (fun m j => by
      obtain ⟨i, rfl⟩ := e.surjective m
      rw [e.symm_apply_apply]
      have h2 : ∀ z : S3, z = r i * (y * w) → (mfderiv (𝓡 3) (𝓡 3) π' z
          (rightFrame z (turn (r i) (a j).2)) : E₃) =
            mfderiv (𝓡 3) (𝓡 3) π' (y * w) (rightFrame (y * w) (a j).2) := by
        rintro _ rfl
        rw [← mfderiv_mul_left_rightFrame]
        exact hd'.mfderiv_mul (hr i) (y * w) _
      exact (mfderiv_rightFrame_of_mul_right hπ hπ' hφ' hφ (r i * y) _).trans
        (h2 _ (mul_assoc _ _ _)))
  have h2 : ∀ (m : M) (v : E₃), m = π x → (mfderiv (𝓡 3) (𝓡 3) φ m v : E₃) =
      mfderiv (𝓡 3) (𝓡 3) φ (π x) v := by
    rintro _ v rfl
    rfl
  rw [hΦ, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype] at h1
  have h3 : ∀ (f : ι → E₃ →L[ℝ] E₃ →L[ℝ] ℝ) (u v : E₃), (∑ i, f i) u v = ∑ i, f i u v :=
    fun f u v => by rw [sum_apply, sum_apply]
  refine Eq.trans ?_ ((congrArg (fun T : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => T (rightFrame (1 : S3) ξ)
    (rightFrame (1 : S3) ζ)) h1).trans ((h3 _ _ _).trans ?_))
  · refine congrArg (fun v : Fin 2 → E₃ × E₃ => L' (σ' (x * w)) (σ' (y * w)) v
      (rightFrame (1 : S3) ξ) (rightFrame (1 : S3) ζ)) (funext fun j => Prod.ext ?_ rfl)
    exact ((h2 _ _ (hd.proj x)).trans
      (mfderiv_rightFrame_of_mul_right hπ hπ' hφ' hφ x (a j).1)).symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.symm_apply_apply]
    exact kernel_op_smul_right hL.2.1 _ _ _ _ _ _

end StatementNotions.Berger

end
