import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.Zorn

/-!
# Decomposing a space along a sesquilinear coefficient map

For a bounded sesquilinear map `c` on a Hilbert space an invariant subspace is one that `c` does not
connect with its orthogonal complement, and an intertwiner is an operator that passes through `c` as
its adjoint.  Eigenspaces of self-adjoint intertwiners are invariant; if every nonzero vector is
moved by a compact one, the space is the orthogonal sum of finite-dimensional minimal invariant
subspaces, and on these only scalars commute with the coefficient matrix.
-/

noncomputable section

open InnerProductSpace Module
open scoped InnerProductSpace Matrix

namespace QuantumCorep

section Subspaces

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E]
  [NormedSpace ℂ E] (c : H →L⋆[ℂ] H →L[ℂ] E)

/-- The subspace is not connected by `c` with its orthogonal complement. -/
def IsInvariant (K : Submodule ℂ H) : Prop :=
  ∀ k ∈ K, ∀ x ∈ Kᗮ, c k x = 0 ∧ c x k = 0

variable {c} {K : Submodule ℂ H}

/-- The vectors which `c` does not connect with a given one form a closed subspace. -/
theorem isClosed_ker_inf_ker_flip (k : H) :
    IsClosed (((c k).ker ⊓ (c.flip k).ker : Submodule ℂ H) : Set H) :=
  (c k).isClosed_ker.inter (c.flip k).isClosed_ker

/-- Membership in the subspace of vectors not connected with a given one. -/
theorem mem_ker_inf_ker_flip (k x : H) :
    x ∈ ((c k).ker ⊓ (c.flip k).ker : Submodule ℂ H) ↔ c k x = 0 ∧ c x k = 0 := Iff.rfl

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- The orthogonal complement of an invariant closed subspace is invariant. -/
theorem IsInvariant.orthogonal [K.HasOrthogonalProjection] (hK : IsInvariant c K) :
    IsInvariant c Kᗮ := fun k hk x hx =>
  (hK x (by rwa [Submodule.orthogonal_orthogonal] at hx) k hk).symm

omit [CompleteSpace H] in
/-- The closed span of a family of invariant subspaces is invariant. -/
theorem isInvariant_closure_sSup {S : Set (Submodule ℂ H)} (hS : ∀ K ∈ S, IsInvariant c K) :
    IsInvariant c (sSup S).topologicalClosure := by
  intro k hk x hx
  refine And.symm ((mem_ker_inf_ker_flip x k).1 ?_)
  refine Submodule.topologicalClosure_minimal _ (sSup_le fun K hK k' hk' => ?_)
    (isClosed_ker_inf_ker_flip x) hk
  exact (mem_ker_inf_ker_flip x k').2 (hS K hK k' hk' x (Submodule.orthogonal_le
    ((le_sSup hK).trans (sSup S).le_topologicalClosure) hx)).symm

variable (c) in
/-- The operator passes through `c` as its adjoint. -/
def Intertwines (S : H →L[ℂ] H) : Prop :=
  ∀ p q, c p (S q) = c (ContinuousLinearMap.adjoint S p) q

/-- Composites of intertwiners intertwine. -/
theorem Intertwines.comp {S T : H →L[ℂ] H} (hS : Intertwines c S) (hT : Intertwines c T) :
    Intertwines c (S.comp T) := fun p q => by
  rw [ContinuousLinearMap.comp_apply, hS, hT, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply]

/-- Real multiples of the identity may be subtracted from a self-adjoint intertwiner. -/
theorem Intertwines.sub_smul_one {T : H →L[ℂ] H} (hT : Intertwines c T) {μ : ℂ} :
    Intertwines c (T - μ • 1) := fun p q => by
  simp only [← ContinuousLinearMap.star_eq_adjoint, sub_apply, smul_apply, map_sub, map_smulₛₗ,
    RingHom.id_apply]
  rw [hT p q, ← ContinuousLinearMap.star_eq_adjoint]
  simp

/-- The projection onto an invariant subspace intertwines. -/
theorem IsInvariant.intertwines_starProjection [K.HasOrthogonalProjection]
    (hK : IsInvariant c K) : Intertwines c K.starProjection := by
  intro p q
  rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_starProjection K]
  have h1 := (hK (K.starProjection q) (K.starProjection_apply_mem q) _
    (K.sub_starProjection_mem_orthogonal p)).2
  have h2 := (hK (K.starProjection p) (K.starProjection_apply_mem p) _
    (K.sub_starProjection_mem_orthogonal q)).1
  rw [map_sub, sub_apply, sub_eq_zero] at h1
  rw [map_sub, sub_eq_zero] at h2
  exact h1.trans h2.symm

/-- The eigenspaces of a self-adjoint intertwiner with real eigenvalue are invariant. -/
theorem Intertwines.isInvariant_eigenspace {T : H →L[ℂ] H} (hT : Intertwines c T)
    (hsa : IsSelfAdjoint T) {μ : ℂ} (hμ : star μ = μ) :
    IsInvariant c (End.eigenspace (T : H →ₗ[ℂ] H) μ) := by
  intro k hk x hx
  set S := T - μ • (1 : H →L[ℂ] H) with hSdef
  have hS : IsSelfAdjoint S := hsa.sub (IsSelfAdjoint.smul hμ (.one _))
  have hSk : S k = 0 := by
    rw [End.mem_eigenspace_iff] at hk
    simpa [S, sub_eq_zero] using hk
  have hker : S.ker ≤ End.eigenspace (T : H →ₗ[ℂ] H) μ := fun y hy => by
    rw [End.mem_eigenspace_iff]
    exact sub_eq_zero.1 (by simpa [S] using hy)
  have hx' : x ∈ S.range.topologicalClosure := by
    have h := Submodule.orthogonal_le hker hx
    rwa [ContinuousLinearMap.orthogonal_ker, ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq] at h
  refine (mem_ker_inf_ker_flip k x).1
    (Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker_inf_ker_flip k) hx')
  rintro _ ⟨y, rfl⟩
  have hSi : Intertwines c S := hT.sub_smul_one
  refine (mem_ker_inf_ker_flip k _).2 ⟨?_, ?_⟩
  · change c k (S y) = 0
    rw [hSi, ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq, hSk, map_zero, zero_apply]
  · change c (S y) k = 0
    have h := hSi y k
    rw [← ContinuousLinearMap.star_eq_adjoint, hS.star_eq, hSk, map_zero] at h
    exact h.symm

variable (c) in
/-- A minimal nonzero finite-dimensional invariant subspace. -/
def IsMinimalInvariant (K : Submodule ℂ H) : Prop :=
  K ≠ ⊥ ∧ FiniteDimensional ℂ K ∧ IsInvariant c K ∧
    ∀ K' ≤ K, IsInvariant c K' → K' ≠ ⊥ → K' = K

/-- Below a nonzero closed invariant subspace there is a minimal one, when every nonzero vector is
moved by a compact self-adjoint intertwiner. -/
theorem exists_isMinimalInvariant_le {L : Submodule ℂ H} [L.HasOrthogonalProjection]
    (hL : IsInvariant c L) (hne : L ≠ ⊥)
    (hT : ∀ ξ : H, ξ ≠ 0 → ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ IsCompactOperator T ∧
      Intertwines c T ∧ ⟪ξ, T ξ⟫_ℂ ≠ 0) :
    ∃ K ≤ L, IsMinimalInvariant c K := by
  obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨T, hsa, hcpt, hint, hTξ⟩ := hT ξ hξ0
  set P := L.starProjection
  set T' := P.comp (T.comp P)
  have hsa' : IsSelfAdjoint T' := by
    simp only [T', ← ContinuousLinearMap.mul_def, IsSelfAdjoint, star_mul, hsa.star_eq, P,
      (isSelfAdjoint_starProjection L).star_eq, mul_assoc]
  have hT'0 : T' ≠ 0 := by
    intro h0
    apply hTξ
    have : ⟪ξ, T' ξ⟫_ℂ = ⟪ξ, T ξ⟫_ℂ := by
      simp only [T', P, ContinuousLinearMap.comp_apply]
      rw [← L.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hξ]
    rw [← this, h0, zero_apply, inner_zero_right]
  have hcpt' : IsCompactOperator T' := (hcpt.comp_clm P).clm_comp P
  obtain ⟨μ, hμe, hμ0⟩ : ∃ μ, End.HasEigenvalue (T' : H →ₗ[ℂ] H) μ ∧ μ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hT'0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hcpt'
      hsa'.isSymmetric).1 hno)
  have hμ : star μ = μ := hsa'.isSymmetric.conj_eigenvalue_eq_self hμe
  set K₀ := End.eigenspace (T' : H →ₗ[ℂ] H) μ with hK₀
  have hK₀L : K₀ ≤ L := fun k hk => by
    rw [hK₀, End.mem_eigenspace_iff] at hk
    have hm : μ • k ∈ L := hk ▸ L.starProjection_apply_mem _
    simpa [smul_smul, hμ0] using L.smul_mem μ⁻¹ hm
  have hex : ∃ n, ∃ K ≤ L, K ≠ ⊥ ∧ FiniteDimensional ℂ K ∧ IsInvariant c K ∧ finrank ℂ K = n :=
    ⟨_, K₀, hK₀L, hμe, ContinuousLinearMap.finite_dimensional_eigenspace hcpt' μ hμ0,
      ((hL.intertwines_starProjection).comp
        (hint.comp hL.intertwines_starProjection)).isInvariant_eigenspace hsa' hμ, rfl⟩
  classical
  obtain ⟨K, hKL, hKne, hKfin, hKinv, hKn⟩ := Nat.find_spec hex
  refine ⟨K, hKL, hKne, hKfin, hKinv, fun K' hle hinv hne' => ?_⟩
  have : FiniteDimensional ℂ K' := Submodule.finiteDimensional_of_le hle
  exact Submodule.eq_of_le_of_finrank_le hle
    (hKn ▸ Nat.find_min' hex ⟨K', hle.trans hKL, hne', this, hinv, rfl⟩)

/-- The space is the orthogonal sum of minimal invariant subspaces, when every nonzero vector is
moved by a compact self-adjoint intertwiner. -/
theorem exists_orthogonal_family
    (hT : ∀ ξ : H, ξ ≠ 0 → ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ IsCompactOperator T ∧
      Intertwines c T ∧ ⟪ξ, T ξ⟫_ℂ ≠ 0) :
    ∃ S : Set (Submodule ℂ H), (∀ K ∈ S, IsMinimalInvariant c K) ∧
      S.Pairwise (fun K K' => K ⟂ K') ∧ (sSup S).topologicalClosure = ⊤ := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set (Submodule ℂ H) |
      (∀ K ∈ S, IsMinimalInvariant c K) ∧ S.Pairwise (fun K K' => K ⟂ K')}
    fun C hC hchain => ⟨⋃₀ C,
      ⟨fun K ⟨s, hs, hK⟩ => (hC hs).1 K hK,
        (Set.pairwise_sUnion hchain.directedOn).2 fun s hs => (hC hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  refine ⟨S, hS.1.1, hS.1.2, ?_⟩
  by_contra hne
  set M := (sSup S).topologicalClosure with hM
  have : CompleteSpace M := (sSup S).isClosed_topologicalClosure.completeSpace_coe
  have hMinv : IsInvariant c M := isInvariant_closure_sSup fun K hK => (hS.1.1 K hK).2.2.1
  obtain ⟨K, hK, hmin⟩ := exists_isMinimalInvariant_le hMinv.orthogonal
    (fun h => hne (Submodule.orthogonal_eq_bot_iff.1 h)) hT
  have horth : ∀ K' ∈ S, K ⟂ K' := fun K' hK' =>
    (Submodule.isOrtho_orthogonal_left M).mono hK
      ((le_sSup hK').trans (sSup S).le_topologicalClosure)
  have hmem : K ∈ S := hS.2 (y := insert K S)
    ⟨Set.forall_mem_insert.2 ⟨hmin, hS.1.1⟩,
      hS.1.2.insert fun K' hK' _ => ⟨horth K' hK', (horth K' hK').symm⟩⟩
    (Set.subset_insert K S) (Set.mem_insert K S)
  exact hmin.1 (Submodule.isOrtho_self.1 (horth K hmem))

end Subspaces

section Schur

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A] {c : H →L⋆[ℂ] H →L[ℂ] A} {K : Submodule ℂ H} {m : ℕ}

/-- The matrices commuting with a unitary matrix are closed under adjoints. -/
theorem conjTranspose_commute_of_mem_unitary {w : Matrix (Fin m) (Fin m) A}
    (hw : w ∈ unitary (Matrix (Fin m) (Fin m) A)) {T : Matrix (Fin m) (Fin m) ℂ}
    (hT : Commute (T.map (algebraMap ℂ A)) w) : Commute (Tᴴ.map (algebraMap ℂ A)) w := by
  have h1 : Tᴴ.map (algebraMap ℂ A) = star (T.map (algebraMap ℂ A)) := by
    ext i j
    simp [Matrix.star_apply, Algebra.algebraMap_eq_smul_one]
  have h2 : Commute (star (T.map (algebraMap ℂ A))) (star w) := hT.star_star
  rw [h1]
  calc star (T.map (algebraMap ℂ A)) * w
      = w * (star w * star (T.map (algebraMap ℂ A))) * w := by
        rw [← mul_assoc w, (Unitary.mem_iff.1 hw).2, one_mul]
    _ = w * star (T.map (algebraMap ℂ A)) := by
        rw [← h2.eq, mul_assoc, mul_assoc, (Unitary.mem_iff.1 hw).1, mul_one]

variable (b : OrthonormalBasis (Fin m) ℂ K)

/-- The operator on the whole space with a given matrix on `K` and zero on its complement. -/
def opOfMatrix (T : Matrix (Fin m) (Fin m) ℂ) : H →L[ℂ] H :=
  ∑ i, ∑ j, T i j • rankOne ℂ (b i : H) (b j : H)

omit [CompleteSpace H] in
/-- The coordinates of a basis vector. -/
theorem inner_coe_basis (i j : Fin m) : ⟪(b i : H), (b j : H)⟫_ℂ = if i = j then 1 else 0 := by
  rw [← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal]

omit [CompleteSpace H] in
/-- The operator on a basis vector. -/
theorem opOfMatrix_basis (T : Matrix (Fin m) (Fin m) ℂ) (l : Fin m) :
    opOfMatrix b T (b l) = ∑ k, T k l • (b k : H) := by
  simp [opOfMatrix, sum_apply, inner_coe_basis b, ite_smul, smul_ite]

/-- The adjoint of the operator. -/
theorem star_opOfMatrix (T : Matrix (Fin m) (Fin m) ℂ) :
    star (opOfMatrix b T) = opOfMatrix b Tᴴ := by
  simp only [opOfMatrix, star_sum, star_smul, ContinuousLinearMap.star_eq_adjoint,
    adjoint_rankOne, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

omit [CompleteSpace H] in
/-- A vector of `K` in the basis. -/
theorem sum_inner_smul_coe {q : H} (hq : q ∈ K) : ∑ l, ⟪(b l : H), q⟫_ℂ • (b l : H) = q := by
  simpa using congrArg Subtype.val (b.sum_repr' ⟨q, hq⟩)

omit [CompleteSpace H] in
/-- A vector orthogonal to the basis is orthogonal to `K`. -/
theorem mem_orthogonal_of_inner_eq_zero {x : H} (hx : ∀ k, ⟪(b k : H), x⟫_ℂ = 0) : x ∈ Kᗮ :=
  fun q hq => by
    rw [← sum_inner_smul_coe b hq, sum_inner]
    simp [inner_smul_left, hx]

/-- A matrix commuting with the coefficient matrix gives an intertwiner. -/
theorem intertwines_opOfMatrix [K.HasOrthogonalProjection] (hK : IsInvariant c K)
    {T : Matrix (Fin m) (Fin m) ℂ}
    (hT : Commute (T.map (algebraMap ℂ A)) (Matrix.of fun k l => c (b k : H) (b l : H))) :
    Intertwines c (opOfMatrix b T) := by
  intro p q
  rw [← ContinuousLinearMap.star_eq_adjoint, star_opOfMatrix]
  have hcomp : ∀ x ∈ Kᗮ, ∀ T', opOfMatrix b T' x = 0 := fun x hx T' => by
    simp [opOfMatrix, sum_apply, hx _ (b _).2]
  have hrange : ∀ x T', opOfMatrix b T' x ∈ K := fun x T' => by
    simp only [opOfMatrix, sum_apply, smul_apply, rankOne_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      K.smul_mem _ (K.smul_mem _ (b i).2)
  have hbasis : ∀ i l, c (b i : H) (opOfMatrix b T (b l)) = c (opOfMatrix b Tᴴ (b i)) (b l) := by
    intro i l
    have h := congrFun (congrFun hT.eq i) l
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply] at h
    simp only [opOfMatrix_basis, map_sum, sum_apply, map_smul, map_smulₛₗ, smul_apply,
      Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
    simpa [Algebra.algebraMap_eq_smul_one] using h.symm
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := K.exists_add_mem_mem_orthogonal p
  obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := K.exists_add_mem_mem_orthogonal q
  simp only [map_add, add_apply, hcomp _ hp₂, hcomp _ hq₂, add_zero,
    (hK _ (hrange q₁ T) p₂ hp₂).2, (hK _ (hrange p₁ Tᴴ) q₂ hq₂).1]
  rw [← sum_inner_smul_coe b hp₁, ← sum_inner_smul_coe b hq₁]
  simp only [map_sum, map_smul, map_smulₛₗ, sum_apply, smul_apply, hbasis]

/-- Only scalars commute with the coefficient matrix of a minimal invariant subspace. -/
theorem exists_eq_smul_one_of_commute (hK : IsMinimalInvariant c K)
    (hw : Matrix.of (fun k l => c (b k : H) (b l : H)) ∈ unitary (Matrix (Fin m) (Fin m) A))
    {T : Matrix (Fin m) (Fin m) ℂ}
    (hT : Commute (T.map (algebraMap ℂ A)) (Matrix.of fun k l => c (b k : H) (b l : H))) :
    ∃ a : ℂ, T = a • 1 := by
  obtain ⟨hne, hfin, hinv, hminK⟩ := hK
  have : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (eq_bot_iff.2 fun x hx => by rw [← sum_inner_smul_coe b hx]; simp)
  set w := Matrix.of fun k l => c (b k : H) (b l : H)
  set f := Algebra.ofId ℂ A |>.mapMatrix (m := Fin m)
  have hf : ∀ X : Matrix (Fin m) (Fin m) ℂ, X.map (algebraMap ℂ A) = f X := fun X => rfl
  have herm : ∀ S : Matrix (Fin m) (Fin m) ℂ, Sᴴ = S → Commute (f S) w → ∃ a : ℂ, S = a • 1 := by
    intro S hS hSw
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' S)
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    set k : H := ∑ l, u l • (b l : H)
    have hk0 : k ≠ 0 := fun h0 => hu.2 (funext fun i => by
      simpa [k, inner_sum, inner_smul_right, inner_coe_basis b] using
        congrArg (fun z => ⟪(b i : H), z⟫_ℂ) h0)
    have hop : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (ν : ℂ), X *ᵥ u = ν • u →
        opOfMatrix b X k = ν • k := fun X ν hX => by
      simp only [k, map_sum, map_smul, opOfMatrix_basis, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hX i
    have hSu : S *ᵥ u = μ • u := by simpa using hu.apply_eq_smul
    have hμr : star μ = μ := by
      have hsym : (opOfMatrix b S : H →ₗ[ℂ] H).IsSymmetric :=
        IsSelfAdjoint.isSymmetric (by rw [IsSelfAdjoint, star_opOfMatrix, hS])
      exact hsym.conj_eigenvalue_eq_self
        (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (hop S μ hSu), hk0⟩)
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℂ, star r = r ∧ μ + r ≠ 0 := by
      rcases eq_or_ne μ 0 with h | h
      · exact ⟨1, star_one ℂ, by simp [h]⟩
      · exact ⟨0, star_zero ℂ, by simpa using h⟩
    set S' := S + r • (1 : Matrix (Fin m) (Fin m) ℂ) with hS'
    have hS'h : S'ᴴ = S' := by
      rw [hS', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hS,
        hr]
    have hS'w : Commute (f S') w := by
      rw [hS', map_add, map_smul, map_one]
      exact hSw.add_left ((Commute.one_left w).smul_left r)
    have hk : opOfMatrix b S' k = (μ + r) • k := hop S' _ (by
      rw [hS', Matrix.add_mulVec, hSu, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul])
    set K' := End.eigenspace (opOfMatrix b S' : H →ₗ[ℂ] H) (μ + r)
    have hle : K' ≤ K := fun x hx => by
      rw [End.mem_eigenspace_iff] at hx
      have hm : (μ + r) • x ∈ K := by
        rw [← hx]
        simp only [ContinuousLinearMap.coe_coe, opOfMatrix, sum_apply, smul_apply, rankOne_apply]
        exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          K.smul_mem _ (K.smul_mem _ (b i).2)
      simpa [smul_smul, hr'] using K.smul_mem (μ + r)⁻¹ hm
    have hKK : K' = K := hminK K' hle
      ((intertwines_opOfMatrix b hinv (by rwa [hf])).isInvariant_eigenspace
        (by rw [IsSelfAdjoint, star_opOfMatrix, hS'h]) (by rw [star_add, hμr, hr]))
      fun h => hk0 ((Submodule.mem_bot ℂ).1 (h ▸ (End.mem_eigenspace_iff.2 hk : k ∈ K')))
    refine ⟨μ, ?_⟩
    ext i l
    have hl : (b l : H) ∈ K' := hKK.ge (b l).2
    rw [End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, opOfMatrix_basis] at hl
    have h := congrArg (fun z => ⟪(b i : H), z⟫_ℂ) hl
    simp only [inner_sum, inner_smul_right, inner_coe_basis b, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simp only [hS', Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at h
    by_cases hil : i = l <;> simp_all [Matrix.smul_apply]
  have hT' : Commute (f Tᴴ) w := by
    simpa [hf] using conjTranspose_commute_of_mem_unitary hw hT
  obtain ⟨a, ha⟩ := herm (T + Tᴴ) (by simp [add_comm]) (by
    rw [map_add]; exact Commute.add_left (by simpa [hf] using hT) hT')
  obtain ⟨a', ha'⟩ := herm (Complex.I • (T - Tᴴ)) (by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, smul_sub]
    abel) (by
    rw [map_smul, map_sub]
    exact (Commute.sub_left (by simpa [hf] using hT) hT').smul_left _)
  refine ⟨(a - Complex.I * a') / 2, ?_⟩
  have h : (2 : ℂ) • T = (a - Complex.I * a') • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    calc (2 : ℂ) • T = (T + Tᴴ) - Complex.I • (Complex.I • (T - Tᴴ)) := by
          rw [smul_smul, Complex.I_mul_I, two_smul, neg_one_smul]; abel
      _ = _ := by rw [ha, ha', smul_smul, sub_smul]
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul]
  simp

end Schur

end QuantumCorep

end
