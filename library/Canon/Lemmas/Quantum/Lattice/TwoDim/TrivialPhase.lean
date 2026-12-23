/-
The ground state of the trivial interaction.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.OnSiteGroundState
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut
import Canon.Lemmas.Quantum.Lattice.ProductState

/-!
# The trivial phase

A ground state of an on-site interaction whose term has a simple lowest eigenvalue is the product
of the eigenvector over all sites: it is pure and a product over every set of sites.

## Main results

* `Quantum.Lattice.IsGroundState.isPureState_and_product`: purity and the product property.
* `Matrix.IsHermitian.exists_diagonal_lowest_zero`: the term with its lowest eigenvalue first.
* `Matrix.IsHermitian.exists_forall_eigenvalues_lt`: a simple least eigenvalue is below the others.
-/

open Filter Topology Matrix ComplexOrder
open scoped InnerProductSpace

/-- A Hermitian matrix with one eigenvalue below all others is diagonal in a basis that has this
eigenvalue first. -/
theorem Matrix.IsHermitian.exists_diagonal_lowest_zero {n : ℕ} [NeZero n]
    {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) {i : Fin n}
    (hi : ∀ j, j ≠ i → hh.eigenvalues i < hh.eigenvalues j) :
    ∃ (w : Matrix.unitaryGroup (Fin n) ℂ) (e : Fin n → ℝ), (∀ k, k ≠ 0 → e 0 < e k) ∧
      h = (w : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun k => (e k : ℂ)) *
        star (w : Matrix (Fin n) (Fin n) ℂ) := by
  set π := Equiv.swap (0 : Fin n) i
  set U : Matrix (Fin n) (Fin n) ℂ := (hh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set W := U.submatrix id π
  have hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    show (U.submatrix id π)ᴴ * U.submatrix id π = 1
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      show Uᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.1 hh.eigenvectorUnitary.2,
      Matrix.submatrix_one_equiv]
  refine ⟨⟨W, hW⟩, fun k => hh.eigenvalues (π k), fun k hk => ?_, ?_⟩
  · simp only [π, Equiv.swap_apply_left]
    exact hi _ fun h' => hk ((Equiv.swap (0 : Fin n) i).injective
      (h'.trans (Equiv.swap_apply_left _ _).symm))
  · conv_lhs => rw [hh.spectral_theorem, Unitary.conjStarAlgAut_apply]
    show _ = U.submatrix id π * _ * (U.submatrix id π)ᴴ
    rw [Matrix.conjTranspose_submatrix,
      show Matrix.diagonal (fun k => (hh.eigenvalues (π k) : ℂ)) =
        (Matrix.diagonal fun k => (hh.eigenvalues k : ℂ)).submatrix π π by
        rw [Matrix.submatrix_diagonal_equiv]; rfl,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rfl

/-- A Hermitian matrix whose least eigenvalue has a one-dimensional eigenspace has one of its
eigenvalues below all others. -/
theorem Matrix.IsHermitian.exists_forall_eigenvalues_lt {n : ℕ} {h : Matrix (Fin n) (Fin n) ℂ}
    (hh : h.IsHermitian) {e : ℝ}
    (he : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h) (μ : ℂ)} e)
    (h1 : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h) (e : ℂ)) = 1) :
    ∃ i, ∀ j, j ≠ i → hh.eigenvalues i < hh.eigenvalues j := by
  set b := hh.eigenvectorBasis
  let v : Fin n → Fin n → ℂ := fun j => ⇑(b j)
  have hv : ∀ j, v j ∈ Module.End.eigenspace (Matrix.toLin' h) (hh.eigenvalues j : ℂ) := fun j => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hh.mulVec_eigenvectorBasis j]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have hne : ∀ j, v j ≠ 0 := fun j hj =>
    b.orthonormal.ne_zero j (PiLp.ext fun k => congrFun hj k)
  obtain ⟨i, rfl⟩ : ∃ i, hh.eigenvalues i = e := by
    have hs := he.1.mem_spectrum
    rw [Matrix.spectrum_toLin', hh.spectrum_eq_image_range] at hs
    obtain ⟨x, ⟨i, rfl⟩, hx⟩ := hs
    exact ⟨i, Complex.ofReal_injective hx⟩
  refine ⟨i, fun j hj => lt_of_le_of_ne (he.2 (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨hv j, hne j⟩)) fun heq => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v i, hv i⟩ :
    Module.End.eigenspace (Matrix.toLin' h) (hh.eigenvalues i : ℂ))
    fun hz => hne i (congrArg Subtype.val hz)).1 h1 ⟨v j, by rw [heq]; exact hv j⟩
  have hc' : b j = c • b i := PiLp.ext fun k => (congrFun (congrArg Subtype.val hc) k).symm
  have h0 : ⟪b i, b j⟫_ℂ = 0 := b.orthonormal.2 (Ne.symm hj)
  rw [hc', inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h0
  refine b.orthonormal.ne_zero j ?_
  rw [hc', show c = 0 by simpa using h0, zero_smul]

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- An operator of one site as one of its volume. -/
noncomputable def singleSiteOp (x : V) (M : Matrix (Fin n) (Fin n) ℂ) :
    VolumeOp (fun _ : V => n) {x} :=
  productOp fun _ => M

theorem opMatrix_singleSiteOp (x : V) (M : Matrix (Fin n) (Fin n) ℂ)
    (a b : ({x} : Finset V) → Fin n) :
    opMatrix (singleSiteOp x M) a b = M (a default) (b default) := by
  rw [singleSiteOp, opMatrix_productOp, Fintype.prod_unique]

theorem singleSiteOp_mul (x : V) (M N : Matrix (Fin n) (Fin n) ℂ) :
    singleSiteOp x M * singleSiteOp x N = singleSiteOp x (M * N) :=
  productOp_mul _ _

theorem star_singleSiteOp (x : V) (M : Matrix (Fin n) (Fin n) ℂ) :
    star (singleSiteOp x M) = singleSiteOp x (star M) :=
  star_productOp _

theorem singleSiteOp_one (x : V) : singleSiteOp x (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  productOp_one

theorem singleSiteOp_smul (x : V) (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    singleSiteOp x (c • M) = c • singleSiteOp x M := by
  apply opMatrix_injective
  ext a b
  simp only [opMatrix, map_smul, Matrix.smul_apply]
  exact (opMatrix_singleSiteOp x _ a b).trans
    (by rw [Matrix.smul_apply]; exact congrArg (c • ·) (opMatrix_singleSiteOp x M a b).symm)

theorem singleSiteOp_sub (x : V) (M N : Matrix (Fin n) (Fin n) ℂ) :
    singleSiteOp x (M - N) = singleSiteOp x M - singleSiteOp x N := by
  apply opMatrix_injective
  ext a b
  simp only [opMatrix, map_sub, Matrix.sub_apply]
  exact (opMatrix_singleSiteOp x _ a b).trans (by
    rw [Matrix.sub_apply]
    exact congrArg₂ (· - ·) (opMatrix_singleSiteOp x M a b).symm (opMatrix_singleSiteOp x N a b).symm)

theorem singleSiteOp_sum (x : V) {κ : Type*} (s : Finset κ) (M : κ → Matrix (Fin n) (Fin n) ℂ) :
    singleSiteOp x (∑ k ∈ s, M k) = ∑ k ∈ s, singleSiteOp x (M k) := by
  apply opMatrix_injective
  ext a b
  simp only [opMatrix, map_sum, Matrix.sum_apply]
  exact (opMatrix_singleSiteOp x _ a b).trans (by
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (opMatrix_singleSiteOp x (M k) a b).symm)

variable [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- **The ground state of the trivial phase is a pure product state.** -/
theorem IsGroundState.isPureState_and_product {Φ : ∀ X : Finset V, VolumeOp (fun _ => n) X}
    {ω : A →ₗ[ℂ] ℂ} (hω : IsGroundState ι Φ ω) (h0 : ∀ X : Finset V, 2 ≤ X.card → Φ X = 0)
    (w : Matrix.unitaryGroup (Fin n) ℂ) (e : Fin n → ℝ) (he : ∀ k, k ≠ 0 → e 0 < e k)
    (hterm : ∀ x, Φ {x} = singleSiteOp x ((w : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun k => (e k : ℂ)) * star (w : Matrix (Fin n) (Fin n) ℂ))) :
    CStarAlgebra.IsPureState ω ∧ ∀ Γ : Set V, ∀ a ∈ hω.isQuasiLocalAlgebra.regionAlgebra Γ,
      ∀ b ∈ hω.isQuasiLocalAlgebra.regionAlgebra Γᶜ, ω (a * b) = ω a * ω b := by
  classical
  have hι := hω.isQuasiLocalAlgebra
  let R : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) w : _ →⋆ₐ[ℂ] _)
  have hR : ∀ M, R M = (w : Matrix (Fin n) (Fin n) ℂ) * M * star (w : Matrix (Fin n) (Fin n) ℂ) :=
    fun M => Unitary.conjStarAlgAut_apply (S := ℂ) w M
  have hsingle : ∀ i j k l : Fin n, (Matrix.single i j (1 : ℂ)) * Matrix.single k l 1 =
      if j = k then Matrix.single i l 1 else 0 := fun i j k l => by
    split_ifs with h
    · subst h; simp
    · simp [h]
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, k ≠ 0 → δ ≤ e k - e 0 := by
    rcases (Finset.univ.filter fun k : Fin n => k ≠ 0).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun k hk => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
        (h ▸ Finset.notMem_empty k)⟩
    · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun k => e k - e 0) h
      exact ⟨_, sub_pos.2 (he m (Finset.mem_filter.1 hm).2), fun k hk =>
        hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)⟩
  -- the value one at each site
  have hsite : ∀ x, ω (ι {x} (singleSiteOp x (R (Matrix.single 0 0 1)))) = 1 := fun x => by
    refine hω.apply_site_eq_one h0 (E := e 0) hδ (Finset.univ.filter fun k : Fin n => k ≠ 0)
      (fun k => singleSiteOp x (R (Matrix.single 0 k 1))) (fun k _ => ?_) ?_ ?_ ?_
    · rw [hterm, ← hR, singleSiteOp_mul, ← map_mul, ← singleSiteOp_smul, ← map_smul]
      congr 2
      ext i j
      simp [Matrix.diagonal_mul, Matrix.single_apply]
      aesop
    · have hstar : ∀ k, star (Matrix.single (0 : Fin n) k (1 : ℂ)) = Matrix.single k 0 1 :=
        fun k => by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
      simp only [star_singleSiteOp, singleSiteOp_mul, ← map_star, ← map_mul, hstar, hsingle,
        if_true]
      rw [← singleSiteOp_sum, ← map_sum, ← singleSiteOp_one x, ← singleSiteOp_sub]
      refine congrArg (singleSiteOp x) ((congrArg R ?_).trans ((map_sub R _ _).trans
        (congrArg (fun z => z - R (Matrix.single 0 0 1)) (map_one R))))
      ext i j
      rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · subst hi; simp [Finset.filter_ne', Matrix.single_apply]
        · simp [hi, Matrix.single_apply, Ne.symm hi, Finset.filter_ne']
      · simp only [if_neg hij, Matrix.single_apply]
        rw [Finset.sum_eq_zero fun k _ => if_neg fun h => hij (h.1.symm.trans h.2),
          if_neg fun h => hij (h.1.symm.trans h.2), sub_zero]
    · rw [hterm, ← hR, singleSiteOp_mul, ← map_mul, ← singleSiteOp_smul, ← map_smul]
      congr 2
      ext i j
      simp [Matrix.mul_diagonal, Matrix.single_apply]
      aesop
    · refine ⟨singleSiteOp x (R (Matrix.diagonal fun k => ((Real.sqrt
          (if k = 0 then 0 else e k - e 0 - δ) : ℝ) : ℂ))), ?_⟩
      rw [star_singleSiteOp, singleSiteOp_mul, ← map_star, ← map_mul, hterm, ← hR,
        ← singleSiteOp_one x, ← singleSiteOp_smul, ← singleSiteOp_sub, ← singleSiteOp_sub,
        ← singleSiteOp_smul, ← singleSiteOp_sub, ← map_one R, ← map_smul, ← map_sub, ← map_sub,
        ← map_smul, ← map_sub]
      congr 2
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi, Ne.symm hi, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (show 0 ≤ e i - e 0 - δ by linarith [hδe i hi])]
      · simp [hij, Matrix.single_apply]
        aesop
  -- rotate to the vacuum
  obtain ⟨τ, hτ⟩ := hι.exists_siteAut fun _ => w
  let ω' : A →ₗ[ℂ] ℂ := ω.comp τ.toAlgEquiv.toLinearMap
  have hω' : CStarAlgebra.IsState ω' := ⟨fun a => by
      show 0 ≤ ω (τ (star a * a))
      rw [map_mul, map_star]
      exact hω.isState.apply_star_mul_self_nonneg _, by
      show ω (τ 1) = 1
      rw [map_one, hω.isState.apply_one]⟩
  have hproj : ∀ X : Finset V, ω (ι X (productOp fun _ : X => R (Matrix.single 0 0 1))) = 1 := by
    intro X
    induction X using Finset.induction with
    | empty =>
      rw [show (productOp fun _ : (∅ : Finset V) => R (Matrix.single 0 0 1)) =
        (1 : VolumeOp (fun _ : V => n) ∅) by
          rw [← productOp_one]
          exact congrArg productOp (funext fun y => absurd y.2 (Finset.notMem_empty _))]
      rw [map_one, hω.isState.apply_one]
    | insert x X hx ih =>
      have hp : IsStarProjection (singleSiteOp x (R (Matrix.single 0 0 1))) := by
        refine ⟨?_, ?_⟩
        · rw [IsIdempotentElem, singleSiteOp_mul, ← map_mul]
          simp
        · rw [IsSelfAdjoint, star_singleSiteOp, ← map_star]
          simp [Matrix.star_eq_conjTranspose]
      rw [productOp_eq_mul (d := fun _ : V => n)
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x X))
        (Finset.subset_insert x X) (Finset.disjoint_singleton_left.2 hx)
        (by rw [Finset.insert_eq]), map_mul, hι.apply_includeOp, hι.apply_includeOp]
      exact ((hω.isState.apply_compress (hp.map (ι {x})) (hsite x) _).1).trans ih
  have hvac : IsVacuum ι ω' := ⟨hω', fun X => by
    show ω (τ (ι X (vacuumProj n X))) = 1
    rw [hτ, vacuumProj, star_productOp, productOp_mul, productOp_mul]
    simp only [← hR]
    exact hproj X⟩
  have hback : ∀ a, ω a = ω' (τ.symm a) := fun a => by
    show ω a = ω (τ (τ.symm a))
    rw [StarAlgEquiv.apply_symm_apply]
  refine ⟨?_, fun Γ a ha b hb => ?_⟩
  · obtain ⟨-, hext⟩ := hvac.isPureState hι
    refine ⟨hω.isState, fun φ hφ ψ hψ ⟨s, t, hs, ht, hst, heq⟩ => ?_⟩
    have hcomp : ∀ χ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState χ →
        CStarAlgebra.IsState (χ.comp τ.toAlgEquiv.toLinearMap) := fun χ hχ => ⟨fun a => by
      show 0 ≤ χ (τ (star a * a))
      rw [map_mul, map_star]
      exact hχ.apply_star_mul_self_nonneg _, by
      show χ (τ 1) = 1
      rw [map_one, hχ.apply_one]⟩
    have h := hext (hcomp φ hφ) (hcomp ψ hψ) ⟨s, t, hs, ht, hst, by
      refine LinearMap.ext fun a => ?_
      exact LinearMap.congr_fun heq (τ a)⟩
    refine LinearMap.ext fun a => ?_
    have h' : φ (τ (τ.symm a)) = ω' (τ.symm a) := LinearMap.congr_fun h (τ.symm a)
    rw [hback, ← h', StarAlgEquiv.apply_symm_apply]
  · have hm : ∀ (Γ : Set V) c, c ∈ hι.regionAlgebra Γ → τ.symm c ∈ hι.regionAlgebra Γ :=
      fun Γ c hc => hι.map_mem_regionAlgebra (τ.symm : A →⋆ₐ[ℂ] A) (fun X hX d => by
        set P := productOp (d := fun _ : V => n) fun _ : X => (w : Matrix (Fin n) (Fin n) ℂ)
        have hP : P * star P = 1 := by
          rw [star_productOp, productOp_mul]
          simp only [Matrix.mem_unitaryGroup_iff.1 w.2, productOp_one]
        have he : τ (ι X (star P * d * P)) = ι X d := by
          rw [hτ, show P * (star P * d * P) * star P = P * star P * d * (P * star P) by
            simp only [mul_assoc], hP, one_mul, mul_one]
        show τ.symm (ι X d) ∈ _
        rw [← he, StarAlgEquiv.symm_apply_apply]
        exact hι.apply_mem_regionAlgebra hX _) hc
    rw [hback, map_mul, hvac.apply_mul_region hι (hm Γ a ha) (hm Γᶜ b hb), ← hback, ← hback]

end Quantum.Lattice
