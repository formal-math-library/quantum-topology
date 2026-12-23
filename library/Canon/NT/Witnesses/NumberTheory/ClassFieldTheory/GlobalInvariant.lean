import Canon.NumberTheory.ClassFieldTheory.GlobalInvariant
import Canon.NumberTheory.ClassFieldTheory.GlobalInvariant.Sanity
import Mathlib.Algebra.Quaternion
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

noncomputable section

open NumberField NumberField.InfinitePlace Quaternion

namespace NT.Witnesses.NumberTheory.ClassFieldTheory.GlobalInvariant

section Quaternion

variable {F : Type} [Field F] (σ : F ≃+* ℝ)

include σ in
/-- Over a field isomorphic to `ℝ`, the quaternion norm of a non-zero quaternion is non-zero. -/
theorem normSq_ne_zero {a : ℍ[F]} (ha : a ≠ 0) : normSq a ≠ 0 := by
  intro h
  rw [normSq_def'] at h
  have h' := congrArg σ h
  simp only [map_add, map_pow, map_zero] at h'
  have s1 := sq_nonneg (σ a.re)
  have s2 := sq_nonneg (σ a.imI)
  have s3 := sq_nonneg (σ a.imJ)
  have s4 := sq_nonneg (σ a.imK)
  have h1 : σ a.re ^ 2 = 0 := by linarith
  have h2 : σ a.imI ^ 2 = 0 := by linarith
  have h3 : σ a.imJ ^ 2 = 0 := by linarith
  have h4 : σ a.imK ^ 2 = 0 := by linarith
  simp only [pow_eq_zero_iff two_ne_zero, map_eq_zero_iff σ σ.injective] at h1 h2 h3 h4
  exact ha (QuaternionAlgebra.ext h1 h2 h3 h4)

include σ in
/-- Over a field isomorphic to `ℝ`, every non-zero quaternion is a unit. -/
theorem isUnit_or_eq_zero (a : ℍ[F]) : IsUnit a ∨ a = 0 := by
  by_cases ha : a = 0
  · exact Or.inr ha
  have hn := normSq_ne_zero σ ha
  refine Or.inl ⟨⟨a, ((normSq a)⁻¹ : F) • star a, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, self_mul_star, ← coe_mul_eq_smul, ← coe_mul,
      inv_mul_cancel₀ hn, coe_one]
  · rw [Algebra.smul_mul_assoc, star_mul_self, ← coe_mul_eq_smul, ← coe_mul,
      inv_mul_cancel₀ hn, coe_one]

include σ in
/-- Over a field isomorphic to `ℝ`, the quaternions form a simple ring (a division ring). -/
theorem isSimpleRing : IsSimpleRing ℍ[F] :=
  @DivisionRing.isSimpleRing _ (DivisionRing.ofIsUnitOrEqZero (isUnit_or_eq_zero σ))

include σ in
/-- Over a field isomorphic to `ℝ`, the centre of the quaternions is `F`. -/
theorem isCentral : Algebra.IsCentral F ℍ[F] where
  out z hz := by
    rw [Subalgebra.mem_center_iff] at hz
    have h2 : (2 : F) ≠ 0 := fun h => by
      have := congrArg σ h
      rw [map_ofNat, map_zero] at this
      norm_num at this
    have hi := hz ⟨0, 1, 0, 0⟩
    have hj := hz ⟨0, 0, 1, 0⟩
    have hi3 := congrArg QuaternionAlgebra.imJ hi
    have hi4 := congrArg QuaternionAlgebra.imK hi
    have hj4 := congrArg QuaternionAlgebra.imK hj
    erw [Quaternion.imJ_mul, Quaternion.imJ_mul] at hi3
    erw [Quaternion.imK_mul, Quaternion.imK_mul] at hi4 hj4
    have eK : (2 : F) * z.imK = 0 := by linear_combination -hi3
    have eJ : (2 : F) * z.imJ = 0 := by linear_combination hi4
    have eI : (2 : F) * z.imI = 0 := by linear_combination -hj4
    rw [Algebra.mem_bot]
    refine ⟨z.re, QuaternionAlgebra.ext rfl ?_ ?_ ?_⟩
    · exact ((mul_eq_zero.1 eI).resolve_left h2).symm
    · exact ((mul_eq_zero.1 eJ).resolve_left h2).symm
    · exact ((mul_eq_zero.1 eK).resolve_left h2).symm

end Quaternion

section Split

variable {F : Type} [Field F]

/-- A division algebra `D` over `F` that is strictly larger than `F` (some `q ∉ F`) is not
Brauer-trivial: there is no `F`-algebra isomorphism `M_n(D) ≅ M_m(F)` with `m ≠ 0`. The corner
`f M_n(D) f` of the idempotent `f` corresponding to `E₀₀` would be `F · f`, forcing `D = F`. -/
theorem not_matrix_algEquiv {D : Type} [Ring D] [Algebra F D] (hD : ∀ a : D, IsUnit a ∨ a = 0)
    (q : D) (hq : q ∉ Set.range (algebraMap F D)) {n m : ℕ} (hm : m ≠ 0)
    (e : Matrix (Fin n) (Fin n) D ≃ₐ[F] Matrix (Fin m) (Fin m) F) : False := by
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let E : Matrix (Fin m) (Fin m) F := Matrix.single i0 i0 1
  let f := e.symm E
  have hcorner (y : Matrix (Fin n) (Fin n) D) : f * y * f = e y i0 i0 • f := by
    apply e.injective
    rw [map_mul, map_mul, map_smul, e.apply_symm_apply, Matrix.single_mul_mul_single,
      one_mul, mul_one]
    simp only [E, Matrix.smul_single, smul_eq_mul, mul_one]
  have hf : f ≠ 0 := fun h => by
    have h1 : E = 0 := by rw [← e.apply_symm_apply E]; exact (congrArg e h).trans (map_zero e)
    have := congrFun (congrFun h1 i0) i0
    simp [E] at this
  obtain ⟨i, j, hij⟩ : ∃ i j, f i j ≠ 0 := by
    by_contra h
    exact hf (Matrix.ext fun i j => not_not.1 fun hij => h ⟨i, j, hij⟩)
  obtain ⟨u, hu⟩ := (hD (f i j)).resolve_right hij
  have hentry (r : D) : (f * Matrix.single j i r * f) i j = f i j * r * f i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.mul_single_apply_same]
    · intro l _ hl
      rw [Matrix.mul_single_apply_of_ne (hbj := hl), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have key (r : D) : f i j * r = algebraMap F D (e (Matrix.single j i r) i0 i0) := by
    have h := congrFun (congrFun (hcorner (Matrix.single j i r)) i) j
    rw [hentry, Matrix.smul_apply, Algebra.smul_def] at h
    rw [← hu] at h ⊢
    exact (Units.mul_left_inj u).1 h
  have h1 := key 1
  rw [mul_one] at h1
  have hc : e (Matrix.single j i 1) i0 i0 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact hij h1
  apply hq
  refine ⟨(e (Matrix.single j i 1) i0 i0)⁻¹ * e (Matrix.single j i q) i0 i0, ?_⟩
  rw [map_mul, ← key q]
  generalize e (Matrix.single j i 1) i0 i0 = c at hc h1 ⊢
  rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

end Split

section Models

/-- Every infinite place of `ℚ` is real. -/
theorem isReal_rat (w : InfinitePlace ℚ) : w.IsReal :=
  Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace

/-- The ring isomorphism `ℚ_w ≅ ℝ` at the (real) infinite place `w` of `ℚ`. -/
def completionEquivReal (w : InfinitePlace ℚ) : w.Completion ≃+* ℝ :=
  Completion.ringEquivRealOfIsReal (isReal_rat w)

/-- Hamilton's quaternions `ℍ = (-1, -1)` over `ℚ_w ≅ ℝ`, as a central simple algebra. -/
def hamiltonCSA (w : InfinitePlace ℚ) : CSA.{0, 0} w.Completion :=
  haveI := isCentral (completionEquivReal w)
  haveI := isSimpleRing (completionEquivReal w)
  ⟨AlgCat.of w.Completion ℍ[w.Completion]⟩

/-- The class `[ℍ] ∈ Br(ℚ_w) ≅ Br(ℝ)`. -/
def hamiltonClass (w : InfinitePlace ℚ) : BrauerGroup.{0, 0} w.Completion :=
  Quotient.mk _ (hamiltonCSA w)

/-- `[ℍ]` is not the trivial class `[ℚ_w]` of `Br(ℚ_w)`. -/
theorem hamiltonClass_ne_one (w : InfinitePlace ℚ) :
    hamiltonClass w ≠ Quotient.mk _ ⟨AlgCat.of w.Completion w.Completion⟩ := by
  intro h
  obtain ⟨n, m, -, hm, ⟨e⟩⟩ := Quotient.exact h
  refine not_matrix_algEquiv (D := ℍ[w.Completion])
    (isUnit_or_eq_zero (completionEquivReal w)) ⟨0, 1, 0, 0⟩ ?_ hm e
  rintro ⟨c, hc⟩
  have := congrArg QuaternionAlgebra.imI hc
  erw [Quaternion.algebraMap_def, Quaternion.imI_coe] at this
  exact zero_ne_one this

/-- The element of `⊕_v Br(ℚ_v)` with Hamilton's quaternions `[ℍ]` at the real place and the
trivial class at every prime `p`. (The class of the rational quaternions `(-1, -1)_ℚ` has in
addition `[ℍ ⊗ ℚ₂]` at `p = 2`; this family is its real component alone.)
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
def hamiltonFamily : LocalBrauerFamily ℚ :=
  GlobalInvariantSanity.infiniteSingle Rat.infinitePlace (hamiltonClass _)

/-- `Σ` of `hamiltonFamily` is `inv_∞ [ℍ] = 1/2`. -/
theorem sumInvariants_hamiltonFamily :
    hamiltonFamily.sumInvariants = QuotientAddGroup.mk (2⁻¹ : ℚ) := by
  rw [hamiltonFamily, GlobalInvariantSanity.sumInvariants_infiniteSingle]
  exact GlobalInvariantSanity.archimedeanInvariant_of_ne _ (hamiltonClass_ne_one _)

/-- `1/2 ≠ 0` in `ℚ/ℤ`: `hamiltonFamily` is not the zero element of `⊕_v Br(ℚ_v)`. -/
theorem sumInvariants_hamiltonFamily_ne_zero : hamiltonFamily.sumInvariants ≠ 0 := by
  rw [sumInvariants_hamiltonFamily]
  intro h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  have h2 : ((k * 2 : ℤ) : ℚ) = 1 := by push_cast; rw [hk]; norm_num
  have h3 : k * 2 = 1 := by exact_mod_cast h2
  omega

/-- The global invariant map of `ℚ` on `H = ℚ/ℤ` (the target of `inv_ℚ : H²(ℚ^al/ℚ) ≃ ℚ/ℤ`) with
`loc = Σ`: `inv_ℚ` is the identity of `ℚ/ℤ`.
Catalogue: nt-con-global-invariant-map. -/
def globalInvariantMapRat :
    GlobalInvariantMap ℚ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) LocalBrauerFamily.sumInvariants :=
  ⟨AddEquiv.refl _, fun _ => rfl⟩

/-- `inv_ℚ` sends the class of `hamiltonFamily` to `1/2`. -/
theorem globalInvariantMapRat_hamiltonFamily :
    globalInvariantMapRat.toAddEquiv hamiltonFamily.sumInvariants =
      QuotientAddGroup.mk (2⁻¹ : ℚ) := by
  rw [globalInvariantMapRat.map_loc, sumInvariants_hamiltonFamily]

end Models

end NT.Witnesses.NumberTheory.ClassFieldTheory.GlobalInvariant

