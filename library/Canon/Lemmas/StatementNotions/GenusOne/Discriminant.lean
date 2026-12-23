/-
The discriminant of a reductive group.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.NormalForm
import Canon.Lemmas.StatementNotions.GenusOne.RegularNormaliser
import Canon.Lemmas.StatementNotions.GenusOne.TorusEigenvalues

/-!
# The discriminant of a reductive group

Let `r` be the dimension of a maximal torus `T` of a connected reductive group `G`.  The coefficient
of degree `r` of the characteristic polynomial of the adjoint action, expanded at one, is a class
function `D` on `G`.  It is not zero at `x` only if the multiplicity of the eigenvalue one of `Ad x`
is at most `r`.  For a point of `T` this says that no root has the value one there.  In general the
semisimple part of `x` is conjugate to a point `τ` of `T`, which then fixes the tangent vectors of
`T` only.  So the unipotent part, which commutes with `τ`, fixes these too, and it is in `T`.

## Main results

* `StatementNotions.GenusOne.exists_discriminant`: `D` is not zero at the regular points of `T`, and
  where it is not zero, a point is conjugate to one of `T`.
* `StatementNotions.GenusOne.isNilpotent_adjoint_sub_one`: the adjoint action of a unipotent point.
-/

noncomputable section

open AffineGroup Module Polynomial StatementNotions.CommutingPairs SatakeCategory
open HopfAlgebra hiding Points
open scoped TensorProduct

namespace StatementNotions.GenusOne

section LinearAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The multiplicity of the eigenvalue one is bounded by the degree of every term of the
characteristic polynomial at one. -/
theorem finrank_maxGenEigenspace_le {A : Module.End K V} {r : ℕ}
    (h : (taylor 1 A.charpoly).coeff r ≠ 0) : finrank K (A.maxGenEigenspace 1) ≤ r := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, rootMultiplicity_eq_natTrailingDegree]
  exact natTrailingDegree_le_of_ne_zero h

/-- The term of the characteristic polynomial at one whose degree is the multiplicity of the
eigenvalue one. -/
theorem coeff_taylor_charpoly_ne_zero (A : Module.End K V) :
    (taylor 1 A.charpoly).coeff (finrank K (A.maxGenEigenspace 1)) ≠ 0 := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, rootMultiplicity_eq_natTrailingDegree]
  exact trailingCoeff_nonzero_iff_nonzero.2 (mt (taylor_eq_zero 1 _).1 A.charpoly_monic.ne_zero)

end LinearAlgebra

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]

omit [Algebra.FiniteType ℂ H] in
/-- The characteristic polynomial of the action of a point. -/
theorem map_charpoly_coeffMatrix (M : FDComod ℂ H) (x : H →ₐ[ℂ] ℂ) :
    (coeffMatrix M).charpoly.map (x : H →+* ℂ) =
      LinearMap.charpoly (FDComod.act x.toLinearMap M) := by
  let b := finBasis ℂ M
  rw [← Matrix.charpoly_map, ← LinearMap.charpoly_toMatrix _ b]
  congr 1
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← Basis.coord_apply, FDComod.apply_act]
  rfl

/-- The terms of the characteristic polynomial of the adjoint action at one. -/
theorem apply_taylor_charpoly (x : Points ℂ H ℂ) (r : ℕ) :
    x.hom ((taylor 1 (coeffMatrix (adjointComodule ℂ H)).charpoly).coeff r) =
      (taylor 1 (LinearMap.charpoly (PointDerivation.adjoint (k := ℂ) x.hom))).coeff r := by
  have h := map_charpoly_coeffMatrix (adjointComodule ℂ H) x.hom
  rw [show FDComod.act x.hom.toLinearMap (adjointComodule ℂ H) = PointDerivation.adjoint x.hom from
    LinearMap.ext fun η => convAction_adjointComodule_point x.hom η] at h
  refine Eq.trans ?_ (congrArg (fun p => (taylor 1 p).coeff r) h)
  rw [← map_one (x.hom : H →+* ℂ), ← map_taylor, coeff_map]
  rfl

omit [Algebra.FiniteType ℂ H] in
/-- A class function takes the same value at conjugate points. -/
theorem apply_conj {f : H} (hf : f ∈ classFunctions ℂ H) (g x : Points ℂ H ℂ) :
    (g * x * g⁻¹).hom f = x.hom f := by
  conv_rhs => rw [← mem_classFunctions.1 hf g.hom]
  rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
  exact (apply_rightShift (pointInv g.hom) (g * x).hom f).symm

/-- The terms of the characteristic polynomial at one of a comodule are class functions. -/
theorem taylor_charpoly_mem_classFunctions (M : FDComod ℂ H) (r : ℕ) :
    (taylor 1 (coeffMatrix M).charpoly).coeff r ∈ classFunctions ℂ H := by
  have : IsReduced H := isReduced_of_charZero (k := ℂ)
  rw [taylor_coeff, eval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [hasseDeriv_coeff, one_pow, mul_one]
    exact mul_mem (natCast_mem _ _) (SatakeCategory.charpoly_coeff_mem_classFunctions M _)

section Unipotent

variable {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := ℂ) c)
  (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)

include hc hgen in
omit [Algebra.FiniteType ℂ H] in
/-- The adjoint action of a unipotent point is unipotent. -/
theorem isNilpotent_adjoint_sub_one {u : Points ℂ H ℂ} (hu : IsNilpotent (pointMatrix c u - 1)) :
    IsNilpotent
      (PointDerivation.adjoint (k := ℂ) u.hom - 1 : Module.End ℂ (PointDerivation ℂ H)) := by
  have h1 : pointMatrix c u * pointMatrix c u⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  have h2 : pointMatrix c u⁻¹ * pointMatrix c u = 1 := mul_eq_one_comm.1 h1
  have hu' : IsNilpotent (pointMatrix c u⁻¹ - 1) := by
    rw [show pointMatrix c u⁻¹ - 1 = -(pointMatrix c u⁻¹ * (pointMatrix c u - 1)) by
      rw [mul_sub, h2, mul_one, neg_sub]]
    refine (Commute.isNilpotent_mul_left ?_ hu).neg
    rw [Commute, SemiconjBy, mul_sub, sub_mul, h1, h2, mul_one, one_mul]
  have h : IsNilpotent (LinearMap.mulLeft ℂ (pointMatrix c u) *
      LinearMap.mulRight ℂ (pointMatrix c u⁻¹) - 1) := by
    rw [show LinearMap.mulLeft ℂ (pointMatrix c u) * LinearMap.mulRight ℂ (pointMatrix c u⁻¹) - 1 =
      LinearMap.mulLeft ℂ (pointMatrix c u - 1) * LinearMap.mulRight ℂ (pointMatrix c u⁻¹) +
        LinearMap.mulRight ℂ (pointMatrix c u⁻¹ - 1) from LinearMap.ext fun X => by
      simp [sub_mul, mul_sub]]
    exact Commute.isNilpotent_add (.mul_left (LinearMap.commute_mulLeft_right _ _)
      (LinearMap.ext fun X => by simp [mul_sub, sub_mul])) (Commute.isNilpotent_mul_right
        (LinearMap.commute_mulLeft_right _ _) ((LinearMap.isNilpotent_mulLeft_iff ℂ _).2 hu))
          ((LinearMap.isNilpotent_mulRight_iff ℂ _).2 hu')
  obtain ⟨n, hn⟩ := h
  refine ⟨n, LinearMap.ext fun ξ => derivationMatrix_injective hgen ?_⟩
  have h3 := Module.End.commute_pow_left_of_commute (f := derivationMatrix c)
    (g := PointDerivation.adjoint (k := ℂ) u.hom - 1) (g₂ := LinearMap.mulLeft ℂ (pointMatrix c u) *
      LinearMap.mulRight ℂ (pointMatrix c u⁻¹) - 1) (LinearMap.ext fun η => by
        simp [derivationMatrix_adjoint hc, mul_assoc]) n
  rw [hn] at h3
  exact (LinearMap.congr_fun h3 ξ).symm.trans (map_zero _).symm

include hc hgen in
omit [Algebra.FiniteType ℂ H] in
/-- The vectors that the semisimple part of a point fixes are generalised eigenvectors. -/
theorem mem_maxGenEigenspace_adjoint_mul {s u : Points ℂ H ℂ} (hsu : Commute s u)
    (hu : IsNilpotent (pointMatrix c u - 1)) {ξ : PointDerivation ℂ H}
    (hξ : PointDerivation.adjoint s.hom ξ = ξ) :
    ξ ∈ Module.End.maxGenEigenspace (PointDerivation.adjoint (k := ℂ) (s * u).hom) 1 := by
  let ρ : _root_.Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) :=
    lieAdjointRepresentation ℂ H
  obtain ⟨n, hn⟩ := isNilpotent_adjoint_sub_one hc hgen hu
  have h (n : ℕ) : ∀ ξ, ρ s ξ = ξ → ((ρ (s * u) - 1) ^ n) ξ = ((ρ u - 1) ^ n) ξ := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro ξ hξ
      have h1 : ρ s (ρ u ξ) = ρ u ξ := by
        rw [← Module.End.mul_apply, ← map_mul, hsu.eq, map_mul, Module.End.mul_apply, hξ]
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih _ (by
        rw [LinearMap.sub_apply, map_sub, h1, Module.End.one_apply, hξ]), LinearMap.sub_apply,
        LinearMap.sub_apply, map_mul, Module.End.mul_apply, h1]
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, ?_⟩
  rw [one_smul]
  exact (h n ξ hξ).trans (LinearMap.congr_fun hn ξ)

include hc hgen in
omit [Algebra.FiniteType ℂ H] in
/-- A unipotent point fixes a tangent vector that commutes with all those that a commuting point
fixes. -/
theorem adjoint_eq_self_of_lie_eq_zero {t u : Points ℂ H ℂ} (htu : Commute t u)
    (hu : IsNilpotent (pointMatrix c u - 1)) {η : PointDerivation ℂ H}
    (h : ∀ ξ : PointDerivation ℂ H, PointDerivation.adjoint t.hom ξ = ξ → ⁅ξ, η⁆ = 0) :
    PointDerivation.adjoint u.hom η = η := by
  have hinv (p : Points ℂ H ℂ) : pointMatrix c p * pointMatrix c p⁻¹ = 1 := by
    rw [← pointMatrix_mul hc, mul_inv_cancel, pointMatrix_one hc]
  obtain ⟨a, n, -, ha, ha'⟩ := exists_logarithm hc hgen u hu
  obtain ⟨ξ, rfl⟩ := (TensorProduct.lid ℂ (PointDerivation ℂ H)).symm.surjective a
  have hM (ξ : PointDerivation ℂ H) :
      tangentMatrix (R := ℂ) c (1 ⊗ₜ[ℂ] ξ) = derivationMatrix c ξ := by
    rw [tangentMatrix_tmul, one_smul]
    rfl
  rw [TensorProduct.lid_symm_apply, hM] at ha ha'
  have h1 : ⁅ξ, η⁆ = 0 := h ξ (derivationMatrix_injective hgen (by
    rw [derivationMatrix_adjoint hc, (ha' _ ?_).eq, mul_assoc, hinv, mul_one]
    rw [Commute, SemiconjBy, ← pointMatrix_mul hc, ← pointMatrix_mul hc, htu.eq]))
  have h2 : Commute (derivationMatrix c ξ) (derivationMatrix c η) := by
    have h := tangentMatrix_lie (R := ℂ) hc (1 ⊗ₜ[ℂ] ξ) (1 ⊗ₜ[ℂ] η)
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, h1, hM, hM, hM, map_zero] at h
    exact sub_eq_zero.1 h.symm
  refine derivationMatrix_injective hgen ?_
  have h3 : Commute (pointMatrix c u) (derivationMatrix c η) := by
    rw [ha]
    exact Commute.sum_left _ _ _ fun i _ => (h2.pow_left i).smul_left _
  rw [derivationMatrix_adjoint hc, h3.eq, mul_assoc, hinv, mul_one]

end Unipotent

variable [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

omit [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] in
/-- The tangent vectors of a torus are fixed by its points. -/
theorem range_map_le_maxGenEigenspace (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
    LinearMap.range (PointDerivation.map φ₀).toLinearMap ≤
      Module.End.maxGenEigenspace (PointDerivation.adjoint (k := ℂ) (torusPoints φ₀ τ).hom) 1 := by
  rintro _ ⟨x, rfl⟩
  exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2
    ((adjoint_comp_map_eq_self τ.hom x).trans (one_smul ℂ _).symm))

omit [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] [R.IsReduced] in
/-- A point of the torus is regular if and only if it fixes the tangent vectors of the torus
only. -/
theorem finrank_maxGenEigenspace_le_iff (F : RootDecomposition φ₀ R)
    (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
    finrank ℂ (Module.End.maxGenEigenspace
      (PointDerivation.adjoint (k := ℂ) (torusPoints φ₀ τ).hom) 1) ≤
        finrank ℂ (LinearMap.range (PointDerivation.map φ₀).toLinearMap) ↔
      ∀ i, characterValue (R.root i) τ ≠ 1 := by
  refine ⟨fun h i hi => ?_, fun h => Submodule.finrank_mono fun ξ hξ => ?_⟩
  · have h1 : F.rootVec i ∈ LinearMap.range (PointDerivation.map φ₀).toLinearMap := by
      rw [Submodule.eq_of_le_of_finrank_le (range_map_le_maxGenEigenspace τ) h]
      exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2
        ((adjoint_torusPoints_eq_smul (F.rootVec_mem_weightSpace i) τ).trans (by rw [hi])))
    obtain ⟨x, hx : PointDerivation.map φ₀ x = _⟩ := h1
    have h2 := F.lie_map_rootVec (torusVector ℂ Λ (corootMap ℂ R i)) i
    rw [characterDifferential_root_coroot, ← hx, lie_map_map, hx] at h2
    exact F.rootVec_ne_zero i ((smul_eq_zero.1 h2.symm).resolve_left two_ne_zero)
  · rw [(isSemisimple_adjoint_torusPoints τ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff, one_smul] at hξ
    exact mem_range_of_adjoint_eq F h hξ

/-- **The discriminant** of a reductive group: a class function that is not zero at the regular
points of a maximal torus and at their conjugates only. -/
theorem exists_discriminant (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H) :
    ∃ D ∈ classFunctions ℂ H,
      (∀ τ, (torusPoints φ₀ τ).hom D ≠ 0 ↔ ∀ i, characterValue (R.root i) τ ≠ 1) ∧
      ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹ := by
  classical
  refine ⟨_, taylor_charpoly_mem_classFunctions (adjointComodule ℂ H)
    (finrank ℂ (LinearMap.range (PointDerivation.map φ₀).toLinearMap)), fun τ => ?_, fun x hx => ?_⟩
  · rw [← finrank_maxGenEigenspace_le_iff F, apply_taylor_charpoly]
    refine ⟨finrank_maxGenEigenspace_le, fun h => ?_⟩
    rw [(Submodule.finrank_mono (range_map_le_maxGenEigenspace τ)).antisymm h]
    exact coeff_taylor_charpoly_ne_zero _
  · -- the Jordan decomposition, with the semisimple part in the torus
    obtain ⟨N, c, hc, hgen⟩ := exists_comatrix_adjoin_eq_top ℂ H
    obtain ⟨s, u, rfl, hs, hu, hsu⟩ := exists_jordan hc hgen x
    have hsu' : Commute s u := (hsu s (hsu _ (.refl _)).1.symm).2
    obtain ⟨g, τ, hτ⟩ := exists_conj_eq_torusPoints F hH (isSemisimple_adjoint hc hgen hs)
    obtain ⟨v, hv⟩ : ∃ v, v = g * u * g⁻¹ := ⟨_, rfl⟩
    have hτv : Commute (torusPoints φ₀ τ) v := by
      rw [← hτ, hv]
      exact (Commute.conj_iff g).2 hsu'
    have hx' : g * (s * u) * g⁻¹ = torusPoints φ₀ τ * v := by rw [← hτ, hv]; group
    rw [← apply_conj (taylor_charpoly_mem_classFunctions _ _) g, hx', apply_taylor_charpoly] at hx
    have hv' : IsNilpotent (pointMatrix c v - 1) := hv ▸ isNilpotent_conj hc hu g
    -- a vector that the semisimple part fixes is one of the torus
    have h1 : LinearMap.range (PointDerivation.map φ₀).toLinearMap ≤ Module.End.maxGenEigenspace
        (PointDerivation.adjoint (k := ℂ) (torusPoints φ₀ τ * v).hom) 1 := by
      rintro _ ⟨y, rfl⟩
      exact mem_maxGenEigenspace_adjoint_mul hc hgen hτv hv' (adjoint_comp_map_eq_self τ.hom y)
    have hW {ξ} (hξ : PointDerivation.adjoint (torusPoints φ₀ τ).hom ξ = ξ) :
        ξ ∈ LinearMap.range (PointDerivation.map φ₀).toLinearMap := by
      rw [Submodule.eq_of_le_of_finrank_le h1 (finrank_maxGenEigenspace_le hx)]
      exact mem_maxGenEigenspace_adjoint_mul hc hgen hτv hv' hξ
    -- so the unipotent part fixes a regular integral vector
    obtain ⟨ψ, hψ⟩ := GroupRing.exists_injOn_addMonoidHom
      (insert 0 (Set.finite_range R.root).toFinset)
    have hψ0 (i) : ψ (R.root i) ≠ 0 := fun h =>
      R.ne_zero i (hψ (by simp) (by simp) (h.trans (map_zero ψ).symm))
    obtain ⟨σ, rfl⟩ := exists_eq_torusPoints F (z := v)
      (x := torusVector ℂ Λ ((Int.castAddHom ℂ).comp ψ))
      (fun i => ⟨ψ (R.root i), hψ0 i, characterDifferential_torusVector _ _⟩)
      (adjoint_eq_self_of_lie_eq_zero hc hgen hτv hv' fun ξ hξ => by
        obtain ⟨y, rfl⟩ := hW hξ
        exact lie_map_map φ₀ y _)
    refine ⟨g⁻¹, τ * σ, ?_⟩
    rw [map_mul, ← hx']
    group

end StatementNotions.GenusOne

end
