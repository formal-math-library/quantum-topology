import Canon.NumberTheory.Automorphic.DualPair
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Canon.NumberTheory.Automorphic.TraceFormula.FineGeometric.Sanity
import Mathlib.GroupTheory.SpecificGroups.Dihedral

universe u

open CategoryTheory
open AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open AlgebraicGeometry.AffineGroupScheme.TorusExample DihedralGroup

namespace AlgebraicGeometry.AffineGroupScheme

namespace DualPairExample

open Polynomial in
/-- `ℚ[t]/(t² − 1) ≃ ℚ × ℚ` (Chinese remainder theorem, `t² − 1 = (t − 1)(t + 1)`). -/
noncomputable def adjoinRootEquivProd : AdjoinRoot (X ^ 2 - 1 : ℚ[X]) ≃ₐ[ℚ] ℚ × ℚ := by
  have hc : IsCoprime (Ideal.span {(X - C 1 : ℚ[X])}) (Ideal.span {X - C (-1)}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    have h2 : C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]; norm_num
    refine ⟨-C (1 / 2), C (1 / 2), ?_⟩
    rw [map_neg, map_one]
    linear_combination h2
  have hI : Ideal.span {(X ^ 2 - 1 : ℚ[X])} =
      Ideal.span {X - C 1} ⊓ Ideal.span {X - C (-1)} := by
    have hf : (X ^ 2 - 1 : ℚ[X]) = (X - C 1) * (X - C (-1)) := by
      rw [map_neg, map_one]; ring
    rw [← Ideal.mul_eq_inf_of_isCoprime hc, Ideal.span_singleton_mul_span_singleton, hf]
  exact RingEquiv.toRatAlgEquiv ((Ideal.quotEquivOfEq hI).trans
    ((Ideal.quotientInfEquivQuotientProd _ _ hc).trans
      (RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv (1 : ℚ)).toRingEquiv
        (quotientSpanXSubCAlgEquiv (-1 : ℚ)).toRingEquiv)))

/-- `ℚ × ℚ` is geometrically reduced: `ℚ̄ ⊗_ℚ (ℚ × ℚ) ≃ ℚ̄ × ℚ̄`. -/
theorem isGeometricallyReduced_rat_prod : Algebra.IsGeometricallyReduced ℚ (ℚ × ℚ) := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  let e := (Algebra.TensorProduct.prodRight ℚ ℚ (AlgebraicClosure ℚ) ℚ ℚ).trans
    (AlgEquiv.prodCongr (Algebra.TensorProduct.rid ℚ ℚ (AlgebraicClosure ℚ))
      (Algebra.TensorProduct.rid ℚ ℚ (AlgebraicClosure ℚ)))
  exact isReduced_of_injective e e.injective

open Polynomial in
/-- `O(μ₂) ≃ ℚ × ℚ`, through the corepresentation `μ₂ = Spec ℚ[t]/(t² − 1)`. -/
noncomputable def mu2RingEquiv :
    AlgebraicGeometry.FunctorOfPoints.ringOfFunctions (C := CommAlgCat.{0} ℚ)
      (TraceFormulaSetupSanity.mu2 ⋙ forget GrpCat) ≃ₐ[ℚ] ℚ × ℚ :=
  (CommAlgCat.algEquivOfIso TraceFormulaSetupSanity.mu2Corep.isoCoreprX).symm.trans
    adjoinRootEquivProd

/-- `μ₂` over `ℚ` is smooth: `O(μ₂) ≃ ℚ × ℚ` is of finite type and geometrically reduced. -/
theorem isSmooth_mu2 : IsSmooth TraceFormulaSetupSanity.mu2 := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType ℚ (ℚ × ℚ)))
    mu2RingEquiv.symm, ?_⟩
  have := isGeometricallyReduced_rat_prod
  exact Algebra.IsGeometricallyReduced.of_injective mu2RingEquiv.toAlgHom mu2RingEquiv.injective

/-- `μ₂` over `ℚ` is not connected: `(1, 0)` is an idempotent of `O(μ₂) ≃ ℚ × ℚ` other than `0`
and `1`. -/
theorem not_isConnected_mu2 : ¬ IsConnected TraceFormulaSetupSanity.mu2 := by
  intro h
  have : ConnectedSpace (PrimeSpectrum (AlgebraicGeometry.FunctorOfPoints.ringOfFunctions
    (C := CommAlgCat.{0} ℚ) (TraceFormulaSetupSanity.mu2 ⋙ forget GrpCat))) := h
  have he : IsIdempotentElem (mu2RingEquiv.symm (1, 0)) := by
    rw [IsIdempotentElem, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]
  rcases TraceFormulaSetupSanity.eq_zero_or_one_of_connectedSpace he with h0 | h1
  · have h0' := congrArg mu2RingEquiv h0
    rw [AlgEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero] at h0'
    exact one_ne_zero h0'.1
  · have h1' := congrArg mu2RingEquiv h1
    rw [AlgEquiv.apply_symm_apply, map_one, Prod.mk_eq_one] at h1'
    exact zero_ne_one h1'.2

/-- A morphism from a connected affine group to `μ₂` over `ℚ` is trivial at every `R`: the
universal point `r` has `(1 − r)/2` idempotent, so `r = ±1`, and `r = 1` since `1 ↦ 1`. -/
theorem app_eq_one_of_isConnected_mu2 {H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    [(H ⋙ forget GrpCat).IsCorepresentable] (hH : IsConnected H)
    (f : H ⟶ TraceFormulaSetupSanity.mu2) (R : CommAlgCat.{0} ℚ) (y : H.obj R) :
    (f.app R).hom y = 1 := by
  let F := H ⋙ forget GrpCat
  let r : rootsOfUnity 2 F.coreprX := (f.app F.coreprX).hom F.coreprx
  have hpt : ∀ (R : CommAlgCat.{0} ℚ) (y : H.obj R),
      (f.app R).hom y = restrictRootsOfUnity (F.corepresentableBy.homEquiv.symm y).hom 2 r :=
    fun R y => by
      have hy : F.map (F.corepresentableBy.homEquiv.symm y) F.coreprx = y := by
        rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp,
          Equiv.apply_symm_apply]
      conv_lhs => rw [← hy]
      exact NatTrans.naturality_apply (Functor.whiskerRight f (forget GrpCat)) _ _
  have hv : ((r : F.coreprXˣ) : F.coreprX) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 2 _).1 r.2, Units.val_one]
  let e : F.coreprX := algebraMap ℚ F.coreprX (1 / 2) * (1 - (r : F.coreprXˣ))
  have h2 : algebraMap ℚ F.coreprX (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ F.coreprX) 2, ← map_mul]; norm_num
  have he : IsIdempotentElem e := by
    change _ * _ * (_ * _) = _ * _
    linear_combination (algebraMap ℚ F.coreprX (1 / 2)) * (1 - (r : F.coreprXˣ)) * h2 +
      (algebraMap ℚ F.coreprX (1 / 2)) ^ 2 * hv
  have : ConnectedSpace (PrimeSpectrum F.coreprX) := hH
  have hr : ((r : F.coreprXˣ) : F.coreprX) = 1 := by
    rcases TraceFormulaSetupSanity.eq_zero_or_one_of_connectedSpace he with h | h
    · linear_combination -(2 : F.coreprX) * h + (1 - ((r : F.coreprXˣ) : F.coreprX)) * h2
    · exfalso
      have hm : ((r : F.coreprXˣ) : F.coreprX) = -1 := by
        linear_combination -(2 : F.coreprX) * h + (1 - ((r : F.coreprXˣ) : F.coreprX)) * h2
      have h1 := Units.ext_iff.1 (Subtype.ext_iff.1
        ((hpt (.of ℚ ℚ) 1).symm.trans (map_one _)))
      simp only [restrictRootsOfUnity_coe_apply, hm, map_neg, map_one] at h1
      change (-1 : ℚ) = 1 at h1
      norm_num at h1
  refine (hpt _ y).trans (Subtype.ext (Units.ext ?_))
  simp only [restrictRootsOfUnity_coe_apply, hr, map_one]
  rfl

end DualPairExample

end AlgebraicGeometry.AffineGroupScheme

namespace Set

/-- Degenerate: the empty set is never a set of conjugacy-class representatives (the class of `1`
has a representative).
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
theorem not_isConjClassReps_empty {G : Type*} [Monoid G] : ¬ (∅ : Set G).IsConjClassReps :=
  fun h => by
    obtain ⟨x, ⟨hx, -⟩, -⟩ := h (ConjClasses.mk 1)
    exact hx

/-- Agreement with Mathlib: for a subgroup `Γ`, `Γ_γ = Γ ⊓ Z_H(γ)` (`Subgroup.centralizer`), the
source's `Γ_γ = Γ ∩ H_γ`.
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
theorem centralizerIn_coe_subgroup {H : Type*} [Group H] (Γ : Subgroup H) (γ : H) :
    (Γ : Set H).centralizerIn γ = ((Γ ⊓ Subgroup.centralizer {γ} : Subgroup H) : Set H) := by
  ext x
  simp only [centralizerIn, mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_inf,
    Subgroup.mem_centralizer_iff, mem_singleton_iff, forall_eq]
  exact and_congr_right fun _ => ⟨fun h => h.eq.symm, fun h => h.symm⟩

end Set

namespace AlgebraicGeometry.AffineGroupScheme.DualPairExample

/-- `{1, r 1, sr 0}` is a set of conjugacy-class representatives of `D₃`.
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
theorem isConjClassReps_dihedralGroup_three :
    ({r 0, r 1, sr 0} : Set (DihedralGroup 3)).IsConjClassReps := by
  intro c
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  unfold ExistsUnique
  simp only [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert g
  decide +kernel

/-- Non-instance: `D₃` itself is not a set of representatives (`r 1` and `r 2` are conjugate).
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
theorem not_isConjClassReps_univ_dihedralGroup_three :
    ¬ (Set.univ : Set (DihedralGroup 3)).IsConjClassReps := fun h => by
  obtain ⟨x, -, hx⟩ := h (ConjClasses.mk (r 1))
  have h1 := hx (r 1) ⟨Set.mem_univ _, rfl⟩
  have h2 := hx (r 2) ⟨Set.mem_univ _, ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨sr 0, by decide⟩)⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- The centralizer of the reflection `sr 0` in `D₃` is `{1, sr 0}`.
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
theorem centralizerIn_univ_sr_zero :
    (Set.univ : Set (DihedralGroup 3)).centralizerIn (sr 0) = {r 0, sr 0} := by
  ext x
  simp only [Set.centralizerIn, Set.mem_ofPred_eq, Set.mem_univ, true_and, commute_iff_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- The centralizer of `sr 0` in the rotation subset `Ω = {r 0, r 1, r 2}` is `{1}`,
smaller than its centralizer `{1, sr 0}` in `D₃`.
Catalogue: nt-not-notation-and-for-conjugacy-class-representatives-and-central. -/
theorem centralizerIn_range_r_sr_zero :
    (Set.range r : Set (DihedralGroup 3)).centralizerIn (sr 0) = {r 0} := by
  ext x
  simp only [Set.centralizerIn, Set.mem_ofPred_eq, Set.mem_range, commute_iff_eq,
    Set.mem_singleton_iff]
  revert x
  decide

end AlgebraicGeometry.AffineGroupScheme.DualPairExample

