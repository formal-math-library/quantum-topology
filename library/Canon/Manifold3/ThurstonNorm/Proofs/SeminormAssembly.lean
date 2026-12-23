/-
The Thurston seminorm and its rational unit ball, from subadditivity of the norm.
-/
import Canon.Lemmas.Convexity.IntegralSeminorm
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.GroupTheory.HomLattice
import Canon.Manifold3.RealClass
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Manifold3.ThurstonNorm.Proofs.LefschetzDuality
import Canon.Manifold3.ThurstonNorm.Proofs.Multiples
import Canon.Manifold3.ThurstonSeminorm
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The Thurston seminorm from subadditivity

For a finitely generated fundamental group the integral classes form a full lattice in
`H¹(N; ℝ)`.  A finite, subadditive Thurston norm is then the restriction of a unique seminorm,
the largest absolute value of finitely many integral homology classes, by Thurston's argument on
integral sublinear functions.

## Main results

* `Manifold3.injective_realClass`, `Manifold3.surjective_kroneckerPairing`.
* `Manifold3.exists_basis_range_realClass`: the lattice of integral classes.
* `Manifold3.exists_finset_thurstonSeminorm`: the seminorm, its unit ball and its dual ball.
* `Manifold3.exists_thurstonSeminorm_of_subadditive`,
  `Manifold3.exists_rational_ball_of_subadditive`: Thurston's two theorems on a compact oriented
  3-manifold, from subadditivity.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Manifold3

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- The first integral homology of `N`, as the abelianised fundamental group. -/
private abbrev FirstHomologyInt (N : Type) [TopologicalSpace N] (x₀ : N) : Type :=
  Additive (Abelianization (FundamentalGroup N x₀))

/-- The integral class of a homomorphism on `H₁(N; ℤ)`. -/
private def homClass (f : FirstHomologyInt N x₀ →+ ℤ) :
    FundamentalGroup N x₀ →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicativeRight
    (f.comp (MonoidHom.toAdditive (Abelianization.of (G := FundamentalGroup N x₀))))

/-- Every integral class comes from a homomorphism on first homology. -/
private theorem homClass_surjective : Function.Surjective (homClass (N := N) (x₀ := x₀)) :=
  fun φ => ⟨MonoidHom.toAdditiveLeft (Abelianization.lift φ), MonoidHom.ext fun γ => by
    simp [homClass]⟩

/-- The class of a sum is the product of the classes. -/
private theorem homClass_add (f g : FirstHomologyInt N x₀ →+ ℤ) :
    homClass (f + g) = homClass f * homClass g := rfl

/-- The class of a multiple is the power of the class. -/
private theorem homClass_zsmul (n : ℤ) (f : FirstHomologyInt N x₀ →+ ℤ) :
    homClass (n • f) = homClass f ^ n := by
  ext γ
  simp [homClass, MonoidHom.zpow_apply]

/-- A homomorphism on `H₁(N; ℤ)` with real values as a class in `H¹(N; ℝ)`. -/
private def cohomologyEquiv : (FirstHomologyInt N x₀ →+ ℝ) ≃ₗ[ℝ] RealFirstCohomology N x₀ where
  toFun f := f.comp (MonoidHom.toAdditive (Abelianization.of (G := FundamentalGroup N x₀)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := abelianEval
  left_inv f := AddMonoidHom.ext fun c => by
    obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
      QuotientGroup.mk_surjective c.toMul
    simp [abelianEval]
  right_inv v := AddMonoidHom.ext fun c => by simp [abelianEval]

/-- The real class of an integral one is its cast homomorphism. -/
private theorem cohomologyEquiv_cast (f : FirstHomologyInt N x₀ →+ ℤ) :
    cohomologyEquiv ((Int.castAddHom ℝ).comp f) = realClass (homClass f) := rfl

/-- For a finitely generated fundamental group first homology is finitely generated. -/
private theorem fg_abelianization [Group.FG (FundamentalGroup N x₀)] :
    AddGroup.FG (FirstHomologyInt N x₀) :=
  have := Group.fg_of_surjective (f := Abelianization.of (G := FundamentalGroup N x₀))
    fun c => QuotientGroup.mk_surjective c
  inferInstance

/-- The integral classes embed in `H¹(N; ℝ)`. -/
theorem injective_realClass : Function.Injective (realClass (X := N) (x₀ := x₀)) := fun φ ψ h => by
  ext γ
  have h' : ((φ γ).toAdd : ℝ) = (ψ γ).toAdd := DFunLike.congr_fun h (Additive.ofMul γ)
  exact_mod_cast h'

/-- The pairing with `r ⊗ [γ]` is `r` times the value at `γ`. -/
private theorem pairing_tmul (v : RealFirstCohomology N x₀) (r : ℝ)
    (γ : FundamentalGroup N x₀) :
    kroneckerPairing v (r ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of γ)) =
      r * v (Additive.ofMul γ) := by
  simp [kroneckerPairing, abelianEval]

/-- Each functional on `H₁(N; ℝ)` is the pairing with a class. -/
theorem surjective_kroneckerPairing :
    Function.Surjective (kroneckerPairing (X := N) (x₀ := x₀)) := fun ℓ => by
  refine ⟨cohomologyEquiv (ℓ.toAddMonoidHom.comp
    ((TensorProduct.mk ℤ ℝ (FirstHomologyInt N x₀)) 1).toAddMonoidHom), LinearMap.ext fun β => ?_⟩
  induction β using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul r c =>
    obtain ⟨γ, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
      QuotientGroup.mk_surjective c.toMul
    rw [pairing_tmul, ← smul_eq_mul]
    refine (ℓ.map_smul r _).symm.trans (congrArg ℓ ?_)
    exact (TensorProduct.smul_tmul' ..).trans (by rw [smul_eq_mul, mul_one]; rfl)

/-- **The lattice.**  The integral classes of a space with finitely generated fundamental group
are the integral span of a real basis of `H¹(N; ℝ)`. -/
theorem exists_basis_range_realClass [Group.FG (FundamentalGroup N x₀)] :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀)),
      Set.range (realClass (X := N) (x₀ := x₀)) = Submodule.span ℤ (Set.range b) := by
  have := fg_abelianization (N := N) (x₀ := x₀)
  obtain ⟨d, b, hb⟩ := AddMonoidHom.exists_basis_realPart (FirstHomologyInt N x₀)
  refine ⟨d, b.map cohomologyEquiv, ?_⟩
  have himg := Submodule.map_span
    (cohomologyEquiv (N := N) (x₀ := x₀)).toAddEquiv.toIntLinearEquiv.toLinearMap (Set.range b)
  rw [← homClass_surjective.range_comp realClass]
  calc Set.range (realClass ∘ homClass)
      = cohomologyEquiv (N := N) (x₀ := x₀) '' Set.range fun f : FirstHomologyInt N x₀ →+ ℤ =>
          (Int.castAddHom ℝ).comp f := by
        rw [← Set.range_comp]; rfl
    _ = cohomologyEquiv (N := N) (x₀ := x₀) '' (Submodule.span ℤ (Set.range b)) := by rw [hb]
    _ = _ := by
      rw [show Set.range (b.map cohomologyEquiv) = cohomologyEquiv '' Set.range b by
        rw [← Set.range_comp]; rfl]
      exact (SetLike.ext'_iff.1 himg)

/-- The dual unit ball consists of the classes that pair below the seminorm. -/
theorem dualUnitBall_eq (p : Seminorm ℝ (RealFirstCohomology N x₀)) :
    dualUnitBall p = {β | ∀ v, kroneckerPairing v β ≤ p v} := by
  refine Set.ext fun β => ⟨fun h v => le_of_forall_pos_le_add fun ε hε => ?_, fun h v hv =>
    (h v).trans (p.mem_closedBall_zero.1 hv)⟩
  have hpos : 0 < p v + ε := add_pos_of_nonneg_of_pos (apply_nonneg p v) hε
  have := h ((p v + ε)⁻¹ • v) (p.mem_closedBall_zero.2 (by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_one₀ hpos]
    linarith))
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_le_one₀ hpos] at this

/-- **The rational polyhedron.**  If the Thurston norm is finite and subadditive and the
fundamental group is finitely generated, the norm is the largest absolute value of finitely many
integral homology classes, their maximum is the one seminorm extending it and their convex hull,
with the negatives, is the dual unit ball. -/
theorem exists_finset_thurstonSeminorm [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    [Group.FG (FundamentalGroup N x₀)]
    (hfin : ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, thurstonNormOfHom φ ≠ ⊤)
    (hadd : ∀ φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) :
    ∃ (S : Finset (RealFirstHomology N x₀)) (hS : S.Nonempty),
      (∀ β ∈ S, β ∈ integralLattice N x₀) ∧
      (∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, ∃ m : ℕ, thurstonNormOfHom φ = m ∧
        (m : ℝ) = S.sup' hS fun β => |kroneckerPairing (realClass φ) β|) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology N x₀),
        (∀ v, p v = S.sup' hS fun β => |kroneckerPairing v β|) ∧
        IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
        p.closedBall 0 1 = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1} ∧
        Convex ℝ (p.closedBall 0 1) ∧
        (∀ β ∈ S, ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          ∃ c : ℤ, kroneckerPairing (realClass φ) β = c) ∧
        dualUnitBall p = convexHull ℝ
          ((S : Set (RealFirstHomology N x₀)) ∪
            (fun β => -β) '' (S : Set (RealFirstHomology N x₀))) ∧
        Set.extremePoints ℝ (dualUnitBall p) ⊆ integralLattice N x₀ := by
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := fg_abelianization (N := N) (x₀ := x₀)
  have := AddMonoidHom.fg_int (FirstHomologyInt N x₀)
  have : Module.Finite ℤ (FirstHomologyInt N x₀) := Module.Finite.iff_addGroup_fg.2 inferInstance
  choose q hq using fun f : FirstHomologyInt N x₀ →+ ℤ =>
    ENat.ne_top_iff_exists.1 (hfin (homClass f))
  let j : (FirstHomologyInt N x₀ →+ ℤ) →+ RealFirstCohomology N x₀ :=
    AddMonoidHom.mk' (fun f => cohomologyEquiv ((Int.castAddHom ℝ).comp f)) fun f g => by
      rw [← map_add]
      exact congrArg cohomologyEquiv (AddMonoidHom.ext fun c => by simp)
  have hj : ∀ f, j f = realClass (homClass f) := cohomologyEquiv_cast
  obtain ⟨S, hS, p, hΛ, hp, hpq, huniq⟩ := IntegralSublinear.existsUnique_seminorm (q := q) j b
    (by rw [funext hj, ← hb]; exact homClass_surjective.range_comp realClass)
    kroneckerPairing (Λ := integralLattice N x₀)
    (fun F => by
      obtain ⟨c, hc⟩ := AddMonoidHom.exists_eq_eval (FirstHomologyInt N x₀) F
      obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
        QuotientGroup.mk_surjective c.toMul
      refine ⟨_, ⟨Additive.ofMul (Abelianization.of g), rfl⟩, fun f => ?_⟩
      rw [hj, pairing_tmul, one_mul, hc]
      rfl)
    (fun f g => by
      have h := hadd (homClass f) (homClass g)
      rw [← homClass_add, ← hq, ← hq, ← hq] at h
      exact_mod_cast h)
    (fun n f => by
      have h := norm_zpow_of_subadditive hadd (homClass f) n
      rw [← homClass_zsmul, ← hq, ← hq] at h
      exact_mod_cast h)
  have hval : ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      ∃ m : ℕ, thurstonNormOfHom φ = m ∧ p (realClass φ) = m := fun φ => by
    obtain ⟨f, rfl⟩ := homClass_surjective φ
    exact ⟨q f, (hq f).symm, by rw [← hj, hpq]⟩
  have hball : p.closedBall 0 1 = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1} := by
    rw [p.closedBall_zero_eq]
    exact Seminorm.setOf_le_one_eq_of_eq_sup'_abs kroneckerPairing hS hp
  have hsurj := surjective_kroneckerPairing (N := N) (x₀ := x₀)
  let Λ : AddSubgroup (RealFirstHomology N x₀) :=
    ((TensorProduct.mk ℤ ℝ (FirstHomologyInt N x₀)) 1).toAddMonoidHom.range
  refine ⟨S, hS, hΛ, fun φ => ?_, p, hp, hval, fun p' hp' => huniq p' fun f => ?_, hball,
    p.convex_closedBall 0 1, fun β hβ φ => ?_, ?_, ?_⟩
  · obtain ⟨m, hm, hpm⟩ := hval φ
    exact ⟨m, hm, by rw [← hpm, hp]⟩
  · obtain ⟨m, hm, hpm⟩ := hp' (homClass f)
    rw [hj, hpm]
    rw [← hq f] at hm
    exact_mod_cast hm.symm
  · obtain ⟨c, hc⟩ := hΛ β hβ
    obtain ⟨γ, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
      QuotientGroup.mk_surjective c.toMul
    exact ⟨(φ γ).toAdd, by rw [← hc]; exact (pairing_tmul ..).trans (one_mul _)⟩
  · rw [dualUnitBall_eq, Seminorm.setOf_pairing_le_eq_convexHull kroneckerPairing hsurj hS hp,
      Set.image_neg_eq_neg]
  · rw [dualUnitBall_eq]
    exact Seminorm.extremePoints_setOf_pairing_le_subset kroneckerPairing hsurj hS hp Λ hΛ

section Manifold

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N]

/-- The fundamental group of a compact connected 3-manifold with boundary is finitely
generated. -/
theorem fundamentalGroup_fg_of_compact (x : N) : Group.FG (FundamentalGroup N x) := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  exact SemilocallySimplyConnected.fundamentalGroup_fg
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) N) x

variable [IsManifold (𝓡∂ 3) ∞ N]

/-- Thurston's theorem on the seminorm, for a manifold on which the norm is subadditive. -/
theorem exists_thurstonSeminorm_of_subadditive [SecondCountableTopology N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N)
    (hadd : ∀ φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) :
    (∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, thurstonNormOfHom φ ≠ ⊤) ∧
    (∀ (n : ℤ) (φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      thurstonNormOfHom (φ ^ n) = n.natAbs * thurstonNormOfHom φ ∧
        thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) ∧
    (Function.Injective (realClass (X := N) (x₀ := x₀)) ∧
      ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀)),
        Set.range (realClass (X := N) (x₀ := x₀)) = Submodule.span ℤ (Set.range b)) ∧
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (∀ (t : ℝ) (v : RealFirstCohomology N x₀), 0 ≤ t → p (t • v) = t * p v) ∧
      ∃ D : RealFirstCohomology N x₀ ≃ₗ[ℝ]
          AlgebraicTopology.relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N)
            (Set.subset_univ _) 2,
        (∀ v z, IsRealLefschetzDual o v z ↔ D v = z) ∧
          ∃ q : Seminorm ℝ (AlgebraicTopology.relativeHomology ℝ (Set.univ : Set N)
            ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2), ∀ v, q (D v) = p v := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := fundamentalGroup_fg_of_compact x₀
  have hfin := thurstonNormOfHom_ne_top_of_compact (x₀ := x₀) o
  obtain ⟨-, -, -, -, p, -, hT, huniq, -⟩ := exists_finset_thurstonSeminorm hfin hadd
  obtain ⟨D, hD⟩ := exists_linearEquiv_isRealLefschetzDual o x₀
  exact ⟨hfin, fun n φ ψ => ⟨norm_zpow_of_subadditive hadd φ n, hadd φ ψ⟩,
    ⟨injective_realClass, exists_basis_range_realClass⟩, p, hT, huniq,
    fun t v ht => by rw [map_smul_eq_mul, Real.norm_of_nonneg ht], D, hD,
    p.comp D.symm.toLinearMap, fun v => by simp⟩

/-- Thurston's theorem on the rational unit ball, for a manifold on which the norm is
subadditive. -/
theorem exists_rational_ball_of_subadditive (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N)
    (hadd : ∀ φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) :
    ∃ (S : Finset (RealFirstHomology N x₀)) (hS : S.Nonempty),
      (∀ β ∈ S, β ∈ integralLattice N x₀) ∧
      (∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, ∃ m : ℕ, thurstonNormOfHom φ = m ∧
        (m : ℝ) = S.sup' hS fun β => |kroneckerPairing (realClass φ) β|) ∧
      ∃ p : Seminorm ℝ (RealFirstCohomology N x₀),
        (∀ v, p v = S.sup' hS fun β => |kroneckerPairing v β|) ∧
        IsThurstonSeminorm p ∧
        (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
        p.closedBall 0 1 = {v | ∀ β ∈ S, |kroneckerPairing v β| ≤ 1} ∧
        Convex ℝ (p.closedBall 0 1) ∧
        (∀ β ∈ S, ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ,
          ∃ c : ℤ, kroneckerPairing (realClass φ) β = c) ∧
        dualUnitBall p = convexHull ℝ
          ((S : Set (RealFirstHomology N x₀)) ∪
            (fun β => -β) '' (S : Set (RealFirstHomology N x₀))) ∧
        Set.extremePoints ℝ (dualUnitBall p) ⊆ integralLattice N x₀ := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := fundamentalGroup_fg_of_compact x₀
  exact exists_finset_thurstonSeminorm (thurstonNormOfHom_ne_top_of_compact o) hadd

end Manifold

end Manifold3
