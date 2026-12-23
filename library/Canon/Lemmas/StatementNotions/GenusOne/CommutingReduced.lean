/-
Lemmas only: the scheme of commuting pairs of a reductive group is generically reduced.
-/
import Canon.Lemmas.RingTheory.FormalCurves
import Canon.Lemmas.StatementNotions.GenusOne.Discriminant
import Canon.Lemmas.StatementNotions.GenusOne.PointExponential
import Canon.Lemmas.StatementNotions.SurfaceRelations.NonZeroDivisor

/-!
# Commuting pairs with a regular member form a reduced scheme

Let `x` and `y` be commuting points of a reductive group, with `x` regular and semisimple.  A
tangent vector of the scheme of commuting pairs at `(x, y)` is the sum of a conjugation, of a vector
that moves `x` and is fixed by both points, and of a vector that moves `y` and is fixed by `x`.  The
vectors that `x` fixes commute, so the exponentials of these three give a formal curve of commuting
pairs.  Hence the scheme is reduced at those generic points where the discriminant of `x` is not
zero.

## Main results

* `StatementNotions.GenusOne.exists_commute_firstOrder`: the formal curves.
* `StatementNotions.GenusOne.exists_forall_mul_mem_relationIdeal`: the scheme is generically reduced.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety Module PowerSeries
open StatementNotions.CommutingPairs
open HopfAlgebra hiding Points
open scoped commutatorElement TensorProduct

namespace StatementNotions.GenusOne

section LinearAlgebra

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The solutions of `ξ - b ξ = η - a η` for two maps that commute, if the vectors that `a` fixes
have the differences `ζ - a ζ` as a complement. -/
theorem exists_sub_eq_of_commute {a b : End k V} (hab : Commute a b)
    (ha : IsCompl (LinearMap.ker (1 - a)) (LinearMap.range (1 - a))) {ξ η : V}
    (h : ξ - b ξ = η - a η) : ∃ ζ ξ' η', a ξ' = ξ' ∧ b ξ' = ξ' ∧ a η' = η' ∧
      ξ = ξ' + (ζ - a ζ) ∧ η = η' + (ζ - b ζ) := by
  obtain ⟨ξ', hξ', _, ⟨ζ, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (ha.sup_eq_top.ge (Submodule.mem_top (x := ξ)))
  have h1 : a ξ' = ξ' := (sub_eq_zero.1 hξ').symm
  have hab' (v) : a (b v) = b (a v) := LinearMap.congr_fun hab v
  have h2 : (1 - a) (η - (ζ - b ζ)) = ξ' - b ξ' := by
    simp only [LinearMap.sub_apply, End.one_apply, map_add, map_sub, hab'] at h ⊢
    rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel
  have h3 : ξ' - b ξ' = 0 := Submodule.disjoint_def.1 ha.disjoint _ (by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, End.one_apply, map_sub, hab', h1, sub_self])
    ⟨_, h2⟩
  rw [h3] at h2
  exact ⟨ζ, ξ', η - (ζ - b ζ), h1, (sub_eq_zero.1 h3).symm, (sub_eq_zero.1 h2).symm, rfl,
    (sub_add_cancel _ _).symm⟩

/-- The vectors that a semisimple map fixes have a complement. -/
theorem isCompl_ker_range_one_sub [FiniteDimensional k V] {a : End k V} (ha : a.IsSemisimple) :
    IsCompl (LinearMap.ker (1 - a)) (LinearMap.range (1 - a)) := by
  refine (Submodule.isCompl_iff_disjoint _ _
    ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge).2
      (Submodule.disjoint_def.2 ?_)
  rintro _ h ⟨v, rfl⟩
  have h1 : v ∈ a.maxGenEigenspace 1 := (End.mem_maxGenEigenspace _ _ _).2 ⟨2, by
    rw [one_smul, ← neg_sub, neg_sq, pow_two]
    exact h⟩
  rw [ha.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, End.mem_eigenspace_iff,
    one_smul] at h1
  rw [LinearMap.sub_apply, End.one_apply, h1, sub_self]

end LinearAlgebra

section Matrices

variable {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  (hc : FDComod.IsComatrix (k := ℂ) c)
  (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)

include hc hgen

/-- Points with values in power series commute if the coefficients of their matrices do. -/
theorem commute_of_coeff {α β : Points ℂ H ℂ⟦X⟧} (h : ∀ m n,
    Commute ((pointMatrix c α).map (coeff m)) ((pointMatrix c β).map (coeff n))) : Commute α β := by
  refine pointMatrix_injective hgen ?_
  rw [pointMatrix_mul hc, pointMatrix_mul hc]
  ext i j n
  have h1 (P Q : Matrix (Fin N) (Fin N) ℂ⟦X⟧) : coeff n ((P * Q) i j) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (P.map (coeff p.1) * Q.map (coeff p.2)) i j := by
    simp only [Matrix.mul_apply, map_sum, coeff_mul, Matrix.map_apply]
    exact Finset.sum_comm
  rw [h1, h1, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => congrFun (congrFun (h _ _) i) j

omit hgen in
/-- The value of the matrix of a product. -/
theorem map_fst_mul (p q : Points ℂ H (DualNumber ℂ)) : (pointMatrix c (p * q)).map (·.fst) =
    (pointMatrix c p).map (·.fst) * (pointMatrix c q).map (·.fst) :=
  (congrArg (pointMatrix c) (map_mul (Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ)) p q)).trans
    (pointMatrix_mul hc _ _)

omit hgen in
/-- The derivative of the matrix of a product. -/
theorem map_snd_mul (p q : Points ℂ H (DualNumber ℂ)) : (pointMatrix c (p * q)).map (·.snd) =
    (pointMatrix c p).map (·.fst) * (pointMatrix c q).map (·.snd) +
      (pointMatrix c p).map (·.snd) * (pointMatrix c q).map (·.fst) := by
  rw [pointMatrix_mul hc]
  ext i j
  simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]

omit hgen in
/-- The derivative of the matrix of a point with values in the dual numbers. -/
theorem exists_map_snd_eq (a : Points ℂ H (DualNumber ℂ)) : ∃ ξ : PointDerivation ℂ H,
    (pointMatrix c a).map (·.snd) = derivationMatrix c ξ * (pointMatrix c a).map (·.fst) := by
  let x := Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) a
  let y : Points ℂ H (DualNumber ℂ) := Points.map (TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ) x
  have h (f : H) : ((a * y⁻¹).hom f).fst = Coalgebra.counit (R := ℂ) f := by
    have h1 : Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (a * y⁻¹) = 1 := by
      rw [map_mul, map_inv]
      exact mul_inv_cancel x
    exact congrArg (fun p : Points ℂ H ℂ => p.hom f) h1
  refine ⟨.mk ((TrivSqZeroExt.sndHom ℂ ℂ).restrictScalars ℂ ∘ₗ (a * y⁻¹).hom.toLinearMap)
    fun f g => ?_, ?_⟩
  · simp [h, mul_comm]
  · have h1 : (pointMatrix c y).map (·.snd) = 0 := rfl
    conv_lhs => rw [← inv_mul_cancel_right a y, map_snd_mul hc, h1, mul_zero, zero_add]
    rfl

omit hc in
/-- A point with values in the dual numbers is known from the two parts of its matrix. -/
theorem eq_of_map_fst_of_map_snd {p q : Points ℂ H (DualNumber ℂ)}
    (h : (pointMatrix c p).map (·.fst) = (pointMatrix c q).map (·.fst))
    (h' : (pointMatrix c p).map (·.snd) = (pointMatrix c q).map (·.snd)) : p = q :=
  pointMatrix_injective hgen (Matrix.ext fun i j =>
    TrivSqZeroExt.ext (congrFun (congrFun h i) j) (congrFun (congrFun h' i) j))

/-- **Commuting pairs of tangent vectors are velocities of commuting formal curves** at a
semisimple point whose fixed vectors commute. -/
theorem exists_commute_firstOrder {a b : Points ℂ H (DualNumber ℂ)} (hab : Commute a b)
    {x : Points ℂ H ℂ} (hx : Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) a = x)
    (hss : IsCompl (LinearMap.ker (1 - lieAdjointRepresentation ℂ H x))
      (LinearMap.range (1 - lieAdjointRepresentation ℂ H x)))
    (hfix : ∀ ξ η, lieAdjointRepresentation ℂ H x ξ = ξ → lieAdjointRepresentation ℂ H x η = η →
      ⁅ξ, η⁆ = 0) :
    ∃ α β : Points ℂ H ℂ⟦X⟧, Commute α β ∧ Points.map (firstOrder ℂ) α = a ∧
      Points.map (firstOrder ℂ) β = b := by
  subst hx
  set x := Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) a
  let y := Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) b
  let M : Points ℂ H ℂ → Matrix (Fin N) (Fin N) ℂ := pointMatrix c
  let D := derivationMatrix c
  have hxy : Commute x y := hab.map _
  have hM (p q) : M (p * q) = M p * M q := pointMatrix_mul hc p q
  have hM' (p) : M p * M p⁻¹ = 1 := by rw [← hM, mul_inv_cancel]; exact pointMatrix_one hc
  have hM'' (p) : M p⁻¹ * M p = 1 := mul_eq_one_comm.1 (hM' p)
  obtain ⟨ξ, hξ : _ = D ξ * M x⟩ := exists_map_snd_eq hc a
  obtain ⟨η, hη : _ = D η * M y⟩ := exists_map_snd_eq hc b
  have hD (p : Points ℂ H ℂ) (ξ) : D (lieAdjointRepresentation ℂ H p ξ) = M p * (D ξ * M p⁻¹) :=
    (derivationMatrix_adjoint hc p ξ).trans (mul_assoc _ _ _)
  have h1 : ξ - lieAdjointRepresentation ℂ H y ξ = η - lieAdjointRepresentation ℂ H x η := by
    have h : M x * (D η * M y) + D ξ * M x * M y = M y * (D ξ * M x) + D η * M y * M x := by
      rw [← hξ, ← hη]
      exact (map_snd_mul hc a b).symm.trans
        ((congrArg (fun p => (pointMatrix c p).map (·.snd)) hab.eq).trans (map_snd_mul hc b a))
    have hxy' (A) : M x * (M y⁻¹ * A) = M y⁻¹ * (M x * A) := by
      rw [← mul_assoc, ← hM, hxy.inv_right.eq, hM, mul_assoc]
    have hy (A) : M y * (M y⁻¹ * A) = A := by rw [← mul_assoc, hM', one_mul]
    have h' := congrArg (· * (M y⁻¹ * M x⁻¹)) h
    simp only [add_mul, mul_assoc, hxy', hy, hM', mul_one] at h'
    refine derivationMatrix_injective hgen ?_
    change D _ = D _
    rw [map_sub, map_sub, hD, hD, sub_eq_sub_iff_add_eq_add, add_comm, h', add_comm]
  obtain ⟨ζ, ξ', η', h2, h3, h4, h5, h6⟩ := exists_sub_eq_of_commute
    (hxy.map (lieAdjointRepresentation ℂ H)) hss h1
  obtain ⟨Z, hZ⟩ := exists_pointMatrix_coeff hc ζ
  obtain ⟨P, hP⟩ := exists_pointMatrix_coeff hc ξ'
  obtain ⟨Q, hQ⟩ := exists_pointMatrix_coeff hc η'
  let C := Points.map (H := H) (Algebra.ofId ℂ ℂ⟦X⟧)
  have hC (p m) : (pointMatrix c (C p)).map (coeff m) = if m = 0 then M p else 0 := by
    ext i j
    refine (coeff_C m (p.hom (c i j))).trans ?_
    split_ifs <;> rfl
  have hMD {p : Points ℂ H ℂ} {ξ} (h : lieAdjointRepresentation ℂ H p ξ = ξ) :
      Commute (M p) (D ξ) := by
    have h' := hD p ξ
    rw [h] at h'
    rw [Commute, SemiconjBy]
    nth_rw 2 [h']
    rw [mul_assoc, mul_assoc, hM'', mul_one]
  have hDD : Commute (D ξ') (D η') := by
    have hT (ξ) : tangentMatrix (R := ℂ) c (1 ⊗ₜ[ℂ] ξ) = D ξ := by
      rw [tangentMatrix_tmul, one_smul]
      rfl
    have h := tangentMatrix_lie (R := ℂ) hc (1 ⊗ₜ[ℂ] ξ') (1 ⊗ₜ[ℂ] η')
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hfix _ _ h2 h4, hT, hT, hT, map_zero] at h
    exact sub_eq_zero.1 h.symm
  have hPQ : Commute P Q := commute_of_coeff hc hgen fun m n => by
    rw [hP, hQ]
    exact ((hDD.pow_pow m n).smul_left _).smul_right _
  have hPy : Commute P (C y) := commute_of_coeff hc hgen fun m n => by
    rw [hP, hC]
    split_ifs
    exacts [(((hMD h3).pow_right m).smul_right _).symm, Commute.zero_right _]
  have hxQ : Commute (C x) Q := commute_of_coeff hc hgen fun m n => by
    rw [hQ, hC]
    split_ifs
    exacts [((hMD h4).pow_right n).smul_right _, Commute.zero_left _]
  have key {p : Points ℂ H (DualNumber ℂ)} {q : Points ℂ H ℂ} {ξ ξ'} {P : Points ℂ H ℂ⟦X⟧}
      (hq : (pointMatrix c p).map (·.fst) = M q) (hξ : (pointMatrix c p).map (·.snd) = D ξ * M q)
      (hP : ∀ n, (pointMatrix c P).map (coeff n) = (n.factorial : ℂ)⁻¹ • D ξ' ^ n)
      (h : ξ = ξ' + (ζ - lieAdjointRepresentation ℂ H q ζ)) :
      Points.map (firstOrder ℂ) (Z * (P * C q) * Z⁻¹) = p := by
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]
    have h0 (W : Points ℂ H ℂ⟦X⟧) : (pointMatrix c (Points.map (firstOrder ℂ) W)).map (·.fst) =
        (pointMatrix c W).map (coeff 0) := by
      ext i j
      simp [firstOrder, pointMatrix]
    have h1 (W : Points ℂ H ℂ⟦X⟧) : (pointMatrix c (Points.map (firstOrder ℂ) W)).map (·.snd) =
        (pointMatrix c W).map (coeff 1) := by
      ext i j
      simp [firstOrder, pointMatrix]
    refine eq_of_map_fst_of_map_snd hgen ?_ ?_
    · rw [map_fst_mul hc, hq, map_mul, map_mul, map_fst_mul hc, map_fst_mul hc, h0, h0, h0, hZ, hP,
        hC]
      simp
    · rw [map_snd_mul hc, hq, hξ, map_mul, map_mul, map_snd_mul hc, map_snd_mul hc, map_fst_mul hc,
        h0, h0, h0, h1, h1, h1, hZ, hP, hC, hZ, hP, hC]
      have h2 : D ξ' * M q + D ζ * M q = M q * D ζ + D ξ * M q := by
        rw [h, map_add, map_sub, hD, add_mul, sub_mul, mul_assoc, mul_assoc, hM'', mul_one]
        abel
      simpa using h2
  exact ⟨Z * (P * C x) * Z⁻¹, Z * (Q * C y) * Z⁻¹, (Commute.conj_iff Z).2
    ((hPQ.mul_right hPy).mul_left (hxQ.mul_right (hxy.map C))), key rfl hξ hP h5, key rfl hη hQ h6⟩

end Matrices

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {Λ Y ι : Type}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup Y] {R : RootDatum ι Λ Y}
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (F : RootDecomposition φ₀ R)

include F

/-- **Commuting pairs of tangent vectors are velocities of commuting formal curves** at a regular
semisimple point. -/
theorem exists_commute_firstOrder_of_regular {a b : Points ℂ H (DualNumber ℂ)} (hab : Commute a b)
    {g : Points ℂ H ℂ} {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (ha : Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) a = g * torusPoints φ₀ τ * g⁻¹)
    (hτ : ∀ i, characterValue (R.root i) τ ≠ 1) :
    ∃ α β : Points ℂ H ℂ⟦X⟧, Commute α β ∧ Points.map (firstOrder ℂ) α = a ∧
      Points.map (firstOrder ℂ) β = b := by
  obtain ⟨N, c, hc, hgen⟩ := exists_comatrix_adjoin_eq_top ℂ H
  let C := Points.map (H := H) (Algebra.ofId ℂ ℂ⟦X⟧)
  let C' := Points.map (H := H) (Algebra.ofId ℂ (DualNumber ℂ))
  have hC (x) : Points.map (firstOrder ℂ) (C x) = C' x :=
    Points.ext fun f => (firstOrder ℂ).commutes (x.hom f)
  have hC' (x) : Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (C' x) = x := rfl
  obtain ⟨α, β, hαβ, h1, h2⟩ := exists_commute_firstOrder hc hgen (a := C' g⁻¹ * a * (C' g⁻¹)⁻¹)
    (b := C' g⁻¹ * b * (C' g⁻¹)⁻¹) (x := torusPoints φ₀ τ) ((Commute.conj_iff _).2 hab) (by
      simp only [map_mul, map_inv, ha, hC']
      group) (isCompl_ker_range_one_sub (isSemisimple_adjoint_torusPoints τ)) fun ξ η hξ hη => by
    obtain ⟨x, rfl⟩ := mem_range_of_adjoint_eq F hτ hξ
    obtain ⟨y, rfl⟩ := mem_range_of_adjoint_eq F hτ hη
    exact lie_map_map φ₀ x y
  refine ⟨C g * α * (C g)⁻¹, C g * β * (C g)⁻¹, (Commute.conj_iff _).2 hαβ, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, h1, hC, map_inv]
    group
  · rw [map_mul, map_mul, map_inv, h2, hC, map_inv]
    group

/-- **The scheme of commuting pairs is generically reduced** along the components on which the first
member is regular somewhere, which means that its discriminant `D` is not zero. -/
theorem exists_forall_mul_mem_relationIdeal {D : H} (hD : D ∈ SatakeCategory.classFunctions ℂ H)
    (hDr : ∀ τ, (torusPoints φ₀ τ).hom D ≠ 0 ↔ ∀ i, characterValue (R.root i) τ ≠ 1)
    (hDs : ∀ x : Points ℂ H ℂ, x.hom D ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {p : Ideal (FramedRing H 1)} (hp : p ∈ (relationIdeal H 1).minimalPrimes)
    (hDp : (universalPoint H 1 (.inl 0)).hom D ∉ p) :
    ∃ f ∉ p, ∀ a ∈ p, f * a ∈ relationIdeal H 1 := by
  have := SurfaceRelations.smooth_framedRing (H := H) 1
  refine Ideal.exists_forall_mul_mem_of_powerSeries (k := ℂ) hp hDp fun Ψ hΨ hΨD => ?_
  let x (i : Loops 1) : Points ℂ H (DualNumber ℂ) := Points.map Ψ (universalPoint H 1 i)
  obtain ⟨g, τ, hx⟩ := hDs (Points.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (x (.inl 0))) hΨD
  have hτ : (torusPoints φ₀ τ).hom D ≠ 0 := by
    rw [← apply_conj hD g, ← hx]
    exact hΨD
  have h {A : Type} [CommRing A] [Algebra ℂ A] (y : Loops 1 → Points ℂ H A) :
      commutatorProduct y = ⁅y (.inl 0), y (.inr 0)⁆ := by
    simp [commutatorProduct]
  have hxy : Commute (x (.inl 0)) (x (.inr 0)) := by
    have h3 := SurfaceRelations.commutatorProduct_map_universalPoint (φ := Ψ) fun a ha => hΨ ha
    rw [h] at h3
    exact commutatorElement_eq_one_iff_mul_comm.1 h3
  obtain ⟨α, β, hαβ, h1, h2⟩ := exists_commute_firstOrder_of_regular F hxy hx ((hDr τ).1 hτ)
  let ρ : Loops 1 → Points ℂ H ℂ⟦X⟧ := Sum.elim (fun _ => α) fun _ => β
  refine ⟨framedLift ρ, relationIdeal_le_ker ρ ?_, PiTensorProduct.algHom_ext fun i => ?_⟩
  · rw [h]
    exact commutatorElement_eq_one_iff_mul_comm.2 hαβ
  · have h3 : Points.map (firstOrder ℂ) (ρ i) = x i := by
      rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
      exacts [h1, h2]
    rw [← map_framedLift_universalPoint ρ i] at h3
    exact congrArg Points.hom h3

end StatementNotions.GenusOne
