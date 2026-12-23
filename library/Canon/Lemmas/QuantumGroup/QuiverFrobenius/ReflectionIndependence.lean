/-
Algebraic independence of the central matrix of the reflection algebra.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeFactorUnit
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Independence of the entries of `C`

The reflection algebra maps to an edge model by `A ↦ (1 + c X D)⁻¹`, which sends `C` to the
inverse of `1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ)`.  If the powers of the entries of the model are independent,
so are the entries of that inverse, a generic invertible matrix.

* `QuantumGroup.QuiverFrobenius.injective_aeval_of_inverse`: the commutative statement.
* `QuantumGroup.QuiverFrobenius.injective_reflectionCoeff`: independence of the entries of `C`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped IsMulCommutative

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {N : ℕ}

/-- The entries of an inverse of the image of `P` under an injective map are independent if some
point inverts `P` to a matrix with independent entries. -/
theorem injective_aeval_inverse_of_point {R K F : Type*} [CommRing R] [Algebra k R] [CommRing K]
    [Algebra k K] [CommRing F] [Algebra k F] (P : Matrix (Fin N) (Fin N) R) (φ : R →ₐ[k] K)
    (hφ : Function.Injective φ) (V : Matrix (Fin N) (Fin N) K) (hV : φ.mapMatrix P * V = 1)
    (χ : R →ₐ[k] F) (M : Matrix (Fin N) (Fin N) F) (hχ : χ.mapMatrix P * M = 1)
    (hM : Function.Injective
      (MvPolynomial.aeval fun p => M p.1 p.2 : MvPolynomial (Fin N × Fin N) k →ₐ[k] F)) :
    Function.Injective
      (MvPolynomial.aeval fun p => V p.1 p.2 : MvPolynomial (Fin N × Fin N) k →ₐ[k] K) := by
  have unit_det : ∀ {T : Type _} [CommRing T] {U W : Matrix (Fin N) (Fin N) T}, U * W = 1 →
      IsUnit U.det := fun {T} _ {U W} h => .of_mul_eq_one W.det (by rw [← det_mul, h, det_one])
  have hu : IsUnit (φ P.det) := by rw [AlgHom.map_det]; exact unit_det hV
  have hu' : IsUnit (χ P.det) := by
    rw [AlgHom.map_det]
    exact .of_mul_eq_one M.det (by rw [← det_mul, hχ, det_one])
  let ι : R →ₐ[k] Localization.Away P.det := IsScalarTower.toAlgHom k R _
  let ψ : Localization.Away P.det →ₐ[k] K := IsLocalization.Away.liftAlgHom (f := φ) P.det hu
  let ξ : Localization.Away P.det →ₐ[k] F := IsLocalization.Away.liftAlgHom (f := χ) P.det hu'
  have hψι : ψ.comp ι = φ :=
    AlgHom.ext fun r => IsLocalization.Away.lift_eq (g := φ.toRingHom) P.det hu r
  have hξι : ξ.comp ι = χ :=
    AlgHom.ext fun r => IsLocalization.Away.lift_eq (g := χ.toRingHom) P.det hu' r
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun z hz => by
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj P.det z
    have hr0 : r = 0 := hφ (by
      rw [map_zero, ← hψι, AlgHom.comp_apply]
      show ψ (algebraMap R (Localization.Away P.det) r) = 0
      rw [← hr, map_mul, hz, zero_mul])
    rw [hr0, map_zero] at hr
    exact ((IsLocalization.Away.algebraMap_isUnit P.det).pow n).mul_left_eq_zero.1 hr
  have hdet : IsUnit (ι.mapMatrix P).det := by
    rw [← AlgHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit P.det
  have hW : ι.mapMatrix P * (ι.mapMatrix P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hψW : ψ.mapMatrix (ι.mapMatrix P)⁻¹ = V := by
    refine left_inv_eq_right_inv (a := φ.mapMatrix P) (mul_eq_one_comm.1 ?_) hV
    rw [← hψι, ← AlgHom.mapMatrix_comp, AlgHom.comp_apply, ← map_mul, hW, map_one]
  have hξW : ξ.mapMatrix (ι.mapMatrix P)⁻¹ = M := by
    refine left_inv_eq_right_inv (a := χ.mapMatrix P) (mul_eq_one_comm.1 ?_) hχ
    rw [← hξι, ← AlgHom.mapMatrix_comp, AlgHom.comp_apply, ← map_mul, hW, map_one]
  refine (injective_iff_map_eq_zero _).2 fun G hG => ?_
  have hW₀ : MvPolynomial.aeval (fun p : Fin N × Fin N => (ι.mapMatrix P)⁻¹ p.1 p.2) G =
      (0 : Localization.Away P.det) := hψ (by
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← hG, ← hψW]
    rfl)
  refine hM ?_
  rw [map_zero, ← map_zero ξ, ← hW₀, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← hξW]
  rfl

/-- The entries of the inverse of `1 + a X D` are independent if those of `X`, `D` are. -/
theorem injective_aeval_of_inverse {K : Type*} [CommRing K] [Algebra k K] {a : k} (ha : a ≠ 0)
    (φ : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k →ₐ[k] K) (hφ : Function.Injective φ)
    (V : Matrix (Fin N) (Fin N) K)
    (hV : (1 + a • ((Matrix.of fun i j => φ (MvPolynomial.X (.inl (i, j)))) *
      Matrix.of fun i j => φ (MvPolynomial.X (.inr (i, j))))) * V = 1) :
    Function.Injective
      (MvPolynomial.aeval fun p => V p.1 p.2 : MvPolynomial (Fin N × Fin N) k →ₐ[k] K) := by
  let M : Matrix (Fin N) (Fin N) (FractionRing (MvPolynomial (Fin N × Fin N) k)) :=
    (algebraMap (MvPolynomial (Fin N × Fin N) k) _).mapMatrix (mvPolynomialX (Fin N) (Fin N) k)
  have hM : IsUnit M.det := by
    show IsUnit ((algebraMap (MvPolynomial (Fin N × Fin N) k) _).mapMatrix
      (mvPolynomialX (Fin N) (Fin N) k)).det
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (det_mvPolynomialX_ne_zero (Fin N) k))
  let χ : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k →ₐ[k]
      FractionRing (MvPolynomial (Fin N × Fin N) k) := MvPolynomial.aeval
    (Sum.elim (fun p => (1 : Matrix (Fin N) (Fin N) _) p.1 p.2)
      fun p => (a⁻¹ • (M⁻¹ - 1)) p.1 p.2)
  refine injective_aeval_inverse_of_point
    (1 + a • ((Matrix.of fun i j => MvPolynomial.X (.inl (i, j))) *
      Matrix.of fun i j => MvPolynomial.X (.inr (i, j)))) φ hφ V ?_ χ M ?_ ?_
  · simp only [map_add, map_one, map_smul, map_mul]
    exact hV
  · have hx : χ.mapMatrix (Matrix.of fun i j => MvPolynomial.X (.inl (i, j))) = 1 :=
      Matrix.ext fun i j => MvPolynomial.aeval_X _ _
    have hy : χ.mapMatrix (Matrix.of fun i j => MvPolynomial.X (.inr (i, j))) =
        a⁻¹ • (M⁻¹ - 1) := Matrix.ext fun i j => MvPolynomial.aeval_X _ _
    simp only [map_add, map_one, map_smul, map_mul, hx, hy, one_mul, smul_smul,
      mul_inv_cancel₀ ha, one_smul, add_sub_cancel]
    exact Matrix.nonsing_inv_mul _ hM
  · convert IsFractionRing.injective (MvPolynomial (Fin N × Fin N) k)
      (FractionRing (MvPolynomial (Fin N × Fin N) k)) using 1
    exact congrArg DFunLike.coe (MvPolynomial.algHom_ext (g := IsScalarTower.toAlgHom k _ _)
      fun p => MvPolynomial.aeval_X _ _)

variable {q : kˣ} {ℓ : ℕ}

/-- `q - q⁻¹` is nonzero at an odd root of unity of order above `1`. -/
theorem sub_inv_ne_zero_of_odd (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ) :
    (q : k) - ↑q⁻¹ ≠ 0 := fun e => by
  rw [sub_eq_zero] at e
  have h2 : (q : k) ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 2 [e]
    exact q.mul_inv
  have := Nat.le_of_dvd (by omega) (hq.dvd_of_pow_eq_one 2 h2)
  obtain ⟨m, rfl⟩ := hℓ
  omega

/-- **The entries of `C` are algebraically independent**, given an edge model with independent
powers. -/
theorem injective_reflectionCoeff (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    {B : Type*} [Ring B] [Algebra k B] {X D : Matrix (Fin N) (Fin N) B} (h : IsEdgePair q X D)
    {Y : Matrix (Fin N) (Fin N) B}
    (hY₁ : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * Y = 1)
    (hY₂ : Y * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1)
    (φ : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k →ₐ[k] B)
    (hφX : ∀ i j, φ (MvPolynomial.X (.inl (i, j))) = X i j ^ ℓ)
    (hφD : ∀ i j, φ (MvPolynomial.X (.inr (i, j))) = D i j ^ ℓ) (hφ : Function.Injective φ)
    (e : MvPolynomial (Fin N × Fin N) k →ₐ[k] ReflectionAlgebra q N)
    (he : ∀ i j, e (MvPolynomial.X (i, j)) = reflectionCoeff q N ℓ i j) :
    Function.Injective e := by
  set f := reflectionLift Y _ (h.momentFactor_inv_reflection hY₁ hY₂) hY₂ hY₁
  have hgen : ∀ x, ∀ i j, Commute (φ (MvPolynomial.X x)) (X i j) ∧
      Commute (φ (MvPolynomial.X x)) (D i j) := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) i j
    · rw [hφX]
      exact ⟨h.pow_x_commute_x hℓ h1 hq _ _ _ _, h.pow_x_commute_d hℓ h1 hq _ _ _ _⟩
    · rw [hφD]
      exact ⟨h.pow_d_commute_x hℓ h1 hq _ _ _ _, h.pow_d_commute_d hℓ h1 hq _ _ _ _⟩
  have hfac : ∀ x i j, Commute (φ (MvPolynomial.X x))
      (((1 : Matrix (Fin N) (Fin N) B) + ((q : k) - ↑q⁻¹) • (X * D)) i j) := fun x i j => by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    refine Commute.add_right (by split_ifs <;> simp) ?_
    exact (Commute.sum_right _ _ _ fun c _ =>
      (hgen x i c).1.mul_right (hgen x c j).2).smul_right _
  have hf : ∀ x r, Commute (φ (MvPolynomial.X x)) (f r) := fun x r =>
    Subalgebra.mem_centralizer_iff k |>.1 (reflection_induction
      (S := (Subalgebra.centralizer k {φ (MvPolynomial.X x)}).comap f)
      (fun i j => (Subalgebra.mem_centralizer_iff k).2 fun _ hg => by
        rw [Set.mem_singleton_iff.1 hg]
        show φ (MvPolynomial.X x) * f _ = f _ * φ (MvPolynomial.X x)
        simp only [f, reflectionLift_gen]
        exact (commute_inverse_entry hY₁ hY₂ (hfac x) i j).eq)
      (fun i j => (Subalgebra.mem_centralizer_iff k).2 fun _ hg => by
        rw [Set.mem_singleton_iff.1 hg]
        show φ (MvPolynomial.X x) * f _ = f _ * φ (MvPolynomial.X x)
        simp only [f, reflectionLift_inv]
        exact (hfac x i j).eq)
      r) _ rfl
  let K : Subalgebra k B := Algebra.adjoin k (Set.range (fun x => φ (MvPolynomial.X x)) ∪
    Set.range fun p : Fin N × Fin N => f (reflectionCoeff q N ℓ p.1 p.2))
  have : IsMulCommutative K := Algebra.isMulCommutative_adjoin k (by
    rintro _ (⟨x, rfl⟩ | ⟨p, rfl⟩) _ (⟨y, rfl⟩ | ⟨p', rfl⟩)
    · exact ((Commute.all (MvPolynomial.X x) (MvPolynomial.X y)).map φ).eq
    · exact (hf x _).eq
    · exact (hf y _).symm.eq
    · have hc : Commute (reflectionCoeff q N ℓ p.1 p.2) (reflectionCoeff q N ℓ p'.1 p'.2) :=
        (Subalgebra.mem_center_iff.1 (reflectionCoeff_mem_center hq hℓ h1 p.1 p.2) _).symm
      exact (hc.map f).eq)
  let V : Matrix (Fin N) (Fin N) K := Matrix.of fun i j =>
    ⟨f (reflectionCoeff q N ℓ i j), Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)⟩
  let φK : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k →ₐ[k] K :=
    MvPolynomial.aeval fun x => ⟨φ (MvPolynomial.X x), Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)⟩
  have hval : K.val.comp φK = φ := MvPolynomial.algHom_ext fun x => by simp [φK]
  have hφK : Function.Injective φK := fun u v huv => hφ (by rw [← hval]; exact congrArg K.val huv)
  have hV : (1 + ((q : k) - ↑q⁻¹) ^ ℓ •
      ((Matrix.of fun i j => φK (MvPolynomial.X (.inl (i, j)))) *
        Matrix.of fun i j => φK (MvPolynomial.X (.inr (i, j))))) * V = 1 := by
    refine Matrix.map_injective (f := K.val) Subtype.val_injective ?_
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_add _ (map_add K.val), map_one_matrix,
      Matrix.map_smul K.val _ (map_smul K.val _), Matrix.map_mul]
    have hx : (Matrix.of fun i j => φK (MvPolynomial.X (.inl (i, j)))).map K.val =
        X.map (· ^ ℓ) := Matrix.ext fun i j => by simp [φK, hφX]
    have hd : (Matrix.of fun i j => φK (MvPolynomial.X (.inr (i, j)))).map K.val =
        D.map (· ^ ℓ) := Matrix.ext fun i j => by simp [φK, hφD]
    rw [hx, hd, show V.map K.val = (reflectionCoeff q N ℓ).map f from rfl]
    exact momentPowers_mul_coeff hℓ h1 hq h hY₁ hY₂
  have key : f.comp e = K.val.comp (MvPolynomial.aeval fun p => V p.1 p.2) :=
    MvPolynomial.algHom_ext fun p => by simp [he, V]
  have hinj := injective_aeval_of_inverse (pow_ne_zero ℓ (sub_inv_ne_zero_of_odd hℓ h1 hq))
    φK hφK V hV
  exact fun u v huv => hinj (Subtype.val_injective
    ((DFunLike.congr_fun key u).symm.trans ((congrArg f huv).trans (DFunLike.congr_fun key v))))

end QuantumGroup.QuiverFrobenius
