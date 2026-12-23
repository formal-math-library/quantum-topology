import Canon.Lemmas.ClassicalLanglands.JetScheme.Derivation
import Canon.Lemmas.LanglandsStatement.Satake.WeightSlots
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.FamilyMonodromic

/-!
# Monodromy along a cocharacter for modules invariant along the jets

The right-invariant derivation of the tangent vector of a cocharacter `μ` gives a derivation of
the jets. Along the constant arcs of `μ` it is `T d/dT` and in weight bases the matrices of the
jets are diagonal with exponents `μ χ`. So a module invariant along the jets is monodromic on the
chart of weight bases for the weights of `μ`.

## Main results

* `LanglandsStatement.MatrixRealisation.isMonodromic_euler_cocharacter`: the monodromy.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra WithConv
  Opposite

open scoped TensorProduct

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

open Grassmannian _root_.Grassmannian

attribute [local instance] sectionsAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- A diagonal matrix on slots. -/
theorem slotShift_diagonal {R : Type u} [CommRing R] {m : ℕ} (N : ℕ) (v : Fin m → R) :
    slotShift N (Matrix.diagonal v) 0 =
      Matrix.diagonal fun p : ULift.{u} (Fin m × Fin (2 * N)) => v p.down.1 := by
  ext ⟨a, s⟩ ⟨b, t⟩
  simp only [slotShift, Matrix.of_apply, Matrix.diagonal_apply, add_zero, Fin.val_inj,
    ULift.up_inj, Prod.mk.injEq]
  by_cases h : t = s <;> by_cases h' : a = b <;> simp_all [eq_comm (a := s), eq_comm (a := a)]

/-- A change of scalars on slots. -/
theorem slotShift_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (N : ℕ)
    (a : Matrix (Fin m) (Fin m) R) : (slotShift N a 0).map f = slotShift N (a.map f) 0 := by
  ext p q
  simp [slotShift, apply_ite f]

/-- A frame of slots from a weight basis. -/
def weightSlotFrame (F : ∀ j, FDComod.WeightFrame φ (ρ.coeff j)) (N : ℕ) (j : Fin ρ.count) :
    Matrix.GeneralLinearGroup (ρ.Slots j N) k :=
  ⟨slotShift N (F j).basis 0, slotShift N (F j).inv 0,
    by rw [slotShift_mul_slotShift, (F j).inv_mul, slotShift_one],
    by rw [slotShift_mul_slotShift, (F j).mul_inv, slotShift_one]⟩

/-- The right-invariant derivation of a cocharacter is `T d/dT` along it. -/
theorem exists_cocharacterDerivation (μ : X →+ ℤ) :
    ∃ D : Derivation k H H,
      (∀ f, D f = TensorProduct.lid k H ((PointDerivation.toForm k H
        (torusLie φ ((Int.castAddHom k).comp μ))).rTensor H (Coalgebra.comul (R := k) f))) ∧
      ∀ f, AddMonoidAlgebra.mapDomainAlgHom k k μ (φ (D f)) =
        LaurentPolynomial.logDeriv k (AddMonoidAlgebra.mapDomainAlgHom k k μ (φ f)) := by
  let l : X →+ k := (Int.castAddHom k).comp μ
  obtain ⟨D, hD⟩ := exists_rightInvariantDerivation (torusLie φ l)
  refine ⟨D, hD, fun f => ?_⟩
  let E : AddMonoidAlgebra k X ⊗[k] AddMonoidAlgebra k X →ₗ[k] AddMonoidAlgebra k X :=
    (TensorProduct.lid k _).toLinearMap ∘ₗ (characterForm l).rTensor _
  have h1 : φ (D f) = E (Coalgebra.comul (φ f)) := by
    rw [hD, ← CoalgHomClass.map_comp_comul_apply]
    generalize Coalgebra.comul (R := k) f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [E, toForm_torusLie]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h1]
  generalize φ f = x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x c =>
    simp [E, -LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.comul_single,
      characterForm_single, l, mul_comm]

/-- The matrices of the jets are differentiated by the matrix of the tangent vector. -/
theorem map_jetMatrix_derivation (N : ℕ) {ξ : PointDerivation k H} {D : Derivation k H H}
    (hD : ∀ f, D f = TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H (Coalgebra.comul (R := k) f)))
    {δ : Derivation k (JetAlgebra k H (2 * N)) (JetAlgebra k H (2 * N))}
    (hδ : ∀ h n, δ (JetAlgebra.coordinate h n) = JetAlgebra.coordinate (D h) n)
    (j : Fin ρ.count) :
    (ρ.jetMatrix j N).map δ = ρ.jetMatrix j N * (slotShift N
      (FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H ξ))) 0).map
        (algebraMap k _) := by
  classical
  ext ⟨b, s'⟩ ⟨a, s⟩
  simp only [Matrix.map_apply, jetMatrix, Matrix.mul_apply, slotShift, Matrix.of_apply,
    add_zero, apply_ite δ, map_zero, apply_ite (algebraMap k (JetAlgebra k H (2 * N))), mul_ite,
    ite_mul, zero_mul, mul_zero]
  rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.ulift_symm_apply, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : s' ≤ s
  · simp only [if_pos h, hδ, hD, (ρ.isComatrix j).1, map_sum, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, FDComod.formMatrix_apply]
    let coord : H →+ JetAlgebra k H (2 * N) := AddMonoidHom.mk'
      (fun z => JetAlgebra.coordinate z ((s : ℕ) - s')) fun x y => JetAlgebra.coordinate_add x y _
    change coord _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change JetAlgebra.coordinate _ _ = _
    rw [JetAlgebra.coordinate_smul]
    exact (Algebra.smul_def (A := JetAlgebra k H (2 * N)) _ _).trans (mul_comm _ _)
  · simp only [if_neg h, Finset.sum_const_zero]

variable [CharZero k] [Algebra.Smooth k H] (F : ∀ j, FDComod.WeightFrame φ (ρ.coeff j)) (N : ℕ)
  {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))

/-- **Invariance along the jets gives monodromy for every cocharacter.** -/
theorem isMonodromic_euler_cocharacter (μ : X →+ ℤ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    {n : ℕ} (e : ProductVariables J ≃ Fin n) :
    Monodromic.IsMonodromic k
      (Monodromic.Weyl.euler fun i =>
        ((variableWeight J (fun j p => μ ((F j).weight p.down.1)) (e.symm i) : ℤ) : k))
      ((Semipurity.weylRestrict (ρ.isAffineOpen_frameChart N k hJ (weightSlotFrame F N))
        (ρ.frameCoordinates N k hJ (weightSlotFrame F N) e)).obj
          ((sectionsAt (ρ.frameChart N k hJ (weightSlotFrame F N)).opensRange).obj M)) := by
  classical
  have := JetAlgebra.smooth k H (2 * N)
  obtain ⟨D, hD, hτ⟩ := exists_cocharacterDerivation (φ := φ) μ
  obtain ⟨δ, hδ'⟩ := JetAlgebra.exists_derivation (m := 2 * N) D 0
  have hδ : ∀ h n, δ (JetAlgebra.coordinate h n) = JetAlgebra.coordinate (D h) n := fun h n => by
    rcases lt_or_ge n (2 * N) with hn | hn
    · simpa using hδ' h n hn
    · rw [JetAlgebra.coordinate_of_le _ hn, JetAlgebra.coordinate_of_le _ hn, map_zero]
  let τ : H →ₐ[k] LaurentPolynomial k :=
    (AddMonoidAlgebra.mapDomainAlgHom k k μ).comp (φ : H →ₐ[k] AddMonoidAlgebra k X)
  obtain ⟨γ, hγ⟩ := JetAlgebra.exists_of_truncated (k := k) (m := 2 * N)
    (fun h => PowerSeries.C (τ h)) (fun a b i _ => by simp)
    (fun c a i _ => by simp [PowerSeries.coeff_C, apply_ite (fun z => c • z)])
    (fun i _ => by rw [map_one, map_one]) (fun a b i _ => by rw [map_mul, map_mul])
  refine ρ.isMonodromic_euler_of_familyAction N (fun j => ρ.jetMatrix j N)
    (fun j => ρ.jetMatrix_rightInverse j N) hJ (weightSlotFrame F N) hM hinv δ
    (fun j => map_jetMatrix_derivation N hD hδ j) γ (fun z => ?_)
    (fun j => ?_) (fun j => ?_) e
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C c =>
      change γ (δ (algebraMap k _ c)) =
        LaurentPolynomial.logDeriv k (γ (algebraMap k (JetAlgebra k H (2 * N)) c))
      rw [δ.map_algebraMap, map_zero, γ.commutes]
      simp [-LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coe_algebraMap]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      obtain ⟨h, i, hi⟩ := i
      have hX : (Ideal.Quotient.mk (Ideal.span (jetRelations k H (2 * N))))
          (MvPolynomial.X (h, ⟨i, hi⟩)) = JetAlgebra.coordinate h i := by
        rw [JetAlgebra.coordinate, jetSymbol, dif_pos hi]
      rw [map_mul, hX, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        map_mul, LaurentPolynomial.logDeriv_mul, hp, hδ, hγ _ _ hi, hγ _ _ hi, PowerSeries.coeff_C,
        PowerSeries.coeff_C]
      split_ifs
      · rw [show τ (D h) = LaurentPolynomial.logDeriv k (τ h) from hτ h]
      · rw [map_zero]
  · change slotShift N (F j).basis 0 * slotShift N _ 0 * slotShift N (F j).inv 0 = _
    simp only [slotShift_mul_slotShift, add_zero, ← mul_assoc]
    refine Eq.trans ?_ (slotShift_diagonal N fun x => ((μ ((F j).weight x) : ℤ) : k))
    refine congrArg (fun B => slotShift N B 0) (Matrix.ext fun x y => ?_)
    refine ((F j).lieMatrix_apply (torusLie φ ((Int.castAddHom k).comp μ)) x y).trans ?_
    rw [toForm_torusLie, (F j).torus_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp [characterForm_single]
    · simp
  · let Mτ : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentPolynomial k) :=
      Matrix.of fun x y => τ (ρ.coeff j x y)
    have hC : (ρ.jetMatrix j N).map γ = slotShift N Mτ 0 := by
      refine Matrix.ext fun ⟨b, s'⟩ ⟨a, s⟩ => ?_
      simp only [Matrix.map_apply, jetMatrix, slotShift, Matrix.of_apply, add_zero, Mτ]
      by_cases h : s' ≤ s
      · rw [if_pos h, hγ _ _ (by omega), PowerSeries.coeff_C]
        refine if_congr ?_ rfl rfl
        rw [Nat.sub_eq_zero_iff_le]
        exact ⟨fun h' => le_antisymm h' h, le_of_eq⟩
      · rw [if_neg h, map_zero, if_neg fun h' => h (le_of_eq (Fin.ext h').symm)]
    rw [conjugate, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, hC,
      ← AlgHom.coe_toRingHom, ← RingHom.coe_comp, AlgHom.comp_algebraMap]
    change (slotShift N (F j).basis 0).map _ * _ * (slotShift N (F j).inv 0).map _ = _
    simp only [slotShift_map, slotShift_mul_slotShift, add_zero, ← mul_assoc]
    refine Eq.trans ?_ (slotShift_diagonal N fun x => LaurentPolynomial.T (μ ((F j).weight x)))
    refine congrArg (fun B => slotShift N B 0) (Matrix.ext fun x y => ?_)
    have h := congrArg (AddMonoidAlgebra.mapDomainAlgHom k k μ) ((F j).torus_apply x y)
    rw [apply_ite (AddMonoidAlgebra.mapDomainAlgHom k k μ), map_zero] at h
    refine Eq.trans ?_ (h.trans ?_)
    · change _ = τ _
      simp only [map_sum, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Mτ,
        Finset.sum_mul, Algebra.smul_def, map_mul, AlgHom.commutes]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · rw [Matrix.diagonal_apply]
      refine if_congr Iff.rfl ?_ rfl
      simp [-LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T]

end SatakePackage.LanglandsStatement.MatrixRealisation

end
