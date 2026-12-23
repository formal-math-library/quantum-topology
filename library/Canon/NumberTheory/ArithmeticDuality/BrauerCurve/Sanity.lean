import Canon.NumberTheory.ArithmeticDuality.BrauerCurve
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TensorProduct.Maps

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace BrauerCurveSanity

section Plumbing

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- `L ⊗_K M_n(C) ≅ M_n(L ⊗_K C)` as `L`-algebras. -/
def tensorMatrixEquiv (C : Type u) [Ring C] [Algebra K C] (n : ℕ) :
    L ⊗[K] Matrix (Fin n) (Fin n) C ≃ₐ[L] Matrix (Fin n) (Fin n) (L ⊗[K] C) :=
  (Algebra.TensorProduct.congr (Matrix.uniqueAlgEquiv (m := Unit)).symm AlgEquiv.refl).trans
    ((Matrix.kroneckerTMulAlgEquiv Unit (Fin n) K L L C).trans
      (Matrix.reindexAlgEquiv L _ (Equiv.punitProd (Fin n))))

/-- The base change of the class of `A` is the class of any central simple `L`-algebra
isomorphic to `L ⊗_K A`. -/
theorem baseChange_mk (A : CSA.{u, u} K) (B : CSA.{u, u} L) (e : L ⊗[K] A ≃ₐ[L] B) :
    BrauerGroup.baseChange K L (Quotient.mk _ A) = Quotient.mk _ B := by
  have h : ∃ (B : CSA.{u, u} L) (A' : CSA.{u, u} K),
      Quotient.mk _ A' = Quotient.mk (Brauer.CSA_Setoid K) A ∧
        Nonempty (L ⊗[K] A' ≃ₐ[L] B) := ⟨B, A, rfl, ⟨e⟩⟩
  unfold BrauerGroup.baseChange
  rw [dif_pos h]
  obtain ⟨A', hA', ⟨e'⟩⟩ := h.choose_spec
  obtain ⟨n, m, hn, hm, ⟨g⟩⟩ := Quotient.exact hA'
  exact Quotient.sound ⟨n, m, hn, hm, ⟨e'.symm.mapMatrix.trans <|
    (tensorMatrixEquiv K L A' n).symm.trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl g).trans <|
        (tensorMatrixEquiv K L A m).trans e.mapMatrix⟩⟩

/-- The central simple `K`-algebra `M_{n+1}(K)`. -/
def matrixCSA (n : ℕ) : CSA.{u, u} K := ⟨AlgCat.of K (Matrix (Fin (n + 1)) (Fin (n + 1)) K)⟩

/-- The class of `M_{n+1}(K)` is split by every extension `L / K`. -/
theorem matrixCSA_mem_relative (n : ℕ) :
    Quotient.mk _ (matrixCSA K n) ∈ BrauerGroup.relative K L := by
  show BrauerGroup.baseChange K L _ = _
  rw [baseChange_mk K L (matrixCSA K n) ⟨AlgCat.of L (Matrix (Fin (n + 1)) (Fin (n + 1)) L)⟩
    ((tensorMatrixEquiv K L K (n + 1)).trans (Algebra.TensorProduct.rid K L L).mapMatrix)]
  exact Quotient.sound ⟨1, n + 1, one_ne_zero, n.succ_ne_zero,
    ⟨(Matrix.compAlgEquiv (Fin 1) (Fin (n + 1)) L L).trans
      (Matrix.reindexAlgEquiv L L (Equiv.uniqueProd (Fin (n + 1)) (Fin 1)))⟩⟩

/-- For a Dedekind domain `R` that is not a field, the local rings of `Spec R` at closed
points are discrete valuation rings. -/
theorem isDiscreteValuationRing_stalk_spec (R : CommRingCat.{u}) [IsDedekindDomain R]
    (hR : ¬ IsField R) (v : Spec R) (hv : IsClosed ({v} : Set (Spec R))) :
    IsDiscreteValuationRing ((Spec R).presheaf.stalk v) := by
  let p : PrimeSpectrum R := v
  let _ : Algebra R ((Spec R).presheaf.stalk v) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk v) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hmax : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hv
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R
    (Ring.ne_bot_of_isMaximal_of_not_isField hmax hR) _

/-- The inclusion `Spec 𝔽₂ ⟶ Spec ℤ` of the closed point `(2)`. -/
def specZModTwoToInt : Spec (.of (ZMod 2)) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- `Spec 𝔽₂ ⟶ Spec ℤ` does not send the generic point to the generic point. -/
theorem specZModTwoToInt_genericPoint_ne :
    specZModTwoToInt (genericPoint (Spec (.of (ZMod 2)))) ≠ genericPoint (Spec (.of ℤ)) := by
  intro h
  have h2 : (2 : ℤ) ∈ PrimeSpectrum.asIdeal
      (R := CommRingCat.of ℤ) (specZModTwoToInt (genericPoint (Spec (.of (ZMod 2))))) := by
    show Int.castRingHom (ZMod 2) 2 ∈ PrimeSpectrum.asIdeal
      (R := CommRingCat.of (ZMod 2)) (genericPoint (Spec (.of (ZMod 2))))
    rw [show Int.castRingHom (ZMod 2) 2 = 0 from rfl]
    exact Ideal.zero_mem _
  rw [h, genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at h2
  exact absurd h2 (by decide)

end Plumbing

section Brauer

variable (Y : Scheme.{u}) [IsIntegral Y]
  (hY : ∀ v : Y, IsClosed ({v} : Set Y) → IsDiscreteValuationRing (Y.presheaf.stalk v))

/-- Characterisation: a class of `Br(F)` lies in `Br(Y)` iff it is split by the completion `F_v`
at every closed point `v` (its base change to `F_v` is the class of `F_v`).
Catalogue: nt-def-brauer-group-of-a-curve. -/
theorem mem_curveBrauerGroup_iff (x : BrauerGroup.{u, u} Y.functionField) :
    x ∈ Y.curveBrauerGroup hY ↔ ∀ (v : Y) (hv : IsClosed ({v} : Set Y)),
      letI := hY v hv
      BrauerGroup.baseChange Y.functionField
        ((⟨IsLocalRing.maximalIdeal _, inferInstance, IsDiscreteValuationRing.not_a_field _⟩ :
          IsDedekindDomain.HeightOneSpectrum (Y.presheaf.stalk v)).adicCompletion
            Y.functionField) x =
        Quotient.mk _ ⟨AlgCat.of _ ((⟨IsLocalRing.maximalIdeal _, inferInstance,
          IsDiscreteValuationRing.not_a_field _⟩ : IsDedekindDomain.HeightOneSpectrum
            (Y.presheaf.stalk v)).adicCompletion Y.functionField)⟩ :=
  Set.mem_iInter₂

/-- Characterisation, local case: for the spectrum of a local domain whose closed point `v` has a
discrete valuation ring as local ring, `Br(Y)` is the relative Brauer group `Br(F_v / F)` of the
completion at `v`; the generic point imposes no condition.
Catalogue: nt-def-brauer-group-of-a-curve. -/
theorem curveBrauerGroup_spec_of_isLocalRing (R : CommRingCat.{u}) [IsDomain R] [IsLocalRing R]
    (hY : ∀ v : Spec R, IsClosed ({v} : Set (Spec R)) →
      IsDiscreteValuationRing ((Spec R).presheaf.stalk v))
    (v : Spec R) (hv : IsClosed ({v} : Set (Spec R))) :
    (Spec R).curveBrauerGroup hY =
      letI := hY v hv
      BrauerGroup.relative (Spec R).functionField
        ((⟨IsLocalRing.maximalIdeal _, inferInstance, IsDiscreteValuationRing.not_a_field _⟩ :
          IsDedekindDomain.HeightOneSpectrum ((Spec R).presheaf.stalk v)).adicCompletion
            (Spec R).functionField) := by
  ext x
  refine ⟨fun h => Set.mem_iInter₂.1 h v hv, fun h => Set.mem_iInter₂.2 fun w hw => ?_⟩
  obtain rfl : w = v := by
    have hw' := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := R) w).1 hw
    have hv' := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := R) v).1 hv
    exact PrimeSpectrum.ext ((IsLocalRing.eq_maximalIdeal hw').trans
      (IsLocalRing.eq_maximalIdeal hv').symm)
  exact h

/-- Test, at `Y = Spec ℤ` (a regular integral scheme of dimension one): the class of the
matrix algebra `M₂(F)` lies in `Br(Spec ℤ)`, and every closed point (a prime `(p)`) has a
discrete valuation ring as local ring.
Catalogue: nt-def-brauer-group-of-a-curve. -/
theorem matrixCSA_mem_curveBrauerGroup_specInt :
    Quotient.mk _ (matrixCSA (Spec (.of ℤ)).functionField 1) ∈
      (Spec (.of ℤ)).curveBrauerGroup
        (isDiscreteValuationRing_stalk_spec (.of ℤ) Int.not_isField) :=
  Set.mem_iInter₂.2 fun _ _ => matrixCSA_mem_relative _ _ 1

end Brauer

section Degree

variable {X Y : Scheme.{u}}

/-- Agreement: the separable degree of the identity at `x` is Mathlib's `Field.finSepDegree` of
`κ(x)` over itself (the trivial extension).
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem residueSepDegree_id (x : X) :
    (𝟙 X : X ⟶ X).residueSepDegree x =
      Field.finSepDegree (X.residueField x) (X.residueField x) := by
  dsimp [Scheme.Hom.residueSepDegree]
  rw [Scheme.residueFieldMap_id]
  rfl

/-- The identity of `Spec ℚ` has separable degree `1` at the generic point (not the
junk value `0` of an infinite extension).
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem residueSepDegree_id_specRat :
    (𝟙 (Spec (.of ℚ)) : Spec (.of ℚ) ⟶ Spec (.of ℚ)).residueSepDegree
      (genericPoint (Spec (.of ℚ))) = 1 := by
  rw [residueSepDegree_id]
  exact Field.finSepDegree_self _

/-- Characterisation: separable degree times inseparable degree is the degree
`Scheme.Hom.residueDegree`, at every point.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem residueSepDegree_mul_finInsepDegree (f : X ⟶ Y) (x : X) :
    f.residueSepDegree x *
      (letI := (f.residueFieldMap x).hom.toAlgebra
      Field.finInsepDegree (Y.residueField (f x)) (X.residueField x)) = f.residueDegree x := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  exact Field.finSepDegree_mul_finInsepDegree _ _

/-- Test (holds): the identity of `Spec ℚ` is separable.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem isGenericallySeparable_id_specRat :
    (𝟙 (Spec (.of ℚ)) : Spec (.of ℚ) ⟶ Spec (.of ℚ)).IsGenericallySeparable := by
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [Scheme.residueFieldMap_id]
  exact Algebra.isSeparable_self _

/-- Non-instance: the closed point `Spec 𝔽₂ ⟶ Spec ℤ` is not separable, although its residue
extension `𝔽₂ / 𝔽₂` at the generic point is: a constant map is never separable.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem not_isGenericallySeparable_specZModTwoToInt :
    ¬ specZModTwoToInt.IsGenericallySeparable := fun h =>
  specZModTwoToInt_genericPoint_ne h.1

/-- Characterisation: a nonconstant morphism with finite function field extension is separable
iff its separable degree equals its degree.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem isGenericallySeparable_iff [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y)
    (hf : f (genericPoint X) = genericPoint Y)
    (hfin : letI := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
      FiniteDimensional (Y.residueField (f (genericPoint X))) (X.residueField (genericPoint X))) :
    f.IsGenericallySeparable ↔
      f.residueSepDegree (genericPoint X) = f.residueDegree (genericPoint X) := by
  let _ := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
  have : FiniteDimensional (Y.residueField (f (genericPoint X)))
    (X.residueField (genericPoint X)) := hfin
  exact ⟨fun h => (Field.finSepDegree_eq_finrank_iff _ _).2 h.2,
    fun h => ⟨hf, (Field.finSepDegree_eq_finrank_iff _ _).1 h⟩⟩

/-- Test (holds): the identity of `Spec ℚ` is purely inseparable.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem isGenericallyPurelyInseparable_id_specRat :
    (𝟙 (Spec (.of ℚ)) : Spec (.of ℚ) ⟶ Spec (.of ℚ)).IsGenericallyPurelyInseparable := by
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [Scheme.residueFieldMap_id]
  exact isPurelyInseparable_self _

/-- Non-instance: the closed point `Spec 𝔽₂ ⟶ Spec ℤ` is not purely inseparable: a constant
map is never purely inseparable.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem not_isGenericallyPurelyInseparable_specZModTwoToInt :
    ¬ specZModTwoToInt.IsGenericallyPurelyInseparable := fun h =>
  specZModTwoToInt_genericPoint_ne h.1

/-- Characterisation: a morphism is purely inseparable iff it is nonconstant and has separable
degree `1` at the generic point.
Catalogue: nt-def-degree-of-a-morphism-of-curves. -/
theorem isGenericallyPurelyInseparable_iff [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) : f.IsGenericallyPurelyInseparable ↔
      f (genericPoint X) = genericPoint Y ∧ f.residueSepDegree (genericPoint X) = 1 := by
  let _ := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
  exact and_congr_right fun _ => isPurelyInseparable_iff_finSepDegree_eq_one _ _

end Degree

end BrauerCurveSanity
