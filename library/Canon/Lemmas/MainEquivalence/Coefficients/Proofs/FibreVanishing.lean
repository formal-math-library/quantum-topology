import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreTorsion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.CoordinateEtale

/-!
# Torsion in the cohomology of complexes of modules over operators

Let `K` be a complex of modules over the differential operators of a smooth algebra `R` with
coordinates. If the derived inverse images of `K` to the primes of `R` vanish in small degrees, then
the cohomology of `K` in small degrees is torsion over functions. This uses a semifree resolution of
`K`, whose terms are free over functions.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.VanishesOver`: the derived inverse image to a domain over the
  closure of a prime vanishes below a degree.
* `SatakeTheory.CoarseFunctor.Joint.exists_smul_eq_zero_of_vanishesOver`: torsion from all primes.
* `SatakeTheory.CoarseFunctor.Joint.exists_smul_eq_zero_of_vanishesOver_of_smul`: torsion in the
  kernel of a function from its zeros.
-/

noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.SmoothCrystals
  TensorProduct

/-- Exactness with coefficients in an algebra passes to flat algebras over it. -/
theorem Function.Exact.lTensor_of_baseChange {R B F M N P : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing F] [Algebra R F] [Algebra B F] [IsScalarTower R B F] [Module.Flat B F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact (f.lTensor B) (g.lTensor B)) :
    Function.Exact (f.lTensor F) (g.lTensor F) :=
  (iff_of_ladder_linearEquiv (R := B) (g₁₂ := AlgebraTensorModule.lTensor B F f)
    (g₂₃ := AlgebraTensorModule.lTensor B F g)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R B B f)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R B B g)).2
      (Module.Flat.lTensor_exact F (f := AlgebraTensorModule.lTensor B B f)
        (g := AlgebraTensorModule.lTensor B B g) h)

/-- The cohomology of a complex of modules in terms of cycles and boundaries. -/
theorem DerivedCategory.exists_forall_smul_eq_zero_iff {A : Type u} [Ring A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {L : CochainComplex (ModuleCat.{u} A) ℤ}
    {K : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ Q.obj L) {i : ℤ}
    (v : (homologyFunctor (ModuleCat.{u} A) (i + 1)).obj K) :
    ∃ x : L.X (i + 1), L.d (i + 1) (i + 1 + 1) x = 0 ∧
      ∀ a : A, a • v = 0 ↔ ∃ y, L.d i (i + 1) y = a • x := by
  let S := L.sc' i (i + 1) (i + 1 + 1)
  let f : (homologyFunctor (ModuleCat.{u} A) (i + 1)).obj K ≅ S.moduleCatLeftHomologyData.H :=
    (homologyFunctor _ (i + 1)).mapIso e ≪≫ (homologyFunctorFactors _ (i + 1)).app L ≪≫
      ShortComplex.homologyMapIso (L.isoSc' i (i + 1) (i + 1 + 1) (by simp) (by simp)) ≪≫
        S.moduleCatHomologyIso
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (f.hom v)
  refine ⟨x.1, x.2, fun a => ?_⟩
  have h : a • v = 0 ↔ a • f.hom v = 0 := by
    rw [← map_smul]
    exact (map_eq_zero_iff f.hom.hom f.toLinearEquiv.injective).symm
  rw [h, ← hx]
  exact (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩

namespace SatakeTheory.CoarseFunctor.Joint

open CochainComplex MainEquivalence

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

attribute [local instance] SmoothCrystals.functionsModule

/-- Where the cohomology of a derived inverse image vanishes, a semifree resolution is exact in the
fibres. -/
theorem exact_lTensor_of_isZero {B : Type u} [CommRing B] [Algebra k B] {g : R →ₐ[k] B}
    (K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) {i : ℤ}
    (h : IsZero ((homologyFunctor _ (i + 1)).obj ((derivedPullback g).obj (Q.obj K)))) (F : Type u)
    [CommRing F] [Algebra R F] [Algebra B F] [Module.Flat B F]
    (hF : ∀ r, algebraMap B F (g r) = algebraMap R F r) :
    Function.Exact
      ((functionsMap (((SemifreeResolution.functor _).obj K).d i (i + 1))).lTensor F)
      ((functionsMap (((SemifreeResolution.functor _).obj K).d
        (i + 1) (i + 1 + 1))).lTensor F) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : IsScalarTower R B F := IsScalarTower.of_algebraMap_eq fun r => (hF r).symm
  obtain ⟨e⟩ := isInverseImageAlong_derivedPullback g
  refine Function.Exact.lTensor_of_baseChange (B := B) ?_
  let L := (SemifreeResolution.functor _).obj K
  have h₁ := (h.of_iso ((homologyFunctor _ (i + 1)).mapIso (e.app K)).symm).of_iso
    ((homologyFunctorFactors _ (i + 1)).app
      (((inverseImage k R B).mapHomologicalComplex _).obj L)).symm
  have h₂ := ((HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp)).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h₁))
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₂

variable (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R)))

/-- The derived inverse image of a complex along some map to a domain with kernel `P` vanishes below
the degree `m`. -/
def VanishesOver (P : Ideal R) (m : ℤ) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (g : R →ₐ[k] B),
    RingHom.ker g = P ∧ ∀ i < m, IsZero ((homologyFunctor _ i).obj ((derivedPullback g).obj K))

variable {K}

theorem VanishesOver.mono {P : Ideal R} {m m' : ℤ} (h : VanishesOver K P m) (hm : m' ≤ m) :
    VanishesOver K P m' := by
  obtain ⟨B, _, _, _, g, hg, h⟩ := h
  exact ⟨B, _, ‹_›, _, g, hg, fun i hi => h i (hi.trans_le hm)⟩

/-- Over such a prime the fibres of a semifree resolution are exact. -/
theorem VanishesOver.exists_exact {P : Ideal R} {m : ℤ} (h : VanishesOver K P m)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (e : K ≅ Q.obj L) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra R F), RingHom.ker (algebraMap R F) = P ∧
      ∀ i, i + 1 < m → Function.Exact
        ((functionsMap (((SemifreeResolution.functor _).obj L).d i (i + 1))).lTensor F)
        ((functionsMap (((SemifreeResolution.functor _).obj L).d
          (i + 1) (i + 1 + 1))).lTensor F) := by
  obtain ⟨B, _, _, _, g, rfl, h⟩ := h
  let _ : Algebra R (FractionRing B) := ((algebraMap B (FractionRing B)).comp g.toRingHom).toAlgebra
  refine ⟨FractionRing B, inferInstance, inferInstance, ?_, fun i hi => ?_⟩
  · exact RingHom.ker_comp_of_injective g.toRingHom (IsFractionRing.injective B (FractionRing B))
  · exact exact_lTensor_of_isZero L ((h _ hi).of_iso
      ((homologyFunctor _ _).mapIso ((derivedPullback g).mapIso e.symm))) _ fun _ => rfl

variable {n : ℕ} (c : CoordinateSystem k R (Fin n))

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
include c in
/-- The terms of semifree complexes are free over functions. -/
theorem free_semifreeResolution (K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (i : ℤ) : Module.Free R (((SemifreeResolution.functor _).obj K).X i) := by
  obtain ⟨σ, _, _, _, _⟩ := RankOne.DerivedGeometry.CoordinateSystem.exists_formallyEtale c
  have h₁ : Module.Free R (operators k R R) := .of_basis (coordinateBasis k σ R)
  let M := (ModuleCat.restrictScalars (functionsHom k R)).obj
    (ModuleCat.of (differentialOperators k R) (differentialOperators k R))
  have h₂ : Module.Free R M := Module.Free.of_equiv (operatorsEquiv k R)
  exact (Module.Free.finsupp R M (SemifreeResolution.Gen K i) :)

include c in
/-- The cohomology of a complex of modules over operators in terms of a complex of free modules over
functions whose fibres are exact where the derived inverse images vanish. -/
theorem exists_free (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) :
    ∃ L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ, Nonempty (K ≅ Q.obj L) ∧
      (∀ i, Module.Free R (L.X i)) ∧ ∀ P m, VanishesOver K P m →
        ∃ (F : Type u) (_ : Field F) (_ : Algebra R F), RingHom.ker (algebraMap R F) = P ∧
          ∀ i, i + 1 < m → Function.Exact ((functionsMap (L.d i (i + 1))).lTensor F)
            ((functionsMap (L.d (i + 1) (i + 1 + 1))).lTensor F) := by
  let K' := Q.objPreimage K
  have := SemifreeResolution.quasiIso_augmentation_app _ K'
  exact ⟨(SemifreeResolution.functor _).obj K', ⟨(Q.objObjPreimageIso K).symm ≪≫
    (asIso (Q.map ((SemifreeResolution.augmentation _).app K'))).symm⟩,
      free_semifreeResolution c K', fun P m h => h.exists_exact (Q.objObjPreimageIso K).symm⟩

include c in
/-- **The cohomology of a complex of modules over operators is torsion** if the derived inverse
images to the primes have small cohomology. -/
theorem exists_smul_eq_zero_of_vanishesOver (U : Submonoid R) {m : ℤ}
    (h : ∀ (P : Ideal R) [P.IsPrime] (e : ℕ), P.height = e → Disjoint (U : Set R) P →
      VanishesOver K P (m - e)) {i : ℤ} (hi : i < m)
    (v : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) i).obj K) :
    ∃ s ∈ U, s • v = 0 := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  have : IsRegularRing R := Algebra.Smooth.isRegularRing k R
  obtain ⟨L, ⟨e⟩, hL, hF⟩ := exists_free c K
  obtain ⟨x, hx, hxv⟩ := exists_forall_smul_eq_zero_iff e v
  obtain ⟨s, hs, y, hy⟩ := exists_smul_eq_d (fun i => Module.Free.chooseBasis R (L.X i))
    (d := fun i => functionsMap (L.d i (i + 1)))
    (fun i x => congr($(L.d_comp_d i (i + 1) (i + 1 + 1)) x)) U (m := m)
    (fun P _ e he hU => hF P _ (h P e he hU)) hi (x := x) hx
  exact ⟨s, hs, (hxv _).2 ⟨y, hy⟩⟩

include c in
/-- **The cohomology killed by a function is torsion** if the derived inverse images to its zeros
have small cohomology. -/
theorem exists_smul_eq_zero_of_vanishesOver_of_smul {ψ : R} [IsRegularRing (R ⧸ Ideal.span {ψ})]
    (hψ : ψ ∈ nonZeroDivisors R) (U : Submonoid R) {m : ℤ}
    (h : ∀ (P : Ideal (R ⧸ Ideal.span {ψ})) [P.IsPrime] (e : ℕ), P.height = e →
      Disjoint (U : Set R) (P.under R) → VanishesOver K (P.under R) (m - e)) {i : ℤ} (hi : i ≤ m)
    (v : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) i).obj K) (hv : ψ • v = 0) :
    ∃ s ∈ U, s • v = 0 := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  obtain ⟨L, ⟨e⟩, hL, hF⟩ := exists_free c K
  obtain ⟨x, -, hxv⟩ := exists_forall_smul_eq_zero_iff e v
  obtain ⟨y, hy⟩ := (hxv _).1 hv
  obtain ⟨s, hs, y, hy⟩ := exists_smul_eq_d_of_smul (fun i => Module.Free.chooseBasis R (L.X i))
    (d := fun i => functionsMap (L.d i (i + 1)))
    (fun i x => congr($(L.d_comp_d i (i + 1) (i + 1 + 1)) x)) hψ U (m := m)
    (fun P _ e he hU => hF _ _ (h P e he hU)) (Int.lt_of_add_one_le hi) (x := x) (y := y) hy
  exact ⟨s, hs, (hxv _).2 ⟨y, hy⟩⟩

end SatakeTheory.CoarseFunctor.Joint
