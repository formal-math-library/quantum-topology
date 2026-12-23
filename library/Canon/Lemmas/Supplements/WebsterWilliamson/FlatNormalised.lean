import Canon.Lemmas.Supplements.WebsterWilliamson.PerfectComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.PerfectLevels

/-!
# Normalised complexes of flat modules over the quotients of the ring of integers

A normalised complex of systems of modules over the rings `O / ℓ ^ m` that are flat over the rings
`ℤ / ℓ ^ m` is isomorphic to one of systems that are flat over the rings `O / ℓ ^ m`. So the
constructible `ℓ`-adic sheaves without torsion generate the normalised bounded complexes of flat
modules over the rings `O / ℓ ^ m` with constructible cohomology sheaves.

## Main results

* `Supplements.isInvertible_of_leftOrthogonal`
* `Supplements.ModuleSystem.triangEnvelope_iff_isFlat`
-/

open CategoryTheory Abelian Limits Opposite DerivedCategory WebsterWilliamson
open FurtherNotions.WebsterWilliamson

universe w w' v u

noncomputable section

namespace Supplements

/-- Let `F` be a bounded complex of objects in `Φ` without maps to the complexes with cohomology in
`P`, and let `P` contain the kernels and the cokernels of `τ`. Then the map from `R F` to `F` is a
quasi-isomorphism. -/
theorem isInvertible_of_leftOrthogonal {A : Type u} [Category.{v} A] [Abelian A] {D : A ⥤ A}
    [D.Additive] (τ : 𝟭 A ⟶ D) [HasExt.{w'} A] [EnoughInjectives A] [HasDerivedCategory.{w} A]
    {Φ : ObjectProperty A} (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V) {R : A ⥤ A} [R.Additive]
    (adj : R ⊣ D) (hD : ∀ (J : A) [Injective J], extAcyclic Φ (D.obj J)) {P : ObjectProperty A}
    [IsClosedUnderExact P] [P.ContainsZero] [PreservesFiniteLimits D] [PreservesFiniteColimits D]
    (hk : ∀ X, P (kernel (τ.app X))) (hc : ∀ X, P (cokernel (τ.app X))) {F : CochainComplex.Plus A}
    {b : ℤ} (hb : F.obj.IsStrictlyLE b) (hF : ∀ i, Φ (F.obj.X i))
    (hK : (cohomologyProperty P).leftOrthogonal (Plus.Q.obj F)) : IsInvertible τ adj F.obj := by
  obtain ⟨a, ha⟩ := F.property
  have hF' (N : DerivedCategory A) (c : ℤ) (hc : N.IsGE c)
      (hN : ∀ i, P ((homologyFunctor A i).obj N)) (f : Q.obj F.obj ⟶ N) : f = 0 :=
    congr(($(hK (Y := ⟨N, c, hc⟩) (ObjectProperty.homMk f) hN)).hom)
  obtain ⟨v, hv⟩ := (bijective_comp_mapComplexes τ hk hc hF'
    (L := (R.mapHomologicalComplex _).obj F.obj) a).2 (Q.map (adj.mapComplexes.unit.app F.obj))
  exact isInvertible_of_comp_eq τ hΦ adj hD ha hb hF hv fun f hf ↦
    (bijective_comp_mapComplexes τ hk hc hF' a).1 (hf.trans zero_comp.symm)

/-- The condition for the powers of a number, without coefficients. -/
theorem hasRoots_one_of_killsMultiples {R C : Type*} [CommRing R] [Category* C] [Abelian C]
    [Linear R C] {c m : ℕ} {V : C} (h : Towers.KillsMultiples (c : R) (c ^ m) V) :
    HasRoots c 1 m V := fun X x hx ↦ by
  obtain ⟨Y, q, hq, y, hy⟩ := h x (by rwa [Nat.cast_smul_eq_nsmul, ← pow_one c])
  exact ⟨Y, q, hq, y, by rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy⟩

namespace ModuleSystem

open Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- Flat modules over the rings `O / ℓ ^ m`, by elements. -/
theorem isFlat_iff_killsMultiples {V : Adic.ModuleSystem S F E} : IsFlat V ↔
    ∀ (m : ℕ) (a b : IntegerRing E), a * b = ℓ ^ m →
      Towers.KillsMultiples a b ((member S F E m).obj V) := by
  refine forall₄_congr fun m a b h ↦ (Towers.killsMultiples_iff_exact ?_).symm
  rw [h, Towers.natCast_pow_smul_id]
  exact V.property m

/-- Flat modules over the rings `O / ℓ ^ m` are flat over the rings `ℤ / ℓ ^ m`. -/
theorem IsFlat.flatModule {V : Adic.ModuleSystem S F E} (hV : IsFlat V) : flatModule S F E V :=
  fun m ↦ hasRoots_one_of_killsMultiples
    (isFlat_iff_killsMultiples.1 hV (m + 1) ℓ (ℓ ^ m) (pow_succ' _ _).symm)

variable [FiniteDimensional ℚ_[ℓ] E]

/-- A bounded complex without maps to the complexes whose cohomology is zero in the sense of Artin
and Rees is a normalised complex of flat modules over the rings `O / ℓ ^ m`. -/
theorem exists_isFlat {K : Plus (Adic.ModuleSystem S F E)}
    (hK : (nullComplex S F E).leftOrthogonal K) {b : ℤ} (hb : K.IsLE b) :
    ∃ P : CochainComplex.Plus (Adic.ModuleSystem S F E), (∃ n, P.obj.IsStrictlyLE n) ∧
      (∀ i, IsFlat (P.obj.X i)) ∧ IsNormalised P.obj ∧ Nonempty (Plus.Q.obj P ≅ K) := by
  obtain ⟨P, ⟨n, hn⟩, hP, hq, ⟨e⟩⟩ := exists_isNormalised hK hb
  obtain ⟨a, ha⟩ := P.property
  obtain ⟨P', ha', hn', hP', ⟨e'⟩⟩ := Towers.exists_flat_of_isNormalised hP hq
  let L : CochainComplex.Plus (Adic.ModuleSystem S F E) := ⟨P', a, ha' a ha⟩
  let i : Plus.Q.obj L ≅ K := Plus.ι.preimageIso (X := Plus.Q.obj L) (Y := Plus.Q.obj P) e' ≪≫ e
  have hL (i : ℤ) : IsFlat (L.obj.X i) := isFlat_iff_killsMultiples.2 (hP' i)
  refine ⟨L, ⟨n, hn' n hn⟩, hL, isNormalised_iff.2 ?_, ⟨i⟩⟩
  exact isInvertible_of_leftOrthogonal (toDelayModule S F E) exists_epi_flatModule
    (reductionAdjunction S F E) extAcyclic_delayModule (P := nullModule S F E)
      (fun X ↦ nullModule_of_toDelayModule_app_eq_zero (app_kernel_eq_zero (toDelayModule S F E) X))
      (fun X ↦ nullModule_of_toDelayModule_app_eq_zero
        (app_cokernel_eq_zero (toDelayModule_delayModule X))) (hn' n hn)
          (fun i ↦ (hL i).flatModule) (ObjectProperty.prop_of_iso _ i.symm hK)

variable [S.IsAlgebraic]

/-- The constructible `ℓ`-adic sheaves without torsion generate the normalised bounded complexes of
flat modules over the rings `O / ℓ ^ m` with constructible cohomology sheaves. -/
theorem triangEnvelope_iff_isFlat {K : Plus (Adic.ModuleSystem S F E)} :
    ((torsionFreeSheaf S F E).map (Plus.singleFunctor _ 0)).triangEnvelope K ↔
      cohomologyProperty (constructibleModule S F E) K ∧
        ∃ P : CochainComplex.Plus (Adic.ModuleSystem S F E), (∃ n, P.obj.IsStrictlyLE n) ∧
          (∀ i, IsFlat (P.obj.X i)) ∧ IsNormalised P.obj ∧ Nonempty (Plus.Q.obj P ≅ K) := by
  refine ⟨fun hK ↦ ?_, fun ⟨hc, P, hn, hP, h⟩ ↦
    triangEnvelope_iff.2 ⟨hc, P, hn, fun i ↦ (hP i).flatModule, h⟩⟩
  obtain ⟨b, hb⟩ := exists_isLE_of_triangEnvelope hK
  exact ⟨(triangEnvelope_iff.1 hK).1, exists_isFlat (leftOrthogonal_of_triangEnvelope hK) hb⟩

end ModuleSystem

end Supplements
