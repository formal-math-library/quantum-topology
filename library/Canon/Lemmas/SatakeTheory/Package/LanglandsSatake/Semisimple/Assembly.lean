import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CentralLines
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.SeparatingPlace
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.Criterion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.Lines
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.RootSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SatakeFields
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightFields

/-!
# The Satake category is semisimple, given its fibre functor

An exact faithful monoidal functor `ω` on the Satake category with finite values, graded by
cocharacters and with finitely many derivations of degree two, makes the category semisimple as
soon as the weights of the objects `IC_μ` lie among the translations in the closure of their orbit
and contain `μ`, the lines and the non-central objects have the expected weights, the exchange of
factors lifts to morphisms, and for each antidominant `y`, negative on some simple root, some
derivation does not kill the weight `y` of the `IC_μ` with `t^y` in its orbit: a generic
combination then has a component at every simple coroot. Cohomology with the first Chern classes
of the determinant lines at the places of a realisation is the intended `ω`; none of the
hypotheses asks for semisimplicity.

## Main results

* `LanglandsSatake.unit_isIntersectionCohomologySystem`: the unit is `IC_0`.
* `LanglandsSatake.isSemisimpleCategory_satakeCategory`: the theorem.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.FibreFunctor ClassicalLanglands DerivedGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

omit [IsAlgClosed k] [CharZero k] in
/-- A graded piece of a functor is an internal direct sum. -/
theorem isInternal_part {C : Type*} [Category C] {ω : C ⥤ ModuleCat.{u} k} {ι : Type*}
    [DecidableEq ι] (wt : ω.Grading ι) (A : C) : DirectSum.IsInternal (wt.part A) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (wt.independent A)
    (wt.iSup_eq_top A)

/-- **The unit is `IC_0`**: it is a line of weight zero. -/
theorem unit_isIntersectionCohomologySystem {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
    [Abelian (ρ.SatakeCategory P)] [MonoidalCategory (ρ.SatakeCategory P)]
    (ω : ρ.SatakeCategory P ⥤ ModuleCat.{u} k) [ω.Monoidal] [ω.Faithful]
    [PreservesFiniteLimits ω] [∀ A, _root_.Module.Finite k (ω.obj A)]
    (wt : ω.Grading (X →+ ℤ)) (hwt : wt.IsMonoidal)
    (hcentral : ∀ (c : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) →
      ρ.IsIntersectionCohomologySystem P c A →
        Module.finrank k (ω.obj A) = 1 ∧ wt.part A c ≠ ⊥)
    (htwo : ∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant l →
      (∃ α ∈ P.positiveRoots, l α ≠ 0) → ρ.IsIntersectionCohomologySystem P l A →
        ∃ a b, a ≠ b ∧ wt.part A a ≠ ⊥ ∧ wt.part A b ≠ ⊥) :
    ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) := by
  let e : k ≃ₗ[k] ω.obj (𝟙_ (ρ.SatakeCategory P)) :=
    (Functor.Monoidal.εIso ω).toLinearEquiv
  refine (exists_orthogonal_of_line hG P ρ ω wt hcentral htwo
    (e.finrank_eq.symm.trans (Module.finrank_self k)) fun h => ?_).2
  have h1 := hwt.ε_mem
  rw [h, Submodule.mem_bot] at h1
  exact one_ne_zero (e.injective (h1.trans (map_zero e).symm))

/-- **The Satake category with a graded fibre functor with derivations of degree two is
semisimple**, if for each antidominant `y` negative on some simple root one of them does not kill
the weight `y` in the orbit of which it lies. -/
theorem isSemisimpleCategory_satakeCategory (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [MonoidalCategory (ρ.SatakeCategory P)]
    (ω : ρ.SatakeCategory P ⥤ ModuleCat.{u} k) [ω.Monoidal] [ω.Additive] [ω.Linear k]
    [ω.Faithful] [PreservesFiniteLimits ω] [PreservesFiniteColimits ω]
    [∀ A, _root_.Module.Finite k (ω.obj A)]
    (wt : ω.Grading (X →+ ℤ)) (hwt : wt.IsMonoidal)
    {J : Type*} [Fintype J] (c : J → (ω ⟶ ω)) (hder : ∀ j, ω.IsMonoidalDerivation (c j))
    (hdeg : ∀ (j : J) (A : ρ.SatakeCategory P) (a : X →+ ℤ), ∀ v ∈ wt.part A a,
      ((c j).app A).hom v ∈ ⨆ (b : X →+ ℤ) (_ : b P.twoRho = a P.twoRho + 2), wt.part A b)
    (hsupp : ∀ (μ l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant μ →
      ρ.IsIntersectionCohomologySystem P μ A → wt.part A l ≠ ⊥ →
        P.grassmannianPoint l ∈ closure (P.arcOrbit μ))
    (htop : ∀ (μ : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant μ →
      ρ.IsIntersectionCohomologySystem P μ A → wt.part A μ ≠ ⊥)
    (hone : ∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, l α = 0) →
      ρ.IsIntersectionCohomologySystem P l A → Module.finrank k (wt.part A l) ≤ 1)
    (htwo : ∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant l →
      (∃ α ∈ P.positiveRoots, l α ≠ 0) → ρ.IsIntersectionCohomologySystem P l A →
        ∃ a b, a ≠ b ∧ wt.part A a ≠ ⊥ ∧ wt.part A b ≠ ⊥)
    (hc : ∀ (μ y : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant μ → P.IsDominant (-y) →
      P.grassmannianPoint y ∈ P.arcOrbit μ → (∃ β ∈ P.simpleRoots, y β < 0) →
        ρ.IsIntersectionCohomologySystem P μ A →
          ∃ j, ∃ v ∈ wt.part A y, ((c j).app A).hom v ≠ 0)
    (hswap : ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
      Functor.LaxMonoidal.μ ω A B ≫ ω.map s =
        (β_ (ω.obj A) (ω.obj B)).hom ≫ Functor.LaxMonoidal.μ ω B A) :
    IsSemisimpleCategory (ρ.SatakeCategory P) := by
  classical
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hne
      has_finite_products := hfp }
  have : Module.Free ℤ (X →+ ℤ) :=
    Module.Free.of_equiv (addMonoidHomLequivInt ℤ (A := X) (B := ℤ)).symm
  have : Module.Finite ℤ (X →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt ℤ (A := X) (B := ℤ)).symm
  obtain ⟨I, _, S, α, -, hrange, hform, hco, hroot, hcone, hdom⟩ := exists_weightSystem hG P
  obtain ⟨L, hL, hsimple, hall, hself, hunitExt⟩ := exists_satakeFields hG P ρ S hcone hdom
  have hcentral : ∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ β ∈ P.positiveRoots, l β = 0) →
      ρ.IsIntersectionCohomologySystem P l A →
        Module.finrank k (ω.obj A) = 1 ∧ wt.part A l ≠ ⊥ := fun l A hl hA => by
    have hd := (isDominant_neg_of_orthogonal P hl).1
    have hne := htop l A hd hA
    have htop' : wt.part A l = ⊤ := eq_top_iff.2 <| (wt.iSup_eq_top A).ge.trans <|
      iSup_le fun a => by
        by_cases ha : wt.part A a = ⊥
        · exact ha ▸ bot_le
        · rw [eq_of_grassmannianPoint_mem_central hG P ρ hl (hsupp l a A hd hA ha)]
    have hle := hone l A hl hA
    have hge := Submodule.one_le_finrank_iff.2 hne
    rw [htop', finrank_top] at hle hge
    exact ⟨le_antisymm hle hge, hne⟩
  let wtL := fun μ => wt.part (L μ)
  have hcomp₀ : ∀ i : I, ∃ j, ∃ μ ∈ S.dominant, ∃ (a : X →+ ℤ) (v : ω.obj (L μ)),
      v ∈ wtL μ a ∧
        gradingProj (wtL μ) (isInternal_part wt _) (a + S.root i) (((c j).app (L μ)).hom v) ≠ 0 :=
    exists_component_of_weightSystem hG P S hcone hrange hform hco hroot hdom
      wtL (fun μ => isInternal_part wt _)
      (fun μ χ hμ hne => hsupp μ χ (L μ) hμ (hL μ ((hdom μ).2 hμ)) hne)
      (fun j μ => ((c j).app (L μ)).hom) (fun j μ a _ v hv => hdeg j (L μ) a v hv)
      (fun μ y hμ hy hyμ hneg => hc μ y (L μ) hμ hy hyμ hneg (hL μ ((hdom μ).2 hμ)))
  choose j₀ μ₀ hμ₀ a₀ v₀ hv₀ hne₀ using hcomp₀
  obtain ⟨t, ht⟩ := exists_forall_sum_smul_ne_zero (k := k)
    (fun i j => gradingProj (wtL (μ₀ i)) (isInternal_part wt _) (a₀ i + S.root i)
      (((c j).app (L (μ₀ i))).hom (v₀ i))) fun i => ⟨j₀ i, hne₀ i⟩
  let N : ∀ A, ω.obj A →ₗ[k] ω.obj A := fun A => ∑ j, t j • ((c j).app A).hom
  have hN : ∀ A x, N A x = ∑ j, t j • ((c j).app A).hom x := fun A x => by
    simp only [N, LinearMap.sum_apply, LinearMap.smul_apply]
  have hNdeg : ∀ (A : ρ.SatakeCategory P) (a : X →+ ℤ), ∀ v ∈ wt.part A a,
      N A v ∈ ⨆ (b : X →+ ℤ) (_ : b P.twoRho = a P.twoRho + 2), wt.part A b :=
    fun A a v hv => by
      rw [hN]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hdeg j A a v hv)
  have hcomp : ∀ i : I, ∃ μ ∈ S.dominant, ∃ (a : X →+ ℤ) (v : ω.obj (L μ)),
      v ∈ wtL μ a ∧
        gradingProj (wtL μ) (isInternal_part wt _) (a + S.root i) (N (L μ) v) ≠ 0 :=
    fun i => ⟨μ₀ i, hμ₀ i, a₀ i, v₀ i, hv₀ i, by
      rw [hN, map_sum]
      simpa only [map_smul] using ht i⟩
  exact GradedFibreData.isSemisimpleCategory (F := ω) (S := S)
    { weight := wt.part
      isInternal := isInternal_part wt
      map_mem := fun _ _ f _ _ hv => wt.map_mem f hv
      tensor_mem := fun _ _ _ _ _ hv _ hv' => hwt.μ_mem hv hv'
      unit_mem := hwt.ε_mem
      derivation := N
      derivation_natural := fun Y Z f v => by
        rw [hN, hN, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        exact congrArg (t j • ·)
          (congrArg (fun g => (ModuleCat.Hom.hom g) v) ((c j).naturality f)).symm
      derivation_tensor := fun Y Z v v' => by
        simp only [hN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          ← Finset.sum_add_distrib, ← smul_add]
        exact Finset.sum_congr rfl fun j _ => congrArg (t j • ·) ((hder j).app_μ Y Z v v')
      degree := AddMonoidHom.eval P.twoRho
      degree_root := hroot
      derivation_degree := hNdeg
      simpleObject := L
      simple := hsimple
      exists_iso := hall
      weight_top := fun μ hμ => htop μ (L μ) ((hdom μ).1 hμ) (hL μ hμ)
      weight_le := fun μ hμ χ hne =>
        sub_mem_cone_of_mem_closure hG P S hcone ((hdom μ).1 hμ)
          (hsupp μ χ (L μ) ((hdom μ).1 hμ) (hL μ hμ) hne)
      exists_component := hcomp
      split_self := hself
      split_unit := hunitExt _
        (unit_isIntersectionCohomologySystem hG P ρ ω wt hwt hcentral htwo)
      swap := hswap
      line := exists_tensor_inverse_of_faithful hG P ρ ω wt hcentral htwo hwt }

end SatakePackage.LanglandsSatake

end
