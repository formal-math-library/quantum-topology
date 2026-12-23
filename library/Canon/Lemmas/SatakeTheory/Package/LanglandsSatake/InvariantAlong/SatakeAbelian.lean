import Canon.Lemmas.CategoryTheory.StableSystem.Abelian
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.AmbientSubobjects

/-!
# The Satake category is abelian

Quasi-coherent submodules and quotients of Satake modules are Satake modules, so Satake systems
are closed under kernels and cokernels in all systems.  The statements are those of
`LanglandsStatement.Satake.Abelian`, over `AmbientSubobjects` of this library; the structure of
abelian category is given by the properties it asks.

## Main results

* `LanglandsSatake.isSatakeModule_of_mono`, `LanglandsSatake.isSatakeModule_of_epi`
* `LanglandsSatake.isClosedUnderKernels_satakeSystem`,
  `LanglandsSatake.isClosedUnderCokernels_satakeSystem`
* `LanglandsSatake.abelian_axioms_satakeCategory`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  Opposite

namespace SatakePackage.LanglandsSatake

open SatakePackage

section Vanishing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- A submodule of a module vanishing on an open vanishes there. -/
theorem isZeroOn_of_mono (f : M' ⟶ M) [Mono f] (h : IsZeroOn M W) : IsZeroOn M' W :=
  fun V hV => ⟨fun _ _ => app_injective_of_mono f V ((h V hV).elim _ _)⟩

/-- A quasi-coherent quotient of a quasi-coherent module vanishing on an open vanishes there. -/
theorem isZeroOn_of_epi (f : M ⟶ M') [Epi f] (hM : isQuasicoherentDModule X M)
    (hM' : isQuasicoherentDModule X M') (h : IsZeroOn M W) : IsZeroOn M' W := fun V hV => by
  refine ⟨fun s t => dSections_ext_nhds fun x hx => ?_⟩
  obtain ⟨T, hT, hxT, hTV⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨T, hTV, hxT, ?_⟩
  obtain ⟨a, ha⟩ := app_surjective_of_epi hT f hM hM' (restrictDSection M' hTV s)
  obtain ⟨b, hb⟩ := app_surjective_of_epi hT f hM hM' (restrictDSection M' hTV t)
  have := h T (hTV.trans hV)
  exact ha.symm.trans ((congrArg _ (Subsingleton.elim a b)).trans hb)

end Vanishing

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [IsDomain H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X} {N : ℕ}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- A quasi-coherent submodule of an object at a level is one. -/
theorem isSatakeModule_of_mono (h : ρ.IsSatakeModule P N M) (f : M' ⟶ M) [Mono f]
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') : ρ.IsSatakeModule P N M' :=
  ⟨h.1.of_mono f hM', h.2.1.imp fun _ hS V hV => isZeroOn_of_mono f (hS V hV),
    isInvariantAlong_submodule ρ N h.1.isQuasicoherent hM' f h.2.2⟩

/-- A quasi-coherent quotient of an object at a level is one. -/
theorem isSatakeModule_of_epi (h : ρ.IsSatakeModule P N M) (f : M ⟶ M') [Epi f]
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') : ρ.IsSatakeModule P N M' :=
  ⟨h.1.of_epi f hM', h.2.1.imp fun _ hS V hV => isZeroOn_of_epi f h.1.isQuasicoherent hM' (hS V hV),
    isInvariantAlong_quotient ρ N h.1.isQuasicoherent hM' f h.2.2⟩

variable (ρ P) [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

omit [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- Kernels of maps of systems of objects are systems of objects. -/
theorem isClosedUnderKernels_satakeSystem : (ρ.IsSatakeSystem P).IsClosedUnderKernels := by
  constructor
  rintro _ ⟨f, c, hc, hA, hB⟩
  obtain ⟨f, rfl⟩ := StableSystemCat.exists_germ_eq f
  obtain ⟨m, hf⟩ := f.2
  obtain ⟨c', hc', ⟨h'⟩⟩ := StableSystemCat.exists_isLimit_kernelSystem f m hf
  refine (ρ.IsSatakeSystem P).prop_of_iso (h'.conePointUniqueUpToIso hc) ?_
  rw [hc']
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨max a b, fun n hn => ?_⟩
  have h := ha n ((le_max_left _ _).trans hn)
  change ρ.IsSatakeModule P n (kernel (f.1 n))
  exact isSatakeModule_of_mono h (kernel.ι (f.1 n))
    (isQuasicoherentDModule_kernel _ h.1.isQuasicoherent
      (hb n ((le_max_right _ _).trans hn)).1.isQuasicoherent)

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- Cokernels of maps of systems of objects are systems of objects. -/
theorem isClosedUnderCokernels_satakeSystem : (ρ.IsSatakeSystem P).IsClosedUnderCokernels := by
  constructor
  rintro _ ⟨f, c, hc, hA, hB⟩
  obtain ⟨f, rfl⟩ := StableSystemCat.exists_germ_eq f
  obtain ⟨m, hf⟩ := f.2
  obtain ⟨c', hc', ⟨h'⟩⟩ := StableSystemCat.exists_isColimit_cokernelSystem f m hf
  refine (ρ.IsSatakeSystem P).prop_of_iso (h'.coconePointUniqueUpToIso hc) ?_
  rw [hc']
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨max a b, fun n hn => ?_⟩
  have h := hb n ((le_max_right _ _).trans hn)
  change ρ.IsSatakeModule P n (cokernel (f.1 n))
  exact isSatakeModule_of_epi h (cokernel.π (f.1 n))
    (isQuasicoherentDModule_cokernel _
      (ha n ((le_max_left _ _).trans hn)).1.isQuasicoherent h.1.isQuasicoherent)

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The Satake category is abelian for the addition of its maps of systems. -/
theorem abelian_axioms_satakeCategory :
    IsNormalMonoCategory (ρ.SatakeCategory P) ∧ IsNormalEpiCategory (ρ.SatakeCategory P) ∧
      HasFiniteProducts (ρ.SatakeCategory P) ∧ HasKernels (ρ.SatakeCategory P) ∧
        HasCokernels (ρ.SatakeCategory P) := zeta% reduceProj% clean%
  haveI := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion n
  haveI := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion n
  letI := StableSystemCat.abelian k fun n => pushforwardDModule (ρ.ambientInclusion n k)
  haveI := isClosedUnderKernels_satakeSystem ρ P
  haveI := isClosedUnderCokernels_satakeSystem ρ P
  haveI : (ρ.IsSatakeSystem P).ContainsZero :=
    ⟨⟨_, StableSystemCat.isZero_zeroSystem, 0,
      fun _ _ => MatrixRealisation.isSatakeModule_of_zero (isZero_zero _)⟩⟩
  haveI := ρ.hasFiniteBiproducts_satakeCategory P
  letI : Abelian (ρ.SatakeCategory P) := Abelian.mk
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end SatakePackage.LanglandsSatake

end
