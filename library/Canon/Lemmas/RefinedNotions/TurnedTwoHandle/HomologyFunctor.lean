/-
The homology of complexes with a variable as a functor.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The homology of complexes with a variable

The homology of a complex with a variable is a module over the polynomials. Homotopic maps induce
the same map of homology, so it is an additive functor on the homotopy category.

## Main definitions

* `RefinedNotions.homologyFunctor`: the functor.

## Main results

* `RefinedNotions.homologyFunctor_map_homMk`: its values on chain maps.
* `RefinedNotions.homologyFunctor_map_of_inducesOnHomology`: induced maps of Floer groups.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Polynomial

noncomputable section

universe u v

namespace RefinedNotions

variable {R : Type u} [CommRing R] {C C' C'' : VariableComplex.{u, v} R}

/-- The map `m` of homology carries the class of each cycle to that of its image under `φ`. -/
def CarriesCycles (φ : C.carrier →ₗ[R] C'.carrier)
    (m : polynomialHomology C.variableMap C.differential →ₗ[R[X]]
      polynomialHomology C'.variableMap C'.differential) : Prop :=
  ∀ v (hv : Module.AEval'.of C.variableMap v ∈ stableCycles C.variableMap C.differential),
    ∃ hw : Module.AEval'.of C'.variableMap (φ v) ∈ stableCycles C'.variableMap C'.differential,
      m (Submodule.Quotient.mk ⟨_, hv⟩) = Submodule.Quotient.mk ⟨_, hw⟩

/-- Homotopic maps have the same map of homology. -/
theorem CarriesCycles.unique {φ ψ : C.carrier →ₗ[R] C'.carrier} {m m'}
    (h : CarriesCycles (C := C) (C' := C') φ m) (h' : CarriesCycles (C := C) (C' := C') ψ m')
    (hφ : AreEquivariantlyHomotopic C.variableMap C.differential C'.variableMap C'.differential
      φ ψ) : m = m' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
  obtain ⟨hw, e⟩ := h v ha
  obtain ⟨hw', e'⟩ := h' v ha
  obtain ⟨-, -, H, -, hH⟩ := hφ
  refine e.trans (Eq.trans ((Submodule.Quotient.eq _).2 (Submodule.mem_comap.2
    (Submodule.subset_span ⟨φ v - ψ v, ⟨H v, ?_⟩, map_sub _ _ _⟩))) e'.symm)
  have h0 : C.differential v = 0 := by
    have h := ha 1
    rwa [one_smul, LinearEquiv.symm_apply_apply] at h
  have h1 := LinearMap.congr_fun hH v
  simpa [h0] using h1.symm

/-- Chain maps have maps of homology. -/
theorem exists_carriesCycles {φ : C.carrier →ₗ[R] C'.carrier}
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ) :
    ∃ m, CarriesCycles (C := C) (C' := C') φ m :=
  exists_polynomialHomology_map φ (LinearMap.congr_fun h.1) (LinearMap.congr_fun h.2)

variable (R) in
/-- **The homology of complexes with a variable**, a functor to the modules over the polynomials. -/
def homologyFunctor : VariableComplex.{u, v} R ⥤ ModuleCat.{v} R[X] where
  obj C := polynomialHomology C.variableMap C.differential
  map g := Quotient.liftOn g (fun φ => ModuleCat.ofHom (exists_carriesCycles φ.2).choose)
    fun φ ψ h => congrArg ModuleCat.ofHom ((exists_carriesCycles φ.2).choose_spec.unique
      (exists_carriesCycles ψ.2).choose_spec h)
  map_id C := congrArg ModuleCat.ofHom ((exists_carriesCycles .id).choose_spec.unique
    (m' := LinearMap.id) (fun _ hv => ⟨hv, rfl⟩) (IsEquivariantChainMap.id.homotopic))
  map_comp g g' := by
    induction g using Quotient.inductionOn with | h φ => ?_
    induction g' using Quotient.inductionOn with | h ψ => ?_
    refine congrArg ModuleCat.ofHom ((exists_carriesCycles (ψ.2.comp φ.2)).choose_spec.unique
      (m' := (exists_carriesCycles ψ.2).choose ∘ₗ (exists_carriesCycles φ.2).choose)
      (fun v hv => ?_) (ψ.2.comp φ.2).homotopic)
    obtain ⟨hw, e⟩ := (exists_carriesCycles φ.2).choose_spec v hv
    obtain ⟨hz, e'⟩ := (exists_carriesCycles ψ.2).choose_spec _ hw
    exact ⟨hz, (congrArg _ e).trans e'⟩

/-- The map of homology of a chain map. -/
theorem homologyFunctor_map_homMk {φ : C.carrier →ₗ[R] C'.carrier} {m}
    (hm : CarriesCycles (C := C) (C' := C') φ m) (h : _) :
    (homologyFunctor R).map (VariableComplex.homMk φ h) = ModuleCat.ofHom m :=
  congrArg ModuleCat.ofHom ((exists_carriesCycles h).choose_spec.unique hm h.homotopic)

instance : (homologyFunctor.{u, v} R).Additive where
  map_add {C C' g g'} := by
    induction g using Quotient.inductionOn with | h φ => ?_
    induction g' using Quotient.inductionOn with | h ψ => ?_
    obtain ⟨m, hm⟩ := exists_carriesCycles φ.2
    obtain ⟨m', hm'⟩ := exists_carriesCycles ψ.2
    have h : CarriesCycles (C := C) (C' := C') (φ.1 + ψ.1) (m + m') := fun v hv => by
      obtain ⟨hw, e⟩ := hm v hv
      obtain ⟨hw', e'⟩ := hm' v hv
      exact ⟨(map_add (Module.AEval'.of C'.variableMap) _ _).symm ▸ add_mem hw hw',
        congrArg₂ (· + ·) e e'⟩
    exact (homologyFunctor_map_homMk h (φ.2.add ψ.2)).trans
      (congrArg₂ (· + ·) (homologyFunctor_map_homMk hm φ.2)
        (homologyFunctor_map_homMk hm' ψ.2)).symm

/-- **Induced maps of Floer groups** are maps of homology. -/
theorem homologyFunctor_map_of_inducesOnHomology {X X' : BasedThreeManifold} {f : Flavour}
    {s : X.SpinClass} {s' : X'.SpinClass} {n : FloerVertex X f s} {n' : FloerVertex X' f s'}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (h : InducesOnHomology φ m) (hφ : _) : (homologyFunctor (ZMod 2)).map
      (VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ hφ) =
        ModuleCat.ofHom m :=
  homologyFunctor_map_homMk (C := vertexComplex n) (C' := vertexComplex n') h.2.2 hφ

end RefinedNotions

end
