import Canon.Lemmas.SingularCohomology.LoopKronecker
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularCohomology.Torsion

/-!
# Change of the coefficients of singular cohomology

A linear map of the coefficients acts on singular cohomology. In degree one the classes that come
from a submodule of the coefficients are those whose values on all loops lie in it.

## Main definitions

* `AlgebraicTopology.singularCohomologyB.mapCoefficients f n`: the map that `f` gives.

## Main results

* `AlgebraicTopology.singularCohomologyB.mem_range_mapCoefficients_iff`
-/

universe u v v' w

open CategoryTheory Simplicial

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]
  [Module R A] {B : Type v'} [AddCommGroup B] [Module R B] (f : A →ₗ[R] B)

/-- A linear map of the coefficients on cocycles. -/
def cocycleMapCoefficients (n : ℕ) : singularCocyclesB R X A n →ₗ[R] singularCocyclesB R X B n :=
  (f.compLeft ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)).restrict fun φ hφ ↦ by
    have h := singularCoboundary_comp_addMonoidHom R f.toAddMonoidHom n φ
    rw [LinearMap.mem_ker.1 hφ] at h
    exact LinearMap.mem_ker.2 (h.trans (funext fun _ ↦ map_zero f))

/-- A linear map of the coefficients on cohomology classes. -/
def singularCohomologyB.mapCoefficients (n : ℕ) :
    singularCohomologyB R X A n →ₗ[R] singularCohomologyB R X B n :=
  Submodule.mapQ _ _ (cocycleMapCoefficients f n) fun φ hφ ↦ by
    match n with
    | 0 =>
      have h : φ.1 = 0 := hφ
      exact (Submodule.mem_bot R).2 (funext fun s ↦ (congrArg f (congrFun h s)).trans (map_zero f))
    | m + 1 =>
      obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.1 hφ
      exact LinearMap.mem_range.2 ⟨fun s ↦ f (ψ s),
        (singularCoboundary_comp_addMonoidHom R f.toAddMonoidHom m ψ).trans
          (congrArg (fun φ s ↦ f (φ s)) hψ)⟩

theorem singularCohomologyB.evalLoop_mapCoefficients {x : X} (γ : Path x x)
    (w : singularCohomologyB R X A 1) :
    singularCohomologyB.evalLoop R B γ (mapCoefficients f 1 w) =
      f (singularCohomologyB.evalLoop R A γ w) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rfl

/-- A cocycle of degree one whose values on loops lie in the range of `f` is cohomologous to one
that takes all its values there. -/
theorem exists_sub_singularCoboundary_mem_range {φ : singularCochain X B 1}
    (hφ : φ ∈ singularCocyclesB R X B 1)
    (h : ∀ (x : X) (γ : Path x x), φ (SingularSimplex.ofPath γ) ∈ LinearMap.range f) :
    ∃ ψ : singularCochain X B 0, ∀ s, φ s - singularCoboundary R X B 0 ψ s ∈ LinearMap.range f := by
  let q := (LinearMap.range f).mkQ
  obtain ⟨ψ', hψ'⟩ := SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero
    ⟨_, (SingularCochain.mem_oneCocyclesSubmodule R).1
      ((singularCocycles_one_eq R X _).le (cocycleMapCoefficients q 1 ⟨φ, hφ⟩).2)⟩
    fun x γ ↦ (Submodule.Quotient.mk_eq_zero _).2 (h x γ)
  choose ψ hψ using fun s ↦ (LinearMap.range f).mkQ_surjective (ψ' s)
  refine ⟨ψ, fun s ↦ (Submodule.Quotient.eq _).1 ((hψ' s).trans ?_)⟩
  rw [← hψ, ← hψ, ← map_sub]
  simp [singularCoboundary, Fin.sum_univ_two, sub_eq_add_neg]

/-- A class of degree one comes from a submodule of the coefficients if and only if its values on
all loops lie in this submodule. -/
theorem singularCohomologyB.mem_range_mapCoefficients_iff (hf : Function.Injective f)
    {w : singularCohomologyB R X B 1} : w ∈ LinearMap.range (mapCoefficients f 1) ↔
      ∀ (x : X) (γ : Path x x), singularCohomologyB.evalLoop R B γ w ∈ LinearMap.range f := by
  constructor
  · rintro ⟨v, rfl⟩ x γ
    exact ⟨_, (evalLoop_mapCoefficients f γ v).symm⟩
  · intro h
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨ψ, hψ⟩ := exists_sub_singularCoboundary_mem_range f φ.2 h
    choose θ hθ using hψ
    have hθ' : (fun s ↦ f (θ s)) = φ.1 - singularCoboundary R X B 0 ψ := funext hθ
    have h₁ : singularCoboundary R X B 1 (fun s ↦ f (θ s)) = 0 := by
      rw [hθ', map_sub, LinearMap.mem_ker.1 φ.2, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun (singularCoboundary_comp_singularCoboundary R X B 0) ψ
    have h₂ : θ ∈ singularCocyclesB R X A 1 := LinearMap.mem_ker.2 (funext fun s ↦ hf
      ((congrFun ((singularCoboundary_comp_addMonoidHom R f.toAddMonoidHom 1 θ).symm.trans h₁)
        s).trans (map_zero f).symm))
    refine ⟨Submodule.Quotient.mk ⟨θ, h₂⟩, (Submodule.Quotient.eq _).2 (LinearMap.mem_range.2
      ⟨-ψ, ?_⟩)⟩
    exact (map_neg _ ψ).trans (sub_eq_iff_eq_add.2 (hθ'.trans (sub_eq_neg_add _ _))).symm

end AlgebraicTopology
