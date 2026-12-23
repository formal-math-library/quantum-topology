/-
The classes of the first cohomology given by their values on loops are the classes of singular
cohomology.
-/
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant

/-!
# First singular cohomology by values on loops

A class of `H¹(X; A)` in singular cohomology has a value on every loop of `X`, and so it gives a
`FirstCohomologyClass`, a class that is known by these values.  On a path-connected space this is
a bijection.

* `FirstCohomologyClass.ofSingular`: the values of a singular class on loops.
* `FirstCohomologyClass.bijective_ofSingular`: on a path-connected space every class is given by
  exactly one singular class.
-/

universe u v

open AlgebraicTopology

namespace FirstCohomologyClass

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]

/-- A cocycle of the first singular cohomology is additive on the boundary of a triangle. -/
theorem mem_oneCocycles_of_singular (φ : singularCocyclesB ℤ X A 1) :
    (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A :=
  (SingularCochain.mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X A).le φ.2)

/-- The values on loops of a class of the first singular cohomology with coefficients in `A`. -/
noncomputable def ofSingular (c : singularCohomologyB ℤ X A 1) : FirstCohomologyClass X A where
  toFun γ := singularCohomologyB.evalLoop ℤ A γ c
  homotopic h := by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    exact SingularCochain.map_ofPath_eq_of_homotopic (mem_oneCocycles_of_singular φ) h
  trans γ γ' := by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    exact SingularCochain.map_ofPath_trans (mem_oneCocycles_of_singular φ) γ γ'
  conj p γ := by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    have hφ := mem_oneCocycles_of_singular φ
    simp only [singularCohomologyB.evalLoop_mk, SingularCochain.map_ofPath_trans hφ,
      SingularCochain.map_ofPath_symm hφ]
    abel

/-- On a path-connected space every class is given by the values of exactly one class of the first
singular cohomology. -/
theorem bijective_ofSingular [PathConnectedSpace X] :
    Function.Bijective (ofSingular : singularCohomologyB ℤ X A 1 → FirstCohomologyClass X A) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  constructor
  · intro c c' h
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    obtain ⟨φ', rfl⟩ := singularCohomologyB.exists_mk_eq c'
    refine (singularCohomologyOneEquivHom ℤ X A x₀).injective (AddMonoidHom.ext fun g => ?_)
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.toMul)
    obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (.mk γ)) = g :=
      congrArg (Additive.ofMul ∘ FundamentalGroup.fromPath) hγ
    exact congrArg (fun ω : FirstCohomologyClass X A => ω.toFun γ) h
  · intro ω
    let f : Additive (FundamentalGroup X x₀) →+ A := AddMonoidHom.mk'
      (fun g => Quotient.lift (fun γ : Path x₀ x₀ => ω.toFun γ) (fun _ _ h => ω.homotopic h)
        (FundamentalGroup.toPath g.toMul)) fun g g' => by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.toMul)
      obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g'.toMul)
      obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (.mk γ)) = g :=
        congrArg (Additive.ofMul ∘ FundamentalGroup.fromPath) hγ
      obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (.mk γ')) = g' :=
        congrArg (Additive.ofMul ∘ FundamentalGroup.fromPath) hγ'
      exact (ω.trans γ' γ).trans (add_comm _ _)
    refine ⟨(singularCohomologyOneEquivHom ℤ X A x₀).symm f, ?_⟩
    have h : ∀ {x : X} (γ : Path x x),
        singularCohomologyB.evalLoop ℤ A γ ((singularCohomologyOneEquivHom ℤ X A x₀).symm f) =
          ω.toFun γ := fun {x} γ => by
      let p := PathConnectedSpace.somePath x x₀
      rw [singularCohomologyB.evalLoop_equivHom_symm x₀ f γ p]
      exact (ω.homotopic (Path.Homotopic.trans_assoc p.symm γ p)).symm.trans (ω.conj p γ)
    cases ω
    unfold ofSingular
    congr
    funext x γ
    exact h γ

end FirstCohomologyClass
