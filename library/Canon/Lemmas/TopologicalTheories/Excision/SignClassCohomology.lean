/-
The classes of the first cohomology with coefficients in `ℤ/2`, given by their values on loops, are
the classes of singular cohomology.
-/
import Canon.TopologicalTheories.Excision.SignClass
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SpineCalculus.PathCocycle

/-!
# Sign classes and singular cohomology

`FarTopology.Excision.signClasses Y` is the group `H¹(Y; ℤ/2)`, its classes given by their values on
loops. It is the first singular cohomology group with coefficients in `ℤ/2`: the value of a class on
a loop is the value of its cocycles on the singular simplex of the loop. This holds for every space.

## Main results

* `FarTopology.Excision.exists_signClasses_addEquiv_singularCohomology`: the isomorphism.
-/

open AlgebraicTopology SingularCochain SingularSimplex SpineCalculus

universe u

namespace FarTopology.Excision

variable {Y : Type u} [TopologicalSpace Y]

/-- A singular cocycle satisfies the cocycle law of the first degree. -/
private theorem mem_oneCocycles (c : singularCocyclesB ℤ Y (ZMod 2) 1) :
    (c : singularCochain Y (ZMod 2) 1) ∈ oneCocycles Y (ZMod 2) :=
  (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ Y (ZMod 2)).le c.2)

/-- Every class given by values on loops has a singular cocycle with these values. -/
private theorem exists_cocycle (s : signClasses Y) : ∃ c : singularCocyclesB ℤ Y (ZMod 2) 1,
    ∀ (x : Y) (γ : Path x x), (c : singularCochain Y (ZMod 2) 1) (ofPath γ) = s.1 x γ := by
  obtain ⟨ψ, hψ⟩ := PathCocycle.exists_toClass_eq
    { toFun := fun {x} γ => s.1 x γ
      homotopic := fun h => s.2.1 _ _ _ h
      trans := fun γ δ => s.2.2.1 _ γ δ
      conj := fun p γ => by
        have h := s.2.2.2 _ _ p.symm γ
        rwa [p.symm_symm] at h : FirstCohomologyClass Y (ZMod 2) }
  have h : ∀ {x y : Y} (γ : Path x y), ψ.toFun (edgePath (ofPath γ)) = ψ.toFun γ := fun γ =>
    ψ.apply_congr _ _ fun t => by
      change toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t
      rw [toMap_ofPath]
      congr 1
  refine ⟨⟨fun e => ψ.toFun (edgePath e), (singularCocycles_one_eq ℤ Y (ZMod 2)).ge
    ((mem_oneCocyclesSubmodule ℤ).2 fun s => ?_)⟩, fun x γ => (h γ).trans ?_⟩
  · rw [δ_eq_ofPath_map_stdEdge s 0 1 2 (by funext i; fin_cases i <;> rfl),
      δ_eq_ofPath_map_stdEdge s 1 0 2 (by funext i; fin_cases i <;> rfl),
      δ_eq_ofPath_map_stdEdge s 2 0 1 (by funext i; fin_cases i <;> rfl), h, h, h,
      ψ.homotopic (stdEdge_homotopic.map (toMap s)), Path.map_trans, ψ.trans]
    abel
  · exact congrArg (fun ω : FirstCohomologyClass Y (ZMod 2) => ω.toFun γ) hψ

/-- **Sign classes are the classes of the first singular cohomology** with coefficients in `ℤ/2`:
the groups are isomorphic, and the cocycles of the class that belongs to `s` are those whose values
on the singular simplices of the loops are the values of `s`. -/
theorem exists_signClasses_addEquiv_singularCohomology (Y : Type u) [TopologicalSpace Y] :
    ∃ e : signClasses Y ≃+ singularCohomologyB ℤ Y (ZMod 2) 1,
      ∀ (s : signClasses Y) (c : singularCocyclesB ℤ Y (ZMod 2) 1),
        e s = Submodule.Quotient.mk c ↔
          ∀ (x : Y) (γ : Path x x), (c : singularCochain Y (ZMod 2) 1) (ofPath γ) = s.1 x γ := by
  let v : singularCohomologyB ℤ Y (ZMod 2) 1 →+ signClasses Y :=
    AddMonoidHom.mk' (fun a => ⟨fun x γ => singularCohomologyB.evalLoop ℤ (ZMod 2) γ a, by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      refine ⟨fun x γ δ h => map_ofPath_eq_of_homotopic (mem_oneCocycles c) h,
        fun x γ δ => map_ofPath_trans (mem_oneCocycles c) γ δ, fun x y p γ => ?_⟩
      simp only [singularCohomologyB.evalLoop_mk]
      rw [map_ofPath_trans (mem_oneCocycles c), map_ofPath_trans (mem_oneCocycles c),
        map_ofPath_symm (mem_oneCocycles c)]
      abel⟩) fun a b => Subtype.ext (funext fun x => funext fun γ => map_add _ a b)
  have hv : ∀ (c : singularCocyclesB ℤ Y (ZMod 2) 1) (s : signClasses Y),
      v (Submodule.Quotient.mk c) = s ↔
        ∀ (x : Y) (γ : Path x x), (c : singularCochain Y (ZMod 2) 1) (ofPath γ) = s.1 x γ :=
    fun c s => ⟨fun h x γ => congrArg (fun t : signClasses Y => t.1 x γ) h,
      fun h => Subtype.ext (funext fun x => funext fun γ => h x γ)⟩
  have hb : Function.Bijective v := by
    refine ⟨(injective_iff_map_eq_zero v).2 fun a ha => ?_, fun s => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (Submodule.Quotient.mk_eq_zero _).2 ((singularCoboundaries_one_eq ℤ Y (ZMod 2)).ge
        (mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨c.1, mem_oneCocycles c⟩ ((hv c 0).1 ha)))
    · obtain ⟨c, hc⟩ := exists_cocycle s
      exact ⟨Submodule.Quotient.mk c, (hv c s).2 hc⟩
  refine ⟨(AddEquiv.ofBijective v hb).symm, fun s c => ?_⟩
  exact ((AddEquiv.ofBijective v hb).symm_apply_eq.trans eq_comm).trans (hv c s)

end FarTopology.Excision
