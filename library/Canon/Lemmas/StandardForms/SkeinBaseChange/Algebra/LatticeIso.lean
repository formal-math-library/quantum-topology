/-
Every object at generic parameter comes from the Laurent polynomials.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.Lattice
import Canon.StandardForms.SkeinBaseChange.ExtendScalars

/-!
# Extension of scalars reaches every object at generic parameter

## Main results

* `StandardForms.SkeinBaseChange.exists_extendScalars_iso`: every object at generic parameter is
  the extension of scalars of one over `ℤ[T, T⁻¹]`.
-/

universe u

open CategoryTheory QuantumGroup QuantumGroup.RestrictedUq Submodule TensorProduct
open scoped LaurentPolynomial

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ} {L : Type u}
  [Field L] [Algebra k L] (Y : LusztigRep G L (Units.map (algebraMap k L : k →* L) q))
  [Module k Y.V] [IsScalarTower k L Y.V] (H : Submodule k Y.V)
  (hH : ∀ u, ∀ v ∈ H, restrictRep Y.ρ u v ∈ H)

/-- The extension of scalars of a lattice with an independent basis which spans is the module. -/
theorem nonempty_extendObj_latticeObj_iso [Module.Finite L Y.V] [Module.Finite k H]
    [Module.Free k H]
    (hproj : ∀ x, ∀ v ∈ H, Y.proj x v ∈ H)
    (hli : ∀ {ι : Type u} (c : Module.Basis ι k H), LinearIndependent L fun j => (c j : Y.V))
    (hspan : span L (H : Set Y.V) = ⊤) :
    Nonempty (extendObj L (latticeObj Y H hH hproj) ≅ Y) := by
  let c := Module.Free.chooseBasis k H
  have hspan' : ⊤ ≤ span L (Set.range fun j => (c j : Y.V)) := by
    rw [← hspan, span_le]
    intro v hv
    rw [SetLike.mem_coe, show v = H.subtype ⟨v, hv⟩ from rfl, ← c.sum_repr ⟨v, hv⟩, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, ← algebraMap_smul L]
    exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
  let e : L ⊗[k] H ≃ₗ[L] Y.V :=
    (Algebra.TensorProduct.basis L c).equiv (Module.Basis.mk (hli c) hspan') (Equiv.refl _)
  have he : ∀ v : H, e (1 ⊗ₜ v) = v := fun v => by
    refine LinearMap.congr_fun (c.ext (f₁ := (e.toLinearMap.restrictScalars k) ∘ₗ
      (TensorProduct.mk k L H 1)) (f₂ := H.subtype) fun j => ?_) v
    simp [e, ← Algebra.TensorProduct.basis_apply]
  refine ⟨LusztigRep.isoOfLinearEquiv (X := extendObj L (latticeObj Y H hH hproj)) (Y := Y) e
    (isRepHom_of_ofLusztigForm L fun u => TensorProduct.AlgebraTensorModule.ext fun a (v : H) => ?_)
    (fun x t ht => ?_) (fun x w hw => ?_)⟩
  · have hu : extendRep L (latticeRep Y H hH) (ofLusztigForm G.latticeDatum L _ u) (a ⊗ₜ v) =
        a • ((1 : L) ⊗ₜ (latticeRep Y H hH) (ofLusztigForm G.latticeDatum k q u) v) := by
      rw [extendRep_ofLusztigForm, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    show e (extendRep L (latticeRep Y H hH) _ (a ⊗ₜ v)) = Y.ρ _ (e (a ⊗ₜ v))
    rw [hu, show a ⊗ₜ v = a • ((1 : L) ⊗ₜ[k] v) by rw [TensorProduct.smul_tmul', smul_eq_mul,
      mul_one], map_smul, map_smul, map_smul, he, he, latticeRep_ofLusztigForm]
  · refine span_le (p := (Y.weight x).comap e.toLinearMap) |>.2 ?_
      ((Submodule.baseChange_eq_span L _).le ht)
    rintro _ ⟨v, hv, rfl⟩
    show e (1 ⊗ₜ v) ∈ Y.weight x
    rw [he]
    exact hv
  · show e.symm w ∈ (((Y.weight x).restrictScalars k).comap H.subtype).baseChange L
    rw [← Y.proj_of_mem hw]
    have htop : w ∈ span L (H : Set Y.V) := hspan.ge mem_top
    refine span_le (p := Submodule.comap (e.symm.toLinearMap ∘ₗ Y.proj x)
      ((((Y.weight x).restrictScalars k).comap H.subtype).baseChange L)) |>.2 (fun v hv => ?_) htop
    have h : Y.proj x v = e (1 ⊗ₜ[k] (⟨Y.proj x v, hproj x v hv⟩ : H)) :=
      (he ⟨Y.proj x v, hproj x v hv⟩).symm
    show e.symm (Y.proj x v) ∈
      (((Y.weight x).restrictScalars k).comap H.subtype).baseChange L
    rw [h, e.symm_apply_apply]
    exact tmul_mem_baseChange_of_mem 1 (Y.proj_mem x v)

/-- Every object of finite dimension at generic parameter is isomorphic to the extension of
scalars of an object over `ℤ[T, T⁻¹]` that is free of finite rank. -/
theorem exists_extendScalars_iso {q : ℤ[T;T⁻¹]ˣ}
    (Y : FreeLusztigRep G (FractionRing ℤ[T;T⁻¹])
      (Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) :
        ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]) q)) :
    ∃ X : FreeLusztigRep G ℤ[T;T⁻¹] q,
      Nonempty ((extendScalars G q (FractionRing ℤ[T;T⁻¹])).obj X ≅ Y) := by
  let K := FractionRing ℤ[T;T⁻¹]
  let _ : Module ℤ[T;T⁻¹] Y.obj.V := Module.compHom Y.obj.V (algebraMap ℤ[T;T⁻¹] K)
  have : IsScalarTower ℤ[T;T⁻¹] K Y.obj.V :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨H, hfin, hfree, hspan, hproj, hE, hF⟩ := exists_free_stable_span rfl Y.obj
  let X₀ := latticeObj Y.obj H (fun u _ hv => restrictRep_mem Y.obj H hproj hE hF u hv) hproj
  refine ⟨⟨X₀, hfin, hfree⟩, ?_⟩
  obtain ⟨e⟩ := nonempty_extendObj_latticeObj_iso Y.obj H
    (fun u _ hv => restrictRep_mem Y.obj H hproj hE hF u hv) hproj
    (fun c => (LinearIndependent.iff_fractionRing ℤ[T;T⁻¹] K).1
      (c.linearIndependent.map' H.subtype H.ker_subtype)) hspan
  exact ⟨ObjectProperty.isoMk _ e⟩

end StandardForms.SkeinBaseChange
