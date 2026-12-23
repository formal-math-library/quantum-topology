import Canon.Lemmas.MainEquivalence.ParabolicComodules.VectorsOfMaps
import Canon.Lemmas.SatakeTheory.Existence.Duals.ChevalleyDual
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Functionals

/-!
# Functions on a quotient factor as fixed vectors do

Maps from the dual of a representation `V` of a group to the functions on a quotient of the group by
a subgroup are given by the vectors of `V` that the subgroup fixes.  So if a homomorphism of
representations takes one fixed vector to another, the map of the second factors through the map of
the first.

## Main results

* `MainEquivalence.exists_comp_eq_of_fixedVectors`
-/

noncomputable section

universe u

open CategoryTheory FDComod HopfAlgebra Limits SatakeTheory

namespace MainEquivalence

/-- **Functions on a quotient factor as fixed vectors do**: if each fixed vector of `U` is the image
of each fixed vector of `V` that is not zero, then maps from the dual of `U` to the functions on the
quotient factor through each map from the dual of `V` that is not zero. -/
theorem exists_comp_eq_of_fixedVectors {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] {π : B →ₐc[k] A} {V U D D' : FDComod.{u, u} k B}
    (h : ∀ (v : V) (w : U), v ≠ 0 →
      (π : B →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ 1 →
        (π : B →ₐ[k] A).toLinearMap.lTensor U (U.coact w) = w ⊗ₜ 1 →
          ∃ i : V ⟶ U, FDComod.Hom.toLinearMap i v = w)
    (p : ExactPairing V D) (p' : ExactPairing U D')
    {ψ : D.toComod ⟶ functionComodule (invariantCoaction π)} (hψ : ψ ≠ 0)
    (φ : D'.toComod ⟶ functionComodule (invariantCoaction π)) :
    ∃ θ : D'.toComod ⟶ D.toComod, θ ≫ ψ = φ := by
  obtain ⟨D₀, p₀, e, he⟩ := exists_exactPairing_dual V
  obtain ⟨D₀', p₀', e', he'⟩ := exists_exactPairing_dual U
  let a := rightDualIso p p₀
  let a' := rightDualIso p' p₀'
  obtain ⟨v, hv, hv'⟩ := exists_fixedVector he (toComodMap a.inv ≫ ψ)
  obtain ⟨w, hw, hw'⟩ := exists_fixedVector he' (toComodMap a'.inv ≫ φ)
  have ha : toComodMap a.hom ≫ toComodMap a.inv = 𝟙 _ :=
    Comod.hom_ext (congrArg FDComod.Hom.toLinearMap a.hom_inv_id)
  have ha' : toComodMap a'.hom ≫ toComodMap a'.inv = 𝟙 _ :=
    Comod.hom_ext (congrArg FDComod.Hom.toLinearMap a'.hom_inv_id)
  have hv₀ : v ≠ 0 := by
    rintro rfl
    refine hψ ?_
    rw [← Category.id_comp ψ, ← ha, Category.assoc, show toComodMap a.inv ≫ ψ = 0 from
      Comod.hom_ext (LinearMap.ext fun x => Subtype.ext ((hv' x).trans (map_zero _))), comp_zero]
  obtain ⟨i, hi⟩ := h v w hv₀ hv hw
  obtain ⟨θ, heθ⟩ : ∃ θ : D₀' →ₗ[k] D₀, ∀ x, e (θ x) = e' x ∘ₗ FDComod.Hom.toLinearMap i :=
    ⟨e.symm.toLinearMap ∘ₗ (FDComod.Hom.toLinearMap i).dualMap ∘ₗ e'.toLinearMap,
      fun x => e.apply_symm_apply _⟩
  have hθ : θ ∈ homSubmodule D₀' D₀ := mem_homSubmodule_of_forall_act_comm _ fun ξ =>
    LinearMap.ext fun x => e.injective <| LinearMap.ext fun m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, heθ, he, heθ, LinearMap.comp_apply, he',
        LinearMap.comp_apply]
      exact congrArg (e' x) (LinearMap.congr_fun (act_comm (ξ ∘ₗ antipode k) i) m).symm
  have h' : toComodMap (FDComod.ofHom θ hθ) ≫ toComodMap a.inv ≫ ψ = toComodMap a'.inv ≫ φ :=
    Comod.hom_ext <| LinearMap.ext fun x => Subtype.ext <| (hv' (θ x)).trans <| by
      rw [heθ, ← coeffMap_hom, hi]
      exact (hw' x).symm
  exact ⟨toComodMap a'.hom ≫ toComodMap (FDComod.ofHom θ hθ) ≫ toComodMap a.inv, by
    rw [Category.assoc, Category.assoc, h', ← Category.assoc, ha', Category.id_comp]⟩

end MainEquivalence

end
