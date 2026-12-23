import Canon.Lemmas.MainEquivalence.Groups.LinearFunctions

/-!
# Linear functions as a representation

A representation acts on the linear functions on an affine space.  If a point of the space has a
dense orbit, then maps of representations into the functions are determined by their values at this
point.

## Main results

* `MainEquivalence.exists_hom_functionComodule_of_injective_orbitMap`: the linear functions, and
  when all maps to the functions are linear.
-/

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P} {I : Type} [Fintype I] {c : AffineCoaction k H (MvPolynomial I k)}
  {v : MvPolynomial I k →ₐ[k] k} {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}

/-- **The linear functions** are a representation, and its maps to the functions are linear, if this
is so for their values at a point `v` with a dense orbit. -/
theorem exists_hom_functionComodule_of_injective_orbitMap
    (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
    (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
    {ξ : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _}
    (hξ : ∀ p, (Hom.toLinearMap ξ (b p) : k) = v (.X p))
    (hJ : ∀ ξ' : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _,
      ∃ s : J ⟶ J, (corestrict π.toCoalgHom).map s ≫ ξ = ξ')
    (hv : Function.Injective (orbitMap c v))
    (hπ : (π : H →ₐ[k] P).comp (orbitMap c v) = (Algebra.ofId k P).comp v) :
    ∃ w : J.toComod ⟶ functionComodule c, (∀ i, w.1 (b i) = MvPolynomial.X i) ∧
      ∀ w' : J.toComod ⟶ functionComodule c, ∃ s : J.toComod ⟶ J.toComod, s ≫ w = w' := by
  let f : J.carrier →ₗ[k] MvPolynomial I k := b.constr k MvPolynomial.X
  have hf (p) : f (b p) = MvPolynomial.X p := b.constr_basis k _ p
  have hf' : flipCoaction ∘ₗ c.coact.toLinearMap ∘ₗ f = f.rTensor H ∘ₗ J.coact := by
    refine b.ext fun p => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hf, hb, map_sum]
    refine (congrArg flipCoaction (hc p)).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun q _ => ?_))
    rw [LinearMap.rTensor_tmul, hf]
    exact congrArg (MvPolynomial.X (R := k) q ⊗ₜ[k] ·) (Hopf.antipode_antipode_of_comm (w q p))
  refine ⟨⟨f, hf'⟩, hf, fun w' => ?_⟩
  let f' : J.carrier →ₗ[k] MvPolynomial I k := w'.1
  let ξ' : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ (FDComod k P) := ⟨v.toLinearMap ∘ₗ f', by
    refine LinearMap.ext fun x => (TensorProduct.lid k P).injective ?_
    have h := congrArg π (antipode_orbitMap_apply v (V := J.toComod) (f := f') w'.2 x)
    have h₁ : π (orbitMap c v (f' x)) = v (f' x) • 1 :=
      (DFunLike.congr_fun hπ (f' x)).trans (Algebra.algebraMap_eq_smul_one _)
    rw [Hopf.bialgHom_antipode, h₁, map_smul, antipode_one] at h
    have h' : (TensorProduct.lid k P).toLinearMap ∘ₗ (v.toLinearMap ∘ₗ f').rTensor P ∘ₗ
        π.toCoalgHom.toLinearMap.lTensor J.carrier = π.toCoalgHom.toLinearMap ∘ₗ
          (TensorProduct.lid k H).toLinearMap ∘ₗ (v.toLinearMap ∘ₗ f').rTensor H :=
      TensorProduct.ext' fun y z => by simp
    exact h.trans (LinearMap.congr_fun h' (J.coact x)).symm⟩
  obtain ⟨s, hs⟩ := hJ ξ'
  refine ⟨s, hom_ext_of_injective_orbitMap hv (LinearMap.ext fun x => ?_)⟩
  have h₁ : v.toLinearMap ∘ₗ f = Hom.toLinearMap ξ := b.ext fun p =>
    (congrArg v (hf p)).trans (hξ p).symm
  exact (LinearMap.congr_fun h₁ (s.1 x)).trans (LinearMap.congr_fun (congrArg Hom.toLinearMap hs) x)

end MainEquivalence
