import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CovectorDensity

/-!
# Values of covectors over the constants

Let a noetherian algebra act on a crystal whose covectors are isotropic.  Given the values of a
covector on the fields of a smooth scheme over the prestack, those of some covector over the
constants satisfy their equations and a given inequality.

## Main definition and result

* `DerivedGeometry.fieldVector`: the tangent vector of a field at a point.
* `SatakeTheory.MainEquivalence.exists_isConstantCovectorOf_fieldVector`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace DerivedGeometry

variable {k R K : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing K] [Algebra k K]

/-- The tangent vector of a derivation at a point. -/
def fieldVector (q : R →ₐ[k] K) (D : Derivation k R R) : tangentVectors q :=
  ⟨q.toLinearMap ∘ₗ (D : R →ₗ[k] R), fun a b => by simp⟩

end DerivedGeometry

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] {α : K →ₐ[k] End F}
  (hY : Y.HasFibreProducts)
  (hα : ∀ ⦃x : Y.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ξ.IsIsotropic) {v : Y.obj}
  [Algebra.Smooth k (Y.p.obj v)] {n : ℕ} (D : Fin n → Derivation k (Y.p.obj v) (Y.p.obj v))
  {x : Y.obj} (g : v ⟶ x) {ξ : Covector x} (hξ : IsCovectorOf α ξ)

include hY hα hξ

/-- **Covectors over the constants are dense** in an isotropic characteristic variety, also if they
are only evaluated on the fields of a smooth scheme over the prestack. -/
theorem exists_isConstantCovectorOf_fieldVector {f : MvPolynomial (Fin n) (Y.p.obj v)}
    (hf : f.eval₂ (Y.p.map g).hom.toRingHom (fun i => ξ.toFun g (fieldVector _ (D i))) ≠ 0) :
    ∃ (y : Y.obj) (h : v ⟶ y) (ζ : Covector y), IsConstantCovectorOf α ζ ∧
      f.eval₂ (Y.p.map h).hom.toRingHom (fun i => ζ.toFun h (fieldVector _ (D i))) ≠ 0 ∧
        ∀ f : MvPolynomial (Fin n) (Y.p.obj v),
          f.eval₂ (Y.p.map g).hom.toRingHom (fun i => ξ.toFun g (fieldVector _ (D i))) = 0 →
            f.eval₂ (Y.p.map h).hom.toRingHom (fun i => ζ.toFun h (fieldVector _ (D i))) = 0 := by
  obtain ⟨hx, -, χ, w, hw, d, c, g₀, _, -⟩ := id hξ
  obtain ⟨v', m, m', hv', hfin⟩ := hY w v
  have := hfin inferInstance inferInstance
  obtain ⟨t, ⟨-, rfl⟩, -⟩ := hv' g₀ g
  -- the fields extend to the fibre product
  have hD (i : Fin n) := exists_tangentVector_comp_eq
    (formallySmooth_of_coproduct hw m m' fun _ f g => hv' f g) (AlgHom.id k (Y.p.obj v'))
      (fieldVector _ (D i)).2
  choose E hE hED using hD
  let L (i : Fin n) : MvPolynomial (Fin d) (Y.p.obj v') :=
    ∑ l, .C (E i ((Y.p.map m).hom (c.coord l))) * .X l
  have key {y : Y.obj} (h : v' ⟶ y) (ζ : Covector y) (s : MvPolynomial (Fin n) (Y.p.obj v)) :
      s.eval₂ (Y.p.map (m' ≫ h)).hom.toRingHom
        (fun i => ζ.toFun (m' ≫ h) (fieldVector _ (D i))) =
      (s.eval₂ (MvPolynomial.C.comp (Y.p.map m').hom.toRingHom) L).eval₂ (Y.p.map h).hom.toRingHom
        (ζ.coordinates c (m ≫ h)) := by
    have h₁ (i) : ζ.toFun (m' ≫ h) (fieldVector _ (D i)) =
        (L i).eval₂ (Y.p.map h).hom.toRingHom (ζ.coordinates c (m ≫ h)) := by
      let E' : tangentVectors (Y.p.map h).hom :=
        ⟨(Y.p.map h).hom.toLinearMap ∘ₗ E i, fun a b => by simp [hE i a b]⟩
      have h₂ : fieldVector (Y.p.map (m' ≫ h)).hom (D i) =
          ⟨_, DerivedGeometry.ClassicalPrestack.comp_mem_tangentVectors m' h E'.2⟩ :=
        Subtype.ext (LinearMap.ext fun a =>
          (congrArg (fun q : Y.p.obj v ⟶ Y.p.obj y => q.hom (D i a)) (Y.p.map_comp m' h)).trans
            (congrArg (Y.p.map h).hom (LinearMap.congr_fun (hED i) a)).symm)
      rw [h₂, ζ.map_comp m' h E', ζ.toFun_eq_sum c m h E', MvPolynomial.eval₂_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
        rfl
    refine Eq.trans ?_ (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom
      (Y.p.map h).hom.toRingHom (ζ.coordinates c (m ≫ h))) _ L s).symm
    rw [funext h₁, ← RingHom.comp_assoc, MvPolynomial.eval₂Hom_comp_C, Functor.map_comp]
    rfl
  obtain ⟨y, h, ζ, hζ, h₁, h₂⟩ :=
    exists_isConstantCovectorOf_comp hY hα hw c m t hξ (by rwa [key] at hf)
  exact ⟨y, m' ≫ h, ζ, hζ, by rwa [key], fun s hs => by
    rw [key] at hs ⊢
    exact h₂ _ hs⟩

end SatakeTheory.MainEquivalence

end
