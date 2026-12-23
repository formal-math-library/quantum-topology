import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.RationalCovectors

/-!
# Covectors over the constants are dense

Let a noetherian algebra act on a crystal whose covectors vanish on the tangent vectors along their
points.  On a smooth chart, a function on the cotangent bundle that is not zero at a covector of the
crystal is not zero at one over the constants.  The function may depend on a further point over the
chart.

## Main results

* `SatakeTheory.MainEquivalence.exists_isConstantCovectorOf_comp`: functions of a further point.
* `SatakeTheory.MainEquivalence.exists_isConstantCovectorOf`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] {α : K →ₐ[k] End F}
  (hY : Y.HasFibreProducts)
  (hα : ∀ ⦃x : Y.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ξ.IsIsotropic) {w : Y.obj}
  [Algebra.Smooth k (Y.p.obj w)] (hw : Y.HasInfinitesimalLifting w) {n : ℕ}
  (c : CoordinateSystem k (Y.p.obj w) (Fin n))

include hY hα hw

/-- **Covectors over the constants are dense** in an isotropic characteristic variety: among the
specialisations of a covector, and of a further point over the chart, there are some at which a
given function is not zero. -/
theorem exists_isConstantCovectorOf_comp {v : Y.obj} [Algebra.FiniteType k (Y.p.obj v)] (m : w ⟶ v)
    {x : Y.obj} (g : v ⟶ x) {ξ : Covector x} (hξ : IsCovectorOf α ξ)
    {f : MvPolynomial (Fin n) (Y.p.obj v)}
    (hf : f.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates c (m ≫ g)) ≠ 0) :
    ∃ (y : Y.obj) (h : v ⟶ y) (ζ : Covector y), IsConstantCovectorOf α ζ ∧
      f.eval₂ (Y.p.map h).hom.toRingHom (ζ.coordinates c (m ≫ h)) ≠ 0 ∧
        ∀ f' : MvPolynomial (Fin n) (Y.p.obj v),
          f'.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates c (m ≫ g)) = 0 →
            f'.eval₂ (Y.p.map h).hom.toRingHom (ζ.coordinates c (m ≫ h)) = 0 := by
  obtain ⟨hx, -⟩ := id hξ
  let := hx.toField
  let I := RingHom.ker (MvPolynomial.eval₂Hom (Y.p.map g).hom.toRingHom
    (ξ.coordinates c (m ≫ g)))
  have : I.IsPrime := RingHom.ker_isPrime _
  have : Algebra.FiniteType k (MvPolynomial (Fin n) (Y.p.obj v) ⧸ I) :=
    have : Algebra.FiniteType k (MvPolynomial (Fin n) (Y.p.obj v)) :=
      .trans (S := Y.p.obj v) inferInstance inferInstance
    .of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  obtain ⟨q, hq⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (c := Ideal.Quotient.mk I f)
    fun h ↦ hf (Ideal.Quotient.eq_zero_iff_mem.1 h)
  let p := q.comp (Ideal.Quotient.mkₐ k I)
  obtain ⟨y, h, e', he⟩ := Y.exists_lift_iso v (S := .of k k)
    (CommAlgCat.ofHom (p.comp (IsScalarTower.toAlgHom k (Y.p.obj v) _)))
  let e : k ≃ₐ[k] Y.p.obj y := CommAlgCat.algEquivOfIso e'
  let P := (e : k →ₐ[k] Y.p.obj y).comp p
  have key (s : MvPolynomial (Fin n) (Y.p.obj v)) :
      s.eval₂ (Y.p.map h).hom.toRingHom (fun i ↦ P (.X i)) = P s := by
    have h1 : (Y.p.map h).hom.toRingHom = P.toRingHom.comp MvPolynomial.C := by
      rw [he]
      rfl
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left P.toRingHom _ _ s).symm.trans
      (congrArg P (MvPolynomial.eval₂_eta s))
  have h0 (s : MvPolynomial (Fin n) (Y.p.obj v))
      (hs : s.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates c (m ≫ g)) = 0) : P s = 0 := by
    have h1 : Ideal.Quotient.mk I s = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hs
    exact (congrArg (fun s ↦ e (q s)) h1).trans (by rw [map_zero, map_zero])
  have hmap {z : Y.obj} (h : v ⟶ z) (η : Fin n → Y.p.obj z) (s : MvPolynomial (Fin n) (Y.p.obj w)) :
      (s.map (Y.p.map m).hom.toRingHom).eval₂ (Y.p.map h).hom.toRingHom η =
        s.eval₂ (Y.p.map (m ≫ h)).hom.toRingHom η := by
    rw [MvPolynomial.eval₂_map, Functor.map_comp]
    rfl
  obtain ⟨ζ, hζ, hζ'⟩ := exists_coordinates_eq hY hα hw c (m ≫ g) hξ (y := y)
    (by rw [← funext e.commutes]; exact e.bijective) (m ≫ h) (η := fun i ↦ P (.X i)) fun s hs ↦ by
      rw [← hmap, key]
      exact h0 _ ((hmap g _ s).trans hs)
  refine ⟨y, h, ζ, hζ, ?_, fun s hs ↦ ?_⟩
  · rw [hζ', key]
    exact fun h1 ↦ hq (e.injective (h1.trans (map_zero e).symm))
  · rw [hζ', key, h0 s hs]

/-- Covectors over the constants are dense in an isotropic characteristic variety. -/
theorem exists_isConstantCovectorOf {x : Y.obj} (g : w ⟶ x) {ξ : Covector x}
    (hξ : IsCovectorOf α ξ) {f : MvPolynomial (Fin n) (Y.p.obj w)}
    (hf : f.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates c g) ≠ 0) :
    ∃ (y : Y.obj) (h : w ⟶ y) (ζ : Covector y), IsConstantCovectorOf α ζ ∧
      f.eval₂ (Y.p.map h).hom.toRingHom (ζ.coordinates c h) ≠ 0 ∧
        ∀ f' : MvPolynomial (Fin n) (Y.p.obj w),
          f'.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates c g) = 0 →
            f'.eval₂ (Y.p.map h).hom.toRingHom (ζ.coordinates c h) = 0 := by
  simpa only [Category.id_comp] using
    exists_isConstantCovectorOf_comp hY hα hw c (𝟙 w) g hξ (f := f) (by rwa [Category.id_comp])

end SatakeTheory.MainEquivalence

end
