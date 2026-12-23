import Canon.Lemmas.MainEquivalence.UniversalPoints.SlicePoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SquareRoots

/-!
# Slices and gerbes of square roots

Let `q : P → M` be a morphism of prestacks in groupoids such that the points of `P` over charts of
`M` are slices.  For a line on `M`, the points of `P` with a square root of this line are affine
spaces over the square roots on `M`.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isInitial_polynomial`: universal points and coordinates.
* `DerivedGeometry.ClassicalPrestack.hasUniversalPoints_squareRootGerbeMap`
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {U : ObjectProperty B.obj} {N : StackLine M}
  (hM : ∀ x : M.obj, ∃ S : SliceChart p q U, Nonempty (S.base ⟶ x))

include hM

/-- **The points over a square root** are those under a universal one, an affine space. -/
theorem exists_isInitial_polynomial (x : (squareRootGerbe N).obj) :
    ∃ (c : StructuredArrow x (squareRootGerbeMap q (.refl (N.pullback q))).toFunctor)
      (_ : IsInitial c) (n : ℕ) (e : (squareRootGerbe (N.pullback q)).p.obj c.right ≃ₐ[k]
        MvPolynomial (Fin n) ((squareRootGerbe N).p.obj x)),
      ∀ a, e ((algebraMapOver c).hom a) = .C a := by
  obtain ⟨S, ⟨v⟩⟩ := hM (SquareRootPoint.point x)
  obtain ⟨b, hb, e, -, -, he, -⟩ := S.exists_isInitial v
  obtain ⟨c, hc, i, hi⟩ := exists_isInitial_squareRootGerbe x hb
  let c' : StructuredArrow (SquareRootPoint.point x) q.toFunctor :=
    .mk (SquareRootPoint.Hom.point c.hom)
  have h : algebraMapOver c' ≫ P.p.map i.inv = algebraMapOver b := by
    refine algebraMapOver_comp_map _ ((congrArg (· ≫ q.map i.inv) hi.symm).trans ?_)
    rw [Category.assoc, ← q.map_comp, i.hom_inv_id, q.map_id]
    exact Category.comp_id _
  exact ⟨c, hc, _, (CommAlgCat.algEquivOfIso (P.p.mapIso i.symm)).trans e, fun a =>
    (congrArg (fun φ => e (φ.hom a)) h).trans (he a)⟩

/-- The morphism of gerbes of square roots has universal points. -/
theorem hasUniversalPoints_squareRootGerbeMap :
    HasUniversalPoints (squareRootGerbeMap q (.refl (N.pullback q))) := fun x => by
  obtain ⟨c, hc, n, e, he⟩ := exists_isInitial_polynomial hM x
  refine ⟨c, ⟨hc⟩, ?_⟩
  have h : (algebraMapOver c).hom.toRingHom = e.symm.toRingEquiv.toRingHom.comp MvPolynomial.C :=
    RingHom.ext fun a => (e.symm_apply_eq.2 (he a).symm).symm
  rw [h]
  exact (RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩ :
    (algebraMap ((squareRootGerbe N).p.obj x) (MvPolynomial (Fin n) _)).Smooth).comp
      (.of_bijective (f := e.symm.toRingEquiv.toRingHom) e.symm.bijective)

end DerivedGeometry.ClassicalPrestack
