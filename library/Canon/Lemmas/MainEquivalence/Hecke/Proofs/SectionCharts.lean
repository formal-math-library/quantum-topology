import Canon.Lemmas.MainEquivalence.Hecke.VersalSections
import Canon.Lemmas.MainEquivalence.Levels.RootThickening
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts

/-!
# Charts with versal sections

The stack of bundles on a curve with a square root of a line has charts with a point of the curve
and a versal section of the bundle on the disc there: through each bundle over an algebraically
closed field, the point being fixed or moving.

## Main results

* `SatakeTheory.MainEquivalence.exists_versalChart`
* `SatakeTheory.MainEquivalence.exists_hom_of_isAlgClosed`: charts reach the points over algebraically
  closed fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Closed

variable {k : Type u} [Field k] {W : ClassicalPrestack k} {a b w : W.obj} {K : Type u} [Field K]
  [IsAlgClosed K] [Algebra k K] (e : W.p.obj w ≅ .of k K)

include e

/-- Maps to points over an algebraically closed field extend to smooth algebras that reach them. -/
theorem exists_factor_of_isAlgClosed {m : a ⟶ b} (hm : (W.p.map m).hom.toRingHom.Smooth) (f : a ⟶ w)
    (hs : PrimeSpectrum.comap (W.p.map f ≫ e.hom).hom.toRingHom ⊥ ∈
      Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom)) : ∃ g : b ⟶ w, m ≫ g = f := by
  obtain ⟨C, i, l, h, hi, q, -⟩ := exists_smooth_square (W.p.map f ≫ e.hom) (W.p.map m) hm
    (p := ⊥) hs
  let _ : Algebra K C := i.hom.toRingHom.toAlgebra
  have : Algebra.Smooth K C := RingHom.smooth_algebraMap.1 hi
  have : Nontrivial C := PrimeSpectrum.nontrivial q
  obtain ⟨z⟩ := Algebra.nonempty_algHom_of_finiteType K C
  have : IsScalarTower k K C := .of_algebraMap_eq fun r => (i.hom.commutes r).symm
  have hz : i ≫ CommAlgCat.ofHom (z.restrictScalars k) = 𝟙 _ :=
    CommAlgCat.hom_ext (AlgHom.ext z.commutes)
  obtain ⟨g, -, hg⟩ := W.exists_factor m f (l ≫ CommAlgCat.ofHom (z.restrictScalars k) ≫ e.inv) (by
    rw [← reassoc_of% h, reassoc_of% hz, Iso.hom_inv_id, Category.comp_id])
  exact ⟨g, hg⟩

/-- Charts reach the points over algebraically closed fields. -/
theorem exists_hom_of_isAlgClosed {ι : Type*} {c : ι → W.obj}
    (hc : ∀ (x : W.obj) (p : PrimeSpectrum (W.p.obj x)), ∃ (i : ι) (b : W.obj) (m : x ⟶ b),
      Nonempty (c i ⟶ b) ∧ (W.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom)) :
    ∃ i, Nonempty (c i ⟶ w) := by
  obtain ⟨i, b, m, ⟨n⟩, hm, hp⟩ := hc w (PrimeSpectrum.comap e.hom.hom.toRingHom ⊥)
  obtain ⟨g, -⟩ := exists_factor_of_isAlgClosed e hm (𝟙 w) (by rwa [W.p.map_id, Category.id_comp])
  exact ⟨i, ⟨n ≫ g⟩⟩

end Closed

section Product

variable {k : Type u} [Field k] {W : ClassicalPrestack k} {a w : W.obj} {C : CommAlgCat.{u} k}

/-- The product of a point with an affine scheme. -/
theorem exists_product (f : a ⟶ w) (c : C ⟶ W.p.obj w) : ∃ (b : W.obj) (m : a ⟶ b)
    (η : C ⟶ W.p.obj b) (g : b ⟶ w), m ≫ g = f ∧ η ≫ W.p.map g = c ∧ Function.Bijective
      (Algebra.TensorProduct.productMap η.hom (W.p.map m).hom) := by
  let A := W.p.obj a
  obtain ⟨b, m, e, hm⟩ := W.exists_lift_iso a (S := .of k (C ⊗[k] A))
    (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
  obtain ⟨g, hg, hg'⟩ := W.exists_factor m f
    (e.inv ≫ CommAlgCat.ofHom (Algebra.TensorProduct.productMap c.hom (W.p.map f).hom)) (by
      rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _).symm)
  refine ⟨b, m, CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ e.hom, g, hg', ?_, ?_⟩
  · rw [hg, Category.assoc, Iso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  · have h : Algebra.TensorProduct.productMap (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫
        e.hom).hom (W.p.map m).hom = (CommAlgCat.algEquivOfIso e).toAlgHom := by
      rw [hm]
      refine Algebra.TensorProduct.ext' fun x y => ?_
      refine (Algebra.TensorProduct.productMap_apply_tmul _ _ x y).trans ?_
      refine (map_mul e.hom.hom (x ⊗ₜ 1) (1 ⊗ₜ y)).symm.trans (congrArg e.hom.hom ?_)
      exact (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [mul_one, one_mul])
    rw [h]
    exact (CommAlgCat.algEquivOfIso e).bijective

end Product

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {C : CommAlgCat.{u} k} [Algebra.Smooth k C] {ν : testScheme C ⟶ X} (hν : ⊤ ≤ ν.left ⁻¹ᵁ V)

include hG in
/-- **Charts with versal sections** through each point over an algebraically closed field. -/
theorem exists_versalChart {m : ℕ} (hm : m ≠ 0) {w₀ : SquareRootPoint L} {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] (e : w₀.point.algebra ≅ .of k K)
    (c : C ⟶ w₀.point.algebra) :
    ∃ (P : SquareRootPoint L) (u : P ⟶ w₀) (η : C ⟶ P.point.algebra)
      (σ : PointSection P.point (pointUnder ν (Under.mk η))), η ≫ u.point.map = c ∧
        Algebra.Smooth k P.point.algebra ∧
          HasRelativeLifting (W := squareRootGerbe L) (w := P) η ∧ σ.IsVersal hν hV hs m := by
  have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
  have : Algebra.Smooth k H := hG.1
  obtain ⟨I, a, h₁, h₂, h₃⟩ := exists_smooth_gerbeCharts hG X L
  obtain ⟨i, ⟨f⟩⟩ := exists_hom_of_isAlgClosed (W := squareRootGerbe L) e h₃
  have := h₁ i
  obtain ⟨w, p, η, g, rfl, rfl, hη⟩ := exists_product f c
  have : Algebra.FormallySmooth k ((bunStack X (hopfGroup k H)).p.obj (a i).point) :=
    (h₁ i).formallySmooth
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj w) :=
    have : Algebra.Smooth k (C ⊗[k] (squareRootGerbe L).p.obj (a i)) := .comp k C _
    .of_equiv (AlgEquiv.ofBijective _ hη)
  have hη : HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := w.point) η :=
    (SquareRootPoint.hasInfinitesimalLifting_point (k := k) (h₂ i)).hasRelativeLifting p.point
      (.of_bijective hη)
  obtain ⟨Q, q, σ, hq, hqs, hσ⟩ := exists_versalSection hν hV hs hη hm
  obtain ⟨M, hM, sq, hsq, r, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push w q
  obtain ⟨h, rfl⟩ := exists_factor_of_isAlgClosed (W := squareRootGerbe L) e (m := r) hq g (hqs _)
  refine ⟨_, h, η ≫ r.point.map, σ, Category.assoc _ _ _, ?_, ?_, hσ⟩
  · exact smooth_of_hom (V := squareRootGerbe L) r hq
  · exact (hη.of_smooth r.point hq.formallySmooth).squareRootGerbe h2

end SatakeTheory.MainEquivalence

end
