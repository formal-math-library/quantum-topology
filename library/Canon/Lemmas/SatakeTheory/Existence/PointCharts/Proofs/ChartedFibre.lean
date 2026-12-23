import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorCharts
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorRoot
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# The charted part of the Grassmannian at a rational point

The points with roots at a rational point whose chain has a chart with spinors have the same
crystals as all points.

## Main definitions and results

* `SatakeTheory.OneLabel.HoldsSmoothLocally.comp`: properties that hold smooth locally pull back.
* `SatakeTheory.fibreChains`: the chains of the points.
* `SatakeTheory.isChartedAt`: the points with a chart, with
  `SatakeTheory.holdsSmoothLocally_isChartedAt`.
* `SatakeTheory.isEquivalence_chartedFibre`: their crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open LanglandsStatement.FactorisationOperation (colour identity Label)
open LanglandsTheory.LoopFamilies (isHecke_of_eq)
open SatakeTheory.OneLabel (chainsOver HoldsSmoothLocally)

namespace SatakeTheory

/-- **Properties that hold smooth locally pull back** along morphisms of prestacks. -/
theorem OneLabel.HoldsSmoothLocally.comp {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
    (Φ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory) {R : ObjectProperty Q.obj}
    (hR : ∀ {a b : Q.obj}, (a ⟶ b) → R a → R b) (h : HoldsSmoothLocally R) :
    HoldsSmoothLocally fun a => R (Φ.obj a) := fun x p => by
  have e : Q.p.obj (Φ.obj x) = P.p.obj x := Φ.w_obj x
  obtain ⟨y, m, hy, hm, hp⟩ := h (Φ.obj x) (PrimeSpectrum.comap (eqToHom e).hom.toRingHom p)
  obtain ⟨hs, q, rfl⟩ := smooth_eqToHom_comp e.symm rfl hm hp
  obtain ⟨z, n, e', hn, hs', hq⟩ := OneLabel.exists_smooth_map x _ hs q
  refine ⟨z, n, ?_, hs', hq⟩
  obtain ⟨χ, -⟩ := Q.existsUnique_factor m (Φ.map n) (eqToHom (e'.trans (Φ.w_obj z).symm)) <| by
    rw [show Q.p.map (Φ.map n) = eqToHom e ≫ P.p.map n ≫ eqToHom (Φ.w_obj z).symm from
      CategoryTheory.Functor.congr_hom Φ.w n, hn]
    simp
  exact hR χ hy

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The gerbe of roots on the affine Grassmannian at a rational point. -/
private abbrev grassmannianFibre (x : testScheme (CommAlgCat.of k k) ⟶ X) : ClassicalPrestack k :=
  restrictPoints (grassmannianGerbe k H X 0) (RootedGrassmannianPoint.IsAt (H := H) x)
    fun f h => h.of_hom f

/-- The chains of the points of the Grassmannian at a rational point. -/
def fibreChains (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (grassmannianGerbeAt (H := H) x).toBasedCategory ⥤ᵇ
      (chainsOver k H X (identity (heckeColour 0))).toBasedCategory where
  obj a := ⟨a.obj.obj.point.chain, a.obj.obj.operation_eq⟩
  map {a b} f := ⟨f.hom.hom.hom.chain, IsHomLift.of_fac' _ _ _ a.obj.obj.operation_eq
    b.obj.obj.operation_eq (f.hom.hom.operation_eq.trans
      (by simp; exact (eqToHom_trans _ _).symm))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

instance subsingleton_label_identity : Subsingleton (Label (identity (heckeColour.{u} 0))) :=
  inferInstanceAs (Subsingleton (Fin 1))

variable [IsAlgClosed k] [CharZero k] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The chain of the point has a chart with spinors. -/
def isChartedAt : ObjectProperty (grassmannianGerbeAt (H := H) x).obj := fun a =>
  hasSpinorChart 𝒜 F a.obj.obj.point.chain

variable {𝒜 F x} [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

theorem isChartedAt.map {a b : (grassmannianGerbeAt (H := H) x).obj} (f : a ⟶ b)
    (h : isChartedAt 𝒜 F x a) : isChartedAt 𝒜 F x b :=
  have : Subsingleton (Label b.obj.obj.point.chain.operation) :=
    subsingleton_label ((fibreChains x).obj b)
  h.imp fun _ h => h.map hH f.hom.hom.hom.chain b.obj.obj.isHecke

/-- **Points have charts smooth locally.** -/
theorem holdsSmoothLocally_isChartedAt :
    HoldsSmoothLocally (X := grassmannianGerbeAt (H := H) x) (isChartedAt 𝒜 F x) :=
  (holdsSmoothLocally_isSpinorChart (𝒜 := 𝒜) hH F rfl).comp (fibreChains x) fun {_ b} f h =>
    have := subsingleton_label b
    h.imp fun _ h => h.map hH f.1 (isHecke_of_eq b.2 rfl)

omit hH in
variable (𝒜 F x) in
/-- The points of the Grassmannian at a rational point with a chart with spinors. -/
abbrev chartedFibre : ClassicalPrestack k :=
  restrictPoints (grassmannianGerbeAt (H := H) x) (isChartedAt 𝒜 F x) (isChartedAt.map hH)

/-- **Crystals on the Grassmannian at a rational point are those on the charted points.** -/
theorem isEquivalence_chartedFibre : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback
    (restrictPointsι (grassmannianGerbeAt (H := H) x) (isChartedAt 𝒜 F x) (isChartedAt.map hH))) :=
  OneLabel.isEquivalence_dmodPullback_restrictPointsι _ (holdsSmoothLocally_isChartedAt hH)

end SatakeTheory

end
