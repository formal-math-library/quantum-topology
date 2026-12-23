import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriPaving

/-!
# Immersed families of loops

A loop `U` over an algebra is immersed in the lattices of level `N` after a translation when its
points there form an immersion.  Loops over reduced algebras with points in the image are values of
`U` up to arcs.  Immersed families that have all rational points of level `N` have all points.

## Main results

* `SatakeTheory.MainEquivalence.exists_value_of_range_subset`: values.
* `SatakeTheory.MainEquivalence.range_windowPoint_subset_iUnion`: families with all rational points.
-/

universe u

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsSatake
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)
open DerivedGeometry.ClosedSupport (pointRange)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

open LanglandsStatement LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {A R : Type u} [CommRing A] [Algebra k A] [CommRing R]
  [Algebra k R]

/-- **A loop over a reduced algebra is a value of an immersed one** when its points are. -/
theorem exists_value_of_range_subset [_root_.IsReduced R] {v : LoopGroup k H k}
    {U : LoopGroup k H A} {g : LoopGroup k H R}
    (hU : HasLevel ρ N (constantLoop k H (.of k A) v * U)) [IsImmersion (windowPoint hU)]
    (hg : HasLevel ρ N (constantLoop k H (.of k R) v * g))
    (h : Set.range (windowPoint hg) ⊆ Set.range (windowPoint hU)) :
    ∃ f : A →ₐ[k] R, (pointsMap k H (mapCoeffAlgHom f) U)⁻¹ * g ∈
      (ArcGroup.toLoopGroup k H R).range := by
  have : AlgebraicGeometry.IsReduced (Spec (.of R)) := inferInstance
  obtain ⟨t, ht⟩ := exists_lift_of_range_subset (windowPoint hU) (windowPoint hg) h
  obtain ⟨θ, rfl⟩ := Spec.map_surjective t
  have hw := congrArg (· ≫ (ρ.latticeAmbient N k).hom) ht
  simp only [Category.assoc, windowPoint_hom] at hw
  rw [← Spec.map_comp] at hw
  have hc := Spec.map_injective hw
  let f : A →ₐ[k] R :=
    { θ.hom with commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }
  refine ⟨f, ?_⟩
  obtain ⟨a, ha⟩ := (windowPoint_eq_iff (hU.map f) hg).1 ((map_windowPoint hU f).symm.trans ht)
  rw [map_mul, show pointsMap k H (mapCoeffAlgHom f) (constantLoop k H (.of k A) v) =
    constantLoop k H (.of k R) v from map_constantLoop k H (CommAlgCat.ofHom f) _, mul_assoc,
    mul_right_inj] at ha
  exact ⟨a, by rw [← ha, inv_mul_cancel_left]⟩

/-- The points of a loop over another algebra. -/
theorem pointRange_loopPointOver {R S : CommAlgCat.{u} k} {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) (φ : R ⟶ S) :
    pointRange ((ofFunctorMap (coyonedaEquiv.symm (loopPointOver hg) :
      coyoneda.obj (op R) ⟶ (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k))).obj ⟨S, φ⟩) =
      Set.range (windowPoint (hg.map φ.hom)) := by
  rw [← map_windowPoint hg φ.hom]
  rfl

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH P in
/-- **Immersed families with all rational points of a level** have all of its points. -/
theorem range_windowPoint_subset_iUnion {Λ : Type*} [Finite Λ] {v : LoopGroup k H k}
    {A : Λ → CommAlgCat.{u} k} {U : ∀ a, LoopGroup k H (A a)}
    (hU : ∀ a, HasLevel ρ N (constantLoop k H (A a) v * U a))
    [∀ a, IsImmersion (windowPoint (hU a))]
    (h : ∀ g : LoopGroup k H k, ρ.IsBounded N (v * g) → ∃ a, ∃ f : A a →ₐ[k] k,
      (pointsMap k H (mapCoeffAlgHom f) (U a))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range)
    {R : CommAlgCat.{u} k} {g : LoopGroup k H R} (hg : HasLevel ρ N g) :
    Set.range (windowPoint hg) ⊆ ⋃ a, Set.range (windowPoint (hU a)) := by
  have := hH.1
  have := Fintype.ofFinite Λ
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hr := subset_biUnion_of_closedPoints (fun a => Set.range (windowPoint (hU a)))
    (fun a => (windowPoint (hU a)).isLocallyClosed_range) Finset.univ
    (Z := latticeLocus ρ N N) isClosed_closure.isLocallyClosed
    ((closure_boundedPoints_inter_closedPoints hH P ρ le_rfl).trans_subset ?_)
  · refine (range_loopPointOver_subset hH P hg le_rfl).trans ?_
    simpa using hr
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, f, c, hc⟩ := h (v⁻¹ * g) (by rwa [mul_inv_cancel_left])
    have hg' := hasLevel_iff_isBounded.2 hg
    have e : pointsMap k H (mapCoeffAlgHom f) (constantLoop k H (A a) v * U a) *
        ArcGroup.toLoopGroup k H k c = g := by
      rw [hc, map_mul, show pointsMap k H (mapCoeffAlgHom f) (constantLoop k H (A a) v) = v from
        (map_constantLoop k H (CommAlgCat.ofHom f) v).trans (constantLoop_self k H v), mul_assoc,
        mul_inv_cancel_left, mul_inv_cancel_left]
    have e' := (map_windowPoint (hU a) f).trans ((windowPoint_eq_iff ((hU a).map f) hg').2 ⟨c, e⟩)
    rw [windowPoint_eq_loopPoint] at e'
    exact Set.mem_biUnion (Finset.mem_univ a) ⟨Spec.map (CommRingCat.ofHom f.toRingHom)
      (IsLocalRing.closedPoint k), congr($e' (IsLocalRing.closedPoint k))⟩

end SatakeTheory.MainEquivalence
