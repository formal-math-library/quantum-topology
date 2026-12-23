import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeDerivation
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PointCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InjectiveCoordinate
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QuotientCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ChartArrows
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.ClosedRestriction

/-!
# Covectors of the restriction of a crystal to the zeros of a coordinate

Let a coordinate on a chart be injective on the cohomology modules of a crystal.  Then the modules
of the restriction to its zeros are the quotients.  If the covectors of the crystal vanish on the
field of this coordinate, then the covectors of the restriction are covectors of the crystal.

## Main results

* `SatakeTheory.Transforms.exists_chartCohomology_quotient`: the modules.
* `SatakeTheory.Transforms.exists_chartCohomology_restriction`: the modules, in coordinates.
* `SatakeTheory.Transforms.isCharacteristic_of_restriction`: the covectors.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
  TensorProduct
open DerivedCategory (homologyFunctor)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartAction chartCohomology chartComplex)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w) {n : ℕ}
  (hm : Function.Surjective (imageMap f m).hom)

section Cohomology

variable {c : CoordinateSystem k (Y.p.obj b) (Fin n)} {i : Fin n} {v : Y.p.obj b}
  (hv : (imageMap f m).hom v = 1) (hi : (imageMap f m).hom (c.coord i) = 0)
  (hker : ∀ r, (imageMap f m).hom r = 0 → v * r ∈ Ideal.span {c.coord i})
  {K : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  (hK : ∀ (q : ℤ) (x : (chartCohomology b q).obj K),
    mulOperator (k := k) (c.coord i) • x = 0 → x = 0) (q : ℤ)

include hm hv hi hker hK

/-- **The cohomology modules of the restriction of a crystal** to a closed subscheme that consists
of the zeros of a coordinate near the points at which a function `v` does not vanish, and on which
`v` is one. -/
theorem exists_chartCohomology_quotient :
    letI P := StableHomotopy.map (isStableCategory_qcoh Y.deRham) (isStableCategory_qcoh X.deRham)
      (underlyingPullback (deRhamMap f))
    ∃ π : (chartCohomology b q).obj K →+ (chartCohomology w q).obj (P.obj K),
      Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, mulOperator (k := k) (c.coord i) • y = mulOperator (k := k) v • x) ∧
      (∀ (T : differentialOperators k (Y.p.obj b)) (T' : differentialOperators k (X.p.obj w)),
        (∀ r, (T' : Module.End k (X.p.obj w)) ((imageMap f m).hom r) =
          (imageMap f m).hom ((T : Module.End k (Y.p.obj b)) r)) →
          ∀ x, π (T • x) = T' • π x) ∧
      ∀ (φ : K ⟶ K) x, π ((chartCohomology b q).map φ x) =
        (chartCohomology w q).map (P.map φ) (π x) := by
  obtain ⟨j⟩ := nonempty_map_comp_chartComplex f m
  have h := exists_homology_derivedPullback_of_mul_mem (L := (chartComplex b).obj K) hm hv hi hker
    hK q
  obtain ⟨g, hg, hg₀, hg', hg''⟩ := h
  let e := ((homologyFunctor _ q).mapIso (j.app K)).toLinearEquiv
  refine ⟨e.toAddEquiv.toAddMonoidHom.comp g, e.surjective.comp hg,
    fun x => e.map_eq_zero_iff.trans (hg₀ x), fun T T' h x => ?_, fun φ x => ?_⟩
  · exact (congrArg e (hg' T T' h x)).trans (e.map_smul T' _)
  · refine (congrArg e (hg'' ((chartComplex b).map φ) x)).trans ?_
    have h1 := (Functor.map_comp (homologyFunctor _ q) _ _).symm.trans
      ((congrArg (homologyFunctor _ q).map (j.hom.naturality φ)).trans
        (Functor.map_comp (homologyFunctor _ q) _ _))
    exact congrArg (fun h => h.hom (g x)) h1

end Cohomology

variable {c : CoordinateSystem k (Y.p.obj b) (Fin (n + 1))}
  {s : CoordinateSystem k (X.p.obj w) (Fin n)}
  (hker : RingHom.ker (imageMap f m).hom = Ideal.span {c.coord (Fin.last n)})
  (hc : ∀ i, (imageMap f m).hom (c.coord i.castSucc) = s.coord i)
  {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {F' : StableHomotopy (isStableCategory_qcoh X.deRham)} {K : Type u} [CommRing K]
  [Algebra k K] {β : K →ₐ[k] End F} {γ : K →ₐ[k] End F'}
  (hβ : ∀ (i : ℤ) (L : Type u) [Field L] (q : K ⊗[k] Y.p.obj b →+* L) (η : Fin (n + 1) → L),
    c.IsCharacteristic (chartAction β c i) q η → η (Fin.last n) = 0)
  (e : F' ≅ (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (underlyingPullback (deRhamMap f))).obj F)
  (he : ∀ a, γ a ≫ e.hom = e.hom ≫ (StableHomotopy.map _ _ _).map (β a))

include hm hc hβ he

/-- **The cohomology modules of the restriction of a crystal** to a fibre of a coordinate on which
the covectors of the crystal vanish, or to the points of the fibre at which a function `v` does not
vanish. -/
theorem exists_chartCohomology_restriction {r : k} {v : Y.p.obj b}
    (hr : (imageMap f m).hom (c.coord (Fin.last n)) = algebraMap k _ r)
    (hv : (imageMap f m).hom v = 1) (hker : ∀ x, (imageMap f m).hom x = 0 →
      v * x ∈ Ideal.span {c.coord (Fin.last n) - algebraMap k _ r}) (q : ℤ) :
    ∃ π : (chartCohomology b q).obj F →+ (chartCohomology w q).obj F',
      Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, mulOperator (k := k) (c.coord (Fin.last n) - algebraMap k _ r) • y =
        mulOperator (k := k) v • x) ∧
      (∀ a x, π (mulOperator (k := k) a • x) =
        mulOperator (k := k) ((imageMap f m).hom a) • π x) ∧
      (∀ i x, π (c.derivOperator i.castSucc • x) = s.derivOperator i • π x) ∧
      ∀ a x, π ((chartAction β c q a).hom x) = (chartAction γ s q a).hom (π x) := by
  let c' := c.translate (Fin.snoc 0 r : Fin (n + 1) → k)
  have hc' : c'.coord (Fin.last n) = c.coord (Fin.last n) - algebraMap k _ r := by
    simp [c', CoordinateSystem.translate]
  have hd : c.deriv (Fin.last n) (c'.coord (Fin.last n)) = 1 := by
    rw [hc', map_sub, c.deriv_coord, if_pos rfl, Derivation.map_algebraMap, sub_zero]
  have h := exists_chartCohomology_quotient f m hm (c := c') (i := Fin.last n) hv
    (by rw [hc', map_sub, hr, AlgHom.commutes, sub_self]) (by rwa [hc']) (K := F)
      (fun i x hx => c.eq_zero_of_mulOperator_smul_eq_zero (hβ i) hd hx) q
  rw [hc'] at h
  obtain ⟨g, hg, hg₀, hg', hg''⟩ := h
  let ε := ((chartCohomology w q).mapIso e.symm).toLinearEquiv
  refine ⟨ε.toAddEquiv.toAddMonoidHom.comp g, ε.surjective.comp hg,
    fun x => ε.map_eq_zero_iff.trans (hg₀ x), fun a x => ?_, fun i x => ?_, fun a x => ?_⟩
  · refine (congrArg ε (hg' _ (mulOperator ((imageMap f m).hom a)) (fun r => ?_) x)).trans
      (ε.map_smul _ _)
    exact (map_mul (imageMap f m).hom a r).symm
  · refine (congrArg ε (hg' _ (s.derivOperator i) (fun a => ?_) x)).trans (ε.map_smul _ _)
    let _ := (imageMap f m).hom.toRingHom.toAlgebra
    have : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
      .of_algebraMap_eq fun r => ((imageMap f m).hom.commutes r).symm
    refine c.algebraMap_eq_of_coord (K := k) (D := s.deriv i) (d := c.deriv i.castSucc)
      (fun l => ?_) a
    change s.deriv i ((imageMap f m).hom (c.coord l)) =
      (imageMap f m).hom (c.deriv i.castSucc (c.coord l))
    rw [c.deriv_coord]
    induction l using Fin.lastCases with
    | last => rw [hr, Derivation.map_algebraMap, if_neg (Fin.castSucc_ne_last i), map_zero]
    | cast l =>
      rw [hc, s.deriv_coord]
      simp
  · refine (congrArg ε (hg'' (β a) x)).trans ?_
    have h1 := e.comp_inv_eq.2 ((e.eq_inv_comp.2 (he a).symm).trans (Category.assoc _ _ _).symm)
    have h2 := ((chartCohomology w q).map_comp _ _).symm.trans
      ((congrArg (chartCohomology w q).map h1).trans ((chartCohomology w q).map_comp _ _))
    exact congrArg (fun h => h.hom (g x)) h2

include hker

/-- **The covectors of the restriction of a crystal** to the zeros of a coordinate. -/
theorem isCharacteristic_of_restriction [IsNoetherianRing K] {i : ℤ} {L : Type*} [CommRing L]
    [IsDomain L] {q : K ⊗[k] X.p.obj w →+* L} {η : Fin n → L}
    (h : s.IsCharacteristic (chartAction γ s i) q η) :
    c.IsCharacteristic (chartAction β c i) (q.comp (Algebra.TensorProduct.map (AlgHom.id k K)
      (imageMap f m).hom).toRingHom) (Fin.snoc η 0) := by
  obtain ⟨π, hπ, -, h₁, h₂, h₃⟩ := exists_chartCohomology_restriction f m hm hc hβ e he (r := 0)
    (by rw [map_zero]; exact hker.ge (Ideal.mem_span_singleton_self _)) (map_one _)
    (fun x hx => by rw [one_mul, map_zero, sub_zero, ← hker]; exact hx) i
  exact CoordinateSystem.IsCharacteristic.of_restriction hπ h₁ h₂ h₃ (hβ i) h

end SatakeTheory.Transforms

end
