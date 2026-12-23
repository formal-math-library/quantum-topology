import Canon.Lemmas.MainEquivalence.Contraction.Proofs.BaseChangedRoots
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedCharts
import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers

/-!
# Carried crystals on roots over contracting charts

Let a crystal on a gerbe of square roots be carried by a map that does not meet the zero section of
a contracting chart. At a square root over a base change of the chart its direct image along the
projection of the chart is zero.

## Main results

* `SatakeTheory.MainEquivalence.isZero_directImage_squareRoot`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [CharZero k] in
/-- The projection of a contracting chart is smooth. -/
theorem _root_.DerivedGeometry.ClassicalPrestack.ContractingChart.smooth_projection
    {X : ClassicalPrestack k} (c : X.ContractingChart) : c.projection.toRingHom.Smooth :=
  RingHom.Smooth.comp (f := algebraMap c.base (MvPolynomial (Fin c.n) c.base))
    (RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩)
    (.of_bijective c.coordinates.symm.bijective)

/-- **Square roots over contracting charts that miss the support**: the direct image of the crystal
along the projection of the chart is zero. -/
theorem isZero_directImage_squareRoot {X W : ClassicalPrestack k} {L : StackLine X}
    (hL : ∀ (t : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj t)],
      (squareRootGerbe L).HasInfinitesimalLifting t → ∀ x : (squareRootGerbe L).obj,
        ∃ (d : (squareRootGerbe L).obj) (m : x ⟶ d) (n : t ⟶ d),
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
            m ≫ s = f ∧ n ≫ s = g)
    (c : X.ContractingChart) [IsDomain c.base] {m : ℕ} (d : CoordinateSystem k c.base (Fin m))
    {ω : L.module c.point} (hω : Submodule.span (X.p.obj c.point) {ω} = ⊤)
    (F : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (hF : ∀ (w : W.obj) (y : X.obj) (_ : (squareRootGerbeProj L).toFunctor.obj (F.obj w) ⟶ y)
      (n : c.point ⟶ y), c.zeroIdeal.map (X.p.map n).hom = ⊤)
    {N : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} (hN : IsCarriedBy F N)
    {r : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj r)]
    (i : c.point ⟶ (squareRootGerbeProj L).toFunctor.obj r) {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {κ : CommAlgCat.of k c.base ⟶ S} {f : S ⟶ (squareRootGerbe L).p.obj r}
    (h : IsPushout (CommAlgCat.ofHom c.projection) κ (X.p.map i) f) :
    IsZero ((Joint.directImage f.hom).obj ((Joint.chartComplex r).obj N)) := by
  refine isZero_of_forall_derivedPullback fun p => ?_
  obtain ⟨r', a, S', l, f', c', m', d', j, κ', n, hl, hp, hfl, hP, hz⟩ :=
    exists_contractingChart_of_isPushout c d hω (r := r) i h p
  have hS : Algebra.Smooth k S' := by
    rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap l.hom]
    exact (RingHom.smooth_algebraMap.2 inferInstance).comp hl
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj r') :=
    smooth_of_smooth_map (m := a) (smooth_of_isPushout hfl hl)
  have := c.smooth
  obtain ⟨e⟩ := Joint.nonempty_chartComplex_iso a
  obtain ⟨e'⟩ := Joint.nonempty_directImage_comp_derivedPullback (f := f.hom) (g := l.hom)
    (g' := ((squareRootGerbe L).p.map a).hom) (f' := f'.hom)
    (smooth_of_isPushout h.flip c.smooth_projection) hfl
  refine ⟨S', hS, l, hl, hp, ?_⟩
  refine IsZero.of_iso ?_ (e'.app ((Joint.chartComplex r).obj N))
  refine IsZero.of_iso ?_ ((Joint.directImage f'.hom).mapIso (e.app N))
  have := c'.smooth
  have : Algebra.Smooth c'.base (MvPolynomial (Fin c'.n) c'.base) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (MvPolynomial (Fin c'.n) c'.base) := .comp k c'.base _
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point) := .of_equiv c'.coordinates.symm
  refine isZero_directImage_of_isPushout c' d' (hL _ c'.hasInfinitesimalLifting) F
    (fun w y m₁ m₂ => ?_) hN j hP
  let n' : c.point ⟶ (squareRootGerbeProj L).toFunctor.obj c'.point := n
  let m₂' := (squareRootGerbeProj L).toFunctor.map m₂
  have h₁ := hF w _ ((squareRootGerbeProj L).toFunctor.map m₁) (n' ≫ m₂')
  rw [X.p.map_comp] at h₁
  rw [hz]
  exact (Ideal.map_mapₐ (I := c.zeroIdeal) (X.p.map n').hom (X.p.map m₂').hom).trans h₁

end SatakeTheory.MainEquivalence

end
