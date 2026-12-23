import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalInitial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.DiscreteTargets
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem

/-!
# Edges between classical points of a chart

A map of rings between two classical dg points of a chart that commutes with restriction from the
chart is restriction along an edge of dg points, which is an edge of classical dg points.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_edge_edgeRes_eq`: the edge.
* `DerivedGeometry.PerfectStacks.exists_classical_edge_edgeRes_eq`: among classical points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Prestack k}

/-- A compatibility of maps of rings, transported along isomorphisms: the transported map is a
map of algebras between the transported rings. -/
theorem exists_algHom_comp_eq {R A A' B B' C C' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [CommRing C] [CommRing C'] [Algebra R A] [Algebra R A']
    [Algebra R B] [Algebra R B'] [Algebra R C] [Algebra R C'] (i : A ≃ₐ[R] A') (j : B ≃ₐ[R] B')
    (l : C ≃ₐ[R] C') (m₁ : A' →ₐ[R] B') (m₂ : A' →ₐ[R] C') (f₁ : A →+* B) (f₂ : A →+* C)
    (φ : B →+* C) (h₁ : ∀ x, f₁ x = j.symm (m₁ (i x))) (h₂ : ∀ x, f₂ x = l.symm (m₂ (i x)))
    (h : φ.comp f₁ = f₂) :
    ∃ ψ : B' →ₐ[R] C', ψ.comp m₁ = m₂ ∧ ∀ x, l.symm (ψ (j x)) = φ x := by
  let ψ : B' →+* C' := l.toRingEquiv.toRingHom.comp (φ.comp j.symm.toRingEquiv.toRingHom)
  have hψ : ∀ x, ψ (m₁ x) = m₂ x := fun x => by
    obtain ⟨x, rfl⟩ := i.surjective x
    change l (φ (j.symm (m₁ (i x)))) = _
    rw [← h₁, show φ (f₁ x) = f₂ x from RingHom.congr_fun h x, h₂, AlgEquiv.apply_symm_apply]
  refine ⟨{ ψ with commutes' := fun r => ?_ }, AlgHom.ext hψ, fun x => ?_⟩
  · have h := hψ (algebraMap R _ r)
    rw [AlgHom.commutes, AlgHom.commutes] at h
    exact h
  · change l.symm (l (φ (j.symm (j x)))) = φ x
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

/-- A map of rings between points of a chart that commutes with restriction is one of algebras
between the rings of the points. -/
theorem exists_pointRing_hom (a : AffineChart X) {z y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (ea : Edge a.1.1.1 z.1.1) (eb : Edge a.1.1.1 y.1.1) (φ : schemeRing z →+* schemeRing y)
    (hφ : φ.comp (edgeRes ea) = edgeRes eb) :
    ∃ ψ : pointRing (animatedAlgebras.piZero k) X.proj z.1.1 ⟶
        pointRing (animatedAlgebras.piZero k) X.proj y.1.1,
      pointMap (animatedAlgebras.piZero k) X.proj ea ≫ ψ =
          pointMap (animatedAlgebras.piZero k) X.proj eb ∧
        ∀ e : Edge z.1.1 y.1.1, pointMap (animatedAlgebras.piZero k) X.proj e = ψ →
          edgeRes e = φ := by
  obtain ⟨ψ, h, h'⟩ := exists_algHom_comp_eq (dgPoints.piZeroEquiv a.1) (dgPoints.piZeroEquiv z)
    (dgPoints.piZeroEquiv y) (pointMap (animatedAlgebras.piZero k) X.proj ea).hom
    (pointMap (animatedAlgebras.piZero k) X.proj eb).hom (edgeRes ea) (edgeRes eb) φ
    (edgeRes_apply ea) (edgeRes_apply eb) hφ
  refine ⟨CommAlgCat.ofHom ψ, CommAlgCat.hom_ext h, fun e he => RingHom.ext fun x => ?_⟩
  rw [edgeRes_apply, he]
  exact h' x

omit [Algebra ℚ k] in
/-- An edge between images under an equivalence is, on the maps of rings, the image of one. -/
theorem exists_edge_pointMap_of_isEquivalence {Y Z : SSet.{u + 1}} {F : Y ⟶ Z}
    (h : InfinityCat.IsEquivalence F) {x y : Y _⦋0⦌} (g : Edge (F.app _ x) (F.app _ y)) :
    ∃ E : Edge x y, ∀ (W : SSet.{u + 1}) (π : W ⟶ nerve (CommAlgCat.{u} k)) (r : Z ⟶ W),
      pointMap π r (E.map F) = pointMap π r g := by
  have : Quasicategory Y := h.1
  have : Quasicategory Z := h.2.1
  let P := (hoFunctor.map F).toFunctor
  have : P.IsEquivalence := isEquivalence_hoFunctor_map h
  obtain ⟨E, hE⟩ := TwoCells.exists_homMk_eq
    (P.preimage (X := SSet.hoObj x) (Y := SSet.hoObj y)
      (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Z) g.toTruncated))
  exact ⟨E, fun W π r => edgeMap_eq_of_homMk_eq (r ≫ π)
    ((congrArg P.map hE).trans (P.map_preimage _))⟩

/-- **Maps of rings between classical points of a chart come from edges.** -/
theorem exists_edge_edgeRes_eq (hT : InfinityCat.IsEquivalence (toAnimated k))
    (a : AffineChart X) {z y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : z ∈ schemePoints a)
    (hy : y ∈ schemePoints a) (hyc : y ∈ classicalPoints X) (φ : schemeRing z →+* schemeRing y)
    (hφ : φ.comp (edgeRes hz.some) = edgeRes hy.some) :
    ∃ e : Edge (X := (dgPoints X : SSet.{u + 1})) z y,
      edgeRes (e.map ((dgPoints X).ι ≫ fst _ _)) = φ := by
  obtain ⟨hP, hh, hinit⟩ := exists_open_of_chart a
  obtain ⟨ψ, hψ, hψφ⟩ := exists_pointRing_hom a hz.some hy.some φ hφ
  have hdisc : X.proj.app _ y.1.1 ∈ discreteAnimatedObjects k :=
    Set.mem_of_eq_of_mem (show X.proj.app _ y.1.1 = (toAnimated k).app _ y.1.2 from y.2)
      (toAnimated_mem_discreteAnimatedObjects hyc)
  obtain ⟨g, hg⟩ := exists_edge_pointMap_eq_of_mem X.2
    (fun x x' e h => hP.mem_of_edge (k := k) e h) hh hinit hdisc hz.some hy.some ψ hψ
  obtain ⟨E, hE⟩ := exists_edge_pointMap_of_isEquivalence (k := k)
    (isEquivalence_dgPoints_fst hT X)
    (F := (dgPoints X).ι ≫ fst X.points (DGAlgebra k)) (x := z) (y := y) g
  refine ⟨E, ?_⟩
  have key : pointMap (animatedAlgebras.piZero k) X.proj (E.map ((dgPoints X).ι ≫ fst _ _)) = ψ :=
    (hE _ _ _).trans hg
  exact hψφ _ key

/-- **Maps of rings between classical points of a chart come from edges of classical points.** -/
theorem exists_classical_edge_edgeRes_eq (hT : InfinityCat.IsEquivalence (toAnimated k))
    (a : AffineChart X) {z y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 ∈ schemePoints a) (hy : y.1 ∈ schemePoints a)
    (φ : schemeRing z.1 →+* schemeRing y.1) (hφ : φ.comp (edgeRes hz.some) = edgeRes hy.some) :
    ∃ e : Edge z y,
      edgeRes ((e.map (classicalDGPoints X).ι).map ((dgPoints X).ι ≫ fst _ _)) = φ := by
  have hzc : z.1 ∈ classicalPoints X := (vertex_mem_fullSubcomplex_iff _).1 z.2
  have hyc : y.1 ∈ classicalPoints X := (vertex_mem_fullSubcomplex_iff _).1 y.2
  obtain ⟨E, hE⟩ := exists_edge_edgeRes_eq hT a hz hy hyc φ hφ
  exact ⟨Edge.mk ⟨E.edge, edge_mem_fullSubcomplex_of_mem E hzc hyc⟩ (Subtype.ext E.src_eq)
    (Subtype.ext E.tgt_eq), hE⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
