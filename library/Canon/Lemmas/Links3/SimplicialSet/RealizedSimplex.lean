import Canon.AlgebraicTopology.BasedRealization
import Canon.Lemmas.AlgebraicTopology.KanRealization.Point
import Canon.Lemmas.AlgebraicTopology.KanRealization.SimplexCube
import Canon.Lemmas.CobordismProgram.Realization.SimplexCube
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Realizations of pointed simplices as maps of cubes

An `n`-simplex of a simplicial set `X` whose boundary lies at a vertex `x` gives a map of the
standard `n`-simplex to the geometric realization `|X|` that is constant on the boundary. Composed
with the map `SimplexCube.cubeSimplex` of the `n`-cube onto the simplex it is a generalized loop.

## Main results

* `Published3.homotopicRel_toTop_map`: relatively homotopic maps of simplicial sets have relatively
  homotopic realizations.
* `Published3.simplexMap_cubeSimplex`: a pointed simplex sends the boundary of the cube to the
  vertex.
* `Published3.homotopicRel_simplexMap`: simplicially homotopic pointed simplices give homotopic
  generalized loops.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CobordismProgram.Realization SimplexCube
open scoped unitInterval Topology

noncomputable section

namespace Published3

/-- The realization of a constant map is constant, at the point of the vertex. -/
theorem toTop_map_const {X Y : SSet.{u}} (y : Y _⦋0⦌) (p : |X|) :
    SSet.toTop.map (SSet.const y) p = realizationPoint y := by
  obtain ⟨m, s, z, rfl⟩ := exists_toTopSimplexMap_eq p
  rw [toTop_map_toTopSimplexMap, SSet.const_app]
  refine (toTopSimplexMap_map _ _ _).trans ((toTopSimplexMap_apply _ _).trans ?_)
  exact congrArg (SSet.toTop.map (yonedaEquiv.symm y)) (Subsingleton.elim _ _)

/-- Relatively homotopic maps of simplicial sets have realizations that are homotopic relative to
the realization of the subcomplex. -/
theorem homotopicRel_toTop_map {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
    {φ : (A : SSet) ⟶ (B : SSet)} {f g : RelativeMorphism A B φ} (H : f.Homotopy g) :
    (SSet.toTop.map f.map).hom.HomotopicRel (SSet.toTop.map g.map).hom
      (Set.range (SSet.toTop.map A.ι)) := by
  refine ⟨{ toFun := fun q ↦ SSet.toTop.map H.h ((prodInterval X).symm (q.2, q.1))
            continuous_toFun := (SSet.toTop.map H.h).hom.continuous.comp
              ((prodInterval X).symm.continuous.comp continuous_swap)
            map_zero_left := fun p ↦ ?_
            map_one_left := fun p ↦ ?_
            prop' := ?_ }⟩
  · dsimp only
    rw [prodInterval_symm_zero]
    exact ConcreteCategory.congr_hom
      ((SSet.toTop.map_comp SSet.ι₀ H.h).symm.trans (congrArg SSet.toTop.map H.h₀)) p
  · dsimp only
    rw [prodInterval_symm_one]
    exact ConcreteCategory.congr_hom
      ((SSet.toTop.map_comp SSet.ι₁ H.h).symm.trans (congrArg SSet.toTop.map H.h₁)) p
  · rintro t _ ⟨p, rfl⟩
    change SSet.toTop.map H.h ((prodInterval X).symm (SSet.toTop.map A.ι p, t)) =
      SSet.toTop.map f.map (SSet.toTop.map A.ι p)
    rw [prodInterval_symm_naturality]
    have h1 := ConcreteCategory.congr_hom ((SSet.toTop.map_comp (A.ι ▷ Δ[1]) H.h).symm.trans
      (congrArg SSet.toTop.map H.rel)) ((prodInterval (A : SSet)).symm (p, t))
    have h2 := ConcreteCategory.congr_hom ((SSet.toTop.map_comp A.ι f.map).symm.trans
      (congrArg SSet.toTop.map f.comm)) p
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Functor.map_comp]
    exact congrArg (SSet.toTop.map (φ ≫ B.ι))
      (congrArg Prod.fst ((prodInterval (A : SSet)).apply_symm_apply (p, t)))

/-- The map of the cube onto the realized simplex sends the boundary to the realized boundary. -/
theorem toTopHomeo_symm_cubeSimplex_mem {n : ℕ} {t : I^(Fin n)} (ht : t ∈ Cube.boundary (Fin n)) :
    (⦋n⦌ : SimplexCategory).toTopHomeo.symm (cubeSimplex n t) ∈
      Set.range (SSet.toTop.map (boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι) :=
  (mem_range_toTop_boundary _).2 <| by
    simpa only [Homeomorph.apply_symm_apply] using exists_cubeSimplex_eq_zero ht

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- The characteristic map of the simplex given by a map `f : Δ[n] ⟶ X` is the realization
of `f`. -/
theorem simplexMap_yonedaEquiv (f : Δ[n] ⟶ X) (z : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexMap (yonedaEquiv f) z = SSet.toTop.map f ((⦋n⦌ : SimplexCategory).toTopHomeo.symm z) := by
  rw [simplexMap_apply, Equiv.symm_apply_apply]

/-- The characteristic map of a simplex whose boundary lies at a vertex sends the boundary of the
cube to the point of the vertex. -/
theorem simplexMap_cubeSimplex (f : X.PtSimplex n x) {t : I^(Fin n)}
    (ht : t ∈ Cube.boundary (Fin n)) :
    simplexMap (yonedaEquiv f.map) (cubeSimplex n t) = realizationPoint x := by
  obtain ⟨p, hp⟩ := toTopHomeo_symm_cubeSimplex_mem.{u} ht
  rw [simplexMap_yonedaEquiv, ← hp]
  exact (ConcreteCategory.congr_hom ((SSet.toTop.map_comp _ _).symm.trans
    (congrArg SSet.toTop.map f.comm)) p).trans (toTop_map_const x p)

/-- The characteristic maps of simplicially homotopic pointed simplices are homotopic relative to
the boundary of the cube. -/
theorem homotopicRel_simplexMap {f g : X.PtSimplex n x} (H : f.Homotopy g) :
    ((simplexMap (yonedaEquiv f.map)).comp (cubeSimplex n)).HomotopicRel
      ((simplexMap (yonedaEquiv g.map)).comp (cubeSimplex n)) (Cube.boundary (Fin n)) := by
  obtain ⟨F⟩ := homotopicRel_toTop_map H
  let c : C(I^(Fin n), |(Δ[n] : SSet.{u})|) :=
    ⟨fun t => (⦋n⦌ : SimplexCategory).toTopHomeo.symm (cubeSimplex n t),
      (⦋n⦌ : SimplexCategory).toTopHomeo.symm.continuous.comp (cubeSimplex n).continuous⟩
  exact ⟨{ toFun := fun q => F (q.1, c q.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun t => (F.map_zero_left (c t)).trans (simplexMap_yonedaEquiv _ _).symm
           map_one_left := fun t => (F.map_one_left (c t)).trans (simplexMap_yonedaEquiv _ _).symm
           prop' := fun r t ht => (F.prop' r (c t) (toTopHomeo_symm_cubeSimplex_mem ht)).trans
            (simplexMap_yonedaEquiv _ _).symm }⟩

end Published3
