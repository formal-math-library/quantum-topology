import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.JSJ
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Irreducible
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped

/-!
# The exterior of a tube as a manifold with a torus cusp

The exterior of a tube in a manifold without boundary is a manifold with boundary. In the
three-sphere it is compact and orientable, so it is a cusped hyperbolic manifold as soon as its
interior is hyperbolic of finite volume.

## Main results

* `Canon.IsTube.isTopologicalManifoldWithBoundary_knotExterior`
* `Canon.IsTube.isCuspedHyperbolicManifold_knotExterior`
-/

noncomputable section

open Topology Set

namespace Canon

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- The exterior of a tube in a manifold without boundary is a manifold with boundary. -/
theorem IsTube.isTopologicalManifoldWithBoundary_knotExterior [T2Space X]
    [SecondCountableTopology X] (hX : manifoldInterior 3 X = univ) (hτ : IsTube τ) :
    IsTopologicalManifoldWithBoundary 3 (knotExterior τ) := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : x ∈ manifoldInterior 3 (knotExterior τ)
  · exact exists_halfSpace_chart_of_mem_manifoldInterior hx
  obtain ⟨t, rfl⟩ : x ∈ range (hτ.isTubeFamily.boundaryTorus ()) :=
    hτ.manifoldBoundary_knotExterior hX ▸ hx
  obtain ⟨f, hf, hfτ⟩ := id hτ
  have hpre : ∀ q : Circle × ℂ, f q ∈ knotExterior τ ↔ 1 ≤ ‖q.2‖ := fun q => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff]
    constructor
    · intro h
      by_contra hq
      push Not at hq
      exact h ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2 hq.le⟩), hq, (hfτ _).trans rfl⟩
    · rintro hq ⟨p, hp, e⟩
      rw [hfτ] at e
      rw [← hf.injective e] at hq
      exact (not_lt.2 hq) hp
  let g : {p : SolidTorus // (p.2 : ℂ) ≠ 0} → knotExterior τ := fun p =>
    ⟨f (inversionHomeomorph p).1, (hpre _).2 (inversionHomeomorph p).2⟩
  have hg : IsOpenEmbedding g :=
    (hf.restrictPreimage (knotExterior τ)).comp
      ((Homeomorph.setCongr (Set.ext fun q => (hpre q).symm)).isOpenEmbedding.comp
        inversionHomeomorph.isOpenEmbedding)
  let p : {p : SolidTorus // (p.2 : ℂ) ≠ 0} :=
    ⟨SolidTorus.boundaryMap t, fun h => Circle.coe_ne_zero t.2 h⟩
  have : Nonempty {p : SolidTorus // (p.2 : ℂ) ≠ 0} := ⟨p⟩
  have he : hτ.isTubeFamily.boundaryTorus () t = g p := Subtype.ext <| by
    show τ (SolidTorus.boundaryMap t) = f ((inversionHomeomorph p).1)
    rw [hfτ]
    refine congrArg f (Prod.ext rfl ?_)
    show (t.2 : ℂ) = (starRingEnd ℂ (t.2 : ℂ))⁻¹
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
  have hopen : IsOpenEmbedding (Subtype.val : {p : SolidTorus // (p.2 : ℂ) ≠ 0} → SolidTorus) :=
    (isOpen_ne_fun (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal
  obtain ⟨d, hd⟩ := isTopologicalManifoldWithBoundary_solidTorus.exists_chart p.1
  refine ⟨((hg.toOpenPartialHomeomorph g).symm.trans (hopen.toOpenPartialHomeomorph _)).trans d, ?_⟩
  rw [he]
  exact ⟨⟨⟨p, mem_univ _, rfl⟩, mem_univ _⟩, by simpa [hg.toOpenPartialHomeomorph_left_inv]⟩

/-- The exterior of a tube in the three-sphere is orientable. -/
theorem IsTube.isOrientableManifold_knotExterior {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    IsOrientableManifold 3 (knotExterior τ) := by
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_manifoldInterior manifoldInterior_sphereThree
  have hN := hτ.isOrientableManifold_compl_tubeCore
  have hM := hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree
  rcases isEmpty_or_nonempty (manifoldInterior 3 (knotExterior τ)) with h | h
  · exact ⟨hM, ∅, fun x hx => (h.false ⟨x, hx⟩).elim, fun _ he => absurd he (notMem_empty _)⟩
  have hopen : IsOpen (manifoldInterior 3 (knotExterior τ)) :=
    isOpen_manifoldInterior
  exact isOrientableManifold_of_partialHomeomorph hM hN
    ((hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      φ.symm.toOpenPartialHomeomorph)
    fun x hx => ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, mem_univ _⟩

/-- The exterior of a tube in the three-sphere with hyperbolic interior of finite volume is a
cusped hyperbolic manifold. -/
theorem IsTube.isCuspedHyperbolicManifold_knotExterior {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ)
    (hv : IsFiniteVolumeHyperbolicThreeManifold (manifoldInterior 3 ↥(knotExterior τ))) :
    IsCuspedHyperbolicManifold ↥(knotExterior τ) fun _ : Unit => ⇑hτ.exteriorTorusMap where
  isManifold := hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree
  compactSpace := hτ.compactSpace_knotExterior
  isEmbedding _ :=
    have := hτ.compactSpace_knotExterior
    (hτ.exteriorTorusMap.continuous.isClosedEmbedding hτ.injective_exteriorTorusMap).isEmbedding
  disjoint i j h := (h (Subsingleton.elim i j)).elim
  iUnion_range := by
    rw [iUnion_const, hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree]
    rfl
  finiteVolume := hv
  isOrientable := hτ.isOrientableManifold_knotExterior

end Canon

end
