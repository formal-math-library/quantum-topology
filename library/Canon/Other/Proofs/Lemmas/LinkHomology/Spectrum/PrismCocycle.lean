import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.CellValue
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.Fund
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.Simplices

/-!
# A cocycle that is odd on the prism of a lowest element

An element at a vertex of weight two with nothing below it, on which a cocycle of the cube complex
is one, has a based cocycle that is one on the staircase triangulation of its prism: its value
there is the value on its four cubes, which is the value on the element.
-/

noncomputable section

namespace Canon.LinkHomology

open RealizationCohomology CubePlus Canon.ModTwoCochain

namespace BurnsideCubeFunctor.NestedBoxes

variable {n : ℕ} {F : BurnsideCubeFunctor n} (N : F.NestedBoxes 1) {u : CubeVertex n}
  {a b : Fin n}

/-- With nothing below the element, the prism map takes the facets to the base point. -/
theorem mapsFamily_triangularPrism (hab : a ≠ b) (hu : vertexState u = {a, b})
    (hlow : ∀ w, w < u → IsEmpty (F.obj w)) (x : F.obj u) :
    MapsFamily (N.triangularPrism hab hu x) TriangularPrism.facets
      {{base N.refinement}} := by
  have hB := (N.box x).lower_lt_upper 0
  have hside : ∀ (i : Fin n), i ∈ vertexState u → ∀ w : TriangularPrism.points,
      (pairPoint hab hu w).1 i = 0 → N.triangularPrism hab hu x w = base N.refinement := by
    intro i hi w hw
    have := hlow _ (clearBit_lt hi)
    rw [triangularPrism_apply]
    refine N.prism_face_of_notMem (clearBit_lt hi) x _ (fun j hj hj' => ?_) (fun k => ?_)
      fun e => isEmptyElim (F.tgt e)
    · rcases eq_or_ne j i with rfl | hne
      · exact hw
      · rw [clearBit, Function.update_of_ne hne] at hj'
        simp [hj] at hj'
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      constructor <;> nlinarith [w.2.2.2.2.1, w.2.2.2.2.2]
  intro A hA
  refine ⟨_, rfl, fun w hw => Set.mem_singleton_iff.2 ?_⟩
  simp only [TriangularPrism.facets, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact hside a (by simp [hu]) w (by simpa [pairPoint] using hw)
  · exact hside b (by simp [hu]) w (by simpa [pairPoint, hab.symm] using hw)
  · exact N.prism_sum x _ _ ((simplexSum_pairPoint hab hu w).trans hw)
  · exact N.prism_boundary x _ (i := 0) (.inl (by simp [show w.1 2 = 0 from hw]))
  · exact N.prism_boundary x _ (i := 0) (.inr (by simp [show w.1 2 = 1 from hw]))

/-- The prism map carries a straight simplex of the triangular prism to a straight simplex. -/
theorem triangularPrism_straightSimplexIn (hab : a ≠ b) (hu : vertexState u = {a, b})
    (x : F.obj u) {q : ℕ} (v : Fin (q + 1) → Fin 3 → ℝ) (hv : ∀ j, v j ∈ TriangularPrism.points)
    (p : Fin (q + 1) → Option (Fin n) × (Fin 1 → ℝ))
    (hcorner : ∀ j i, simplexCorner u (p j).1 i =
      if i = a then v j 0 else if i = b then v j 1 else 0)
    (hheight : ∀ j, (p j).2 0 =
      (N.box x).lower 0 + ((N.box x).upper 0 - (N.box x).lower 0) * v j 2) :
    (N.triangularPrism hab hu x).comp (straightSimplexIn TriangularPrism.convex_points v hv) =
      N.straightPrism x p := by
  refine ContinuousMap.ext fun t => ?_
  rw [ContinuousMap.comp_apply, triangularPrism_apply, straightPrism_apply]
  refine congrArg₂ (N.prism x) (Subtype.ext (funext fun i => ?_)) (funext fun k => ?_)
  · show (if i = a then straightSimplex v t 0 else if i = b then straightSimplex v t 1 else 0) =
      straightSimplex (fun j => simplexCorner u (p j).1) t i
    simp only [straightSimplex_apply, Finset.sum_apply, Pi.smul_apply, hcorner]
    split_ifs <;> simp
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    show (N.box x).lower 0 + ((N.box x).upper 0 - (N.box x).lower 0) * straightSimplex v t 2 =
      straightSimplex (fun j => (p j).2) t 0
    simp only [straightSimplex_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hheight,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul,
      Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- A lowest element on which a cocycle of the cube complex is one has a based cocycle that is one
on the staircase triangulation of its prism. -/
theorem exists_cocycle_straightPrism (hab : a < b) (hu : vertexState u = {a, b}) (y : F.obj u)
    (hlow : ∀ w, w < u → IsEmpty (F.obj w)) {c : CellCochain F 1 3} (hc : IsCellCocycle c)
    (hu3 : (vertexState u).card + 1 = 3)
    (hy : c (Finsupp.single ⟨⟨u, y⟩, hu3⟩ 1) = 1) :
    ∃ f : Cochain N.refinement.Realization 3, IsRelCocycle {{base N.refinement}} f ∧
      f (N.straightPrism y ![(none, (N.box y).lower), (none, (N.box y).upper),
          (some a, (N.box y).upper), (some b, (N.box y).upper)]) +
        f (N.straightPrism y ![(none, (N.box y).lower), (some a, (N.box y).lower),
          (some a, (N.box y).upper), (some b, (N.box y).upper)]) +
        f (N.straightPrism y ![(none, (N.box y).lower), (some a, (N.box y).lower),
          (some b, (N.box y).lower), (some b, (N.box y).upper)]) = 1 := by
  obtain ⟨f, hf, hfc⟩ := exists_cellValue_eq N.refinement zero_lt_one hc
  refine ⟨f, isRelCocycle_point.2 hf, ?_⟩
  set z : VertexIndex F 1 3 := ⟨⟨u, y⟩, hu3⟩ with hz
  -- the value on the element
  have hval : evalChain f (cellChain N.refinement 3 (fundMap F 1 3 (Finsupp.single z 1))) = 1 := by
    rw [← cellValue_eq_evalChain N.refinement zero_lt_one z hlow hf]
    obtain ⟨e, he⟩ := hfc
    have h := DFunLike.congr_fun he (Finsupp.single z 1)
    rw [AddMonoidHom.add_apply, hy, AddMonoidHom.comp_apply,
      show vertexBoundary F 1 2 (Finsupp.single z 1) = 0 by
        rw [vertexBoundary, ElementComplex.ofValues_single, one_smul,
          vertexBoundaryValue_eq_zero z hlow], map_zero] at h
    exact CharTwo.add_eq_zero.1 h
  -- split into the four cubes
  have hcard : (vertexState u).card = 2 := by omega
  set h := pullback (N.triangularPrism hab.ne hu y) f with hh
  have hrel : IsRelCocycle TriangularPrism.facets h :=
    (isRelCocycle_point.2 hf).pullback (N.mapsFamily_triangularPrism hab.ne hu hlow y)
  let Φ : (Chain (CubePlus.vertex u) 2 →₀ ℤ) →+ ZMod 2 :=
    (evalChain f).comp ((cellChain N.refinement 3).comp (cubesOver y (show 2 + 1 = 3 from rfl)))
  have hΦ : ∀ first star, Φ (Finsupp.single (squareChain hcard (firstIndex_mem hu first) star) 1) =
      evalChain (pullback (TriangularPrism.chart first star) h) (cubeChain 3) := fun first star =>
    by
    show evalChain f (cellChain N.refinement 3 (cubesOver y _ _)) = _
    rw [cubesOver_single, cellChain_single, evalChain_pushChain]
    refine congrArg (fun g => evalChain g (cubeChain 3)) ?_
    rw [hh, ← pullback_comp]
    exact congrArg (pullback · f)
      (ContinuousMap.ext fun w => N.cubeMap_squareChain hab.ne hu y first star w)
  rw [fundMap_single, one_smul, cubesOver_fund_congr y hcard _ (show 2 + 1 = 3 from rfl)] at hval
  have hsum : Φ (fund 2 (CubePlus.vertex u)) = ∑ j, h (TriangularPrism.staircaseSimplex j) := by
    rw [← TriangularPrism.evalChain_charts h hrel, apply_fund_two hcard Φ, Fintype.sum_bool]
    let G : Fin n → ZMod 2 := fun i => if hi : i ∈ vertexState u then
      Φ (Finsupp.single (squareChain hcard hi false) 1) +
        Φ (Finsupp.single (squareChain hcard hi true) 1) else 0
    rw [Finset.sum_congr rfl (g := fun i => G i.1) fun i _ => by simp only [G, dif_pos i.2],
      Finset.sum_attach _ G, Finset.sum_congr hu (fun _ _ => rfl), Finset.sum_pair hab.ne]
    simp only [Fintype.sum_bool, G, dif_pos (show a ∈ vertexState u by simp [hu]),
      dif_pos (show b ∈ vertexState u by simp [hu]), ← hΦ, firstIndex]
    abel
  have hstair : ∑ j, h (TriangularPrism.staircaseSimplex j) = 1 := hsum ▸ hval
  rw [Fin.sum_univ_three] at hstair
  rw [← hstair]
  have ha : u a = true := mem_vertexState.1 (by simp [hu])
  have hb : u b = true := mem_vertexState.1 (by simp [hu])
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    refine congrArg f (N.triangularPrism_straightSimplexIn hab.ne hu y _ _ _ (fun j i => ?_)
      fun j => ?_).symm
    · fin_cases j <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
        simp [simplexCorner, TriangularPrism.staircase, hia, hib, ha, hb, hab.ne, hab.ne',
          Ne.symm]
    · fin_cases j <;> simp [TriangularPrism.staircase]

end BurnsideCubeFunctor.NestedBoxes

end Canon.LinkHomology

end
