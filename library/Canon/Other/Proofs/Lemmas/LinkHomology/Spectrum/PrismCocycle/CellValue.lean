import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CellularValues

/-!
# The value on a lowest element is read on its cubes

When a cube functor has nothing at the vertices below the vertex of an element, all the faces of
the cubes over the element where a time is zero are at the base point. So these cubes form a cycle
modulo the base point, and the value of a based cocycle on the element is its value on their
chains.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex Set
open scoped unitInterval

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- A cell point over an object without elements is the base point. -/
theorem mk_eq_base_of_isEmpty (C : ChainBelow (CubePlus n)) (t : Fin C.length → I)
    (hC : ∀ w, C.top = CubePlus.vertex w → IsEmpty (F.obj w)) (p : r.diagram.space C.top) :
    (Quot.mk _ (.inl ⟨C, (t, p)⟩) : r.Realization) = base r := by
  obtain ⟨top, m, c⟩ := C
  rcases top with - | w
  · cases p
    exact mk_base_eq r ⟨none, m, c⟩ t
  · have := hC w rfl
    obtain ⟨o, rfl⟩ := Quot.mk_surjective (p : SphereWedge k (F.obj w))
    rcases o with ⟨y, -⟩ | ⟨⟩
    · exact isEmptyElim y
    · exact mk_base_eq r ⟨some w, m, c⟩ t

variable {v : CubeVertex n}

/-- Above a vertex with nothing below it, the faces where a time is zero are at the base point. -/
theorem cubeMap_facetMap_zero_eq_base (hlow : ∀ w, w < v → IsEmpty (F.obj w)) {m q : ℕ}
    (c : Chain (CubePlus.vertex v) (m + 1)) (x : F.obj v) (hq : m + k = q)
    (h : m + 1 + k = q + 1) (i : Fin (m + 1)) (y : Fin q → ℝ) :
    cubeMap r (CubeIndex.mk c x h) (facetMap q ⟨i, by omega⟩ 0 y) = base r := by
  refine (Quot.sound (.inr (.inl ⟨chainOf c, i, _, _,
    (timesOf_facetMap_self h i ⟨le_rfl, zero_le_one⟩ y).trans (Subtype.ext rfl), rfl, rfl⟩))).trans
      (mk_eq_base_of_isEmpty r ((chainOf c).drop i) _ (fun w hw => hlow w ?_) _)
  exact CubePlus.vertex_lt_vertex.1 ((show c.1 i = CubePlus.vertex w from hw) ▸ c.2.1 i)

/-- Up to chains at the base point the boundary of the cubes over a lowest element is given by
omitting objects from their chains. -/
theorem boundary_cellChain_cubesOver_sub_mem (hlow : ∀ w, w < v → IsEmpty (F.obj w))
    (x : F.obj v) {m q : ℕ} (hq : m + k = q) (h : m + 1 + k = q + 1)
    (y : Chain (CubePlus.vertex v) (m + 1) →₀ ℤ) :
    singularBoundary r.Realization q (cellChain r (q + 1) (cubesOver x h y)) -
      cellChain r q (cubesOver x hq (faceSum _ m y)) ∈ chainsWithin {base r} q := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hy hz
  | single c t =>
    rw [← Finsupp.smul_single_one c t]
    simp only [map_zsmul, ← zsmul_sub]
    refine zsmul_mem ?_ t
    rw [cubesOver_single, cellChain_single, ← pushChain_singularBoundary,
      singularBoundary_cubeChain, map_sum, faceSum_single, map_sum, map_sum]
    have hsphere : ∀ i : Fin (q + 1), m + 1 ≤ (i : ℕ) →
        pushChain (cubeMap r (CubeIndex.mk c x h)) q ((-1 : ℤ) ^ (i : ℕ) •
          (pushChain (facetMap q i 1) q (cubeChain q) -
            pushChain (facetMap q i 0) q (cubeChain q))) = 0 := fun i hi => by
      rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp,
        show (cubeMap r (CubeIndex.mk c x h)).comp (facetMap q i 1) =
          (cubeMap r (CubeIndex.mk c x h)).comp (facetMap q i 0) from ContinuousMap.ext fun y => by
            rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
              cubeMap_facetMap_sphere r c x h i hi (.inr rfl),
              cubeMap_facetMap_sphere r c x h i hi (.inl rfl)],
        sub_self]
      exact zsmul_zero _
    rw [sum_facets h _ hsphere, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp, map_zsmul, map_zsmul,
      cubesOver_single, cellChain_single, cubeMap_facetMap_one r c x hq h j, ← zsmul_sub]
    refine zsmul_mem ?_ _
    rw [sub_sub, add_comm, ← sub_sub, sub_self, zero_sub, neg_mem_iff]
    exact pushChain_mem _ (fun y => cubeMap_facetMap_zero_eq_base r hlow c x hq h j y) _

/-- An element with nothing below it has no boundary. -/
theorem vertexBoundaryValue_eq_zero {q : ℕ} (z : VertexIndex F k (q + 1))
    (hlow : ∀ w, w < z.1.1 → IsEmpty (F.obj w)) : vertexBoundaryValue q z = 0 := by
  rw [vertexBoundaryValue, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hlow _ (clearBit_lt i.2)
  rw [show edgeImage (clearBit_lt i.2) z.1.2 = 0 from Finsupp.ext fun y => isEmptyElim y,
    Finsupp.mapDomain_zero, zsmul_zero]

/-- The value of a based cocycle on an element with nothing below it is its value on the chains
of the cubes over the element. -/
theorem cellValue_eq_evalChain (hk : 0 < k) {q : ℕ} (z : VertexIndex F k q)
    (hlow : ∀ w, w < z.1.1 → IsEmpty (F.obj w)) {f : ModTwoCochain.Cochain r.Realization q}
    (hf : f ∈ modTwoCocycles r.Realization (base r) q) :
    cellValue r hk f (Finsupp.single z 1) =
      evalChain f (cellChain r q (fundMap F k q (Finsupp.single z 1))) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := z.2; omega⟩
  have hbased := (mem_modTwoCocycles_iff.1 hf).1
  have hcyc : cubicalBoundary F k q (fundMap F k (q + 1) (Finsupp.single z 1)) = 0 := by
    rw [cubicalBoundary_fundMap_single, vertexBoundaryValue_eq_zero z hlow, map_zero]
  set c := cellChain r (q + 1) (fundMap F k (q + 1) (Finsupp.single z 1)) with hc
  have hbd : singularBoundary r.Realization q c ∈ chainsWithin {base r} q := by
    obtain ⟨⟨v, x⟩, hz⟩ := z
    dsimp only at hz hlow
    rw [hc, fundMap_single, one_smul]
    obtain hp | ⟨p, hp⟩ : (vertexState v).card = 0 ∨ ∃ p, (vertexState v).card = p + 1 :=
      (Nat.eq_zero_or_eq_succ_pred _).imp_right fun e => ⟨_, e⟩
    · rw [cubesOver_fund_congr x hp _ (show 0 + k = q + 1 by omega)]
      induction fund 0 (CubePlus.vertex v) using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz =>
        simp only [map_add]
        exact add_mem hy hz
      | single c t =>
        rw [← Finsupp.smul_single_one c t, map_zsmul, map_zsmul, map_zsmul]
        refine zsmul_mem ?_ t
        rw [cubesOver_single, cellChain_single, ← pushChain_singularBoundary,
          singularBoundary_cubeChain, map_sum]
        refine sum_mem fun i _ => ?_
        rw [map_zsmul, map_sub, ← pushChain_comp, ← pushChain_comp]
        exact zsmul_mem (sub_mem
          (pushChain_mem _ (fun y => cubeMap_facetMap_sphere r c x _ i (Nat.zero_le _) (.inr rfl) y)
            _)
          (pushChain_mem _ (fun y => cubeMap_facetMap_sphere r c x _ i (Nat.zero_le _) (.inl rfl) y)
            _)) _
    · rw [cubesOver_fund_congr x hp _ (show p + 1 + k = q + 1 by omega)]
      have := boundary_cellChain_cubesOver_sub_mem r hlow x (show p + k = q by omega)
        (show p + 1 + k = q + 1 by omega) (fund (p + 1) (CubePlus.vertex v))
      rwa [faceSum_fund (show weight (CubePlus.vertex v) = p + 1 from hp), map_zero, map_zero,
        sub_zero] at this
  obtain ⟨s, hs, hsm⟩ := AddSubgroup.mem_map.1
    ((stage r hk (q + 1)).approx (fundMap F k (q + 1) (Finsupp.single z 1)))
  have hd : (singularChainComplex r.Realization).d (q + 1) (q + 1 - 1) s ∈
      chainsWithin {base r} (q + 1 - 1) := by
    refine mem_chainsWithin_of_offBasePart_eq_zero _ ?_
    show offBasePart (base r) q (singularBoundary r.Realization q s) = 0
    rw [← offBaseBoundary_part, hsm, map_sub, offBaseBoundary_part,
      offBasePart_eq_zero (base r) hbd, sub_zero]
    show offBaseBoundary (base r) q (((stage r hk q).next r hk).map _) = 0
    rw [Stage.boundary_next, hcyc, map_zero]
  obtain ⟨u, -, hu⟩ := exists_descent r hk le_rfl hs hd
  have hzero : evalChain f s = 0 := by
    have h := offBaseValues_part hbased (s - singularBoundary r.Realization (q + 1) u)
    rw [offBasePart_eq_zero (base r) hu, map_zero, map_sub,
      ModTwoCochain.evalChain_singularBoundary,
      show modTwoCoboundary r.Realization (q + 1) f = 0 from (Submodule.mem_inf.1 hf).2] at h
    have h0 : evalChain (0 : ModTwoCochain.Cochain r.Realization (q + 1 + 1)) u = 0 :=
      DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain
        (0 : ModTwoCochain.Cochain r.Realization (q + 1 + 1))) (g := 0) fun τ => by simp) u
    rw [h0, sub_zero] at h
    exact h.symm
  show offBaseValues (base r) (q + 1) f
    ((stage r hk (q + 1)).map (fundMap F k (q + 1) (Finsupp.single z 1))) = _
  rw [eq_add_of_sub_eq hsm.symm, map_add, offBaseValues_part hbased,
    offBaseValues_part hbased, hzero, zero_add]

end Canon.LinkHomology.RealizationCohomology

end
