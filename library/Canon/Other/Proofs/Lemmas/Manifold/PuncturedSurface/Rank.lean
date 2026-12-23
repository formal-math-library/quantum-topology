import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Punctured
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceRanks
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.TopHomology
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldTop
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The first homology of a punctured closed surface

A closed connected orientable surface of genus `g` has Euler characteristic `2 - 2 g`, each point
removed lowers it by one, and a connected surface that is not compact has no second homology. So
without `k ≥ 1` points the surface has first homology of rank `2 g + k - 1`.

## Main results

* `HasEulerChar.compl_point`: an interior point of a surface removed lowers `χ` by one.
* `IsSurfaceOfType.hasEulerChar_compl`: a closed surface of genus `g` without finitely many
  points.
* `IsSurfaceOfType.rank_abelianizedFundamentalGroup_compl`: the rank of its first homology.
-/

noncomputable section

open Set Metric Topology
open scoped ContinuousMap

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The rank of the first singular homology is that of the abelianised fundamental group. -/
theorem rank_singularHomology_one_eq_rank [PathConnectedSpace X] (x : X) :
    Module.rank ℤ (singularHomology 1 X) = Module.rank ℤ (AbelianizedFundamentalGroup X x) :=
  ((Hurewicz.hurewiczIso x).toLinearEquiv.toAddEquiv.toIntLinearEquiv.rank_eq).symm

/-- With no homology above degree one, the Euler characteristic gives the rank of the first. -/
theorem HasEulerChar.exists_rank_one [PathConnectedSpace X] {χ : ℤ} (hX : HasEulerChar X χ)
    (h : ∀ i, 1 ≤ i → Subsingleton (singularHomology (i + 1) X)) :
    ∃ r : ℕ, Module.rank ℤ (singularHomology 1 X) = r ∧ χ = 1 - r := by
  obtain ⟨r, N, hr, hN, rfl⟩ := hX
  have h0 : r 0 = 1 := by exact_mod_cast (hr 0).symm.trans rank_reducedHomology_addPoint_zero
  have h2 : ∀ n ≥ 2, r n = 0 := fun n hn => by
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have := h i (by omega)
    have e := (hr (i + 1)).symm.trans (rank_reducedHomology_addPoint_succ i)
    rw [rank_subsingleton'] at e
    exact_mod_cast e
  refine ⟨r 1, by rw [← rank_reducedHomology_addPoint_succ, hr], ?_⟩
  rw [← alternatingRankSum_eq hN (le_max_left N 2), alternatingRankSum_eq h2 (le_max_right N 2)]
  simp [alternatingRankSum, Finset.sum_range_succ, h0]
  ring

/-- An interior point of a surface has an open contractible neighbourhood whose punctured part
has Euler characteristic zero. -/
theorem exists_disc_hasEulerChar_diff {a : X} (ha : a ∈ manifoldInterior 2 X) :
    ∃ B : Set X, IsOpen B ∧ a ∈ B ∧ HasEulerChar ↥B 1 ∧ HasEulerChar ↥(B \ {a}) 0 := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨r, hr, hrt⟩ := isOpen_iff.1 e.open_target _ (e.map_source he)
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) X :=
    (OpenPartialHomeomorph.univBall (e a) r).trans e.symm
  have hsrc : ψ.source = univ := by
    refine eq_univ_of_forall fun v => ⟨by simp, hrt ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact (OpenPartialHomeomorph.univBall (e a) r).map_source (by simp)
  have hψ := ψ.isOpenEmbedding hsrc
  have hψ0 : ψ 0 = a := by simp [ψ, e.left_inv he]
  let ι : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → X := fun v => ψ v
  have hι : IsOpenEmbedding ι := hψ.comp isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨range ι, hι.isOpen_range, ⟨⟨0, mem_ball_self one_pos⟩, hψ0⟩, ?_, ?_⟩
  · have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact hasEulerChar_of_contractible.of_homeomorph hι.isEmbedding.toHomeomorph
  · let κ : ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}) → X := fun v => ψ v
    have hκ : IsEmbedding κ := hψ.isEmbedding.comp IsEmbedding.subtypeVal
    have hrange : range κ = range ι \ {a} := by
      refine Set.ext fun y => ⟨?_, ?_⟩
      · rintro ⟨⟨v, hv, hv0⟩, rfl⟩
        exact ⟨⟨⟨v, hv⟩, rfl⟩, fun h => hv0 (hψ.injective ((h : ψ v = a).trans hψ0.symm))⟩
      · rintro ⟨⟨v, rfl⟩, hy⟩
        exact ⟨⟨v, v.2, fun h => hy ((congrArg ψ (mem_singleton_iff.1 h)).trans hψ0)⟩, rfl⟩
    let R := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    have hR : IsEmbedding fun z : Circle => R z :=
      R.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
    have hRr : range (fun z : Circle => R z) = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      refine Set.ext fun v => ⟨?_, fun hv => ?_⟩
      · rintro ⟨z, rfl⟩
        simp [Circle.norm_coe]
      · exact ⟨⟨R.symm v, mem_sphere_zero_iff_norm.2
            (by simpa using mem_sphere_zero_iff_norm.1 hv)⟩,
          R.apply_symm_apply v⟩
    exact (((hasEulerChar_circle.of_homeomorph
      (hR.toHomeomorph.trans (Homeomorph.setCongr hRr))).of_homotopyEquiv
        (puncturedBallHomotopyEquiv one_pos).symm).of_homeomorph
          (hκ.toHomeomorph.trans (Homeomorph.setCongr hrange)))

/-- Removing an interior point of a surface lowers the Euler characteristic by one. -/
theorem HasEulerChar.compl_point [T1Space X] {a : X} (ha : a ∈ manifoldInterior 2 X) {χ : ℤ}
    (h : HasEulerChar X χ) : HasEulerChar ↥({a}ᶜ : Set X) (χ - 1) := by
  obtain ⟨B, hB, haB, hB1, hB0⟩ := exists_disc_hasEulerChar_diff ha
  have hcover : ({a}ᶜ : Set X) ∪ B = univ :=
    eq_univ_of_forall fun x => (em (x = a)).symm.imp id fun hx : x = a => (hx ▸ haB : x ∈ B)
  have hI : HasEulerChar ↥(({a}ᶜ : Set X) ∩ B) 0 :=
    hB0.of_homeomorph (Homeomorph.setCongr (by rw [sdiff_eq, inter_comm]))
  obtain ⟨b, hb⟩ := h.exists_of_cover isOpen_compl_singleton hB hcover hI
  obtain rfl : χ = b + 1 - 0 := h.unique (hb.of_cover isOpen_compl_singleton hB hcover hB1 hI)
  simpa using hb

variable {g : ℕ}

/-- Every point of a surface of type `(g, 0)` has a chart into the plane. -/
theorem IsSurfaceOfType.mem_manifoldInterior (hX : IsSurfaceOfType g 0 X) (x : X) :
    x ∈ manifoldInterior 2 X := by
  by_contra hb
  exact hX.boundaryComponents.some.isEmpty.false (ConnectedComponents.mk ⟨_, hb⟩)

/-- A closed surface of genus `g` without finitely many points has Euler characteristic `2 - 2 g`
less their number. -/
theorem IsSurfaceOfType.hasEulerChar_compl (hX : IsSurfaceOfType g 0 X) (V : Finset X) :
    HasEulerChar ↥((V : Set X)ᶜ) (2 - 2 * g - V.card) := by
  classical
  have := hX.orientable.1.t2Space
  have := hX.compactSpace
  have := hX.connectedSpace
  have hint : manifoldInterior 2 X = univ := eq_univ_of_forall hX.mem_manifoldInterior
  choose e he using hX.mem_manifoldInterior
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  induction V using Finset.induction with
  | empty =>
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
    have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨x⟩ := hX.connectedSpace.toNonempty
    obtain ⟨f⟩ := hX.firstHomology x
    have h₁ : Module.rank ℤ (singularHomology 1 X) = (2 * g : ℕ) := by
      rw [rank_singularHomology_one f, Fintype.card_fin]
      rfl
    have := hX.connectedSpace
    obtain ⟨c, hc'⟩ :=
      hX.orientable.exists_isFundamentalClass (m := 1) (manifoldBoundary_eq_empty_iff.2 hint)
    have hc := hc'.bijective
    have h₂ : Module.rank ℤ (singularHomology 2 X) = (1 : ℕ) := by
      rw [← (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ c)
        (by convert hc using 1; ext k; exact int_smul_eq_zsmul _ k c)).rank_eq, Module.rank_self,
        Nat.cast_one]
    let r : ℕ → ℕ := fun n => match n with | 0 => 1 | 1 => 2 * g | 2 => 1 | _ + 3 => 0
    have h := hasEulerChar_of_ranks (X := X) (r := r) (N := 3) rfl (fun n => ?_) fun n hn => by
      obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
      rfl
    swap
    · match n with
      | 0 => exact h₁
      | 1 => exact h₂
      | n + 2 =>
        have := subsingleton_singularHomology_surface (X := X) (i := n + 2) (by omega)
        simp [r]
    refine (congrArg (HasEulerChar _) ?_).mp
      (h.of_homeomorph ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (by simp))))
    simp [r, alternatingRankSum, Finset.sum_range_succ]
    ring
  | @insert a V ha ih =>
    let U : TopologicalSpace.Opens X := ⟨(V : Set X)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩
    let a' : U := ⟨a, ha⟩
    have hemb : IsEmbedding fun v : ({a'}ᶜ : Set U) => ((v : U) : X) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hrange : range (fun v : ({a'}ᶜ : Set U) => ((v : U) : X)) =
        ((insert a V : Finset X) : Set X)ᶜ := by
      refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
      · rintro ⟨⟨⟨y, hy⟩, hya⟩, rfl⟩
        simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or]
        exact ⟨fun h => hya (Subtype.ext h), hy⟩
      · simp only [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or] at hy
        exact ⟨⟨⟨y, hy.2⟩, fun h => hy.1 (congrArg Subtype.val h)⟩, rfl⟩
    have hU : HasEulerChar U (2 - 2 * g - V.card) := ih
    refine (congrArg (HasEulerChar _) ?_).mp
      ((hU.compl_point (a := a') (manifoldInterior_eq_univ_of_chartedSpace.ge
        (mem_univ a'))).of_homeomorph (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)))
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ]
    ring

/-- A closed surface without a non-empty finite set is not compact, as soon as a point is left. -/
theorem IsSurfaceOfType.noncompactSpace_compl (hX : IsSurfaceOfType g 0 X) {V : Finset X}
    (hV : V.Nonempty) (x : ↥((V : Set X)ᶜ)) : NoncompactSpace ↥((V : Set X)ᶜ) := by
  have := hX.orientable.1.t2Space
  have := hX.connectedSpace
  refine ⟨fun hc => ?_⟩
  have hopen : IsOpen ((V : Set X)ᶜ) := V.finite_toSet.isClosed.isOpen_compl
  have hclosed : IsClosed ((V : Set X)ᶜ) := by
    have h := (hc.image continuous_subtype_val).isClosed
    rwa [image_univ, Subtype.range_coe] at h
  obtain ⟨a, ha⟩ := hV
  rcases isClopen_iff.1 (⟨hclosed, hopen⟩ : IsClopen ((V : Set X)ᶜ)) with h | h
  · exact eq_empty_iff_forall_notMem.1 h _ x.2
  · exact (h.ge (mem_univ a) : a ∈ ((V : Set X)ᶜ)) ha

/-- Without a non-empty finite set a closed surface of genus `g` has first homology of rank `2 g`
plus one less than the number of points removed. -/
theorem IsSurfaceOfType.rank_abelianizedFundamentalGroup_compl (hX : IsSurfaceOfType g 0 X)
    {V : Finset X} (hV : V.Nonempty) [PathConnectedSpace ↥((V : Set X)ᶜ)]
    (x : ↥((V : Set X)ᶜ)) :
    Module.rank ℤ (AbelianizedFundamentalGroup ↥((V : Set X)ᶜ) x) =
      (2 * g + V.card - 1 : ℕ) := by
  have := hX.orientable.1.t2Space
  have := hX.connectedSpace
  choose e he using hX.mem_manifoldInterior
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) X :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have hopen : IsOpen ((V : Set X)ᶜ) := V.finite_toSet.isClosed.isOpen_compl
  let U : TopologicalSpace.Opens X := ⟨(V : Set X)ᶜ, hopen⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) ↥((V : Set X)ᶜ) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) U)
  have := hX.noncompactSpace_compl hV x
  obtain ⟨r, hr, hχ⟩ := (hX.hasEulerChar_compl V).exists_rank_one fun i hi =>
    subsingleton_singularHomology_of_noncompact (m := 1) hi
  rw [← rank_singularHomology_one_eq_rank x, hr]
  have := hV.card_pos
  exact congrArg Nat.cast (by omega)

end Canon

end
