import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Knot.CompanionTorus.LoopDisc
import Canon.Lemmas.Port.Manifold.Circle.Power
import Canon.Lemmas.Port.Manifold.Irreducible
import Canon.Lemmas.Port.Manifold.ConvexBody
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocalAtTarget
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Topology.SingularHomology.Sphere

/-!
# Spheres in a surgery that meet the new core in one point or in none

Let `ψ` carry the complement of a knot in the 3-sphere onto the complement of the core of a new
solid torus, the longitude becoming the meridian. A tame sphere that misses the new core bounds a
ball, on the side away from the knot. A sphere that meets the new solid torus in one meridian disc
makes the longitude null-homotopic in the exterior, so the knot is an unknot.

## Main results

* `Port.exists_ball_disjoint`: the ball of a sphere in the 3-sphere away from a connected set;
* `Port.boundsBall_of_disjoint_newCore`
* `Port.isUnknotInSphere_of_meridianDisc`
-/

noncomputable section

open Set Metric Topology

namespace Port

/-- A compact two-sided surface has collars inside each of its neighbourhoods. -/
theorem IsTwoSided.exists_collar_subset {M : Type*} [TopologicalSpace M] {S U : Set M}
    (h : IsTwoSided S) (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, ⟨0, by simp⟩) = x) ∧
      range c ⊆ U := by
  obtain ⟨b, hb, hb₀⟩ := h
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))) (hU.preimage hb.continuous)
    (fun q hq => by
      rw [mem_preimage, show q = (q.1, ⟨0, by simp⟩) from Prod.ext rfl hq.2, hb₀]
      exact hSU q.1.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (h0 rfl)
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  let m : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t => ⟨δ * t, by
    constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hm : IsOpenEmbedding m :=
    IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
      ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  refine ⟨b ∘ Prod.map id m, hb.comp (IsOpenEmbedding.id.prodMap hm), fun x => ?_, ?_⟩
  · show b (x, m ⟨0, by simp⟩) = x
    rw [show m ⟨0, by simp⟩ = ⟨0, by simp⟩ from Subtype.ext (mul_zero δ), hb₀]
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    refine huv (mk_mem_prod (hu (mem_univ x)) (hball ?_))
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |δ * (t : ℝ) - 0| < ε
    rw [sub_zero, abs_mul, abs_of_pos hδ]
    nlinarith [abs_lt.2 t.2, abs_nonneg (t : ℝ)]

/-- A tame sphere in the 3-sphere bounds a ball that avoids a given connected set off it. -/
theorem exists_ball_disjoint {S K : Set SphereThree}
    (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hS : IsTwoSided S)
    (hK : IsPreconnected K) (hne : K.Nonempty) (hd : Disjoint S K) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → SphereThree, IsEmbedding f ∧
      f '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} = S ∧ Disjoint (range f) K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨p, hp⟩ := hne
  have : CompactSpace S := g.symm.compactSpace
  obtain ⟨c, hc, hc₀, hcp⟩ := hS.exists_collar_subset (isCompact_iff_compactSpace.2 ‹_›)
    isOpen_compl_singleton (fun x hx => fun e : x = p => disjoint_left.1 hd hx (e ▸ hp))
  let e := stereographic' 3 p
  have hes : e.source = {p}ᶜ := stereographic'_source p
  have het : e.target = univ := stereographic'_target p
  have hcs : ∀ q, c q ∈ e.source := fun q => hes.symm.subset (hcp (mem_range_self q))
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun q => e (c (g.symm q.1, q.2))
  have hd' : IsOpenEmbedding d := by
    have h := hc.comp (g.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
    refine .of_continuous_injective_isOpenMap
      (e.continuousOn.comp_continuous h.continuous fun q => hcs _)
      (fun q q' hqq => h.injective (e.injOn (hcs _) (hcs _) hqq)) fun V hV => ?_
    show IsOpen ((e ∘ (c ∘ g.symm.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1)))) '' V)
    rw [image_comp]
    exact e.isOpen_image_of_subset_source (h.isOpenMap V hV)
      (image_subset_iff.2 fun q _ => hcs _)
  obtain ⟨B, hBc, hfr, -, -, -, φ, hφ⟩ :=
    exists_ball_of_collar one_lt_rank_euclideanSpace_three hd'
  have hmem : ∀ v, e.symm v ∈ e.source := fun v => e.map_target (het.symm ▸ mem_univ v)
  have hfrS : e.symm '' frontier B = S := by
    rw [hfr, ← range_comp]
    refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun x hx => ⟨g ⟨x, hx⟩, ?_⟩
    · show e.symm (e (c (g.symm u, _))) ∈ S
      rw [e.left_inv (hcs _), hc₀]
      exact (g.symm u).2
    · show e.symm (e (c (g.symm (g ⟨x, hx⟩), _))) = x
      rw [e.left_inv (hcs _), g.symm_apply_apply, hc₀]
  -- the inside of the ball and the rest separate the connected set
  have hsym : IsOpenEmbedding e.symm :=
    e.symm.isOpenEmbedding (by rw [e.symm_source, het])
  have hBK : IsClosed (e.symm '' B) := (hBc.image hsym.continuous).isClosed
  have hsub : K ⊆ (e.symm '' B)ᶜ := by
    refine (hK.subset_or_subset hBK.isOpen_compl (hsym.isOpenMap _ isOpen_interior)
      (disjoint_compl_left.mono_right (image_mono interior_subset)) fun x hx => ?_).resolve_right
        fun h => ?_
    · by_cases hxB : x ∈ e.symm '' B
      · obtain ⟨v, hv, rfl⟩ := hxB
        refine Or.inr ⟨v, by_contra fun hvi => ?_, rfl⟩
        exact disjoint_left.1 hd (hfrS.subset ⟨v, ⟨subset_closure hv, hvi⟩, rfl⟩) hx
      · exact Or.inl hxB
    · obtain ⟨v, -, hv⟩ := h hp
      exact hes.subset (hmem v) hv
  have hinj : InjOn e.symm B := hsym.injective.injOn
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  refine ⟨fun v => e.symm (φ.symm v : B), (hsym.isEmbedding.comp IsEmbedding.subtypeVal).comp
    φ.symm.isEmbedding, ?_, disjoint_left.2 ?_⟩
  · rw [← hfrS]
    refine subset_antisymm (image_subset_iff.2 fun v hv => ⟨_, (hφ _).1 ?_, rfl⟩) ?_
    · rwa [φ.apply_symm_apply]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨φ ⟨x, hBc.isClosed.frontier_subset hx⟩, (hφ _).2 hx, by simp⟩
  · rintro _ ⟨v, rfl⟩ hK'
    exact hsub hK' ⟨_, (φ.symm v).2, rfl⟩

end Port
