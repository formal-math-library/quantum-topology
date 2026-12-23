/-
Homologous fields of a sutured manifold as homotopic fields outside a ball.
-/
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Sutured.Spinc.PunctureMove
import Canon.Lemmas.Sutured.Spinc.RelBoundary

/-!
# The boundary values and the excised ball

At every boundary point off the tori the allowed vectors exist and are not zero.  On a connected
sutured manifold two fields with equal boundary values are homologous exactly when, outside some
open ball of a chart in the interior, they are joined through fields without zeros that keep
these values.

## Main results

* `Sutured.SuturedManifold.exists_isBoundaryVector`: some vector is allowed at each point.
* `Sutured.SuturedManifold.IsBoundaryVector.ne_zero`: allowed vectors on the boundary off the
  tori are not zero.
* `Sutured.SuturedManifold.spinc_mk_eq_iff_exists_ball`: equality of classes outside a ball.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {u v : ∀ x : M, TangentSpace (𝓡∂ 3) x}

/-- The velocity in `t` of a collar is not zero. -/
theorem collar_velocity_ne_zero (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ) ≠ 0 := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (M := M)
    (γ.collar_subset i (mem_range_self (z, t)))
  obtain ⟨b, hb, -⟩ := γ.positive i z t ν hν
  intro h
  have := hb (Fin.cast finrank_euclideanSpace_fin.symm 2)
  exact b.ne_zero _ (this.trans (by simpa using h))

/-- At a boundary point outside the tori a vector with the boundary condition is not zero. -/
theorem IsBoundaryVector.ne_zero {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) (hxt : x ∉ γ.tori)
    {a : TangentSpace (𝓡∂ 3) x} (ha : γ.IsBoundaryVector x a) : a ≠ 0 := by
  by_cases hA : x ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
    obtain ⟨c, hc, hca⟩ := ha.2.2 i z t ht rfl
    rw [show a = _ from hca]
    exact smul_ne_zero hc.ne' (collar_velocity_ne_zero i z t)
  · rw [γ.boundary_eq] at hx
    rcases hx with ((h | h) | h) | h
    · exact ne_zero_of_outward (ha.1 ⟨h, hA⟩)
    · exact neg_ne_zero.1 (ne_zero_of_outward (ha.2.1 ⟨h, hA⟩))
    · exact absurd h hxt
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact absurd (show γ.collar i p ∈ γ.annuli from
        mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩) hA

/-- At every point some vector satisfies the boundary condition. -/
theorem exists_isBoundaryVector (x : M) :
    ∃ a : TangentSpace (𝓡∂ 3) x, γ.IsBoundaryVector x a := by
  by_cases hA : x ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ),
      fun h => absurd hA h.2, fun h => absurd hA h.2, fun j z' t' _ he => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding j).injective he)
      exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
    · have hd : Disjoint (range (γ.collar j)) (range (γ.collar i)) := γ.collar_disjoint hji
      exact absurd he fun he => disjoint_left.1 hd (mem_range_self (z', t'))
        (he ▸ mem_range_self (z, t))
  · have hno : ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
        γ.collar i (z, t) ≠ x :=
      fun i z t ht he => hA (mem_iUnion.2 ⟨i, (z, t), ht, he⟩)
    by_cases hp : x ∈ γ.rPlus
    · obtain ⟨a, ha⟩ := Manifold.exists_isOutwardPointing (M := M) (p := x)
        (show x ∈ (𝓡∂ 3).boundary M by rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inl hp)))
      exact ⟨a, fun _ => ha, fun h => absurd h.1 (disjoint_left.1 γ.disjoint_rPlus_rMinus hp),
        fun i z t ht he => absurd he (hno i z t ht)⟩
    by_cases hm : x ∈ γ.rMinus
    · obtain ⟨a, ha⟩ := Manifold.exists_isOutwardPointing (M := M) (p := x)
        (show x ∈ (𝓡∂ 3).boundary M by rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inr hm)))
      exact ⟨-a, fun h => absurd h.1 hp, fun _ => by rwa [neg_neg],
        fun i z t ht he => absurd he (hno i z t ht)⟩
    exact ⟨0, fun h => absurd h.1 hp, fun h => absurd h.1 hm,
      fun i z t ht he => absurd he (hno i z t ht)⟩

/-- Compatible fields whose segment has no zero are homologous. -/
theorem areHomologousFields_of_segment_ne_zero (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (1 - t) • u y + t • v y ≠ 0) : γ.AreHomologousFields u v :=
  fun _ _ => ⟨fun t y => (1 - t) • u y + t • v y,
    (Manifold.continuous_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (σ := fun p : ℝ × M => u p.2) (τ := fun p : ℝ × M => v p.2) (hu.1.comp continuous_snd)
      (hv.1.comp continuous_snd) (continuous_const.sub continuous_fst) continuous_fst).continuousOn,
    fun t ht y _ => ⟨h t ht y, (hu.2.2.1 y).segment (hv.2.2.1 y) ht⟩,
    fun y _ => ⟨by module, by module⟩⟩

/-- The set `B` is an open ball of a chart whose closure lies in the target of the chart and in
the interior of the half-space. -/
def IsOpenChartBall (B : Set M) : Prop :=
  ∃ (b : M) (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧
    closedBall p r ⊆ (extChartAt (𝓡∂ 3) b).target ∩ interior (range (𝓡∂ 3)) ∧
      B = (extChartAt (𝓡∂ 3) b).symm '' ball p r

omit [CompactSpace M] [T2Space M] in
/-- Points of a chart's target inside the half-space come from interior points. -/
theorem symm_mem_interior {b : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡∂ 3) b).target ∩ interior (range (𝓡∂ 3))) :
    (extChartAt (𝓡∂ 3) b).symm z ∈ (𝓡∂ 3).interior M := by
  set c := extChartAt (𝓡∂ 3) b with hc
  have hs : c.symm z ∈ c.source := c.map_target hz.1
  rw [hc, extChartAt_source] at hs
  refine (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ b) hs).2 ?_
  show c (c.symm z) ∈ interior c.target
  rw [c.right_inv hz.1, mem_interior_iff_mem_nhds]
  have hm := extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ 3) hz.1
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hz.2)] at hm

/-- The form of the source: on a connected manifold two fields with the same boundary values are
homologous exactly when they are homotopic, without zeros and with fixed boundary values, outside
an open ball in the interior. -/
theorem spinc_mk_eq_iff_exists_ball [ConnectedSpace M] (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) (huv : ∀ y ∈ (𝓡∂ 3).boundary M, u y = v y) :
    Spinc.mk γ u hu = Spinc.mk γ v hv ↔
      ∃ B : Set M, IsOpenChartBall B ∧ ∃ G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
        ContinuousOn (fun p : ℝ × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
          (Icc 0 1 ×ˢ Bᶜ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Bᶜ, G t y ≠ 0) ∧
        (∀ y ∈ Bᶜ, G 0 y = u y ∧ G 1 y = v y) ∧
        ∀ t, ∀ y ∈ (𝓡∂ 3).boundary M, G t y = u y := by
  have hC : ∀ x : M, connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ
  rw [Spinc.mk_eq_mk_iff hu hv]
  constructor
  · intro h
    obtain ⟨z⟩ := (inferInstance : Nonempty M)
    obtain ⟨a, -, hai⟩ :=
      ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty univ isOpen_univ ⟨z, mem_univ z⟩
    set c := extChartAt (𝓡∂ 3) a with hc
    have hai' : c a ∈ interior (range (𝓡∂ 3)) :=
      ModelWithCorners.isInteriorPoint_iff.1 hai |> interior_mono (extChartAt_target_subset_range a)
    obtain ⟨r, hr, hrs⟩ : ∃ r > 0, closedBall (c a) r ⊆ c.target ∩ interior (range (𝓡∂ 3)) :=
      Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (by
        have hm := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) a
        rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hai')] at hm)
        (isOpen_interior.mem_nhds hai'))
    obtain ⟨F, hF, hF0, hF01, hFb⟩ :=
      h.exists_homotopy_fixed_boundary hu.2.2.2 hu hv huv hai
    have hB : ∀ y ∈ (c.symm '' ball (c a) r)ᶜ, y ∈ connectedComponent a \ {a} := fun y hy =>
      ⟨hC a ▸ mem_univ y, fun e => hy ⟨c a, mem_ball_self hr, by
        rw [c.left_inv (mem_extChartAt_source a)]; exact (mem_singleton_iff.1 e).symm⟩⟩
    refine ⟨_, ⟨a, c a, r, hr, hrs, rfl⟩, fun t => F (projIcc (0 : ℝ) 1 zero_le_one t), ?_,
      fun t ht y hy => ?_, fun y hy => ?_, fun t y hy => ?_⟩
    · exact hF.comp (f := fun p : ℝ × M => ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ), p.2))
        ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
          continuous_snd).continuousOn fun p hp => ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1).2, hB _ hp.2⟩
    · exact (hF0 _ (projIcc (0 : ℝ) 1 zero_le_one t).2 y (hB y hy)).1
    · simpa using hF01 y (hB y hy)
    · exact hFb _ (projIcc (0 : ℝ) 1 zero_le_one t).2 y
        ⟨hC a ▸ mem_univ y, fun e => disjoint_left.1
          ((𝓡∂ 3).disjoint_interior_boundary (M := M)) hai (mem_singleton_iff.1 e ▸ hy)⟩ hy
  · rintro ⟨_, ⟨b, p, r, hr, hball, rfl⟩, G, hG, hG0, hG01, hGb⟩
    refine areHomologousFields_of_homotopy_off_point hu hv fun x =>
      ⟨_, symm_mem_interior (hball (mem_closedBall_self hr.le)), hC x ▸ mem_univ _,
        exists_homotopy_off_center hu hv hr hball
          ⟨G, hG.mono (prod_mono subset_rfl fun y hy => hy.2),
            fun t ht y hy => ⟨hG0 t ht y hy.2, ?_⟩, fun y hy => hG01 y hy.2⟩⟩
    by_cases hyb : y ∈ (𝓡∂ 3).boundary M
    · rw [hGb t y hyb]; exact hu.2.2.1 y
    · refine isBoundaryVector_of_isInteriorPoint ?_ _
      rw [← (𝓡∂ 3).compl_boundary]
      exact hyb

end Sutured.SuturedManifold
