/-
A surface with one boundary circle is homotopy equivalent to its planar points.
-/
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PlanarLoops
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# The planar points of a surface with one boundary circle

Pushing a collar of the boundary circle inwards is a homotopy of the surface under which planar
points stay planar.  So the inclusion of the planar points is a homotopy equivalence, and in
particular bijective on fundamental groups.

## Main results

* `Surface.exists_collarPush_planar`: the push.
* `Surface.IsOfType.bijective_map_isPlanarAt`: the inclusion of the planar points is bijective on
  fundamental groups.
-/

open Topology Set Metric

namespace Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The collar push of a disc: a homotopy of the complement of the open disc from the identity to
a map off the closed disc, under which the points off the closed disc stay off it. -/
theorem exists_collarPush_planar {D : EuclideanSpace ℝ (Fin 2) → M} (hD : IsOpenEmbedding D) :
    ∃ G : C(unitInterval × ↥(D '' ball 0 1)ᶜ, ↥(D '' ball 0 1)ᶜ), (∀ y, G (0, y) = y) ∧
      (∀ y, (G (1, y) : M) ∉ D '' closedBall 0 1) ∧
      ∀ t (y : ↥(D '' ball 0 1)ᶜ), (y : M) ∉ D '' closedBall 0 1 →
        (G (t, y) : M) ∉ D '' closedBall 0 1 := by
  have hD' : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) D) :=
    IsOpenEmbedding.id.prodMap hD
  set F : unitInterval × EuclideanSpace ℝ (Fin 2) → unitInterval × EuclideanSpace ℝ (Fin 2) :=
    fun p => (p.1, RadialCollapse.collarPush 1 p.1 p.2)
  have hFc : Continuous F :=
    continuous_fst.prodMk ((RadialCollapse.continuous_collarPush 1).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hFK : ∀ p,
      p ∉ (univ : Set unitInterval) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1) →
      F p = p := by
    intro p hp
    have hp2 : (1 : ℝ) + 1 ≤ ‖p.2‖ := by
      have : ¬ ‖p.2‖ ≤ 1 + 1 := by simpa using hp
      linarith
    exact Prod.ext rfl (RadialCollapse.collarPush_of_le _ hp2)
  have hcont : Continuous (RadialCollapse.transport hD' F) := by
    have h := RadialCollapse.continuousOn_transport hD' isOpen_univ
      (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1)))
      hFc.continuousOn hFK
    rwa [compl_univ, image_empty, compl_empty, continuousOn_univ] at h
  set g : unitInterval × M → M := fun p => (RadialCollapse.transport hD' F p).2
  have hg1 : ∀ (t : unitInterval) x, g (t, D x) = D (RadialCollapse.collarPush 1 t x) :=
    fun t x => congrArg Prod.snd (RadialCollapse.transport_apply hD' F (t, x))
  have hg2 : ∀ (t : unitInterval) (y : M), y ∉ range D → g (t, y) = y := by
    intro t y hy
    have h : (t, y) ∉ range (Prod.map (id : unitInterval → unitInterval) D) := by
      rintro ⟨q, hq⟩
      exact hy ⟨q.2, congrArg Prod.snd hq⟩
    exact congrArg Prod.snd (RadialCollapse.transport_of_notMem hD' F h)
  have hball : ∀ (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ},
      D x ∈ D '' ball 0 r ↔ ‖x‖ < r := fun x r => by
    rw [hD.injective.mem_set_image, mem_ball_zero_iff]
  have hcball : ∀ (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ},
      D x ∈ D '' closedBall 0 r ↔ ‖x‖ ≤ r := fun x r => by
    rw [hD.injective.mem_set_image, mem_closedBall_zero_iff]
  have hle : ∀ (t : unitInterval) (x : EuclideanSpace ℝ (Fin 2)), 1 ≤ ‖x‖ →
      ‖x‖ ≤ ‖RadialCollapse.collarPush 1 t x‖ := fun t x hx => by
    rw [RadialCollapse.norm_collarPush 1 t.2.1 hx]
    exact le_add_of_nonneg_right (mul_nonneg t.2.1 (div_nonneg (le_max_left _ _) zero_le_two))
  have hmem : ∀ (t : unitInterval) (y : ↥(D '' ball 0 1)ᶜ), g (t, y) ∈ (D '' ball 0 1)ᶜ := by
    rintro t ⟨y, hy⟩
    by_cases hyD : y ∈ range D
    · obtain ⟨x, rfl⟩ := hyD
      have hx : 1 ≤ ‖x‖ := not_lt.1 (mt (hball x).2 hy)
      show g (t, D x) ∈ (D '' ball 0 1)ᶜ
      rw [hg1, mem_compl_iff, hball, not_lt]
      exact hx.trans (hle t x hx)
    · rw [hg2 t y hyD]
      exact hy
  refine ⟨⟨fun p => ⟨g (p.1, p.2), hmem p.1 p.2⟩, ((continuous_snd.comp hcont).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    fun y => Subtype.ext ?_, fun y => ?_, fun t y hy => ?_⟩
  · show g (0, (y : M)) = y
    by_cases hyD : (y : M) ∈ range D
    · obtain ⟨x, hx⟩ := hyD
      rw [← hx, hg1, Set.Icc.coe_zero, RadialCollapse.collarPush_zero]
    · exact hg2 0 y hyD
  · show g (1, (y : M)) ∉ D '' closedBall 0 1
    by_cases hyD : (y : M) ∈ range D
    · obtain ⟨x, hx⟩ := hyD
      have h1 : 1 ≤ ‖x‖ := not_lt.1 (mt (hball x).2 (hx ▸ y.2))
      rw [← hx, hg1, hcball, Set.Icc.coe_one, RadialCollapse.norm_collarPush 1 zero_le_one h1]
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]
        norm_num
      · have h2 : (0 : ℝ) ≤ max 0 (1 + 1 - ‖x‖) / 2 :=
          div_nonneg (le_max_left _ _) zero_le_two
        linarith
    · rw [hg2 1 y hyD]
      exact fun h => hyD (image_subset_range _ _ h)
  · show g (t, (y : M)) ∉ D '' closedBall 0 1
    by_cases hyD : (y : M) ∈ range D
    · obtain ⟨x, hx⟩ := hyD
      have h1 : 1 < ‖x‖ := not_le.1 (mt (hcball x).2 (hx ▸ hy))
      rw [← hx, hg1, hcball, not_le]
      exact h1.trans_le (hle t x h1.le)
    · rw [hg2 t y hyD]
      exact hy

/-- The inclusion of the planar points of a surface of type `(g, 1, 0)` is bijective on
fundamental groups. -/
theorem IsOfType.bijective_map_isPlanarAt {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 1 0) (x : {x : S // IsPlanarAt x}) :
    Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C({x : S // IsPlanarAt x}, S)) x) := by
  obtain ⟨D, P, hD, -, -, hcard, ⟨e⟩⟩ := h
  have hP : P = ∅ := Finset.card_eq_zero.1 hcard
  subst hP
  have hone : ∀ A : Fin 1 → Set (standard g), ⋃ j, A j = A 0 := fun A => by
    ext y
    simp [Fin.exists_fin_one]
  have hset : ((⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = (D 0 '' ball 0 1)ᶜ := by
    rw [Finset.coe_empty, union_empty]
    exact congrArg compl (hone _)
  let e' : S ≃ₜ ↥(D 0 '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
    e.trans (Homeomorph.setCongr hset)
  have hM : ∀ z : standard g, IsPlanarAt z := StandardModel.exists_chart g
  have hplanar : ∀ y : ↥(D 0 '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ,
      IsPlanarAt y ↔ (y : standard g) ∉ D 0 '' closedBall 0 1 := by
    intro y
    have h1 := not_isPlanarAt_compl_discs_iff D ((∅ : Finset (standard g)) : Set (standard g))
      hM (fun j => (hD j).continuous)
      (Finset.finite_toSet ∅) ((Homeomorph.setCongr hset).symm y)
    rw [isPlanarAt_homeomorph_iff (Homeomorph.setCongr hset).symm, hone] at h1
    rw [← ball_union_sphere, image_union, mem_union, not_or]
    exact ⟨fun hpl => ⟨y.2, fun hs => h1.2 hs hpl⟩, fun hn => not_not.1 (mt h1.1 hn.2)⟩
  obtain ⟨G, hG0, hG1, hGt⟩ := exists_collarPush_planar (hD 0)
  have hst : ∀ t (y : S), IsPlanarAt y → IsPlanarAt (e'.symm (G (t, e' y))) := fun t y hy =>
    (isPlanarAt_homeomorph_iff e'.symm).2
      ((hplanar _).2 (hGt t (e' y) ((hplanar _).1 ((isPlanarAt_homeomorph_iff e').2 hy))))
  let incl : C({x : S // IsPlanarAt x}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(S, {x : S // IsPlanarAt x}) := ⟨fun y => ⟨e'.symm (G (1, e' y)),
    (isPlanarAt_homeomorph_iff e'.symm).2 ((hplanar _).2 (hG1 _))⟩, by fun_prop⟩
  have h1 : (ContinuousMap.id S).Homotopic (incl.comp r) :=
    ⟨{ toFun := fun p => e'.symm (G (p.1, e' p.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun y => by simp [hG0]
       map_one_left := fun y => rfl }⟩
  have h2 : (ContinuousMap.id {x : S // IsPlanarAt x}).Homotopic (r.comp incl) :=
    ⟨{ toFun := fun p => ⟨e'.symm (G (p.1, e' p.2)), hst p.1 p.2 p.2.2⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun y => Subtype.ext (by simp [hG0])
       map_one_left := fun y => rfl }⟩
  exact FundamentalGroup.map_bijective_of_homotopyEquiv ⟨incl, r, h2.symm, h1.symm⟩ x

end Surface
