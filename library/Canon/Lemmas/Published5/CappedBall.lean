/-
A ball in a three-manifold, closed with a ball, is the three-sphere.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Published5.InjectiveChart
import Canon.Published5.RicciSurgery.Capped
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# A ball, closed with a ball

* `Published5.exists_isCapped_ball`: a ball in a three-manifold, closed with a ball, is the
  three-sphere.
-/

open scoped Manifold ContDiff
open Set Metric TopologicalSpace EuclideanGeometry

namespace Published5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The inversion in the unit sphere is a local diffeomorphism away from the centre. -/
theorem isLocalDiffeomorphAt_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inversion (0 : E) 1) x := by
  have h : MapsTo (inversion (0 : E) 1) {0}ᶜ {0}ᶜ := fun y hy h =>
    hy ((inversion_eq_center one_ne_zero).1 h)
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inversion (0 : E) 1) {0}ᶜ := contMDiffOn_iff_contDiffOn.2
    fun y hy => (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contDiffWithinAt
  exact ⟨⟨⟨inversion 0 1, inversion 0 1, {0}ᶜ, {0}ᶜ, h, h,
    fun y _ => inversion_inversion 0 one_ne_zero y, fun y _ => inversion_inversion 0 one_ne_zero y⟩,
    isOpen_compl_singleton, isOpen_compl_singleton, hs, hs⟩, hx, fun _ _ => rfl⟩

/-- A ball in a three-manifold, closed with a ball, is the three-sphere. -/
theorem exists_isCapped_ball (ι : Type*) [Unique ι] {ρ : ℝ} (hρ : 1 < ρ)
    {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hfρ : ball 0 ρ ⊆ f.target) {U : Opens M}
    (hU : (U : Set M) = interior (f.symm '' closedBall 0 1)) :
    ∃ (ψ : U → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (c : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (EuclideanSpace ℝ (Fin 3))),
      RicciSurgery.IsCapped ρ (fun _ : ι => e) ψ fun _ => c := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hn (y : EuclideanSpace ℝ (Fin 3)) : ‖inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 y‖ =
    ‖y‖⁻¹ := by
    simpa using dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) y 1
  have hii (y : EuclideanSpace ℝ (Fin 3)) : inversion 0 1 (inversion 0 1 y) = y :=
    inversion_inversion 0 one_ne_zero y
  -- the neck is the shell, turned inside out
  set W : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 ρ \ closedBall 0 ρ⁻¹ with hWd
  have hW (y : EuclideanSpace ℝ (Fin 3)) : y ∈ W ↔ ρ⁻¹ < ‖y‖ ∧ ‖y‖ < ρ := by
    rw [hWd, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, and_comm]
  have hW0 (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ W) : 0 < ‖y‖ :=
    (inv_pos.2 hρ0).trans ((hW y).1 hy).1
  have hWi (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ W) : inversion 0 1 y ∈ W := by
    obtain ⟨h1, h2⟩ := (hW y).1 hy
    rw [hW, hn]
    exact ⟨(inv_lt_inv₀ hρ0 (hW0 y hy)).2 h2, (inv_lt_comm₀ (hW0 y hy) hρ0).2 h1⟩
  have hWf (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ W) : y ∈ f.target :=
    hfρ (mem_ball_zero_iff.2 ((hW y).1 hy).2)
  obtain ⟨e, he, het, hes, hej, hej'⟩ := exists_chart_of_injOn (j := f.symm ∘ inversion 0 1)
    (isOpen_ball.sdiff isClosed_closedBall : IsOpen W) (fun y => by
      exact IsLocalDiffeomorphAt.comp _ _
        (isLocalDiffeomorphAt_inversion (norm_pos_iff.1 (hW0 y y.2)))
        (Manifold.isLocalDiffeomorphAt_chart_symm hf (hWf _ (hWi y y.2))))
    fun y hy z hz h => by
      have := f.symm.injOn (hWf _ (hWi y hy)) (hWf _ (hWi z hz)) h
      rw [← hii y, this, hii]
  obtain ⟨c, hc, hct, hcs, -, hcj⟩ := exists_chart_of_injOn (j := Manifold.sphereBall' (n := 3) v)
    (isOpen_ball (x := 0) (ε := ρ)) (fun y => Manifold.isLocalDiffeomorph_sphereBall' (n := 3) v y)
    (Manifold.injective_sphereBall' v).injOn
  have hb : closedBall 0 1 ⊆ f.target := (closedBall_subset_ball hρ).trans hfρ
  replace hU : (U : Set M) = f.symm '' ball 0 1 := by
    have himage : f.IsImage (f.symm '' closedBall 0 1) (closedBall 0 1) := fun y hy =>
      ⟨fun h => ⟨f y, h, f.left_inv hy⟩, fun ⟨z, hz, h⟩ => h ▸ (f.right_inv (hb hz)).symm ▸ hz⟩
    rw [hU, f.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hb),
      ← interior_closedBall _ one_ne_zero, himage.interior.preimage_eq, eq_comm, inter_eq_right]
    exact interior_subset.trans (image_subset_iff.2 fun z hz => f.map_target (hb hz))
  have hmem (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ f.target) : f.symm y ∈ U ↔ ‖y‖ < 1 := by
    rw [← SetLike.mem_coe, hU, ← mem_ball_zero_iff]
    exact ⟨fun ⟨z, hz, h⟩ => f.symm.injOn (hb (ball_subset_closedBall hz)) hy h ▸ hz,
      fun h => ⟨y, h, rfl⟩⟩
  have hUf (p : M) (hp : p ∈ U) : ∃ y ∈ f.target, ‖y‖ < 1 ∧ f.symm y = p := by
    rw [← SetLike.mem_coe, hU] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact ⟨y, hb (ball_subset_closedBall hy), mem_ball_zero_iff.1 hy, rfl⟩
  refine ⟨fun p => Manifold.sphereBall v (f p), e, c, hρ, fun _ => he, fun _ => het,
    fun i j h => absurd (Subsingleton.elim i j) h, fun _ x hx => ?_, ?_, fun p => ?_, fun p q hpq =>
      ?_, fun _ => hc,
    fun _ => hct, fun _ x hx => ?_, ?_⟩
  · rw [hes] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hej' y hy, Function.comp_apply, hmem _ (hWf _ (hWi y hy)), hn,
      inv_lt_one₀ (hW0 y hy)]
  · have hfr (x : M) (hx : x ∈ f.source) : x ∈ frontier (U : Set M) ↔ ‖f x‖ = 1 := by
      have himage : f.IsImage U (ball 0 1) := fun y hy => by
        rw [mem_ball_zero_iff, ← hmem _ (f.map_source hy), f.left_inv hy, SetLike.mem_coe]
      rw [← himage.frontier hx, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
    rw [iUnion_const, hes]
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have hcl : closure (U : Set M) ⊆ f.symm '' closedBall 0 1 := by
        refine closure_minimal (hU.subset.trans (image_mono ball_subset_closedBall)) ?_
        exact ((isCompact_closedBall _ _).image_of_continuousOn
          (f.continuousOn_symm.mono hb)).isClosed
      obtain ⟨y, hy, rfl⟩ := hcl (frontier_subset_closure hx)
      have h1 := (hfr _ (f.map_target (hb hy))).1 hx
      rw [f.right_inv (hb hy)] at h1
      have hyW : y ∈ W := (hW y).2 (h1 ▸ ⟨inv_lt_one_of_one_lt₀ hρ, hρ⟩)
      have hyi : inversion 0 1 y = y := inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 h1)
      have hjy : (f.symm ∘ inversion 0 1) y = f.symm y := congrArg f.symm hyi
      refine ⟨⟨y, hyW, hjy⟩, ?_⟩
      rw [mem_preimage, ← hjy, hej' y hyW, mem_sphere_zero_iff_norm, h1]
    · rintro _ ⟨⟨y, hy, rfl⟩, h1⟩
      rw [mem_preimage, hej' y hy, mem_sphere_zero_iff_norm] at h1
      have hyf := hWf _ (hWi y hy)
      rw [Function.comp_apply, hfr _ (f.map_target hyf), f.right_inv hyf, hn, h1, inv_one]
  · obtain ⟨y, hy, -, hyp⟩ := hUf p p.2
    have hfp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (p : M) :=
      (Manifold.partialDiffeomorphOfChartSymm f hf).symm.isLocalDiffeomorphAt _ _ _
        (hyp ▸ f.map_target hy)
    exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val U p) hfp)
        (Manifold.isLocalDiffeomorph_sphereBall (n := 3) v _)
  · obtain ⟨y, hy, -, hyp⟩ := hUf p p.2
    obtain ⟨z, hz, -, hzq⟩ := hUf q q.2
    have := Manifold.injective_sphereBall v hpq
    refine Subtype.ext ?_
    rw [← hyp, ← hzq, f.right_inv hy, f.right_inv hz] at this
    rw [← hyp, ← hzq, this]
  · rw [hes] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyf := hWf _ (hWi y hy)
    have h0 : inversion 0 1 y ≠ 0 := norm_pos_iff.1 (hW0 _ (hWi y hy))
    have hψ : Manifold.sphereBall v (f x) = Manifold.sphereBall' v y := by
      rw [← hyx, Function.comp_apply, f.right_inv hyf,
        Manifold.sphereBall_eq_sphereBall'_inversion v h0, hii]
    have hyρ : y ∈ ball 0 ρ := mem_ball_zero_iff.2 ((hW y).1 hy).2
    rw [hψ, hcj y hyρ, hcs, ← hyx, hej' y hy]
    exact ⟨⟨y, hyρ, rfl⟩, rfl⟩
  · have hb1 : closedBall 0 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := closedBall_subset_ball hρ
    rw [iUnion_const, hcs]
    refine Subset.antisymm (fun q hq => ?_) ?_
    · suffices h : ∃ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Manifold.sphereBall' v
        y = q by
        obtain ⟨y, hy, rfl⟩ := h
        exact ⟨⟨y, hb1 hy, rfl⟩, by rwa [mem_preimage, hcj y (hb1 hy)]⟩
      rcases eq_or_ne q v with rfl | hqv
      · exact ⟨0, mem_closedBall_self zero_le_one, Manifold.sphereBall'_zero q⟩
      · obtain ⟨z, rfl⟩ := (Manifold.range_sphereBall (n := 3) v).ge hqv
        have hz : 1 ≤ ‖z‖ := by
          by_contra! hz
          have hzf := hb (mem_closedBall_zero_iff.2 hz.le)
          exact hq ⟨⟨f.symm z, (hmem z hzf).2 hz⟩, congrArg _ (f.right_inv hzf)⟩
        refine ⟨inversion 0 1 z, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, hn]
          exact inv_le_one_of_one_le₀ hz
        · exact (Manifold.sphereBall_eq_sphereBall'_inversion v
            (norm_pos_iff.1 (one_pos.trans_le hz))).symm
    · rintro _ ⟨⟨y, hy, rfl⟩, h1⟩ ⟨p, hp⟩
      rw [mem_preimage, hcj y hy, mem_closedBall_zero_iff] at h1
      obtain ⟨z, hz, hz1, hzp⟩ := hUf p p.2
      have hp' : Manifold.sphereBall v z = Manifold.sphereBall' v y :=
        (congrArg _ ((f.right_inv hz).symm.trans (congrArg f hzp))).trans hp
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [Manifold.sphereBall'_zero] at hp'
        exact (Manifold.range_sphereBall (n := 3) v).subset ⟨z, rfl⟩ hp'
      · rw [← hii y, ← Manifold.sphereBall_eq_sphereBall'_inversion v
          ((inversion_eq_center one_ne_zero).not.2 hy0)] at hp'
        rw [Manifold.injective_sphereBall v hp', hn] at hz1
        exact ((one_le_inv₀ (norm_pos_iff.2 hy0)).2 h1).not_gt hz1

end Published5
