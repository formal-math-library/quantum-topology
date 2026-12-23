import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Mathlib.Topology.UnitInterval

/-!
# Pushing a 3-manifold into its interior along a surface

A compact 3-manifold with boundary is moved into its interior by a homotopy of the identity that
keeps a given smooth two-sided surface in itself and the interior in itself: in finitely many
charts, flat on the surface, points move up the first coordinate.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_interiorPush`: the homotopy.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A homotopy of the identity that keeps `S` in itself and moves points only into the interior. -/
structure IsSurfacePush (S : Set M) (F : C(I × M, M)) : Prop where
  apply_zero : ∀ x, F (0, x) = x
  mapsTo : ∀ u, ∀ x ∈ S, F (u, x) ∈ S
  eq_or_mem : ∀ u x, F (u, x) = x ∨ F (u, x) ∈ (𝓡∂ 3).interior M

namespace IsSurfacePush

variable {S : Set M} {F G : C(I × M, M)}

/-- The interior stays in itself. -/
theorem mem_interior (hF : IsSurfacePush S F) (u : I) {x : M} (hx : x ∈ (𝓡∂ 3).interior M) :
    F (u, x) ∈ (𝓡∂ 3).interior M :=
  (hF.eq_or_mem u x).elim (fun h => by rwa [h]) id

/-- One push after another. -/
theorem comp (hF : IsSurfacePush S F) (hG : IsSurfacePush S G) :
    IsSurfacePush S (G.comp (ContinuousMap.fst.prodMk F)) where
  apply_zero x := by simp [hF.apply_zero, hG.apply_zero]
  mapsTo u x hx := hG.mapsTo u _ (hF.mapsTo u x hx)
  eq_or_mem u x := by
    show G (u, F (u, x)) = x ∨ G (u, F (u, x)) ∈ _
    rcases hF.eq_or_mem u x with h | h
    · rw [h]
      exact hG.eq_or_mem u x
    · exact Or.inr (hG.mem_interior u h)

end IsSurfacePush

/-- In a chart in which `S` does not depend on the first coordinate a push sends a neighbourhood
into the interior. -/
theorem exists_surfacePush_nhds [T2Space M] {S : Set M}
    (φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) {p : M} (hp : p ∈ φ.source)
    (hinv : ∀ z ∈ φ.source, ∀ w ∈ φ.source, (φ w).val 2 = (φ z).val 2 → z ∈ S → w ∈ S) :
    ∃ N ∈ 𝓝 p, ∃ F, IsSurfacePush S F ∧ ∀ x ∈ N, F (1, x) ∈ (𝓡∂ 3).interior M := by
  classical
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 φ.open_target
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    (hO.mem_nhds ((Set.ext_iff.1 hOt (φ p)).2 (φ.map_source hp)))
  set r := R / 2 with hr
  have hr0 : 0 < r := half_pos hR
  have htgt : ∀ q : EuclideanHalfSpace 3, dist q.val (φ p).val ≤ r → q ∈ φ.target := fun q hq =>
    (Set.ext_iff.1 hOt q).1 (hball (mem_ball.2 (hq.trans_lt (half_lt_self hR))))
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => max 0 (r - dist q (φ p).val) / 2
  have hχ : Continuous χ := by fun_prop
  have hχ0 : ∀ q, 0 ≤ χ q := fun q => by positivity
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let G : I × EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun q =>
    ⟨q.2.val + ((q.1 : ℝ) * χ q.2.val) • e₀, by
      simpa [e₀] using add_nonneg q.2.2 (mul_nonneg q.1.2.1 (hχ0 _))⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hG0 : ∀ u q, χ q.val = 0 → G (u, q) = q := fun u q h => Subtype.ext (by simp [G, h])
  have hGt : ∀ u, ∀ q ∈ φ.target, G (u, q) ∈ φ.target := fun u q hq => by
    rcases (hχ0 q.val).eq_or_lt with h | h
    · rwa [hG0 u q h.symm]
    · refine htgt _ ((dist_triangle _ q.val _).trans ?_)
      have hd : dist (G (u, q)).val q.val = u * χ q.val := by
        simp [G, e₀, dist_eq_norm, norm_smul, abs_of_nonneg u.2.1, abs_of_nonneg (hχ0 _)]
      have hlt : 0 < r - dist q.val (φ p).val := by
        by_contra hc
        simp [χ, max_eq_left (not_lt.1 hc)] at h
      have hval : χ q.val = (r - dist q.val (φ p).val) / 2 := by
        simp [χ, max_eq_right hlt.le]
      rw [hd, hval]
      nlinarith [u.2.2]
  set f : I × M → M := fun q => if q.2 ∈ φ.source then φ.symm (G (q.1, φ q.2)) else q.2
  set K : Set M := φ.symm '' (Subtype.val ⁻¹' closedBall (φ p).val r)
  have hKt : Subtype.val ⁻¹' closedBall (φ p).val r ⊆ φ.target := fun q hq => htgt q hq
  have hKc : IsClosed K :=
    (((isClosed_Ici.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).isClosedEmbedding_subtypeVal
        |>.isCompact_preimage (isCompact_closedBall _ _)).image_of_continuousOn
      (φ.continuousOn_symm.mono hKt)).isClosed
  have hid : ∀ q : I × M, q.2 ∉ K → f q = q.2 := by
    rintro ⟨u, x⟩ hx
    by_cases hs : x ∈ φ.source
    · have h0 : χ (φ x).val = 0 := by
        by_contra h0
        refine hx ⟨φ x, ?_, φ.left_inv hs⟩
        by_contra hd
        exact h0 (by
          simp [χ, max_eq_left (sub_nonpos.2 (not_le.1 fun h => hd (mem_closedBall.2 h)).le)])
      simp [f, hs, hG0 u _ h0]
    · simp [f, hs]
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ φ.source
    · have ho : IsOpen (univ ×ˢ φ.source : Set (I × M)) := isOpen_univ.prod φ.open_source
      refine ContinuousOn.continuousAt ?_ (ho.mem_nhds ⟨trivial, hq⟩)
      refine ContinuousOn.congr (f := fun q => φ.symm (G (q.1, φ q.2))) ?_
        fun q hq => if_pos hq.2
      exact φ.continuousOn_symm.comp
        (hG.comp_continuousOn (continuous_fst.continuousOn.prodMk
          (φ.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)))
        fun q hq => hGt q.1 _ (φ.map_source hq.2)
    · have hKs : K ⊆ φ.source := by
        rintro _ ⟨y, hy, rfl⟩
        exact φ.map_target (hKt hy)
      exact continuous_snd.continuousAt.congr (Filter.eventuallyEq_of_mem
        ((hKc.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hq (hKs h))
        fun q hq => (hid q hq).symm)
  have hmove : ∀ u : I, ∀ x ∈ φ.source, 0 < (u : ℝ) * χ (φ x).val →
      f (u, x) ∈ (𝓡∂ 3).interior M := fun u x hx h => by
    have hm := φ.map_target (hGt u _ (φ.map_source hx))
    rw [show f (u, x) = φ.symm (G (u, φ x)) from if_pos hx, ← ModelWithCorners.compl_boundary,
      mem_compl_iff, mem_boundary_iff_chart_zero φ hm, φ.right_inv (hGt u _ (φ.map_source hx))]
    have : 0 ≤ (φ x).val 0 := (φ x).2
    refine ne_of_gt ?_
    simp [G, e₀]
    linarith
  refine ⟨φ.source ∩ φ ⁻¹' (Subtype.val ⁻¹' ball (φ p).val r),
    (φ.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)).mem_nhds
      ⟨hp, mem_ball_self hr0⟩, ⟨f, hf⟩, ⟨fun x => ?_, fun u x hx => ?_, fun u x => ?_⟩,
    fun x hx => hmove 1 x hx.1 ?_⟩
  · by_cases hs : x ∈ φ.source
    · have : G (0, φ x) = φ x := Subtype.ext (by simp [G])
      simp [f, hs, this]
    · simp [f, hs]
  · show f (u, x) ∈ S
    by_cases hs : x ∈ φ.source
    · rw [show f (u, x) = φ.symm (G (u, φ x)) from if_pos hs]
      refine hinv x hs _ (φ.map_target (hGt u _ (φ.map_source hs))) ?_ hx
      rw [φ.right_inv (hGt u _ (φ.map_source hs))]
      simp [G, e₀]
    · rwa [show f (u, x) = x from if_neg hs]
  · show f (u, x) = x ∨ f (u, x) ∈ _
    by_cases hs : x ∈ φ.source
    · rcases (mul_nonneg u.2.1 (hχ0 (φ x).val)).eq_or_lt with h | h
      · refine Or.inl ?_
        have : G (u, φ x) = φ x := Subtype.ext (by simp [G, ← h])
        simp [f, hs, this]
      · exact Or.inr (hmove u x hs h)
    · exact Or.inl (if_neg hs)
  · have h : 0 < r - dist (φ x).val (φ p).val := sub_pos.2 hx.2
    simp [χ, max_eq_right h.le]
    exact sub_pos.1 h

/-- A compact manifold is pushed into its interior by a homotopy of the identity that keeps a
smooth two-sided surface in itself. -/
theorem IsSmoothTwoSidedSurface.exists_interiorPush [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    [CompactSpace M] {S : Set M} (hS : IsSmoothTwoSidedSurface S) :
    ∃ F, IsSurfacePush S F ∧ ∀ x, F (1, x) ∈ (𝓡∂ 3).interior M := by
  obtain ⟨F, hF, h⟩ : ∃ F, IsSurfacePush S F ∧
      ∀ x ∈ (univ : Set M), F (1, x) ∈ (𝓡∂ 3).interior M := by
    refine isCompact_univ.induction_on
      (p := fun A => ∃ F, IsSurfacePush S F ∧ ∀ x ∈ A, F (1, x) ∈ (𝓡∂ 3).interior M)
      ⟨ContinuousMap.snd, ⟨fun _ => rfl, fun _ _ h => h, fun _ _ => Or.inl rfl⟩,
        fun x h => h.elim⟩
      (fun A B hAB ⟨F, hF, hA⟩ => ⟨F, hF, fun x hx => hA x (hAB hx)⟩)
      (fun A B ⟨F, hF, hA⟩ ⟨G, hG, hB⟩ =>
        ⟨G.comp (ContinuousMap.fst.prodMk F), hF.comp hG, fun x hx => ?_⟩) fun p _ => ?_
    · rcases hx with hx | hx
      · exact hG.mem_interior 1 (hA x hx)
      · rcases hF.eq_or_mem 1 x with h | h
        · show G (1, F (1, x)) ∈ _
          rw [h]
          exact hB x hx
        · exact hG.mem_interior 1 h
    by_cases hpS : p ∈ S
    · obtain ⟨e, -, hpe, heS⟩ := hS.exists_chart hpS
      obtain ⟨N, hN, F, hF, h⟩ := exists_surfacePush_nhds e hpe fun z hz w hw hzw hzS =>
        (heS w hw).2 (hzw.trans ((heS z hz).1 hzS))
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, F, hF, h⟩
    · obtain ⟨N, hN, F, hF, h⟩ := exists_surfacePush_nhds (S := S)
        ((chartAt (EuclideanHalfSpace 3) p).restrOpen Sᶜ hS.1.isOpen_compl)
        ⟨mem_chart_source _ p, hpS⟩ fun z hz w _ _ hzS => (hz.2 hzS).elim
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, F, hF, h⟩
  exact ⟨F, hF, fun x => h x trivial⟩

end Canon
