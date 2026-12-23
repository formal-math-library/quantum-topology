import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Pushing a compact set off the boundary

In a topological manifold with boundary a compact set is moved into the interior by a deformation
of the identity that keeps a given open neighbourhood of it and the interior.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] {V : Set M}

/-- A deformation of the identity that keeps `V` and the interior and moves points only into the
interior. -/
private def IsPush (n : ℕ) (V : Set M) (F : C(I × M, M)) : Prop :=
  (∀ x, F (0, x) = x) ∧ (∀ t, ∀ x ∈ V, F (t, x) ∈ V) ∧
    (∀ t, ∀ x ∈ manifoldInterior n M, F (t, x) ∈ manifoldInterior n M) ∧
      ∀ x, F (1, x) = x ∨ F (1, x) ∈ manifoldInterior n M

omit [NeZero n] in
/-- Pushes compose. -/
private theorem IsPush.comp {F G : C(I × M, M)} (hF : IsPush n V F) (hG : IsPush n V G) :
    IsPush n V (G.comp (ContinuousMap.fst.prodMk F)) := by
  refine ⟨fun x => (hG.1 _).trans (hF.1 x), fun t x hx => hG.2.1 _ _ (hF.2.1 _ x hx),
    fun t x hx => hG.2.2.1 _ _ (hF.2.2.1 _ x hx), fun x => ?_⟩
  show G (1, F (1, x)) = x ∨ G (1, F (1, x)) ∈ manifoldInterior n M
  rcases hF.2.2.2 x with h | h
  · rw [h]; exact hG.2.2.2 x
  · exact Or.inr (hG.2.2.1 _ _ h)

/-- Near each point of `V` there is a push of a neighbourhood into the interior. -/
private theorem exists_isPush_nhds (hM : IsTopologicalManifoldWithBoundary n M) (hV : IsOpen V)
    {p : M} (hp : p ∈ V) : ∃ N ∈ 𝓝 p, ∃ F, IsPush n V F ∧
      ∀ x ∈ N, F (1, x) ∈ manifoldInterior n M := by
  classical
  have := hM.t2Space
  obtain ⟨e₀, he₀⟩ := hM.exists_chart p
  set e := e₀.restrOpen V hV
  have heV : e.source ⊆ V := fun x hx => hx.2
  have hpe : p ∈ e.source := ⟨he₀, hp⟩
  set c := e p
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 e.open_target
  obtain ⟨ε, hε, hWball⟩ := Metric.isOpen_iff.1 hW c.val
    (show c ∈ Subtype.val ⁻¹' W from hWe.symm ▸ e.map_source hpe)
  have hball : ∀ y : EuclideanHalfSpace n, dist y.val c.val < ε → y ∈ e.target := fun y hy =>
    hWe.subset (hWball hy)
  let β : EuclideanHalfSpace n → ℝ := fun y => max 0 (ε / 2 - dist y.val c.val) / 2
  have hβ : Continuous β := by fun_prop
  have hβ0 : ∀ y, 0 ≤ β y := fun y => by positivity
  have hβε : ∀ y, β y ≤ ε / 4 := fun y => by
    simp only [β]
    linarith [max_le (half_pos hε).le
      (sub_le_self (ε / 2) (dist_nonneg (x := y.val) (y := c.val)))]
  let G : I × EuclideanHalfSpace n → EuclideanHalfSpace n := fun q =>
    ⟨q.2.val + ((q.1 : ℝ) * β q.2) • EuclideanSpace.single 0 1, by
      simpa using add_nonneg q.2.2 (mul_nonneg q.1.2.1 (hβ0 q.2))⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hG0 : ∀ t y, (G (t, y)).val 0 = y.val 0 + (t : ℝ) * β y := fun t y => by simp [G]
  have hGid : ∀ t y, β y = 0 → G (t, y) = y := fun t y h => Subtype.ext (by simp [G, h])
  have hGt : ∀ t, ∀ y ∈ e.target, G (t, y) ∈ e.target := fun t y hy => by
    rcases (hβ0 y).eq_or_lt with h | h
    · rwa [hGid t y h.symm]
    have hd : dist y.val c.val < ε / 2 := by
      by_contra hc
      simp only [β, max_eq_left (show ε / 2 - dist y.val c.val ≤ 0 by linarith), zero_div] at h
      exact lt_irrefl 0 h
    refine hball _ ((dist_triangle _ y.val c.val).trans_lt ?_)
    have h1 : dist (G (t, y)).val y.val = (t : ℝ) * β y := by
      simp [G, norm_smul, abs_of_nonneg, t.2.1, hβ0 y]
    rw [h1]
    nlinarith [t.2.2, hβε y, hβ0 y]
  set K := e.symm '' (Subtype.val ⁻¹' Metric.closedBall c.val (ε / 2))
  have hKt : Subtype.val ⁻¹' Metric.closedBall c.val (ε / 2) ⊆ e.target := fun y hy =>
    hball y ((Metric.mem_closedBall.1 hy).trans_lt (half_lt_self hε))
  have hKc : IsClosed K :=
    (((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) 0)
      ).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
      ).image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  have hKs : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hKt hy)
  let F : I × M → M := fun q => if q.2 ∈ e.source then e.symm (G (q.1, e q.2)) else q.2
  have hout : ∀ q : I × M, q.2 ∉ K → F q = q.2 := fun q hq => by
    simp only [F]
    split_ifs with hs
    · rw [hGid _ _ ?_, e.left_inv hs]
      have hd : ¬ dist (e q.2).val c.val ≤ ε / 2 := fun hd => hq ⟨e q.2, hd, e.left_inv hs⟩
      simp only [β, max_eq_left (show ε / 2 - dist (e q.2).val c.val ≤ 0 by linarith), zero_div]
    · rfl
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q.2 ∈ e.source
    · refine ContinuousOn.continuousAt (ContinuousOn.congr ?_ fun q hq => if_pos hq.2)
        ((isOpen_univ.prod e.open_source).mem_nhds ⟨trivial, hq⟩)
      exact e.continuousOn_symm.comp (hG.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (e.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)))
        fun q hq => hGt q.1 _ (e.map_source hq.2)
    · exact continuous_snd.continuousAt.congr (eventuallyEq_of_mem
        ((hKc.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hq (hKs h))
        fun q hq => (hout q hq).symm)
  have hint : ∀ t : I, ∀ x ∈ e.source, 0 < (e x).val 0 + (t : ℝ) * β (e x) →
      F (t, x) ∈ manifoldInterior n M := fun t x hx hpos => by
    have hm := hGt t _ (e.map_source hx)
    rw [show F (t, x) = e.symm (G (t, e x)) from if_pos hx,
      OpenPartialHomeomorph.mem_manifoldInterior_iff e (e.map_target hm), e.right_inv hm]
    exact mem_manifoldInterior_of_pos (by rwa [hG0])
  refine ⟨e.source ∩ e ⁻¹' (Subtype.val ⁻¹' Metric.ball c.val (ε / 2)),
    (e.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val)).mem_nhds
      ⟨hpe, Metric.mem_ball_self (half_pos hε)⟩,
    ⟨F, hFc⟩, ⟨fun x => ?_, fun t x hx => ?_, fun t x hx => ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · show F (0, x) = x
    simp only [F]
    split_ifs with hs
    · rw [show G (0, e x) = e x from Subtype.ext (by simp [G]), e.left_inv hs]
    · rfl
  · show F (t, x) ∈ V
    simp only [F]
    split_ifs with hs
    · exact heV (e.map_target (hGt _ _ (e.map_source hs)))
    · exact hx
  · by_cases hs : x ∈ e.source
    · refine hint t x hs (add_pos_of_pos_of_nonneg ?_ (mul_nonneg t.2.1 (hβ0 _)))
      refine (e x).2.lt_of_ne fun h => ?_
      exact not_mem_manifoldInterior_of_eq_zero h.symm
        ((OpenPartialHomeomorph.mem_manifoldInterior_iff e hs).1 hx)
    · show F (t, x) ∈ _
      rwa [show F (t, x) = x from if_neg hs]
  · by_cases hs : x ∈ e.source ∧ β (e x) ≠ 0
    · refine Or.inr (hint 1 x hs.1 ?_)
      have := (hβ0 (e x)).lt_of_ne hs.2.symm
      simpa using add_pos_of_nonneg_of_pos (e x).2 this
    · refine Or.inl ?_
      show F (1, x) = x
      simp only [F]
      split_ifs with h
      · rw [hGid _ _ (not_not.1 fun h0 => hs ⟨h, h0⟩), e.left_inv h]
      · rfl
  · refine hint 1 x hx.1 ?_
    have : 0 < β (e x) := by
      have := Metric.mem_ball.1 hx.2
      simp only [β]
      linarith [le_max_right (0 : ℝ) (ε / 2 - dist (e x).val c.val)]
    simpa using add_pos_of_nonneg_of_pos (e x).2 this

/-- A compact set inside an open set is moved into the interior of the manifold by a deformation
of the identity under which the open set and the interior stay invariant. -/
theorem IsTopologicalManifoldWithBoundary.exists_push_into_interior
    (hM : IsTopologicalManifoldWithBoundary n M) (hV : IsOpen V) {K : Set M} (hK : IsCompact K)
    (hKV : K ⊆ V) : ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧ (∀ t, ∀ x ∈ V, F (t, x) ∈ V) ∧
      (∀ t, ∀ x ∈ manifoldInterior n M, F (t, x) ∈ manifoldInterior n M) ∧
        ∀ x ∈ K, F (1, x) ∈ manifoldInterior n M := by
  obtain ⟨F, ⟨h0, h1, h2, -⟩, h3⟩ : ∃ F, IsPush n V F ∧
      ∀ x ∈ K, F (1, x) ∈ manifoldInterior n M := by
    refine hK.induction_on (p := fun A => ∃ F, IsPush n V F ∧
      ∀ x ∈ A, F (1, x) ∈ manifoldInterior n M) ⟨ContinuousMap.snd, ⟨fun _ => rfl,
        fun _ _ h => h, fun _ _ h => h, fun _ => Or.inl rfl⟩, fun _ h => h.elim⟩
      (fun A B hAB ⟨F, hF, hA⟩ => ⟨F, hF, fun x hx => hA x (hAB hx)⟩)
      (fun A B ⟨F, hF, hA⟩ ⟨G, hG, hB⟩ => ⟨_, hF.comp hG, fun x hx => ?_⟩) fun p hp => ?_
    · show G (1, F (1, x)) ∈ _
      rcases hx with hx | hx
      · exact hG.2.2.1 _ _ (hA x hx)
      · rcases hF.2.2.2 x with h | h
        · rw [h]; exact hB x hx
        · exact hG.2.2.1 _ _ h
    · obtain ⟨N, hN, F, hF, hmem⟩ := exists_isPush_nhds hM hV (hKV hp)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, F, hF, hmem⟩
  exact ⟨F, h0, h1, h2, h3⟩

end Canon

end
