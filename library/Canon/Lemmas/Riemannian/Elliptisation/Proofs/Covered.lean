/-
A three-manifold covered by the interiors of two caps.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.TwoCaps
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.SphereSide
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.Surgery

/-!
# Two caps that cover

Two caps of models covered by the three-sphere, each containing the outside of the other, make one
of the models, provided the fundamental group is finite: if the model of the first is not simply
connected, the outside of it is simply connected, so lifts to the sphere from the model of the
second, and is a ball by Alexander's theorem.

* `NecksCaps.IsPuncturedWith.exists_isOpenEmbedding_sdiff`,
  `NecksCaps.IsPuncturedWith.exists_sides`.
* `NecksCaps.exists_homeomorph_of_two_caps_cover`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace NecksCaps

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P Q : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P] [PathConnectedSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [PathConnectedSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
  {K C A A' : Set M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [CompactSpace P] [PathConnectedSpace P] in
/-- A cap less its rim is open, and embeds openly in the model. -/
theorem IsPuncturedWith.exists_isOpenEmbedding_sdiff
    (h : IsPuncturedWith P (EuclideanSpace ℝ (Fin 3)) K A) :
    IsOpen (K \ A) ∧ ∃ j : (K \ A : Set M) → P, IsOpenEmbedding j := by
  obtain ⟨i, f, hi, hf, rfl, rfl⟩ := h
  let W : Set P := (i '' closedBall 0 1)ᶜ
  have hWo : IsOpen W :=
    ((isCompact_closedBall _ _).image hi.continuous).isClosed.isOpen_compl
  have hW : ∀ x ∈ W, x ∈ (i '' ball 0 1)ᶜ := fun x hx h =>
    hx (image_mono ball_subset_closedBall h)
  let g : W → M := fun x => f ⟨x, hW x x.2⟩
  have hgr : range g = range f \ f '' {q | (q : P) ∈ i '' sphere 0 1} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨mem_range_self _, fun ⟨q, hq, hqx⟩ => ?_⟩
      rw [hf.injective hqx] at hq
      exact x.2 (image_mono sphere_subset_closedBall hq)
    · rintro _ ⟨⟨q, rfl⟩, hq⟩
      refine ⟨⟨q, fun ⟨v, hv, hvq⟩ => hq ⟨q, ⟨v, ?_, hvq⟩, rfl⟩⟩, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv)
        (not_lt.1 fun h => q.2 ⟨v, mem_ball_zero_iff.2 h, hvq⟩))
  have hge : IsEmbedding g := hf.comp (IsEmbedding.inclusion hW)
  have hgo : IsOpenEmbedding g := by
    let := (⟨W, hWo⟩ : TopologicalSpace.Opens P).instChartedSpace
      (H := EuclideanSpace ℝ (Fin 3))
    exact .of_continuous_injective_isOpenMap hge.continuous hge.injective
      (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
        (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
        (fun x => ⟨chartAt _ (show (⟨W, hWo⟩ : TopologicalSpace.Opens P) from x),
          mem_chart_source _ _⟩)
        (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hge.continuous hge.injective)
  exact ⟨hgr ▸ hgo.isOpen_range, _, hWo.isOpenEmbedding_subtypeVal.comp
    ((Homeomorph.setCongr hgr).symm.trans hge.toHomeomorph.symm).isOpenEmbedding⟩

omit [CompactSpace M] in
/-- The two sides of a separating bicollared rim of a cap are the cap less its rim and the
complement of the cap; the bicollar may be turned towards the cap. -/
theorem IsPuncturedWith.exists_sides
    (h : IsPuncturedWith P (EuclideanSpace ℝ (Fin 3)) K A)
    {d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hd : IsOpenEmbedding d)
    (hdA : range (fun v => d (v, 0)) = A) (hsep : ¬IsPreconnected (range fun v => d (v, 0))ᶜ) :
    IsPreconnected Kᶜ ∧ ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
      IsOpenEmbedding c ∧ range (fun v => c (v, 0)) = A ∧
      ((c = d) ∨ c = fun x => d (x.1, -x.2)) ∧
      (∀ v t, 0 < t → c (v, t) ∈ K \ A) ∧ ∀ v t, t < 0 → c (v, t) ∈ Kᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hKo := (h.exists_isOpenEmbedding_sdiff).1
  have hKc : IsClosed K := h.isCompact.isClosed
  have hAK : A ⊆ K := h.rim_subset
  have hKp : IsPreconnected (K \ A) :=
    h.isPuncturedAt.isPreconnected_sdiff hrank (mem_singleton A)
  have hKne : (K \ A).Nonempty := by
    obtain ⟨B, L, hB, hBK⟩ := h.exists_collar
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have hdisj := hB.disjoint_ends
    obtain ⟨e, he, rfl, rfl, rfl⟩ := hB
    obtain ⟨v⟩ := this
    exact ⟨_, hBK (mem_range_self (v, ⟨1, right_mem_Icc.2 zero_le_one⟩)),
      fun hA => disjoint_left.1 hdisj hA ⟨v, rfl⟩⟩
  obtain ⟨U, V, hU, hV, hUV, hu, hUc, hVc, hdU, hdV⟩ := KneserMilnor.exists_sides hd hsep
  rw [hdA] at hu
  have main : ∀ S T : Set M, IsOpen S → IsOpen T → Disjoint S T → S ∪ T = Aᶜ →
      IsPreconnected S → IsPreconnected T → (K \ A ∩ S).Nonempty → K \ A = S ∧ Kᶜ = T := by
    intro S T hS hT hST hSTu hSc hTc hne
    have h₁ : K \ A ⊆ S :=
      hKp.subset_left_of_subset_union hS hT hST (fun x hx => hSTu.symm.subset hx.2) hne
    have h₂ : S ⊆ K \ A := by
      obtain ⟨x, hxK, hxS⟩ := hne
      refine hSc.subset_left_of_subset_union hKo hKc.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' hy.1) (fun y hy => ?_) ⟨x, hxS, hxK⟩
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, hSTu.subset (Or.inl hy)⟩
      · exact Or.inr hyK
    refine ⟨subset_antisymm h₁ h₂, ext fun y => ⟨fun hy => ?_, fun hy hyK => ?_⟩⟩
    · exact (hSTu.symm.subset (fun hA => hy (hAK hA) : y ∈ Aᶜ)).resolve_left
        fun hS => hy (h₂ hS).1
    · exact disjoint_left.1 hST (h₁ ⟨hyK, hSTu.subset (Or.inr hy)⟩) hy
  obtain ⟨x, hx⟩ := hKne
  rcases hu.symm.subset hx.2 with hxU | hxV
  · obtain ⟨e₁, e₂⟩ := main U V hU hV hUV hu hUc hVc ⟨x, hx, hxU⟩
    exact ⟨e₂ ▸ hVc, d, hd, hdA, Or.inl rfl, fun v t ht => e₁ ▸ hdU v t ht,
      fun v t ht => e₂ ▸ hdV v t ht⟩
  · obtain ⟨e₁, e₂⟩ :=
      main V U hV hU hUV.symm ((union_comm V U).trans hu) hVc hUc ⟨x, hx, hxV⟩
    exact ⟨e₂ ▸ hUc, _, hd.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding),
      by simpa using hdA, Or.inr rfl, fun v t ht => e₁ ▸ hdV v _ (neg_neg_of_pos ht),
      fun v t ht => e₂ ▸ hdU v _ (neg_pos.2 ht)⟩

omit [CompactSpace Q] [PathConnectedSpace Q] in
/-- The outside of a cap with separating rim that lies in the interior of a second cap is a ball,
if the second model is covered by the sphere and is simply connected, or the first is not and the
fundamental group of the manifold is finite. -/
theorem IsPuncturedWith.nonempty_homeomorph_of_compl_subset
    (hK : IsPuncturedWith P (EuclideanSpace ℝ (Fin 3)) K A)
    (hC : IsPuncturedWith Q (EuclideanSpace ℝ (Fin 3)) C A')
    {d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hd : IsOpenEmbedding d)
    (hdA : range (fun v => d (v, 0)) = A) (hsep : ¬IsPreconnected (range fun v => d (v, 0))ᶜ)
    (hA : A ⊆ C \ A') (hKC : Kᶜ ⊆ C \ A')
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Q} (hq : IsCoveringMap q)
    (hqs : Function.Surjective q)
    (hcase : ((∀ x : P, Nontrivial (FundamentalGroup P x)) ∧
        ∃ m : M, Finite (FundamentalGroup M m)) ∨ SimplyConnectedSpace Q) :
    Nonempty (M ≃ₜ P) := by
  obtain ⟨hKcc, c, hc, hcA, -, hcK, hcN⟩ := hK.exists_sides hd hdA hsep
  obtain ⟨hWo, j, hj⟩ := hC.exists_isOpenEmbedding_sdiff
  have hKo := hK.exists_isOpenEmbedding_sdiff.1
  have hAK : A ⊆ K := hK.rim_subset
  -- a thin bicollar inside the second cap
  obtain ⟨u, w, hu, hw, hsu, hw0, huw⟩ := generalized_tube_lemma
    (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (isCompact_singleton (x := (0 : ℝ)))
    (hWo.preimage hc.continuous) (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact hA (hcA.subset (mem_range_self v)))
  obtain ⟨ε, hε, hεw⟩ := Metric.isOpen_iff.1 hw 0 (hw0 rfl)
  let a : ℝ → ℝ := fun t => ε / 2 * Real.arctan t
  have ha : IsOpenEmbedding a :=
    (Homeomorph.mulLeft₀ (ε / 2) (by positivity)).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding (by simp [Real.tanPartialHomeomorph]))
  let c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun p => c (p.1, a p.2)
  have hc' : IsOpenEmbedding c' := hc.comp (IsOpenEmbedding.id.prodMap ha)
  have hc'A : range (fun v => c' (v, 0)) = A := by
    rw [← hcA]
    exact congrArg range (funext fun v => by simp [c', a])
  have hc'W : range c' ⊆ C \ A' := by
    rintro _ ⟨⟨v, t⟩, rfl⟩
    refine huw (mk_mem_prod (hsu (mem_univ v)) (hεw ?_))
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < ε / 2)]
    have h1 : |Real.arctan t| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_lt_four],
        by linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_four]⟩
    nlinarith
  have hc'N : ∀ v t, t < 0 → c' (v, t) ∈ Kᶜ := fun v t ht =>
    hcN v _ (mul_neg_of_pos_of_neg (by linarith) (Real.arctan_lt_zero.2 ht))
  have hc'K : ∀ v t, 0 < t → c' (v, t) ∈ K \ A := fun v t ht =>
    hcK v _ (mul_pos (by linarith) (Real.arctan_pos.2 ht))
  let U : Set M := Kᶜ ∪ range c'
  have hUo : IsOpen U := hK.isCompact.isClosed.isOpen_compl.union hc'.isOpen_range
  have hUW : U ⊆ C \ A' := union_subset hKC hc'W
  have hR : IsClosed (Kᶜ ∪ A) := by
    rw [show Kᶜ ∪ A = (K \ A)ᶜ by rw [Set.compl_sdiff, union_comm]]
    exact hKo.isClosed_compl
  have hKu : K ∪ (Kᶜ ∪ A) = univ := by rw [← union_assoc, union_compl_self, univ_union]
  have hKi : K ∩ (Kᶜ ∪ A) = A := by
    rw [inter_union_distrib_left, inter_compl_self, empty_union, inter_eq_right]
    exact hAK
  have hι₀ : IsOpenEmbedding (j ∘ inclusion hUW) :=
    hj.comp (IsOpenEmbedding.inclusion hUW (hUo.preimage continuous_subtype_val))
  obtain ⟨ι, hι⟩ : ∃ ι : U → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding ι := by
    rcases hcase with ⟨hP, m, hm⟩ | hQ
    · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
      have : LocallyPathConnectedSpace U := IsOpen.locallyPathConnectedSpace hUo
      obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
      have hS : IsPreconnected (range c') := by
        have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          Subtype.preconnectedSpace (isPreconnected_sphere
            (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
        exact isPreconnected_range hc'.continuous
      have hUp : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
        (hUo.isConnected_iff_isPathConnected.1 ⟨⟨_, Or.inr (mem_range_self (v₀, 0))⟩,
          hKcc.union _ (hc'N v₀ (-1) (by norm_num)) (mem_range_self _) hS⟩)
      have htriv : ∀ x : U, Subsingleton (FundamentalGroup U x) := fun x => by
        rw [← not_nontrivial_iff_subsingleton]
        intro hx
        refine not_finite_iff_infinite.2 (infinite_fundamentalGroup_of_sides hc'
          hKo hK.isCompact.isClosed.isOpen_compl (disjoint_left.2 fun y hy hy' => hy' hy.1) ?_
          (hK.isPuncturedAt.isPreconnected_sdiff
            (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
            (mem_singleton A)) hKcc hc'K hc'N
          (hK.exists_nontrivial hR hKu hKi hP subset_union_left) ⟨x, hx⟩ m) hm
        rw [hc'A]
        exact ext fun y => ⟨fun hy hA => hy.elim (fun h => h.2 hA) fun h => h (hAK hA),
          fun hy => (em (y ∈ K)).imp (fun h => ⟨h, hy⟩) id⟩
      have : SimplyConnectedSpace U := simply_connected_iff_loops_nullhomotopic.2
        ⟨inferInstance, fun x γ => Path.Homotopic.Quotient.eq.1 ((htriv x).elim _ _)⟩
      obtain ⟨ι, hι, -⟩ := exists_isOpenEmbedding_lift hq hqs hι₀
      exact ⟨ι, hι⟩
    · have hloc : IsLocalHomeomorph q := hq.isLocalHomeomorph
      have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
      let e := hloc.toHomeomorphOfBijective ⟨hq.injective_of_simplyConnectedSpace, hqs⟩
      exact ⟨e.symm ∘ j ∘ inclusion hUW, e.symm.isOpenEmbedding.comp hι₀⟩
  have hball := isBallWith_of_isOpenEmbedding_sphere hc' hK.isCompact.isClosed.isOpen_compl hKcc
    (hc'A.symm ▸ disjoint_left.2 fun y hy hA => hy (hAK hA))
    (hc'A.symm ▸ hR.isCompact) hc'N hι
  rw [hc'A] at hball
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨e⟩ := hK.nonempty_homeomorph_of_ball hball hKu hKi
  exact ⟨e.symm⟩

/-- **Two caps that cover.**  A manifold with finite fundamental group in which each of two caps of
models covered by the sphere contains the outside and the rim of the other is one of the models. -/
theorem exists_homeomorph_of_two_caps_cover
    (hK : IsPuncturedWith P (EuclideanSpace ℝ (Fin 3)) K A)
    (hC : IsPuncturedWith Q (EuclideanSpace ℝ (Fin 3)) C A') {m : M}
    (hm : Finite (FundamentalGroup M m))
    {d e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hd : IsOpenEmbedding d)
    (hdA : range (fun v => d (v, 0)) = A) (he : IsOpenEmbedding e)
    (heA : range (fun v => e (v, 0)) = A') (hA : A ⊆ C \ A') (hKC : Kᶜ ⊆ C \ A')
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P} (hp : IsCoveringMap p)
    (hps : Function.Surjective p)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Q} (hq : IsCoveringMap q)
    (hqs : Function.Surjective q) :
    Nonempty (M ≃ₜ P) ∨ Nonempty (M ≃ₜ Q) := by
  by_cases hcase : (∀ x : P, Nontrivial (FundamentalGroup P x)) ∨ SimplyConnectedSpace Q
  · exact Or.inl (hK.nonempty_homeomorph_of_compl_subset hC hd hdA
      (Manifold3.not_isPreconnected_compl_of_finite hd m hm) hA hKC hq hqs
      (hcase.imp_left fun h => ⟨h, m, hm⟩))
  rw [not_or] at hcase
  have hP : SimplyConnectedSpace P := by
    obtain ⟨x, hx⟩ := not_forall.1 hcase.1
    rw [not_nontrivial_iff_subsingleton] at hx
    exact simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ =>
      Path.Homotopic.Quotient.eq.1 (((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
        x y).symm.injective.subsingleton).elim _ _)⟩
  refine Or.inr (hC.nonempty_homeomorph_of_compl_subset hK he heA
    (Manifold3.not_isPreconnected_compl_of_finite he m hm) ?_ ?_ hp hps (Or.inr hP))
  · intro x hx
    exact ⟨by_contra fun hK' => (hKC hK').2 hx, fun hA' => (hA hA').2 hx⟩
  · intro x hx
    exact ⟨by_contra fun hK' => hx (hKC hK').1, fun hA' => hx (hA hA').1⟩

end NecksCaps

end
