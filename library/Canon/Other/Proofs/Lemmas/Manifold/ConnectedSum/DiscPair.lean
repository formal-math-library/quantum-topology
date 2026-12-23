import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Unique

/-!
# The disc theorem for a pair of discs

Two pairs of discs of opposite orientations in a connected manifold, each with disjoint closed
unit balls, correspond on these balls under an orientation-preserving diffeomorphism.

## Main results

* `Canon.exists_disjoint_larger`, `Canon.exists_squeeze_pair`;
* `Canon.exists_diffeomorph_eqOn_pair`.
-/

noncomputable section

open Set Metric Topology Module Function Filter
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {o : ManifoldOrientation (𝓡 n) M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- Two discs with disjoint closed unit balls have disjoint closed balls of some larger radius. -/
theorem exists_disjoint_larger [T2Space M] {a b : EuclideanSpace ℝ (Fin n) → M}
    (ha : Continuous a) (hb : Continuous b)
    (hd : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)) :
    ∃ β, 1 < β ∧ Disjoint (a '' closedBall 0 β) (b '' closedBall 0 β) := by
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image ha)
    ((isCompact_closedBall 0 1).image hb) hd
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    ).exists_cthickening_subset_open ((hU.preimage ha).inter (hV.preimage hb))
    fun v hv => ⟨haU (mem_image_of_mem a hv), hbV (mem_image_of_mem b hv)⟩
  refine ⟨1 + δ, by linarith, hUV.mono ?_ ?_⟩
  all_goals rintro _ ⟨v, hv, rfl⟩
  · exact (hsub (by rwa [cthickening_closedBall hδ.le zero_le_one, add_comm])).1
  · exact (hsub (by rwa [cthickening_closedBall hδ.le zero_le_one, add_comm])).2

/-- An open embedded copy of space is squeezed about its centre by a diffeomorphism that is the
identity outside the image of a given ball of radius more than one. -/
theorem exists_squeeze_of_lt [T2Space M] {i : EuclideanSpace ℝ (Fin n) → M}
    (he : IsOpenEmbedding i) (hi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i) {β : ℝ} (hβ : 1 < β)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ q : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      q (i v) = i (ε • v)) ∧ ∀ x ∉ i '' closedBall 0 β, q x = x := by
  obtain ⟨ρ, hρin, hρout⟩ := exists_radialContraction (n := n) zero_le_one hβ hε hε1
  obtain ⟨Φ, -, hΦ, -, hΦout⟩ := exists_diffeomorph_extend (P := ℝ) he hi.contMDiff (fun v => by
      exact (bijective_differential (hi v) (n := ∞) (by simp) :))
    (g := fun _ => ρ) (ρ.contMDiff.comp contMDiff_snd) (fun _ => ρ.bijective)
    (fun _ v => by exact (bijective_differential (ρ.isLocalDiffeomorph v) (n := ∞) (by simp) :))
    (isCompact_closedBall 0 β) fun _ v hv => hρout v hv
  exact ⟨Φ 0, fun v hv => (hΦ 0 v).trans (congrArg i (hρin v hv)), fun x hx => hΦout 0 x hx⟩

/-- Two discs with disjoint closed unit balls are squeezed to their centres at once by an
orientation-preserving diffeomorphism. -/
theorem exists_squeeze_pair [T2Space M] [ConnectedSpace M] [Nontrivial
    (EuclideanSpace ℝ (Fin n))] {a b : EuclideanSpace ℝ (Fin n) → M}
    (ha : IsOrientedDisc o a) (hb : IsOrientedDisc (-o) b)
    (hd : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ q : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, IsOrientationPreserving o o q ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        q (a v) = a (ε • v) ∧ q (b v) = b (ε • v) := by
  obtain ⟨β, hβ, hdβ⟩ :=
    exists_disjoint_larger ha.isOpenEmbedding.continuous hb.isOpenEmbedding.continuous hd
  obtain ⟨p, hp, hpo⟩ :=
    exists_squeeze_of_lt ha.isOpenEmbedding ha.isLocalDiffeomorph hβ hε hε1
  obtain ⟨q, hq, hqo⟩ :=
    exists_squeeze_of_lt hb.isOpenEmbedding hb.isLocalDiffeomorph hβ hε hε1
  have hsub : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) β ∧
      ε • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) β := fun v hv => by
    refine ⟨closedBall_subset_closedBall hβ.le hv, ?_⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    nlinarith [norm_nonneg v]
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), w ∉ closedBall 0 β := by
    by_contra! h
    exact NormedSpace.unbounded_univ ℝ _ (isBounded_closedBall.subset fun v _ => h v)
  set K := a '' closedBall 0 β ∪ b '' closedBall 0 β
  have hK : IsClosed K := (((isCompact_closedBall _ _).image ha.isOpenEmbedding.continuous).union
    ((isCompact_closedBall _ _).image hb.isOpenEmbedding.continuous)).isClosed
  have hfix : ∀ y ∉ K, (p.trans q) y = y := fun y hy => by
    show q (p y) = y
    rw [hpo y fun h => hy (.inl h), hqo y fun h => hy (.inr h)]
  have hne : ∃ x, x ∉ K := by
    by_contra! hall
    have h' := ha.isOpenEmbedding.injective
    have hw' : a w ∈ b '' closedBall 0 β :=
      (hall (a w)).resolve_left fun ⟨v, hv, e⟩ => hw (h' e ▸ hv)
    obtain ⟨z, hz, hze⟩ := hw'
    have hcl : IsClopen (a '' closedBall 0 β) := by
      refine ⟨((isCompact_closedBall _ _).image ha.isOpenEmbedding.continuous).isClosed, ?_⟩
      rw [show a '' closedBall 0 β = (b '' closedBall 0 β)ᶜ from
        Subset.antisymm hdβ.subset_compl_right fun x hx => (hall x).resolve_right hx]
      exact ((isCompact_closedBall _ _).image hb.isOpenEmbedding.continuous).isClosed.isOpen_compl
    rcases isClopen_iff.1 hcl with h | h
    · exact (h ▸ mem_image_of_mem a (mem_closedBall_self (one_pos.trans hβ).le) :
        a 0 ∈ (∅ : Set M))
    · exact hdβ.le_bot ⟨h ▸ mem_univ (b z), mem_image_of_mem b hz⟩
  obtain ⟨x, hx⟩ := hne
  refine ⟨p.trans q, fun y => ?_, fun v hv => ⟨?_, ?_⟩⟩
  · refine ((preservesOrientationAt_id x).congr ?_).of_isPreconnected isPreconnected_univ
      (fun z _ => (p.trans q).contMDiff.contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential ((p.trans q).isLocalDiffeomorph z) (by simp))
      (mem_univ _) (mem_univ y)
    exact eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hfix
  · show q (p (a v)) = _
    rw [hp v hv, hqo]
    exact fun h => hdβ.le_bot ⟨mem_image_of_mem a (hsub v hv).2, h⟩
  · show q (p (b v)) = _
    rw [hpo, hq v hv]
    exact fun h => hdβ.le_bot ⟨h, mem_image_of_mem b (hsub v hv).1⟩

/-- **The disc theorem for pairs.** Two pairs of discs of opposite orientations, each with
disjoint closed unit balls, correspond on these balls under an orientation-preserving
diffeomorphism of a connected manifold. -/
theorem exists_diffeomorph_eqOn_pair [T2Space M] [ConnectedSpace M] (hn : 2 ≤ n)
    {a b a' b' : EuclideanSpace ℝ (Fin n) → M} (ha : IsOrientedDisc o a)
    (hb : IsOrientedDisc (-o) b) (hd : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1))
    (ha' : IsOrientedDisc o a') (hb' : IsOrientedDisc (-o) b')
    (hd' : Disjoint (a' '' closedBall 0 1) (b' '' closedBall 0 1)) :
    ∃ g : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, IsOrientationPreserving o o g ∧
      EqOn (g ∘ a) a' (closedBall 0 1) ∧ EqOn (g ∘ b) b' (closedBall 0 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set R := PuncturedSum.reflect m
  have hR : ∀ {i : EuclideanSpace ℝ (Fin (m + 1)) → M}, IsOrientedDisc (-o) i →
      IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (i ∘ R) 0 ∧
      PreservesOrientationAt (standardOrientation (m + 1)) o (i ∘ R) 0 := fun {i} hi => by
    have hl := R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
      (0 : EuclideanSpace ℝ (Fin (m + 1)))
    exact ⟨hl.comp (g := i) (hg := hi.isLocalDiffeomorph _),
      PreservesOrientationAt.comp (o' := -standardOrientation (m + 1))
        (preservesOrientationAt_neg_left_iff.2 (hi.preservesOrientationAt _))
        (isOrientationPreserving_reflect m 0)
        ((hi.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ closedBall 0 1 :=
    mem_closedBall_self zero_le_one
  have hinj : ∀ {a b : EuclideanSpace ℝ (Fin (m + 1)) → M},
      Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1) →
      Injective fun i : Bool => (if i then a else b ∘ R) 0 := by
    intro a b hab i j hij
    have hne : a 0 ≠ b 0 := fun e =>
      hab.le_bot ⟨mem_image_of_mem a h0, e ▸ mem_image_of_mem b h0⟩
    cases i <;> cases j <;> simp_all
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (ι := Bool) hn
    (o := o) (p := euclideanOrientation (m + 1))
    (j := fun i => if i then a else b ∘ R) (j' := fun i => if i then a' else b' ∘ R)
    (Bool.rec (hR hb).1 (ha.isLocalDiffeomorph 0))
    (Bool.rec (hR hb').1 (ha'.isLocalDiffeomorph 0))
    (Bool.rec (hR hb).2 (ha.preservesOrientationAt 0))
    (Bool.rec (hR hb').2 (ha'.preservesOrientationAt 0)) (hinj hd) (hinj hd')
  have hgo : IsOrientationPreserving o o g := hg.isOrientationPreserving
  obtain ⟨Φ, -, -, -, rfl, -⟩ := hg
  have hta : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin (m + 1))), Φ 1 (a v) = a' v := hgerm true
  have htb : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin (m + 1))), Φ 1 (b v) = b' v := by
    have h := (show Tendsto R.symm (𝓝 0) (𝓝 0) by
      simpa using R.symm.continuous.tendsto 0).eventually (hgerm false)
    simpa using h
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hta.and htb)
  obtain ⟨q, hq, hqe⟩ :=
    exists_squeeze_pair ha hb hd (lt_min hδ one_pos) (min_le_right δ 1)
  obtain ⟨r, hr, hre⟩ :=
    exists_squeeze_pair ha' hb' hd' (lt_min hδ one_pos) (min_le_right δ 1)
  have hmem : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      min δ 1 • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) δ := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (lt_min hδ one_pos).le]
    exact (mul_le_of_le_one_right (lt_min hδ one_pos).le hv).trans (min_le_left _ _)
  refine ⟨(q.trans (Φ 1)).trans r.symm, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · exact hr.symm_diffeomorph.comp
      (hgo.comp hq ((Φ 1).contMDiff.mdifferentiable (by simp))
        (q.contMDiff.mdifferentiable (by simp)))
      (r.symm.contMDiff.mdifferentiable (by simp))
      (((Φ 1).contMDiff.comp q.contMDiff).mdifferentiable (by simp))
  · show r.symm (Φ 1 (q (a v))) = a' v
    rw [(hqe v hv).1, (hsub (hmem v hv)).1, ← (hre v hv).1, r.symm_apply_apply]
  · show r.symm (Φ 1 (q (b v))) = b' v
    rw [(hqe v hv).2, (hsub (hmem v hv)).2, ← (hre v hv).2, r.symm_apply_apply]

end Canon

end
