import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting

/-!
# Connected complements of discs and round curves

Removing a disc with a connected ring about it keeps an open set connected; an open set whose part
outside a compact set inside it is connected is connected; finitely many curves leave an open set
of the surface free.

## Main results

* `IsPreconnected.diff_of_ring`, `isPreconnected_of_compact_rest`, `isPreconnected_ring`;
* `exists_notMem_iUnion_range`: a point off finitely many curves.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Removing a closed set with a connected punctured neighbourhood inside keeps an open set
connected. -/
theorem IsPreconnected.diff_of_ring {W V D : Set X} (hW : IsPreconnected W) (hD : IsClosed D)
    (hV : IsOpen V) (hDV : D ⊆ V) (hVW : V ⊆ W) (hring : IsPreconnected (V \ D)) :
    IsPreconnected (W \ D) := by
  intro u v hu hv hcov hnu hnv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : ∀ x ∈ W \ D, x ∈ u → x ∈ v → False := fun x h₁ h₂ h₃ =>
    (eq_empty_iff_forall_notMem.1 hne) x ⟨h₁, h₂, h₃⟩
  have hsub : V \ D ⊆ W \ D := sdiff_subset_sdiff_left hVW
  -- the ring lies in one of the two parts
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → W \ D ⊆ u ∪ v →
      (∀ x ∈ W \ D, x ∈ u → x ∈ v → False) → V \ D ⊆ u → ((W \ D) ∩ v).Nonempty →
      ((W \ D) ∩ u).Nonempty → False := by
    intro u v hu hv hcov hdis hVu hnv hnu
    obtain ⟨xu, hxu, hxu'⟩ := hnu
    obtain ⟨xv, hxv, hxv'⟩ := hnv
    obtain ⟨z, hzW, hzu, hzv⟩ := hW (u ∩ Dᶜ ∪ V) (v ∩ Dᶜ)
      ((hu.inter hD.isOpen_compl).union hV) (hv.inter hD.isOpen_compl) (fun x hx => by
        by_cases hxD : x ∈ D
        · exact .inl (.inr (hDV hxD))
        · rcases hcov ⟨hx, hxD⟩ with h | h
          exacts [.inl (.inl ⟨h, hxD⟩), .inr ⟨h, hxD⟩])
      ⟨xu, hxu.1, .inl ⟨hxu', hxu.2⟩⟩ ⟨xv, hxv.1, hxv', hxv.2⟩
    rcases hzu with hzu | hzu
    · exact hdis z ⟨hzW, hzv.2⟩ hzu.1 hzv.1
    · exact hdis z ⟨hzW, hzv.2⟩ (hVu ⟨hzu, hzv.2⟩) hzv.1
  by_cases hVu : V \ D ⊆ u
  · exact key u v hu hv hcov hdis hVu hnv hnu
  · obtain ⟨x, hx, hxu⟩ := not_subset.1 hVu
    have hxv : x ∈ v := (hcov (hsub hx)).resolve_left hxu
    refine key v u hv hu (union_comm u v ▸ hcov) (fun y hy h h' => hdis y hy h' h)
      (fun y hy => (hcov (hsub hy)).resolve_left fun hyu => ?_) hnu hnv
    obtain ⟨z, hz, hzu, hzv⟩ := hring u v hu hv (hsub.trans hcov) ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩
    exact hdis z (hsub hz) hzu hzv

/-- An open set of a connected space which is connected outside a compact subset is connected. -/
theorem isPreconnected_of_compact_rest [PreconnectedSpace X] [T2Space X] {U A I : Set X}
    (hU : IsOpen U) (hA : IsPreconnected A) (hAU : A ⊆ U) (hI : IsCompact I) (hIU : I ⊆ U)
    (hcov : U ⊆ A ∪ I) : IsPreconnected U := by
  intro u v hu hv huv hnu hnv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : ∀ x ∈ U, x ∈ u → x ∈ v → False := fun x h₁ h₂ h₃ =>
    (eq_empty_iff_forall_notMem.1 hne) x ⟨h₁, h₂, h₃⟩
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U ⊆ u ∪ v →
      (∀ x ∈ U, x ∈ u → x ∈ v → False) → A ⊆ u → (U ∩ v).Nonempty →
      (U ∩ u).Nonempty → False := by
    intro u v hu hv huv hdis hAu hnv hnu
    have hQ : U ∩ v = I \ u := by
      ext x
      refine ⟨fun h => ⟨(hcov h.1).resolve_left fun hA => hdis x h.1 (hAu hA) h.2,
        fun hxu => hdis x h.1 hxu h.2⟩,
        fun h => ⟨hIU h.1, (huv (hIU h.1)).resolve_left h.2⟩⟩
    have hclopen : IsClopen (U ∩ v) :=
      ⟨hQ ▸ (hI.diff hu).isClosed, hU.inter hv⟩
    obtain ⟨x, hx, hxu⟩ := hnu
    exact hdis x hx hxu ((hclopen.eq_univ hnv).ge (mem_univ x)).2
  by_cases hAu : A ⊆ u
  · exact key u v hu hv huv hdis hAu hnv hnu
  · obtain ⟨x, hx, hxu⟩ := not_subset.1 hAu
    have hxv : x ∈ v := (huv (hAU hx)).resolve_left hxu
    refine key v u hv hu (union_comm u v ▸ huv) (fun y hy h h' => hdis y hy h' h)
      (fun y hy => (huv (hAU hy)).resolve_left fun hyu => ?_) hnu hnv
    obtain ⟨z, hz, hzu, hzv⟩ := hA u v hu hv (hAU.trans huv) ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩
    exact hdis z (hAU hz) hzu hzv

/-- The image of a round ring of the plane is connected. -/
theorem isPreconnected_ring {π : EuclideanSpace ℝ (Fin 2) → X} (hπ : Continuous π)
    {r r' : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (π '' (Metric.ball 0 r' \ Metric.closedBall 0 r)) := by
  refine IsPreconnected.image ?_ π hπ.continuousOn
  have e : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r' \ Metric.closedBall 0 r =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) '' (Ioo r r' ×ˢ Metric.sphere 0 1) := by
    ext x
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      mem_image, mem_prod, mem_Ioo, mem_sphere_zero_iff_norm, Prod.exists]
    constructor
    · rintro ⟨h', h⟩
      have h0 : (0 : ℝ) < ‖x‖ := hr.trans_lt h
      exact ⟨‖x‖, ‖x‖⁻¹ • x, ⟨⟨h, h'⟩, by simp [norm_smul, h0.ne']⟩, by simp [smul_smul, h0.ne']⟩
    · rintro ⟨a, b, ⟨⟨ha, ha'⟩, hb⟩, rfl⟩
      simp [norm_smul, hb, abs_of_pos (hr.trans_lt ha), ha, ha']
  rw [e]
  exact (isPreconnected_Ioo.prod (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
      zero_le_one).isPreconnected).image _ (continuous_fst.smul continuous_snd).continuousOn

/-- Finitely many curves leave a point of a surface free. -/
theorem exists_notMem_iUnion_range {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Nonempty F] {ι : Type*}
    [Countable ι] (γ : ι → SimpleClosedCurve (𝓡 2) F) : ∃ p, ∀ i, p ∉ (γ i).range := by
  by_contra! h
  have hint : interior (univ : Set F) = ∅ :=
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (γ i).toFun)
      (s := fun _ => univ) (by simp) (fun i t _ => ((γ i).contMDiff_toFun t).of_le (by simp))
      fun p _ => by
        obtain ⟨i, t, ht⟩ := h p
        exact mem_iUnion.2 ⟨i, t, mem_univ t, ht⟩
  simp at hint

end Canon
