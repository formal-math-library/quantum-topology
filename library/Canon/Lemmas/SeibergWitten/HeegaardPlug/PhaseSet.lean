import Canon.Lemmas.ContinuousLog.Discs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# The phases of maps on a Heegaard surface

A map of a Heegaard surface to the plane without zeros has a logarithm if it has one off small discs
about the crossings of the curves and about the basepoint.

* `SeibergWitten.HeegaardPlug.PlugField.IsFine.exists_forall_hasLogOn`
-/

open ContinuousLog Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}

/-- **The phases of a map** on the surface are seen off some discs. -/
theorem PlugField.IsFine.exists_forall_hasLogOn [T2Space S] [CompactSpace S] {ε : ℝ}
    (hε : F.IsFine ε) (hD : IsPlugDiagram a b c T) : ∃ K : Set S, IsClosed K ∧
      Disjoint K (c.symm '' closedBall 0 1) ∧
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) ∧
      ∀ f : S → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ := by
  have h3 : ε < 3 * ε := by linarith [hε.pos]
  let A := Manifold3.circleSet a ∩ Manifold3.circleSet b
  let C (p : A) : Set S := (chartAt ℂ p.1).symm '' closedBall (chartAt ℂ p.1 p) ε
  have hC (p : A) : IsLogDisc (C p) (chartDisc p.1 ε) :=
    isLogDisc_image ((closedBall_subset_ball h3).trans (hε.ball_subset p p.2))
  have hC3 (p : A) : C p ⊆ chartDisc p (3 * ε) := image_mono (closedBall_subset_ball h3)
  have hpC (p : A) : p.1 ∈ chartDisc p.1 ε :=
    ⟨_, mem_ball_self hε.pos, (chartAt ℂ p.1).left_inv (mem_chart_source ℂ p.1)⟩
  have : Finite A := by
    have hA : IsCompact A :=
      (isCompact_iUnion fun i => isCompact_range (hD.isCurveFamily_lower.continuous i)).inter
        (isCompact_iUnion fun i => isCompact_range (hD.isCurveFamily_upper.continuous i))
    obtain ⟨t, ht, hAt⟩ := hA.elim_nhds_subcover (chartDisc · ε) fun p hp =>
      (hC ⟨p, hp⟩).isOpen.mem_nhds (hpC ⟨p, hp⟩)
    refine (t.finite_toSet.subset fun p hp => ?_).to_subtype
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hAt hp)
    by_contra hpt
    exact disjoint_left.1 (hε.disjoint p q hp (ht q hq) fun h => hpt (h ▸ hq))
      (hC3 ⟨p, hp⟩ ((hC ⟨p, hp⟩).subset (hpC ⟨p, hp⟩)))
      (hC3 ⟨q, ht q hq⟩ ((hC ⟨q, ht q hq⟩).subset hpq))
  -- a disc about the basepoint which is a little larger
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (c.isOpen_inter_preimage_symm (isClosed_iUnion_of_finite fun p => (hC p).isClosed).isOpen_compl)
    fun z hz => ⟨hD.closedBall_subset (closedBall_subset_closedBall one_le_two hz), fun h => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hε.disjoint_basepoint p p.2) (hC3 p hp) (mem_image_of_mem _ hz)⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at hδV
  have hB : IsLogDisc (c.symm '' closedBall 0 (δ + 1)) (c.symm '' ball 0 (δ + 1)) :=
    isLogDisc_image fun z hz => (hδV hz).1
  let C' (p : Option A) : Set S := p.elim (c.symm '' closedBall 0 (δ + 1)) C
  let O (p : Option A) : Set S := p.elim (c.symm '' ball 0 (δ + 1)) fun p => chartDisc p.1 ε
  have hC' : ∀ p, IsLogDisc (C' p) (O p) := Option.forall.2 ⟨hB, hC⟩
  have hd : Pairwise (Function.onFun Disjoint C') := by
    have h0 (p : A) : Disjoint (c.symm '' closedBall 0 (δ + 1)) (C p) := disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ h
      exact (hδV hz).2 (mem_iUnion.2 ⟨p, h⟩))
    rintro (_ | p) (_ | q) h
    · exact (h rfl).elim
    · exact h0 q
    · exact (h0 p).symm
    · exact (hε.disjoint p q p.2 q.2 fun h' => h (congrArg some (Subtype.ext h'))).mono
        (hC3 p) (hC3 q)
  refine ⟨(⋃ p, O p)ᶜ, (isOpen_iUnion fun p => (hC' p).isOpen).isClosed_compl,
    disjoint_compl_left_iff_subset.2 ((image_mono (closedBall_subset_ball (by linarith))).trans
      (subset_iUnion O none)),
    fun p hp => disjoint_compl_left_iff_subset.2 (subset_iUnion O (some ⟨p, hp⟩)),
    fun f hf h0 h => ?_⟩
  simpa using HasLogOn.of_discs (B := Empty) (D := Empty.elim) (U := Empty.elim) (K := univ) hC'
    (by simp) hd (by simp) (by simp) isClosed_univ (by simp) hf.continuousOn (fun p _ => h0 p)
    (by simp) (by rwa [← compl_eq_univ_sdiff])

end SeibergWitten.HeegaardPlug
