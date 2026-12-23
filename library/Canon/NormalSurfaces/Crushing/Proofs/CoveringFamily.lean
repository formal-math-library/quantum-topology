/-
Potentials along surgeries on spheres.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CoveringSurgery
import Canon.NormalSurfaces.Crushing.Proofs.SurgeryFamily

/-!
# Coverings and surgery on spheres

Potentials of local cocycles pass along a surgery on spheres, and with a nontrivial group they
make every bicollared sphere separate.  Thus a gluing that passes the checks stays free of
coverings of orders two and three through the surgeries of a crushing step.

## Main results

* `NormalSurfaces.HasPotentials.isSeparatingBicollar`.
* `NormalSurfaces.SphereSurgery.hasPotentials`, `NormalSurfaces.FamilySurgery.hasPotentials`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace NormalSurfaces

variable {G : Type*} [Group G]

/-- With potentials for a nontrivial group every bicollared sphere separates. -/
theorem HasPotentials.isSeparatingBicollar {W : Type} [TopologicalSpace W] [T2Space W]
    [Nontrivial G]
    (h : HasPotentials G W) {c : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → W}
        (hc : IsOpenEmbedding c) :
    IsSeparatingBicollar c := by
  intro C v w hC hCm hv hw
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere KneserMilnor.one_lt_rank_space 0 1)
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_iff_compactSpace.1
      (isCompact_sphere _ _)
  have half : ∀ {I : Set ℝ}, IsPreconnected I → (0 : ℝ) ∉ I →
      IsPreconnected (c '' univ ×ˢ I) ∧ Disjoint (c '' univ ×ˢ I)
          (range fun u : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => c (u, 0)) :=
    fun hI h0 => ⟨(isPreconnected_univ.prod hI).image c hc.continuous.continuousOn,
      disjoint_left.2 fun _ ⟨q, hq, e⟩ ⟨u, hu⟩ => h0 (by
        obtain rfl : q = (u, 0) := hc.injective (e.trans hu.symm)
        exact hq.2)⟩
  obtain ⟨hPc, hPd⟩ := half (I := Ioi 0) isPreconnected_Ioi self_notMem_Ioi
  obtain ⟨hNc, hNd⟩ := half (I := Iio 0) isPreconnected_Iio self_notMem_Iio
  have hp : c (v, 1) ∈ c '' univ ×ˢ Ioi (0 : ℝ) :=
      ⟨(v, 1), ⟨mem_univ _, show (0 : ℝ) < 1 from one_pos⟩, rfl⟩
  have hn : c (w, -1) ∈ c '' univ ×ˢ Iio (0 : ℝ) :=
    ⟨(w, -1), ⟨mem_univ w, show (-1 : ℝ) < 0 by norm_num⟩, rfl⟩
  refine h.not_joined_sides hc v (U := c '' univ ×ˢ Ioi 0 ∪ C ∪ c '' univ ×ˢ Iio 0)
    ((hPc.union (c (v, 1)) hp hv hC).union (c (w, -1)) (Or.inr hw) hn hNc)
    ((hPd.union_left hCm).union_left hNd) ⟨Or.inr ?_, Or.inl (Or.inl ?_)⟩
  · exact ⟨(v, -1 / 2), ⟨mem_univ _, show (-1 / 2 : ℝ) < 0 by norm_num⟩, rfl⟩
  · exact ⟨(v, 1 / 2), ⟨mem_univ _, show (0 : ℝ) < 1 / 2 by norm_num⟩, rfl⟩

/-- Potentials pass to the result of a surgery on a sphere. -/
theorem SphereSurgery.hasPotentials {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]
    [T2Space W] [T1Space V] (s : SphereSurgery W V) (h : HasPotentials G W) :
    HasPotentials G V := by
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere KneserMilnor.one_lt_rank_space 0 1)
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_iff_compactSpace.1
      (isCompact_sphere _ _)
  have : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 3)) := inferInstance
  let e : (s.middleᶜ : Set W) ≃ₜ ({s.top 0, s.bottom 0}ᶜ : Set V) :=
    s.isOpenEmbedding_map.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_domRestrict]; exact s.image_map))
  have he : ∀ x, (e x : V) = s.map x := fun _ => rfl
  have hdisj : Disjoint (range s.top) (range s.bottom) := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy0
    · exact s.top_ne_bottom hy.symm
    · obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hy0
      rw [← neg_neg t, ← s.map_neg v (-t) (neg_lt_zero.2 ht)] at hy
      exact (s.map_ne (s.c_notMem_middle (neg_ne_zero.2 ht.ne'))).1 hy
    · obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hx
      rw [← s.map_pos v t ht] at hy
      exact (s.map_ne (s.c_notMem_middle ht.ne')).2 hy.symm
    · obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hx
      obtain ⟨w, r, hr, rfl⟩ := exists_pos_smul_eq hy0
      rw [← s.map_pos v t ht, ← neg_neg r, ← s.map_neg w (-r) (neg_lt_zero.2 hr)] at hy
      have := congrArg Prod.snd (s.isOpenEmbedding_c.injective (s.injOn_map
        (s.c_notMem_middle (neg_ne_zero.2 hr.ne')) (s.c_notMem_middle ht.ne') hy))
      simp only at this
      linarith
  refine h.surgery s.isOpenEmbedding_c s.isOpenEmbedding_top s.isOpenEmbedding_bottom hdisj 0 0 e
    ?_ ?_ fun r hr => ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht v hv
    exact ⟨_, ((he _).trans (s.map_pos v t ht)).symm⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht v hv
    exact ⟨_, ((he _).trans (s.map_neg v t ht)).symm⟩
  · filter_upwards [(s.isOpenEmbedding_top.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self hr, rfl⟩] with x hx hxc
    obtain ⟨z, hz, rfl⟩ := hx
    have hz0 : z ≠ 0 := fun h0 => hxc (Or.inl (congrArg s.top h0))
    obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hz0
    have htr : t < r := by
      simpa [mem_ball_zero_iff, norm_smul, abs_of_pos ht] using hz
    have hm : e.symm ⟨_, hxc⟩ = (⟨s.c (v, t), s.c_notMem_middle ht.ne'⟩ : (s.middleᶜ : Set W)) :=
      (e.symm_apply_eq).2 (Subtype.ext (((he ⟨s.c (v, t), _⟩).trans (s.map_pos v t ht)).symm))
    show ((e.symm ⟨_, hxc⟩ : (s.middleᶜ : Set W)) : W) ∈ _
    erw [hm]
    exact ⟨(v, t), ⟨mem_univ v, ht, htr⟩, rfl⟩
  · filter_upwards [(s.isOpenEmbedding_bottom.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self hr, rfl⟩] with x hx hxc
    obtain ⟨z, hz, rfl⟩ := hx
    have hz0 : z ≠ 0 := fun h0 => hxc (Or.inr (congrArg s.bottom h0))
    obtain ⟨v, t, ht, rfl⟩ := exists_pos_smul_eq hz0
    have htr : t < r := by
      simpa [mem_ball_zero_iff, norm_smul, abs_of_pos ht] using hz
    have hm : e.symm ⟨_, hxc⟩ =
        (⟨s.c (v, -t), s.c_notMem_middle (neg_ne_zero.2 ht.ne')⟩ : (s.middleᶜ : Set W)) :=
      (e.symm_apply_eq).2 (Subtype.ext (((he ⟨s.c (v, -t), _⟩).trans
        ((s.map_neg v (-t) (neg_lt_zero.2 ht)).trans (by rw [neg_neg]))).symm))
    show ((e.symm ⟨_, hxc⟩ : (s.middleᶜ : Set W)) : W) ∈ _
    erw [hm]
    exact ⟨(v, -t), ⟨mem_univ v, neg_lt_neg htr, neg_lt_zero.2 ht⟩, rfl⟩

/-- Potentials pass to the result of a surgery on finitely many spheres. -/
theorem FamilySurgery.hasPotentials {ι W V : Type} [Finite ι] [TopologicalSpace W] [T2Space W]
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [LocallyConnectedSpace V] (s : FamilySurgery ι W V) (h : HasPotentials G W) :
    HasPotentials G V := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  suffices key : ∀ (k : ℕ) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
      [SecondCountableTopology V] [LocallyConnectedSpace V] (_ : FamilySurgery (Fin k) W V),
      HasPotentials G V from key k V (s.reindex e.symm)
  intro k
  induction k with
  | zero =>
    intro V _ _ _ _ _ s
    have hm : ∀ x, x ∈ s.middlesᶜ := fun x => by simp [FamilySurgery.middles]
    refine h.of_homeomorph (Homeomorph.symm ?_)
    refine (Homeomorph.Set.univ W).symm.trans ((Homeomorph.setCongr
      (eq_univ_of_forall hm).symm).trans (s.isOpenEmbedding_map.isEmbedding.toHomeomorph.trans
        ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ V))))
    rw [range_domRestrict]
    refine s.image_map.trans ?_
    rw [range_eq_empty, compl_empty]
  | succ k ih =>
    intro V _ _ _ _ _ s
    obtain ⟨Z, _, _, _, _, _, ⟨r, -⟩, u, -, -⟩ := s.exists_undo_last
    exact u.hasPotentials (ih Z r)

end NormalSurfaces
