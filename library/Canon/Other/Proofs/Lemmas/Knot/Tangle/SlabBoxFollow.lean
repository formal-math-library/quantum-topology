import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCompanion

/-!
# Bands follow a family of a band with which they share all but a piece

A band whose framed points are, apart from a piece, among those of another band follows a family
of the other band that stands still near the piece and near the faces, the piece staying.

## Main results

* `Canon.IsSlabBand.exists_followed`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l a' l' : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}

/-- **Following.** Let the family `F` with the fixed field `U` stand still on the points in the
open set `O`, which holds the faces and the closed set `C`. A band made of framed points of the
first member and of points over `C` is homotopic to the band with the former carried along. -/
theorem IsSlabBand.exists_followed {F : Fin a ⊕ Fin l → ℝ × ℝ → E}
    {U : Fin a ⊕ Fin l → ℝ → E} (hF : ∀ c, ContDiff ℝ ∞ (F c))
    (hband : ∀ u, IsSlabBand e (fun c t => F c (u, t)) U) {O C : Set E} (hO : IsOpen O)
    (hC : IsClosed C) (hCO : C ⊆ O) (hface : ∀ x : E, x 2 ∉ Ioo (0 : ℝ) 1 → x ∈ O)
    (hfix : ∀ u c, ∀ t ∈ slabTimes c, F c (0, t) ∈ O → F c (u, t) = F c (0, t))
    {κ V : Fin a' ⊕ Fin l' → ℝ → E} (hκ : IsSlabBand e' κ V) {K B : Set (E × E)}
    (hpts : slabFramedPoints κ V = K ∪ B)
    (hK : K ⊆ slabFramedPoints (fun c t => F c (0, t)) U) (hB : ∀ x ∈ B, x.1 ∈ C)
    (hdisj : ∀ u c, ∀ t ∈ slabTimes c, (F c (0, t), U c t) ∈ K → ∀ x ∈ B, F c (u, t) ≠ x.1) :
    ∃ κ', IsSlabBand e' κ' V ∧ SlabHomotopic e' (κ, V) (κ', V) ∧
      slabFramedPoints κ' V = {y | ∃ c, ∃ t ∈ slabTimes c,
        (F c (0, t), U c t) ∈ K ∧ y = (F c (1, t), U c t)} ∪ B := by
  classical
  have hper : ∀ u c c' s s', s ∈ slabTimes c → s' ∈ slabTimes c' →
      F c (0, s) = F c' (0, s') → F c (u, s) = F c' (u, s') ∧ U c s = U c' s' := by
    intro u c c' s s' hs hs' he
    obtain ⟨rfl, h⟩ := (hband 0).eq_imp c c' s hs s' hs' he
    rcases h with rfl | ⟨⟨i, rfl⟩, j, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have e1 := ((hband u).periodic i).int_mul j s
      have e2 := ((hband u).periodic_field i).int_mul j s
      simp only [mul_one] at e1 e2
      exact ⟨e1.symm, e2.symm⟩
  -- the carried point
  let Θ : ℝ → E → E := fun u x =>
    if h : ∃ p : (Fin a ⊕ Fin l) × ℝ, p.2 ∈ slabTimes p.1 ∧ F p.1 (0, p.2) = x
    then F h.choose.1 (u, h.choose.2) else x
  have hΘ : ∀ u c, ∀ s ∈ slabTimes c, Θ u (F c (0, s)) = F c (u, s) := by
    intro u c s hs
    have hex : ∃ p : (Fin a ⊕ Fin l) × ℝ, p.2 ∈ slabTimes p.1 ∧ F p.1 (0, p.2) = F c (0, s) :=
      ⟨(c, s), hs, rfl⟩
    simp only [Θ, dif_pos hex]
    exact (hper u _ _ _ _ hex.choose_spec.1 hs hex.choose_spec.2).1
  have hΘO : ∀ u, ∀ x ∈ O, Θ u x = x := fun u x hx => by
    by_cases h : ∃ p : (Fin a ⊕ Fin l) × ℝ, p.2 ∈ slabTimes p.1 ∧ F p.1 (0, p.2) = x
    · obtain ⟨⟨c, s⟩, hs, rfl⟩ := h
      rw [hΘ u c s hs, hfix u c s hs hx]
    · exact dif_neg h
  have hread : ∀ d, ∀ t ∈ slabTimes d, κ d t ∈ C ∨
      (κ d t, V d t) ∈ K ∧ ∃ c, ∃ s ∈ slabTimes c, F c (0, s) = κ d t ∧ U c s = V d t := by
    intro d t ht
    rcases hpts.subset (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) with h | h
    · obtain ⟨c, s, hs, he⟩ := mem_slabFramedPoints.1 (hK h)
      exact .inr ⟨h, c, s, hs, Prod.ext_iff.1 he⟩
    · exact .inl (hB _ h)
  set G : Fin a' ⊕ Fin l' → ℝ × ℝ → E := fun d p => Θ p.1 (κ d p.2) with hG
  have hcont : ∀ d, ∀ t₀ ∈ slabTimes d, ContinuousWithinAt (κ d) (slabTimes d) t₀ :=
    fun d t₀ ht₀ => (hκ.smooth d).continuousOn t₀ ht₀
  -- near every parameter the band stays or is read in the family
  have hloc : ∀ d, ∀ t₀ ∈ slabTimes d,
      (∀ᶠ t in 𝓝[slabTimes d] t₀, ∀ u, G d (u, t) = κ d t) ∨
      (κ d t₀ ∉ O ∧ ∃ c, ∃ σ : ℝ → ℝ, ContDiffWithinAt ℝ ∞ σ (slabTimes d) t₀ ∧
        derivWithin σ (slabTimes d) t₀ ≠ 0 ∧ σ t₀ ∈ slabTimes c ∧ F c (0, σ t₀) = κ d t₀ ∧
        U c (σ t₀) = V d t₀ ∧ ∀ᶠ t in 𝓝[slabTimes d] t₀, ∀ u, G d (u, t) = F c (u, σ t)) := by
    intro d t₀ ht₀
    by_cases ho : κ d t₀ ∈ O
    · exact .inl (((hcont d t₀ ht₀).tendsto.eventually (hO.mem_nhds ho)).mono
        fun t ht u => hΘO u _ ht)
    refine .inr ⟨ho, ?_⟩
    have hz : κ d t₀ 2 ∈ Ioo (0 : ℝ) 1 := by_contra fun h => ho (hface _ h)
    obtain ⟨c, σ, hσ, hσd, hσ0, hev⟩ := hκ.exists_readParam (hband 0)
      (g := fun c t => F c (0, t)) (fun c => (hF c).comp (contDiff_const.prodMk contDiff_id))
      (fun _ => eqOn_refl _ _) ht₀ hz (by
        filter_upwards [(hcont d t₀ ht₀).tendsto.eventually
          (hC.isOpen_compl.mem_nhds fun h => ho (hCO h)), self_mem_nhdsWithin] with t htC ht
        obtain ⟨-, c, s, hs, he, -⟩ := (hread d t ht).resolve_left htC
        exact ⟨c, s, hs, he⟩)
    have he₀ := (hev.self_of_nhdsWithin ht₀).2
    obtain ⟨-, c', s', hs', he', hU'⟩ := (hread d t₀ ht₀).resolve_left fun h => ho (hCO h)
    refine ⟨c, σ, hσ, hσd, hσ0, he₀, ?_, hev.mono fun t ht u => ?_⟩
    · rw [← hU']
      exact (hper 0 c c' _ s' hσ0 hs' (he₀.trans he'.symm)).2
    · rw [hG]
      simp only
      rw [← ht.2, hΘ u c _ ht.1]
  have hend : ∀ u i (b : Fin 2), ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
      G (.inl i) (u, t) = κ (.inl i) t := fun u i b => by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    rcases hloc (.inl i) _ hb with h | ⟨ho, -⟩
    · exact h.mono fun t ht => ht u
    · refine absurd (hface _ ?_) ho
      rw [hκ.end_height i b, tangleBoundaryPoint_two]
      split_ifs <;> simp
  have hend₀ : ∀ u i (b : Fin 2), G (.inl i) (u, ((b : ℕ) : ℝ)) = κ (.inl i) ((b : ℕ) : ℝ) :=
    fun u i b => (hend u i b).self_of_nhdsWithin (by fin_cases b <;> simp)
  -- a point off `O` is carried into the open slab
  have hslab : ∀ u c, ∀ s ∈ slabTimes c, F c (0, s) ∉ O → F c (u, s) 2 ∈ Ioo (0 : ℝ) 1 := by
    intro u c s hs ho
    rcases c with i | i
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show s ∈ Icc (0 : ℝ) 1 from hs) with
        rfl | rfl | hs'
      · refine absurd (hface _ ?_) ho
        have := (hband 0).end_height i 0
        simp only [Fin.val_zero, Nat.cast_zero] at this
        rw [this, tangleBoundaryPoint_two]
        split_ifs <;> simp
      · refine absurd (hface _ ?_) ho
        have := (hband 0).end_height i 1
        simp only [Fin.val_one, Nat.cast_one] at this
        rw [this, tangleBoundaryPoint_two]
        split_ifs <;> simp
      · exact (hband u).arc_mem_slab i s hs'
    · exact (hband u).circle_mem_slab i s
  have hbandG : ∀ u, IsSlabBand e' (fun d t => G d (u, t)) V := by
    intro u
    refine
      { smooth := fun d t₀ ht₀ => ?_
        smooth_field := hκ.smooth_field
        periodic := fun i t => by simp only [hG, hκ.periodic i t]
        periodic_field := hκ.periodic_field
        independent := fun d t₀ ht₀ => ?_
        eq_imp := fun c d s hs t ht he => ?_
        arc_mem_slab := fun i t ht => ?_
        circle_mem_slab := fun i t => ?_
        end_height := fun i b => by rw [hend₀ u i b]; exact hκ.end_height i b
        bottom_strictMono := fun j k hjk => by
          simp only [hend₀ u]; exact hκ.bottom_strictMono hjk
        top_strictMono := fun j k hjk => by
          simp only [hend₀ u]; exact hκ.top_strictMono hjk
        transverse := fun i b => by
          rw [Filter.EventuallyEq.derivWithin_eq (hend u i b) (hend₀ u i b)]
          exact hκ.transverse i b
        end_field := hκ.end_field }
    · rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, -, -, -, -, h⟩
      · exact (hκ.smooth d t₀ ht₀).congr_of_eventuallyEq (h.mono fun t ht => ht u)
          (h.self_of_nhdsWithin ht₀ u)
      · exact ((hF c).contDiffAt.comp_contDiffWithinAt t₀
          (contDiffWithinAt_const.prodMk hσ)).congr_of_eventuallyEq (h.mono fun t ht => ht u)
          (h.self_of_nhdsWithin ht₀ u)
    · rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, hσd, hσ0, -, hU, h⟩
      · rw [Filter.EventuallyEq.derivWithin_eq (h.mono fun t ht => ht u)
          (h.self_of_nhdsWithin ht₀ u)]
        exact hκ.independent d t₀ ht₀
      · have hg : ContDiff ℝ ∞ fun s => F c (u, s) :=
          (hF c).comp (contDiff_const.prodMk contDiff_id)
        have hd : HasDerivWithinAt (fun t => F c (u, σ t))
            (derivWithin σ (slabTimes d) t₀ • deriv (fun s => F c (u, s)) (σ t₀))
            (slabTimes d) t₀ :=
          (hg.differentiable (by simp) (σ t₀)).hasDerivAt.scomp_hasDerivWithinAt t₀
            (hσ.differentiableWithinAt (by simp)).hasDerivWithinAt
        rw [Filter.EventuallyEq.derivWithin_eq (h.mono fun t ht => ht u)
          (h.self_of_nhdsWithin ht₀ u), hd.derivWithin (uniqueDiffOn_slabTimes d t₀ ht₀), ← hU]
        have hi := (hband u).independent c _ hσ0
        rw [(hg.differentiable (by simp) _).derivWithin (uniqueDiffOn_slabTimes c _ hσ0)] at hi
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi
          (x * derivWithin σ (slabTimes d) t₀) y (by rw [mul_smul]; exact hxy)
        exact ⟨(mul_eq_zero.1 h1).resolve_right hσd, h2⟩
    · refine hκ.eq_imp c d s hs t ht ?_
      change Θ u (κ c s) = Θ u (κ d t) at he
      rcases hpts.subset (mem_slabFramedPoints.2 ⟨c, s, hs, rfl⟩) with hc | hc <;>
        rcases hpts.subset (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) with hd | hd
      · obtain ⟨c₁, s₁, hs₁, e₁⟩ := mem_slabFramedPoints.1 (hK hc)
        obtain ⟨c₂, t₂, ht₂, e₂⟩ := mem_slabFramedPoints.1 (hK hd)
        rw [Prod.ext_iff] at e₁ e₂
        dsimp only at e₁ e₂
        rw [← e₁.1, ← e₂.1, hΘ u _ _ hs₁, hΘ u _ _ ht₂] at he
        rw [← e₁.1, ← e₂.1]
        obtain ⟨rfl, h⟩ := (hband u).eq_imp _ _ _ hs₁ _ ht₂ he
        rcases h with rfl | ⟨⟨i, rfl⟩, j, rfl⟩
        · rfl
        · simpa using (((hband 0).periodic i).int_mul j s₁).symm
      · obtain ⟨c₁, s₁, hs₁, e₁⟩ := mem_slabFramedPoints.1 (hK hc)
        rw [Prod.ext_iff] at e₁
        dsimp only at e₁
        rw [← e₁.1, hΘ u _ _ hs₁, hΘO u _ (hCO (hB _ hd))] at he
        exact absurd he (hdisj u c₁ s₁ hs₁ (by rwa [e₁.1, e₁.2]) _ hd)
      · obtain ⟨c₂, t₂, ht₂, e₂⟩ := mem_slabFramedPoints.1 (hK hd)
        rw [Prod.ext_iff] at e₂
        dsimp only at e₂
        rw [← e₂.1, hΘ u _ _ ht₂, hΘO u _ (hCO (hB _ hc))] at he
        exact absurd he.symm (hdisj u c₂ t₂ ht₂ (by rwa [e₂.1, e₂.2]) _ hc)
      · rwa [hΘO u _ (hCO (hB _ hc)), hΘO u _ (hCO (hB _ hd))] at he
    · rcases hloc (.inl i) t (Ioo_subset_Icc_self ht) with h | ⟨ho, c, σ, -, -, hσ0, he, -, h⟩
      · rw [h.self_of_nhdsWithin (Ioo_subset_Icc_self ht) u]
        exact hκ.arc_mem_slab i t ht
      · rw [h.self_of_nhdsWithin (Ioo_subset_Icc_self ht) u]
        exact hslab u c _ hσ0 (he ▸ ho)
    · rcases hloc (.inr i) t (mem_univ t) with h | ⟨ho, c, σ, -, -, hσ0, he, -, h⟩
      · rw [h.self_of_nhdsWithin (mem_univ t) u]
        exact hκ.circle_mem_slab i t
      · rw [h.self_of_nhdsWithin (mem_univ t) u]
        exact hslab u c _ hσ0 (he ▸ ho)
  refine ⟨fun d t => G d (1, t), hbandG 1, ⟨G, fun d p => V d p.2, ⟨fun d => ?_,
    fun d => (hκ.smooth_field d).comp contDiff_snd.contDiffOn fun p hp => hp.2, hbandG⟩,
    fun d t ht => ⟨⟨?_, rfl⟩, rfl, rfl⟩⟩, ?_⟩
  · rintro ⟨u₀, t₀⟩ ⟨-, ht₀⟩
    rcases hloc d t₀ ht₀ with h | ⟨-, c, σ, hσ, -, -, -, -, h⟩
    all_goals
      have hev : ∀ᶠ p in 𝓝[univ ×ˢ slabTimes d] (u₀, t₀), _ :=
        (continuousWithinAt_snd.tendsto_nhdsWithin fun p hp => hp.2).eventually h
    · exact ((hκ.smooth d t₀ ht₀).comp (u₀, t₀) contDiffWithinAt_snd fun p hp => hp.2
        ).congr_of_eventuallyEq (hev.mono fun p hp => hp p.1) (h.self_of_nhdsWithin ht₀ u₀)
    · exact ((hF c).contDiffAt.comp_contDiffWithinAt (u₀, t₀)
        (contDiffWithinAt_fst.prodMk (hσ.comp (u₀, t₀) contDiffWithinAt_snd fun p hp => hp.2))
        ).congr_of_eventuallyEq (hev.mono fun p hp => hp p.1) (h.self_of_nhdsWithin ht₀ u₀)
  · rcases hread d t ht with h | ⟨-, c, s, hs, he, -⟩
    · exact hΘO 0 _ (hCO h)
    · show Θ 0 (κ d t) = κ d t
      rw [← he, hΘ 0 c s hs]
  ext y
  rw [mem_slabFramedPoints, mem_union]
  constructor
  · rintro ⟨d, t, ht, rfl⟩
    rcases hpts.subset (mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩) with hc | hc
    · obtain ⟨c, s, hs, he⟩ := mem_slabFramedPoints.1 (hK hc)
      refine .inl ⟨c, s, hs, he.symm ▸ hc, ?_⟩
      rw [Prod.ext_iff] at he
      dsimp only at he
      show (Θ 1 (κ d t), V d t) = _
      rw [← he.1, hΘ 1 c s hs, he.2]
    · refine .inr ?_
      show (Θ 1 (κ d t), V d t) ∈ B
      rwa [hΘO 1 _ (hCO (hB _ hc))]
  · rintro (⟨c, s, hs, hc, rfl⟩ | hy)
    · obtain ⟨d, t, ht, he⟩ := mem_slabFramedPoints.1 (hpts.superset (.inl hc))
      refine ⟨d, t, ht, ?_⟩
      rw [Prod.ext_iff] at he
      dsimp only at he
      show (Θ 1 (κ d t), V d t) = _
      rw [he.1, hΘ 1 c s hs, he.2]
    · obtain ⟨d, t, ht, rfl⟩ := mem_slabFramedPoints.1 (hpts.superset (.inr hy))
      refine ⟨d, t, ht, ?_⟩
      show (Θ 1 (κ d t), V d t) = _
      rw [hΘO 1 _ (hCO (hB _ hy))]

end Canon
