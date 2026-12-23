import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabVerticalisation

/-!
# Renumbering and reversing the components of slab bands

Slab bands may have their components renumbered and run through backwards; the ends are renumbered
along. Straight bands, homotopies and families are carried along.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l a' l' : ℕ}

/-- The parameter after a reversal of the components marked by `r` and `r'`. -/
def relabelTime (r : Fin a → Bool) (r' : Fin l → Bool) : Fin a ⊕ Fin l → ℝ → ℝ
  | .inl i, t => if r i then 1 - t else t
  | .inr i, t => if r' i then -t else t

/-- The curves with the components renumbered by `σ` and `τ` and reversed where `r` and `r'` say
so. -/
def relabelCurve (σ : Fin a ≃ Fin a') (τ : Fin l ≃ Fin l') (r : Fin a → Bool) (r' : Fin l → Bool)
    (γ : Fin a' ⊕ Fin l' → ℝ → E) (c : Fin a ⊕ Fin l) (t : ℝ) : E :=
  γ (c.map σ τ) (relabelTime r r' c t)

/-- The renumbering of the ends. -/
def relabelEnd (σ : Fin a ≃ Fin a') (r : Fin a → Bool) : Fin a × Fin 2 ≃ Fin a' × Fin 2 :=
  Equiv.prodShear σ fun i => if r i then Equiv.swap 0 1 else Equiv.refl _

variable {σ : Fin a ≃ Fin a'} {τ : Fin l ≃ Fin l'} {r : Fin a → Bool} {r' : Fin l → Bool}
  {e : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a' ⊕ Fin l' → ℝ → E}

lemma relabelTime_end (i : Fin a) (b : Fin 2) :
    relabelTime r r' (.inl i) ((b : ℕ) : ℝ) = (((relabelEnd σ r (i, b)).2 : ℕ) : ℝ) := by
  cases h : r i <;> fin_cases b <;> simp [relabelTime, relabelEnd, h]

lemma endDir_relabelEnd (i : Fin a) (b : Fin 2) :
    endDir (relabelEnd σ r (i, b)).2 = (if r i then -1 else 1) * endDir b := by
  cases h : r i <;> fin_cases b <;> norm_num [relabelEnd, endDir, h]

lemma slabEndParam_relabelEnd (i : Fin a) (b : Fin 2) (t : ℝ) :
    slabEndParam (relabelEnd σ r (i, b)).2 (relabelTime r r' (.inl i) t) = slabEndParam b t := by
  cases h : r i <;> fin_cases b <;> norm_num [relabelEnd, relabelTime, slabEndParam, endDir, h]

lemma relabelTime_mem (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c) :
    relabelTime r r' c t ∈ slabTimes (c.map σ τ) := by
  rcases c with i | i
  · simp only [slabTimes, Sum.elim_inl, Sum.map_inl, relabelTime] at ht ⊢
    split_ifs
    exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]
  · exact mem_univ _

lemma exists_relabelTime (c : Fin a ⊕ Fin l) :
    ∃ s c₀ : ℝ, (s = 1 ∨ s = -1) ∧ relabelTime r r' c = fun t => s * t + c₀ := by
  rcases c with i | i
  · cases h : r i
    exacts [⟨1, 0, .inl rfl, funext fun t => by simp [relabelTime, h]⟩,
      ⟨-1, 1, .inr rfl, funext fun t => by simp [relabelTime, h]; ring⟩]
  · cases h : r' i
    exacts [⟨1, 0, .inl rfl, funext fun t => by simp [relabelTime, h]⟩,
      ⟨-1, 0, .inr rfl, funext fun t => by simp [relabelTime, h]⟩]

lemma contDiff_relabelTime (c : Fin a ⊕ Fin l) : ContDiff ℝ ∞ (relabelTime r r' c) := by
  obtain ⟨s, c₀, -, h⟩ := exists_relabelTime (r := r) (r' := r') c
  rw [h]
  exact (contDiff_const.mul contDiff_id).add contDiff_const

/-- The velocity is the old one up to sign. -/
lemma hasDerivWithinAt_relabelCurve {v : E} (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c)
    (h : HasDerivWithinAt (γ (c.map σ τ)) v (slabTimes (c.map σ τ)) (relabelTime r r' c t)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      HasDerivWithinAt (relabelCurve σ τ r r' γ c) (s • v) (slabTimes c) t ∧
      ∀ i, c = .inl i → s = if r i then -1 else 1 := by
  obtain ⟨s, c₀, hs, hrt⟩ := exists_relabelTime (r := r) (r' := r') c
  have hd : HasDerivWithinAt (relabelTime r r' c) s (slabTimes c) t := by
    rw [hrt]
    simpa using (((hasDerivAt_id t).const_mul s).add_const c₀).hasDerivWithinAt
  refine ⟨s, hs, h.scomp t hd fun x hx => relabelTime_mem c hx, ?_⟩
  rintro i rfl
  have e₀ := congrFun hrt 0
  have e₁ := congrFun hrt 1
  cases hr : r i <;> simp [relabelTime, hr] at e₀ e₁ ⊢ <;> linarith

/-- A renumbered and reversed slab band is a slab band with the ends renumbered along. -/
theorem IsSlabBand.relabel (h : IsSlabBand e γ W) :
    IsSlabBand ((relabelEnd σ r).trans e) (relabelCurve σ τ r r' γ) (relabelCurve σ τ r r' W) := by
  have hm : ∀ c : Fin a ⊕ Fin l, MapsTo (relabelTime r r' c) (slabTimes c)
      (slabTimes (c.map σ τ)) := fun c t ht => relabelTime_mem c ht
  have hend : ∀ (γ : Fin a' ⊕ Fin l' → ℝ → E) i (b : Fin 2),
      relabelCurve σ τ r r' γ (.inl i) ((b : ℕ) : ℝ) =
        γ (.inl (relabelEnd σ r (i, b)).1) (((relabelEnd σ r (i, b)).2 : ℕ) : ℝ) := fun γ i b => by
    rw [relabelCurve, relabelTime_end (σ := σ)]
    rfl
  have hd : ∀ c, ∀ t ∈ slabTimes c, HasDerivWithinAt (γ (c.map σ τ))
      (derivWithin (γ (c.map σ τ)) (slabTimes (c.map σ τ)) (relabelTime r r' c t))
      (slabTimes (c.map σ τ)) (relabelTime r r' c t) := fun c t ht =>
    ((h.smooth _).differentiableOn (by simp) _ (hm c ht)).hasDerivWithinAt
  have hper : ∀ (γ : Fin a' ⊕ Fin l' → ℝ → E), (∀ i, Periodic (γ (.inr i)) 1) → ∀ i,
      Periodic (relabelCurve σ τ r r' γ (.inr i)) 1 := fun γ hγ i t => by
    simp only [relabelCurve, relabelTime, Sum.map_inr]
    split_ifs
    · rw [neg_add, ← sub_eq_add_neg]
      exact (hγ _).sub_eq _
    · exact hγ _ t
  exact
  { smooth := fun c => (h.smooth _).comp (contDiff_relabelTime c).contDiffOn (hm c)
    smooth_field := fun c => (h.smooth_field _).comp (contDiff_relabelTime c).contDiffOn (hm c)
    periodic := hper γ h.periodic
    periodic_field := hper W h.periodic_field
    independent := fun c t ht => by
      obtain ⟨s, hs, hv, -⟩ := hasDerivWithinAt_relabelCurve c ht (hd c t ht)
      rw [hv.derivWithin (uniqueDiffOn_slabTimes c t ht)]
      have hi := h.independent _ _ (hm c ht)
      refine LinearIndependent.pair_iff.2 fun x y he => ?_
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi (x * s) y (by
        rw [mul_smul]; exact he)
      exact ⟨(mul_eq_zero.1 h1).resolve_right (by rcases hs with rfl | rfl <;> norm_num), h2⟩
    eq_imp := fun c d s hs t ht he => by
      obtain ⟨hcd, h'⟩ := h.eq_imp _ _ _ (hm c hs) _ (hm d ht) he
      rcases c with i | i <;> rcases d with j | j <;> simp at hcd <;> subst hcd
      · rcases h' with h' | ⟨⟨k, hk⟩, -⟩
        · refine ⟨rfl, .inl ?_⟩
          simp only [relabelTime] at h'
          split_ifs at h' <;> linarith
        · simp at hk
      · refine ⟨rfl, ?_⟩
        rcases h' with h' | ⟨-, k, hk⟩
        · left
          simp only [relabelTime] at h'
          split_ifs at h' <;> linarith
        · refine .inr ⟨⟨i, rfl⟩, if r' i then -k else k, ?_⟩
          simp only [relabelTime] at hk
          split_ifs at hk ⊢ <;> push_cast <;> linarith
    arc_mem_slab := fun i t ht => by
      refine h.arc_mem_slab (σ i) _ ?_
      simp only [relabelTime]
      split_ifs
      exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]
    circle_mem_slab := fun i t => h.circle_mem_slab (τ i) _
    end_height := fun i b => by rw [hend γ i b]; exact h.end_height _ _
    bottom_strictMono := fun j k hjk => by
      simp only [hend, Equiv.symm_trans_apply, Equiv.apply_symm_apply, Prod.mk.eta]
      exact h.bottom_strictMono hjk
    top_strictMono := fun j k hjk => by
      simp only [hend, Equiv.symm_trans_apply, Equiv.apply_symm_apply, Prod.mk.eta]
      exact h.top_strictMono hjk
    transverse := fun i b => by
      have hb : ((b : ℕ) : ℝ) ∈ slabTimes (a := a) (l := l) (.inl i) := by
        fin_cases b <;> simp [slabTimes]
      obtain ⟨s, -, hv, hs⟩ := hasDerivWithinAt_relabelCurve (.inl i) hb (hd (.inl i) _ hb)
      have hv' : derivWithin (relabelCurve σ τ r r' γ (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) =
          _ := hv.derivWithin (uniqueDiffOn_Icc_zero_one _ hb)
      rw [hv', relabelTime_end (σ := σ), hs i rfl, PiLp.smul_apply, smul_eq_mul]
      have ht := h.transverse (relabelEnd σ r (i, b)).1 (relabelEnd σ r (i, b)).2
      rw [Prod.mk.eta, endDir_relabelEnd] at ht
      show 0 < faceSign (e (relabelEnd σ r (i, b))) * _
      simp only [slabTimes, Sum.map_inl, Sum.elim_inl]
      cases hr : r i <;> simp [hr, relabelEnd] at ht ⊢ <;> linarith
    end_field := fun i b => by rw [hend W i b]; exact h.end_field _ _ }

/-- A renumbered and reversed straight band is straight. -/
theorem IsStraightBand.relabel (h : IsStraightBand e γ W) :
    IsStraightBand ((relabelEnd σ r).trans e) (relabelCurve σ τ r r' γ)
      (relabelCurve σ τ r r' W) where
  toIsSlabBand := h.toIsSlabBand.relabel
  contDiff c := (h.contDiff _).comp (contDiff_relabelTime c)
  contDiff_field c := (h.contDiff_field _).comp (contDiff_relabelTime c)
  straight := by
    obtain ⟨η, hη, hs⟩ := h.straight
    refine ⟨η, hη, fun i b t ht => ?_⟩
    have habs : |relabelTime r r' (.inl i) t - (((relabelEnd σ r (i, b)).2 : ℕ) : ℝ)| < η := by
      rw [← relabelTime_end (r' := r')]
      cases hr : r i <;> simp [relabelTime, hr]
      · exact ht
      · rwa [abs_sub_comm]
    have := hs (relabelEnd σ r (i, b)).1 (relabelEnd σ r (i, b)).2 _ habs
    rwa [Prod.mk.eta, slabEndParam_relabelEnd] at this

/-- A renumbered and reversed family is a family. -/
theorem IsSlabFamily.relabel {F G : Fin a' ⊕ Fin l' → ℝ × ℝ → E} (h : IsSlabFamily e F G) :
    IsSlabFamily ((relabelEnd σ r).trans e)
      (fun c p => relabelCurve σ τ r r' (fun c t => F c (p.1, t)) c p.2)
      fun c p => relabelCurve σ τ r r' (fun c t => G c (p.1, t)) c p.2 where
  smooth c := (h.smooth _).comp
    (contDiff_fst.prodMk ((contDiff_relabelTime c).comp contDiff_snd)).contDiffOn
    fun _ hp => ⟨mem_univ _, relabelTime_mem c hp.2⟩
  smooth_field c := (h.smooth_field _).comp
    (contDiff_fst.prodMk ((contDiff_relabelTime c).comp contDiff_snd)).contDiffOn
    fun _ hp => ⟨mem_univ _, relabelTime_mem c hp.2⟩
  band u := (h.band u).relabel

/-- Homotopies are carried along. -/
theorem SlabHomotopic.relabel
    {p q : (Fin a' ⊕ Fin l' → ℝ → E) × (Fin a' ⊕ Fin l' → ℝ → E)} (h : SlabHomotopic e p q) :
    SlabHomotopic ((relabelEnd σ r).trans e)
      (relabelCurve σ τ r r' p.1, relabelCurve σ τ r r' p.2)
      (relabelCurve σ τ r r' q.1, relabelCurve σ τ r r' q.2) := by
  obtain ⟨F, G, hF, h⟩ := h
  exact ⟨_, _, hF.relabel, fun c t ht => h _ _ (relabelTime_mem c ht)⟩

end Canon
