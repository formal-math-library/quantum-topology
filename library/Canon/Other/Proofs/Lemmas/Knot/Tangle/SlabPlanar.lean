import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening

/-!
# Planar slab bands

A planar band lies in the plane of the front projection and is framed by the line of sight, so its
projection is embedded. It is straightened among planar bands.

## Main results

* `Canon.IsPlanarBand.exists_straight`
* `Canon.IsPlanarBand.lift`
* `Canon.IsPlanarBand.isGeneric_lift`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ}

/-- The curves make a band in the plane of the projection, framed by the line of sight. -/
structure IsPlanarBand (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ : Fin a ⊕ Fin l → ℝ → E) : Prop where
  band : IsSlabBand e γ fun _ _ => sightVector
  apply_one : ∀ c, ∀ t ∈ slabTimes c, γ c t 1 = 0

/-- The curves are the ends of a smooth family of planar bands that moves only the arcs, within
`ρ` of their ends. -/
def PlanarHomotopic (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (ρ : ℝ)
    (γ γ' : Fin a ⊕ Fin l → ℝ → E) : Prop :=
  ∃ F : Fin a ⊕ Fin l → ℝ × ℝ → E, (∀ c, ContDiffOn ℝ ∞ (F c) (univ ×ˢ slabTimes c)) ∧
    (∀ u, IsPlanarBand e fun c t => F c (u, t)) ∧
      (∀ c, ∀ t ∈ slabTimes c, F c (0, t) = γ c t ∧ F c (1, t) = γ' c t) ∧
      (∀ u i t, (∀ b, ρ ≤ slabEndParam b t) → F (.inl i) (u, t) = γ (.inl i) t) ∧
      ∀ u i t, F (.inr i) (u, t) = γ (.inr i) t

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ γ' : Fin a ⊕ Fin l → ℝ → E}

namespace IsPlanarBand

/-- The conditions depend only on the values on the parameters. -/
lemma congr (h : IsPlanarBand e γ) (hγ : ∀ c, EqOn (γ' c) (γ c) (slabTimes c)) :
    IsPlanarBand e γ' :=
  ⟨h.band.congr hγ fun _ _ _ => rfl, fun c t ht => by rw [hγ c ht]; exact h.apply_one c t ht⟩

/-- Every planar band is straightened by two planar homotopies. -/
theorem exists_straight (h : IsPlanarBand e γ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ γ₁ γ₂, PlanarHomotopic e ρ γ γ₁ ∧ PlanarHomotopic e ρ γ₁ γ₂ ∧
      IsStraightBand e γ₂ (fun _ _ => sightVector) ∧ IsPlanarBand e γ₂ := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have z : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have o : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hs1 : ∀ x : Fin n ⊕ Fin m, tangleBoundaryPoint x 1 = 0 := fun x => by
    cases x <;> simp [tangleBoundaryPoint]
  have hfield : ∀ ε r : ℝ, verticalField ε r (fun (_ : Fin a ⊕ Fin l) (_ : ℝ) => sightVector) =
      fun _ _ => sightVector := fun ε r => by
    funext c t; cases c <;> simp [verticalField]
  have hF : IsSlabFamily e (fun c x => γ c x.2) (fun _ _ => sightVector) :=
    ⟨fun c => (h.band.smooth c).comp contDiff_snd.contDiffOn fun _ hx => hx.2,
      fun c => contDiffOn_const, fun _ => h.band⟩
  obtain ⟨ε, ⟨hε, hε4⟩, hερ, hε0⟩ := ((hF.eventually_verticalised.and (show ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ε ≤ 1 / 4 from nhdsWithin_le_nhds (eventually_le_nhds (by norm_num)))).and
      ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ρ from nhdsWithin_le_nhds (eventually_le_nhds hρ)).and
        eventually_mem_nhdsWithin)).exists
  set γ₁ := verticalCurve e ε 1 γ
  have h₁ : ∀ r ∈ Icc (0 : ℝ) 1, IsPlanarBand e (verticalCurve e ε r γ) := fun r hr => by
    refine ⟨hfield ε r ▸ hε 0 ⟨le_rfl, zero_le_one⟩ r hr, fun c t ht => ?_⟩
    rcases c with i | i
    · simp [verticalCurve, h.apply_one (.inl i) t ht,
        show γ (.inl i) 0 1 = 0 from h.apply_one (.inl i) 0 (by simp [slabTimes]),
        show γ (.inl i) 1 1 = 0 from h.apply_one (.inl i) 1 (by simp [slabTimes])]
    · exact h.apply_one (.inr i) t ht
  have hv₁ : IsVerticalNear e (slowRadius ε) γ₁ fun _ _ => sightVector :=
    hfield ε 1 ▸ isVerticalNear_verticalCurve hε0 hε4
  have hF₁ : IsSlabFamily e (fun c x => γ₁ c x.2) (fun _ _ => sightVector) :=
    ⟨fun c => ((h₁ 1 ⟨zero_le_one, le_rfl⟩).band.smooth c).comp contDiff_snd.contDiffOn
        fun _ hx => hx.2, fun c => contDiffOn_const,
      fun _ => (h₁ 1 ⟨zero_le_one, le_rfl⟩).band⟩
  obtain ⟨c₀, hc₀, hfar⟩ := hF₁.exists_faceDistance (slowRadius_pos hε0)
  set δ := min (slowRadius ε) c₀
  have hδ : 0 < δ ∧ δ ≤ slowRadius ε ∧ δ / 2 < c₀ :=
    ⟨lt_min (slowRadius_pos hε0) hc₀, min_le_left _ _, by linarith [min_le_right (slowRadius ε) c₀]⟩
  have hδ₀ : slowRadius ε ≤ 1 / 4 := by linarith [slowRadius_lt (ε := ε) hε0]
  have h₂ : ∀ r ∈ Icc (0 : ℝ) 1, IsPlanarBand e (shiftCurve e δ r γ₁) := fun r hr => by
    refine ⟨(h₁ 1 ⟨zero_le_one, le_rfl⟩).band.shifted hv₁ hδ₀ hδ.1 hδ.2.1 hδ.2.2
      (hfar 0 ⟨le_rfl, zero_le_one⟩).1 (hfar 0 ⟨le_rfl, zero_le_one⟩).2 hr, fun c t ht => ?_⟩
    have hγ₁ := (h₁ 1 ⟨zero_le_one, le_rfl⟩).apply_one
    rcases c with i | i
    · simp [shiftCurve, hs1, show γ₁ (.inl i) t 1 = 0 from hγ₁ (.inl i) t ht,
        show γ₁ (.inl i) 0 1 = 0 from hγ₁ (.inl i) 0 (by simp [slabTimes]),
        show γ₁ (.inl i) 1 1 = 0 from hγ₁ (.inl i) 1 (by simp [slabTimes])]
    · exact hγ₁ (.inr i) t ht
  set γ₂ := extendEnds e (shiftCurve e δ 1 γ₁)
  have hp₂ : IsPlanarBand e γ₂ :=
    (h₂ 1 ⟨zero_le_one, le_rfl⟩).congr fun c => extendEnds_eqOn c
  have hw : ∀ i b t, t ∈ Icc (0 : ℝ) 1 → slabEndParam b t ≤ δ / 4 →
      shiftCurve e δ 1 γ₁ (.inl i) t = endLine (e (i, b)) (slabEndParam b t) := by
    intro i b t ht hb
    rw [shiftCurve_eq_of_lt hδ.1 (by linarith [hδ.1, hδ.2.1]), shiftWeight_eq hδ.1 hb]
    simp only [(hv₁ i b t ht (by linarith [hδ.1, hδ.2.1])).1, endLine]
    rw [one_smul]
    abel
  have hη : 0 < δ / 4 ∧ δ / 4 < 1 / 2 := ⟨by linarith [hδ.1], by linarith [hδ.2.1]⟩
  have hsm : ∀ c, ContDiff ℝ ∞ (γ₂ c) := by
    rintro (i | i)
    · have key := contDiff_extension (η := δ / 4)
        (f := fun p : ℝ × ℝ => shiftCurve e δ 1 γ₁ (.inl i) p.2)
        (A := fun p => endLine (e (i, 0)) (slabEndParam 0 p.2))
        (B := fun p => endLine (e (i, 1)) (slabEndParam 1 p.2))
        (((h₂ 1 ⟨zero_le_one, le_rfl⟩).band.smooth (.inl i)).comp contDiff_snd.contDiffOn
          fun _ hx => hx.2)
        ((contDiff_endLine _).comp ((contDiff_slabEndParam 0).comp contDiff_snd))
        ((contDiff_endLine _).comp ((contDiff_slabEndParam 1).comp contDiff_snd)) hη.1 hη.2
        (fun u t ht => hw i 0 t ⟨ht.1, by linarith [ht.2, hη.2]⟩
          (by norm_num [slabEndParam, endDir]; linarith [ht.2]))
        (fun u t ht => hw i 1 t ⟨by linarith [ht.1, hη.2], ht.2⟩
          (by norm_num [slabEndParam, endDir]; linarith [ht.1]))
      exact key.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    · exact contDiffOn_univ.1 ((h₂ 1 ⟨zero_le_one, le_rfl⟩).band.smooth (.inr i))
  refine ⟨γ₁, γ₂,
    ⟨fun c p => verticalCurve e ε (σ p.1) γ c p.2,
      fun c => (hF.contDiffOn_verticalCurve hε0 contDiff_id hσ c).1,
      fun u => h₁ (σ u) (hσI u), fun c t _ => ⟨?_, by simp [γ₁, o]⟩,
      fun u i t hb => (verticalCurve_eq_self (W := fun _ _ => sightVector) hε0
        fun b => hερ.trans (hb b)).1, fun u i t => rfl⟩,
    ⟨fun c p => shiftCurve e δ (σ p.1) γ₁ c p.2,
      fun c => hF₁.contDiffOn_shiftCurve δ contDiff_id hσ c,
      fun u => h₂ (σ u) (hσI u), fun c t ht => ⟨?_, ?_⟩,
      fun u i t hb => shiftCurve_eq_self hδ.1 fun b => by
        linarith [hb b, hδ.1, hδ.2.1, slowRadius_lt (ε := ε) hε0],
      fun u i t => rfl⟩,
    ⟨hp₂.band, hsm, fun c => contDiff_const, δ / 4, hη.1, fun i b t ht => ⟨?_, rfl⟩⟩, hp₂⟩
  · rcases c with i | i <;> simp [z, verticalCurve, endWeight]
  · rcases c with i | i <;> simp [z, shiftCurve, shiftWeight]
  · simp only [show γ₂ c t = _ from extendEnds_eqOn c ht, o]
  · have hp := slabEndParam_le_of_abs ht
    have ht' := abs_lt.1 ht
    show extendEnds e (shiftCurve e δ 1 γ₁) (.inl i) t = _
    simp only [extendEnds]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at ht'
      simp only [if_neg (show ¬ 1 < t by linarith [hη.2])]
      by_cases h0 : t < 0
      · simp [h0]
      · simp only [if_neg h0]
        exact hw i 0 t ⟨not_lt.1 h0, by linarith [hη.2]⟩ hp
    · simp only [Fin.val_one, Nat.cast_one] at ht'
      simp only [if_neg (show ¬ t < 0 by linarith [hη.2])]
      by_cases h1 : 1 < t
      · simp [h1]
      · simp only [if_neg h1]
        exact hw i 1 t ⟨by linarith [hη.2], not_lt.1 h1⟩ hp

/-- The velocity of a planar band is not along the line of sight. -/
lemma frontProjection_derivWithin_ne_zero (h : IsPlanarBand e γ) (c : Fin a ⊕ Fin l) {t : ℝ}
    (ht : t ∈ slabTimes c) : frontProjection (derivWithin (γ c) (slabTimes c) t) ≠ 0 := by
  intro h0
  have e0 : derivWithin (γ c) (slabTimes c) t 0 = 0 := congrArg Prod.fst h0
  have e2 : derivWithin (γ c) (slabTimes c) t 2 = 0 := congrArg Prod.snd h0
  have := (LinearIndependent.pair_iff.1 (h.band.independent c t ht) 1
    (derivWithin (γ c) (slabTimes c) t 1) (by
      ext j; fin_cases j <;> simp [e0, e2, sightVector])).1
  norm_num at this

variable {p g W : Fin a ⊕ Fin 0 → ℝ → E}

/-- A planar band of arcs covers no point of its plane twice. -/
lemma eq_of_apply_eq (h : IsPlanarBand e p) {i j : Fin a} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : p (.inl i) s 0 = p (.inl j) t 0)
    (h2 : p (.inl i) s 2 = p (.inl j) t 2) : i = j ∧ s = t := by
  have he : p (.inl i) s = p (.inl j) t := by
    ext k
    fin_cases k
    exacts [h0, (h.apply_one (.inl i) s hs).trans (h.apply_one (.inl j) t ht).symm, h2]
  obtain ⟨hij, hst | ⟨⟨k, hk⟩, -⟩⟩ := h.band.eq_imp (.inl i) (.inl j) s hs t ht he
  · exact ⟨Sum.inl_injective hij, hst⟩
  · cases hk

/-- Curves over a planar band, with fields that are the line of sight or independent of the
velocity, make a band. -/
theorem lift (h : IsPlanarBand e p) (hg : ∀ c, ContDiffOn ℝ ∞ (g c) (slabTimes c))
    (hW : ∀ c, ContDiffOn ℝ ∞ (W c) (slabTimes c))
    (hfront : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      g (.inl i) t 0 = p (.inl i) t 0 ∧ g (.inl i) t 2 = p (.inl i) t 2)
    (hind : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, W (.inl i) t = sightVector ∨
      LinearIndependent ℝ ![derivWithin (g (.inl i)) (Icc 0 1) t, W (.inl i) t])
    (hend : ∀ i (b : Fin 2), W (.inl i) ((b : ℕ) : ℝ) = sightVector) : IsSlabBand e g W := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hder : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 3, j ≠ 1 →
      derivWithin (g (.inl i)) (Icc 0 1) t j = derivWithin (p (.inl i)) (Icc 0 1) t j := by
    intro i t ht j hj
    have h₁ : ∀ f : ℝ → E, ContDiffOn ℝ ∞ f (Icc 0 1) →
        HasDerivWithinAt (fun u => f u j) (derivWithin f (Icc 0 1) t j) (Icc 0 1) t := fun f hf =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
        (hf.differentiableOn (by simp) t ht).hasDerivWithinAt
    refine (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ ((h₁ _ (hg (.inl i))).congr (fun u hu => ?_)
      ?_) (h₁ _ (h.band.smooth (.inl i)))
    all_goals fin_cases j
    exacts [(hfront i u hu).1.symm, absurd rfl hj, (hfront i u hu).2.symm,
      (hfront i t ht).1.symm, absurd rfl hj, (hfront i t ht).2.symm]
  exact
  { smooth := hg
    smooth_field := hW
    periodic := fun i => i.elim0
    periodic_field := fun i => i.elim0
    independent := by
      rintro (i | i) t ht
      swap
      · exact i.elim0
      rcases hind i t ht with he | he
      · rw [he]
        refine LinearIndependent.pair_iff.2 fun r s hrs => ?_
        have e0 := congrArg (fun x : E => x 0) hrs
        have e1 := congrArg (fun x : E => x 1) hrs
        have e2 := congrArg (fun x : E => x 2) hrs
        simp [slabTimes, sightVector, hder i t ht 0 (by decide), hder i t ht 2 (by decide)]
          at e0 e1 e2
        have hr : r = 0 := by
          by_contra hr
          exact h.frontProjection_derivWithin_ne_zero (.inl i) ht
            (Prod.ext (e0.resolve_left hr) (e2.resolve_left hr))
        exact ⟨hr, by simpa [hr] using e1⟩
      · exact he
    eq_imp := by
      rintro (i | i) (j | j) s hs t ht he <;> (try exact i.elim0) <;> (try exact j.elim0)
      obtain ⟨rfl, rfl⟩ := h.eq_of_apply_eq hs ht
        (by rw [← (hfront i s hs).1, ← (hfront j t ht).1, he])
        (by rw [← (hfront i s hs).2, ← (hfront j t ht).2, he])
      exact ⟨rfl, .inl rfl⟩
    arc_mem_slab := fun i t ht => by
      rw [(hfront i t (Ioo_subset_Icc_self ht)).2]; exact h.band.arc_mem_slab i t ht
    circle_mem_slab := fun i => i.elim0
    end_height := fun i b => by rw [(hfront i _ (hb b)).2]; exact h.band.end_height i b
    bottom_strictMono := fun j k hjk => by
      simp only [(hfront _ _ (hb _)).1]; exact h.band.bottom_strictMono hjk
    top_strictMono := fun j k hjk => by
      simp only [(hfront _ _ (hb _)).1]; exact h.band.top_strictMono hjk
    transverse := fun i b => by
      rw [hder i _ (hb b) 2 (by decide)]; exact h.band.transverse i b
    end_field := fun i b => by rw [hend i b]; simp [sightVector] }

/-- A straight band over a planar band of arcs has a generic projection, which covers no point
twice. -/
theorem isGeneric_lift (h : IsPlanarBand e p) (hs : IsStraightBand e g W)
    (hfront : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      g (.inl i) t 0 = p (.inl i) t 0 ∧ g (.inl i) t 2 = p (.inl i) t 2) :
    hs.tangle.IsGeneric ∧ ∀ x y, x.2 ∈ hs.tangle.domain x.1 → y.2 ∈ hs.tangle.domain y.1 →
      hs.tangle.Meets x y → x = y := by
  have hmeet : ∀ x y, x.2 ∈ hs.tangle.domain x.1 → y.2 ∈ hs.tangle.domain y.1 →
      hs.tangle.Meets x y → x = y := by
    rintro ⟨i | i, s⟩ ⟨j | j, t⟩ hx hy hm <;> (try exact Fin.elim0 i) <;> (try exact Fin.elim0 j)
    obtain ⟨rfl, rfl⟩ := h.eq_of_apply_eq (i := i) (j := j) hx hy
      ((hfront i s hx).1.symm.trans ((congrArg Prod.fst hm).trans (hfront j t hy).1))
      ((hfront i s hx).2.symm.trans ((congrArg Prod.snd hm).trans (hfront j t hy).2))
    rfl
  refine ⟨⟨fun c t ht => ?_, fun x y z hx hy _ hxy _ => .inl (hmeet x y hx hy hxy),
    fun x y hx hy hne hm => absurd (hmeet x y hx hy hm) hne⟩, hmeet⟩
  rcases c with i | i
  swap
  · exact Fin.elim0 i
  intro h0
  have hsh := ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))
    ).hasFDerivAt.comp_hasDerivAt t ((hs.contDiff (.inl i)).differentiable (by simp) t).hasDerivAt
  replace h0 := hsh.deriv.symm.trans h0
  refine h.frontProjection_derivWithin_ne_zero (.inl i) ht ?_
  have hd : ∀ j : Fin 3, j ≠ 1 → derivWithin (p (.inl i)) (Icc 0 1) t j =
      deriv (g (.inl i)) t j := fun j hj => by
    refine (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
        ((h.band.smooth (.inl i)).differentiableOn (by simp) t ht).hasDerivWithinAt).congr
          (fun u hu => ?_) ?_)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
        ((hs.contDiff (.inl i)).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    all_goals fin_cases j
    exacts [(hfront i u hu).1, absurd rfl hj, (hfront i u hu).2,
      (hfront i t ht).1, absurd rfl hj, (hfront i t ht).2]
  exact Prod.ext ((hd 0 (by decide)).trans (congrArg Prod.fst h0))
    ((hd 2 (by decide)).trans (congrArg Prod.snd h0))

end IsPlanarBand

end Canon
