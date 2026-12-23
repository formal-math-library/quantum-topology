import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedMotion

/-!
# Framed bands in the slab

A slab band is given by curves with fields along them, the arcs ending transversally on the two
faces of the slab, in a prescribed order of the first coordinate. At an end the field is horizontal
and points into the half plane that contains both the first coordinate direction and the line of
sight. A straight band is vertical with unit speed near the standard boundary points and carries
the line of sight there, so it is a tangle with a framing.

Slab bands are compared by smooth families.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ}

/-- The parameters of a component of a slab band. -/
def slabTimes : Fin a ⊕ Fin l → Set ℝ := Sum.elim (fun _ => Icc (0 : ℝ) 1) fun _ => univ

lemma uniqueDiffOn_slabTimes (c : Fin a ⊕ Fin l) : UniqueDiffOn ℝ (slabTimes c) := by
  cases c
  exacts [uniqueDiffOn_Icc_zero_one, uniqueDiffOn_univ]

lemma Icc_subset_slabTimes (c : Fin a ⊕ Fin l) : Icc (0 : ℝ) 1 ⊆ slabTimes c := by
  cases c
  exacts [subset_rfl, subset_univ _]

/-- The direction into the slab at a boundary point. -/
def faceSign : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) fun _ => -1

lemma faceSign_mul_self (p : Fin n ⊕ Fin m) : faceSign p * faceSign p = 1 := by
  cases p <;> simp [faceSign]

/-- The direction into the unit interval at an end. -/
def endDir (b : Fin 2) : ℝ := 1 - 2 * ((b : ℕ) : ℝ)

lemma endDir_mul_self (b : Fin 2) : endDir b * endDir b = 1 := by
  fin_cases b <;> norm_num [endDir]

/-- The distance along the unit interval from an end, negative outside. -/
def slabEndParam (b : Fin 2) (t : ℝ) : ℝ := endDir b * (t - ((b : ℕ) : ℝ))

@[simp] lemma slabEndParam_self (b : Fin 2) : slabEndParam b ((b : ℕ) : ℝ) = 0 := by
    simp [slabEndParam]

/-- The vertical line through a boundary point, run through with unit speed. -/
def endLine (p : Fin n ⊕ Fin m) (s : ℝ) : E :=
  tangleBoundaryPoint p + EuclideanSpace.single 2 (faceSign p * s)

/-- The conditions on a slab band with the ends numbered by `e`. -/
structure IsSlabBand (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ W : Fin a ⊕ Fin l → ℝ → E) :
    Prop where
  smooth : ∀ c, ContDiffOn ℝ ∞ (γ c) (slabTimes c)
  smooth_field : ∀ c, ContDiffOn ℝ ∞ (W c) (slabTimes c)
  periodic : ∀ i, Periodic (γ (.inr i)) 1
  periodic_field : ∀ i, Periodic (W (.inr i)) 1
  independent : ∀ c, ∀ t ∈ slabTimes c,
    LinearIndependent ℝ ![derivWithin (γ c) (slabTimes c) t, W c t]
  eq_imp : ∀ c d, ∀ s ∈ slabTimes c, ∀ t ∈ slabTimes d, γ c s = γ d t →
    c = d ∧ (s = t ∨ (∃ i, c = .inr i) ∧ ∃ j : ℤ, t = s + j)
  arc_mem_slab : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ (.inl i) t 2 ∈ Ioo (0 : ℝ) 1
  circle_mem_slab : ∀ i t, γ (.inr i) t 2 ∈ Ioo (0 : ℝ) 1
  end_height : ∀ i (b : Fin 2),
    γ (.inl i) ((b : ℕ) : ℝ) 2 = tangleBoundaryPoint (e (i, b)) 2
  bottom_strictMono : StrictMono fun j : Fin n =>
    γ (.inl (e.symm (.inl j)).1) (((e.symm (.inl j)).2 : ℕ) : ℝ) 0
  top_strictMono : StrictMono fun j : Fin m =>
    γ (.inl (e.symm (.inr j)).1) (((e.symm (.inr j)).2 : ℕ) : ℝ) 0
  transverse : ∀ i (b : Fin 2), 0 < faceSign (e (i, b)) *
    (endDir b * derivWithin (γ (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) 2)
  end_field : ∀ i (b : Fin 2), W (.inl i) ((b : ℕ) : ℝ) 2 = 0 ∧
    W (.inl i) ((b : ℕ) : ℝ) 1 < W (.inl i) ((b : ℕ) : ℝ) 0

/-- A slab band that runs vertically with unit speed, framed by the line of sight, near its ends at
the standard boundary points. -/
structure IsStraightBand (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ W : Fin a ⊕ Fin l → ℝ → E) :
    Prop extends IsSlabBand e γ W where
  contDiff : ∀ c, ContDiff ℝ ∞ (γ c)
  contDiff_field : ∀ c, ContDiff ℝ ∞ (W c)
  straight : ∃ η > (0 : ℝ), ∀ i (b : Fin 2) t, |t - ((b : ℕ) : ℝ)| < η →
    γ (.inl i) t = endLine (e (i, b)) (slabEndParam b t) ∧ W (.inl i) t = sightVector

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W γ' W' : Fin a ⊕ Fin l → ℝ → E}

namespace IsSlabBand

lemma ne_smul (h : IsSlabBand e γ W) (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c) (r : ℝ) :
    W c t ≠ r • derivWithin (γ c) (slabTimes c) t := fun he => by
  have := LinearIndependent.pair_iff.1 (h.independent c t ht) r (-1) (by rw [he]; module)
  norm_num at this

lemma deriv_ne_zero (h : IsSlabBand e γ W) (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c) :
    derivWithin (γ c) (slabTimes c) t ≠ 0 := fun he => by
  simpa [he] using LinearIndependent.pair_iff.1 (h.independent c t ht) 1 0

/-- The conditions depend only on the values on the parameters. -/
lemma congr (h : IsSlabBand e γ W) (hγ : ∀ c, EqOn (γ' c) (γ c) (slabTimes c))
    (hW : ∀ c, EqOn (W' c) (W c) (slabTimes c)) : IsSlabBand e γ' W' := by
  have hI : ∀ i, EqOn (γ' (.inl i)) (γ (.inl i)) (Icc 0 1) := fun i => hγ _
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  exact
  { smooth := fun c => (h.smooth c).congr (hγ c)
    smooth_field := fun c => (h.smooth_field c).congr (hW c)
    periodic := fun i t => by
      rw [hγ (.inr i) (mem_univ (t + 1)), hγ (.inr i) (mem_univ t)]; exact h.periodic i t
    periodic_field := fun i t => by
      rw [hW (.inr i) (mem_univ (t + 1)), hW (.inr i) (mem_univ t)]; exact h.periodic_field i t
    independent := fun c t ht => by
      rw [derivWithin_congr (hγ c) (hγ c ht), hW c ht]; exact h.independent c t ht
    eq_imp := fun c d s hs t ht he => h.eq_imp c d s hs t ht (by
      rwa [hγ c hs, hγ d ht] at he)
    arc_mem_slab := fun i t ht => by
      rw [hI i (Ioo_subset_Icc_self ht)]; exact h.arc_mem_slab i t ht
    circle_mem_slab := fun i t => by
      rw [hγ (.inr i) (mem_univ t)]; exact h.circle_mem_slab i t
    end_height := fun i b => by rw [hI i (hb b)]; exact h.end_height i b
    bottom_strictMono := fun j k hjk => by
      simp only [hI _ (hb _)]; exact h.bottom_strictMono hjk
    top_strictMono := fun j k hjk => by
      simp only [hI _ (hb _)]; exact h.top_strictMono hjk
    transverse := fun i b => by
      rw [derivWithin_congr (hI i) (hI i (hb b))]; exact h.transverse i b
    end_field := fun i b => by rw [hW (.inl i) (hb b)]; exact h.end_field i b }

end IsSlabBand

namespace IsStraightBand

lemma derivWithin_eq (h : IsStraightBand e γ W) (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c) :
    derivWithin (γ c) (slabTimes c) t = deriv (γ c) t :=
  (((h.contDiff c).differentiable (by simp)) t).derivWithin (uniqueDiffOn_slabTimes c t ht)

/-- The tangle of a straight band. -/
@[simps]
def tangle (h : IsStraightBand e γ W) : Tangle n m where
  numArcs := a
  numCircles := l
  arc i := γ (.inl i)
  circle i := γ (.inr i)
  contDiff_arc i := h.contDiff (.inl i)
  contDiff_circle i := h.contDiff (.inr i)
  periodic_circle i := h.periodic i
  deriv_arc_ne_zero i t ht := h.derivWithin_eq (.inl i) ht ▸ h.deriv_ne_zero (.inl i) ht
  deriv_circle_ne_zero i t :=
    h.derivWithin_eq (.inr i) (mem_univ t) ▸ h.deriv_ne_zero (.inr i) (mem_univ t)
  injOn := by
    have hsub : ∀ c : Fin a ⊕ Fin l,
        Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) c ⊆ slabTimes c := fun c => by
      cases c
      exacts [subset_rfl, subset_univ _]
    rintro ⟨c, s⟩ hs ⟨d, t⟩ ht he
    obtain ⟨rfl, h'⟩ := h.eq_imp c d s (hsub c hs) t (hsub d ht) (by
      rcases c with i | i <;> rcases d with j | j <;> exact he)
    rcases h' with rfl | ⟨⟨i, rfl⟩, j, rfl⟩
    · rfl
    · have hlt : |(j : ℝ)| < 1 := abs_lt.2
        ⟨by have := hs.2; have := ht.1; simp at *; linarith,
          by have := hs.1; have := ht.2; simp at *; linarith⟩
      rw [show j = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)]
      simp
  arc_mem_slab i := h.arc_mem_slab i
  circle_mem_slab i := h.circle_mem_slab i
  endpoint := e
  arc_endpoint i b := by
    obtain ⟨η, hη, hs⟩ := h.straight
    rw [(hs i b ((b : ℕ) : ℝ) (by simpa using hη)).1]
    simp [endLine]
  vertical_near_endpoint i b := by
    obtain ⟨η, hη, hs⟩ := h.straight
    refine ⟨η, hη, fun t _ ht => ?_⟩
    rw [(hs i b t ht).1, (hs i b ((b : ℕ) : ℝ) (by simpa using hη)).1]
    simp [endLine]

/-- The field of a straight band frames its tangle. -/
lemma exists_isEndFramed (h : IsStraightBand e γ W) :
    ∃ η > 0, h.tangle.IsEndFramed γ η W := by
  obtain ⟨η, hη, hs⟩ := h.straight
  refine ⟨η, hη, h.contDiff_field, fun i => h.periodic_field i, fun c t ht r => ?_,
    fun i b t ht => (hs i b t ht).2⟩
  exact h.derivWithin_eq c (Icc_subset_slabTimes c ht) ▸
    h.ne_smul c (Icc_subset_slabTimes c ht) r

end IsStraightBand

/-- A smooth family of slab bands. -/
structure IsSlabFamily (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (F G : Fin a ⊕ Fin l → ℝ × ℝ → E) : Prop where
  smooth : ∀ c, ContDiffOn ℝ ∞ (F c) (univ ×ˢ slabTimes c)
  smooth_field : ∀ c, ContDiffOn ℝ ∞ (G c) (univ ×ˢ slabTimes c)
  band : ∀ u, IsSlabBand e (fun c t => F c (u, t)) fun c t => G c (u, t)

namespace IsSlabFamily

variable {F G : Fin a ⊕ Fin l → ℝ × ℝ → E}

/-- A family with a smooth change of time. -/
lemma comp_time (h : IsSlabFamily e F G) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsSlabFamily e (fun c p => F c (φ p.1, p.2)) fun c p => G c (φ p.1, p.2) where
  smooth c := (h.smooth c).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp => ⟨mem_univ _, hp.2⟩
  smooth_field c := (h.smooth_field c).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp => ⟨mem_univ _, hp.2⟩
  band u := h.band (φ u)

end IsSlabFamily

/-- Two slab bands are the ends of one smooth family. -/
def SlabHomotopic (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m)
    (p q : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)) : Prop :=
  ∃ F G, IsSlabFamily e F G ∧ ∀ c, ∀ t ∈ slabTimes c,
    (F c (0, t) = p.1 c t ∧ G c (0, t) = p.2 c t) ∧ F c (1, t) = q.1 c t ∧ G c (1, t) = q.2 c t

namespace SlabHomotopic

variable {p q r : (Fin a ⊕ Fin l → ℝ → E) × (Fin a ⊕ Fin l → ℝ → E)}

/-- A slab band is homotopic to itself. -/
lemma refl (h : IsSlabBand e p.1 p.2) : SlabHomotopic e p p :=
  ⟨fun c x => p.1 c x.2, fun c x => p.2 c x.2,
    ⟨fun c => (h.smooth c).comp contDiff_snd.contDiffOn fun _ hx => hx.2,
      fun c => (h.smooth_field c).comp contDiff_snd.contDiffOn fun _ hx => hx.2,
      fun _ => h⟩, fun _ _ _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩

lemma symm (h : SlabHomotopic e p q) : SlabHomotopic e q p := by
  obtain ⟨F, G, hF, h⟩ := h
  exact ⟨_, _, hF.comp_time (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id), fun c t ht =>
    by simpa using (h c t ht).symm⟩

/-- Bands with the same values on the parameters are homotopic. -/
lemma of_eqOn (h : IsSlabBand e p.1 p.2) (h₁ : ∀ c, EqOn (q.1 c) (p.1 c) (slabTimes c))
    (h₂ : ∀ c, EqOn (q.2 c) (p.2 c) (slabTimes c)) : SlabHomotopic e p q := by
  obtain ⟨F, G, hF, h'⟩ := refl h
  exact ⟨F, G, hF, fun c t ht =>
    ⟨(h' c t ht).1, (h' c t ht).2.1.trans (h₁ c ht).symm, (h' c t ht).2.2.trans (h₂ c ht).symm⟩⟩

lemma trans (h : SlabHomotopic e p q) (h' : SlabHomotopic e q r) : SlabHomotopic e p r := by
  obtain ⟨F, G, hF, hpq⟩ := h
  obtain ⟨F', G', hF', hqr⟩ := h'
  set σ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  set τ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hone : ∀ u, 1 / 3 ≤ u → σ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hzero : ∀ u, u ≤ 2 / 3 → τ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have H₁ := hF.comp_time hσ
  have H₂ := hF'.comp_time hτ
  have smooth : ∀ (c : Fin a ⊕ Fin l) (A B : ℝ × ℝ → E),
      ContDiffOn ℝ ∞ A (univ ×ˢ slabTimes c) → ContDiffOn ℝ ∞ B (univ ×ˢ slabTimes c) →
      (∀ u t, t ∈ slabTimes c → 1 / 3 ≤ u → u ≤ 2 / 3 → A (u, t) = B (u, t)) →
      ContDiffOn ℝ ∞ (fun x => if x.1 ≤ 1 / 2 then A x else B x) (univ ×ˢ slabTimes c) := by
    intro c A B hA hB he x hx
    rcases lt_or_ge x.1 (2 / 3) with hlt | hge
    · refine (hA x hx).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_fst.continuousAt.eventually_lt continuousAt_const hlt)] with y hy hy'
        by_cases hle : y.1 ≤ 1 / 2
        · rw [if_pos hle]
        · rw [if_neg hle]
          exact (he y.1 y.2 hy.2 (by linarith) hy'.le).symm
      · by_cases hle : x.1 ≤ 1 / 2
        · rw [if_pos hle]
        · rw [if_neg hle]
          exact (he x.1 x.2 hx.2 (by linarith) hlt.le).symm
    · refine (hB x hx).congr_of_eventuallyEq ?_ (if_neg (by linarith))
      filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt
        continuous_fst.continuousAt (show (1 / 2 : ℝ) < x.1 by linarith))] with y hy
      exact if_neg (not_le.2 hy)
  refine ⟨fun c x => if x.1 ≤ 1 / 2 then F c (σ x.1, x.2) else F' c (τ x.1, x.2),
    fun c x => if x.1 ≤ 1 / 2 then G c (σ x.1, x.2) else G' c (τ x.1, x.2),
    ⟨fun c => smooth c _ _ (H₁.smooth c) (H₂.smooth c) fun u t ht h₁ h₂ => ?_,
      fun c => smooth c _ _ (H₁.smooth_field c) (H₂.smooth_field c) fun u t ht h₁ h₂ => ?_,
      fun u => ?_⟩, fun c t ht => ?_⟩
  · simp only [hone u h₁, hzero u h₂, (hpq c t ht).2.1, (hqr c t ht).1.1]
  · simp only [hone u h₁, hzero u h₂, (hpq c t ht).2.2, (hqr c t ht).1.2]
  · by_cases hu : u ≤ 1 / 2
    · simp only [if_pos hu]
      exact H₁.band u
    · simp only [if_neg hu]
      exact H₂.band u
  · norm_num [show σ 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num),
      show τ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    exact ⟨(hpq c t ht).1, (hqr c t ht).2⟩

end SlabHomotopic

end Canon
