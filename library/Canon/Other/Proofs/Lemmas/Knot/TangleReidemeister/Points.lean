import Canon.Other.Proofs.Knot.Tangle.Generic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionCode

/-!
# The points of a tangle

The parameters of every component are taken in the closed unit interval, where those of a circle
name its base point twice. A tangle is then moved by giving new curves for its components.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

/-- The projection to the plane in which diagrams of tangles are drawn. -/
def frontProjection : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))

lemma frontProjection_apply (v : EuclideanSpace ℝ (Fin 3)) : frontProjection v = (v 0, v 2) := rfl

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- The whole numbers that are periods of a component: all for a circle, zero for an arc. -/
def IsPeriod (c : T.Component) (k : ℤ) : Prop := c.elim (fun _ => k = 0) fun _ => True

variable {T} {c d : T.Component} {k l : ℤ}

lemma isPeriod_zero : T.IsPeriod c 0 := by cases c <;> simp [IsPeriod]

lemma IsPeriod.neg (h : T.IsPeriod c k) : T.IsPeriod c (-k) := by
  cases c <;> simp_all [IsPeriod]

lemma IsPeriod.add (h : T.IsPeriod c k) (h' : T.IsPeriod c l) : T.IsPeriod c (k + l) := by
  cases c <;> simp_all [IsPeriod]

variable (T)

/-- New curves for the components make a tangle with the same ends. -/
structure Admits (γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ∀ c, ContDiff ℝ ∞ (γ c)
  periodic : ∀ i, Periodic (γ (.inr i)) 1
  deriv_ne_zero : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ c) t ≠ 0
  eq_imp : ∀ c d, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ c s = γ d t →
    c = d ∧ ∃ k, T.IsPeriod c k ∧ t = s + k
  arc_mem_slab : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ (.inl i) t 2 ∈ Ioo (0 : ℝ) 1
  circle_mem_slab : ∀ i t, γ (.inr i) t 2 ∈ Ioo (0 : ℝ) 1
  arc_endpoint : ∀ i (b : Fin 2),
    γ (.inl i) ((b : ℕ) : ℝ) = tangleBoundaryPoint (T.endpoint (i, b))
  vertical : ∀ i (b : Fin 2), ∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < ε →
    γ (.inl i) t 0 = γ (.inl i) ((b : ℕ) : ℝ) 0 ∧ γ (.inl i) t 1 = γ (.inl i) ((b : ℕ) : ℝ) 1

variable {T} {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}

lemma Admits.add_period (h : T.Admits γ) (hk : T.IsPeriod c k) (t : ℝ) :
    γ c (t + k) = γ c t := by
  rcases c with i | i
  · simp [show k = 0 from hk]
  · simpa using (h.periodic i).int_mul k t

lemma Admits.deriv_circle_ne_zero (h : T.Admits γ) (i : Fin T.numCircles) (t : ℝ) :
    deriv (γ (.inr i)) t ≠ 0 := by
  have := h.deriv_ne_zero (.inr i) (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rwa [show γ (.inr i) = fun u => γ (.inr i) (u + ((-⌊t⌋ : ℤ) : ℝ)) from
    funext fun u => (h.add_period (c := .inr i) (k := -⌊t⌋) trivial u).symm,
    deriv_comp_add_const, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]

/-- The tangle with new curves for the components of `T`. -/
def withCurves (T : Tangle n m) (γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3))
    (h : T.Admits γ) : Tangle n m where
  numArcs := T.numArcs
  numCircles := T.numCircles
  arc i := γ (.inl i)
  circle i := γ (.inr i)
  contDiff_arc _ := h.contDiff _
  contDiff_circle _ := h.contDiff _
  periodic_circle := h.periodic
  deriv_arc_ne_zero _ := h.deriv_ne_zero _
  deriv_circle_ne_zero := h.deriv_circle_ne_zero
  injOn := by
    rintro ⟨c, s⟩ hs ⟨d, t⟩ ht he
    have hI : ∀ (c : T.Component) (u : ℝ), u ∈ T.domain c → u ∈ Icc (0 : ℝ) 1 := fun c u hu => by
      cases c
      exacts [hu, Ico_subset_Icc_self hu]
    obtain ⟨rfl, k, hk, hst⟩ := h.eq_imp c d s (hI c s hs) t (hI d t ht)
      (by rcases c with i | i <;> rcases d with j | j <;> exact he)
    exact Prod.ext rfl (eq_of_mem_domain ht hs hst fun a ha => by subst ha; exact hk).symm
  arc_mem_slab := h.arc_mem_slab
  circle_mem_slab := h.circle_mem_slab
  endpoint := T.endpoint
  arc_endpoint := h.arc_endpoint
  vertical_near_endpoint := h.vertical

@[simp] lemma curve_withCurves (h : T.Admits γ) (c : T.Component) :
    (T.withCurves γ h).curve c = γ c := by
  cases c <;> rfl

variable (T)

/-- The curves of a tangle are admitted by it. -/
theorem admits_curve : T.Admits T.curve where
  contDiff c := by cases c; exacts [T.contDiff_arc _, T.contDiff_circle _]
  periodic := T.periodic_circle
  deriv_ne_zero c t ht := by
    cases c
    exacts [T.deriv_arc_ne_zero _ t ht, T.deriv_circle_ne_zero _ t]
  eq_imp c d s hs t ht he := by
    have hdom : ∀ (c : T.Component), ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, T.IsPeriod c k ∧
        u + k ∈ T.domain c ∧ T.curve c (u + k) = T.curve c u := by
      rintro (i | i) u hu
      · exact ⟨0, rfl, by simpa [domain] using hu, by simp⟩
      · refine ⟨-⌊u⌋, trivial, ?_, T.curve_inr_add_int i u _⟩
        rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
        exact ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    obtain ⟨k, hk, hk₁, hk₂⟩ := hdom c s hs
    obtain ⟨l, hl, hl₁, hl₂⟩ := hdom d t ht
    obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 (T.injOn (x₁ := (c, s + k)) (x₂ := (d, t + l)) hk₁ hl₁
      (hk₂.trans (he.trans hl₂.symm)))
    refine ⟨rfl, k + -l, hk.add hl.neg, ?_⟩
    simp only at hst
    push_cast
    linarith
  arc_mem_slab := T.arc_mem_slab
  circle_mem_slab := T.circle_mem_slab
  arc_endpoint := T.arc_endpoint
  vertical := T.vertical_near_endpoint

lemma contDiff_curve (c : T.Component) : ContDiff ℝ ∞ (T.curve c) := T.admits_curve.contDiff c

lemma curve_add_period {c : T.Component} {k : ℤ} (hk : T.IsPeriod c k) (t : ℝ) :
    T.curve c (t + k) = T.curve c t :=
  T.admits_curve.add_period hk t

lemma shadow_eq (c : T.Component) : T.shadow c = frontProjection ∘ T.curve c := rfl

lemma deriv_shadow_eq (c : T.Component) (t : ℝ) :
    deriv (T.shadow c) t = frontProjection (deriv (T.curve c) t) :=
  (frontProjection.hasFDerivAt.comp_hasDerivAt t
    ((T.contDiff_curve c).differentiable (by simp) t).hasDerivAt).deriv

lemma image_eq_iUnion_Icc : T.image = ⋃ c, T.curve c '' Icc (0 : ℝ) 1 := by
  refine iUnion_congr fun c => ?_
  rcases c with i | i
  · rfl
  · refine (image_mono Ico_subset_Icc_self).antisymm ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, one_pos⟩,
        (by simpa [curve] using (T.periodic_circle i 0).symm)⟩
    · exact ⟨t, ⟨ht.1, h⟩, rfl⟩

lemma isCompact_image : IsCompact T.image := by
  rw [image_eq_iUnion_Icc]
  exact isCompact_iUnion fun c => isCompact_Icc.image (T.contDiff_curve c).continuous

end Tangle

end Canon
