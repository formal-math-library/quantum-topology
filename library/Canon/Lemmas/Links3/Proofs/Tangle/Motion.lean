import Canon.Lemmas.Links3.Proofs.Tangle.SlabOfBox
import Canon.Lemmas.Tangle.Ext
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Motion
import Canon.Published3.Tangle.Isotopy

/-!
# Motions of tangles in the slab as isotopies of tangles in a box

A motion `Canon.Tangle.Motion` moves a tangle of the slab `ℝ² × [0, 1]` smoothly through tangles,
for times in `[0, 1]`, and keeps the arcs still near their ends. An official isotopy
`Published3.IsTangleIsotopy` moves a tangle of a box smoothly through tangles, for all real times,
and keeps the end points still. The members of a motion fit into one box, and there the two notions
agree: two tangles are joined by a motion exactly when their copies in some box are joined by an
official isotopy that keeps the arcs still near their ends.

## Main results

* `Published3.Links.Slab.isTangleIsotopy_boxFamily`: the members of a motion form an official
  isotopy.
* `Published3.Links.Slab.exists_motion`: an official isotopy that keeps the arcs still near their
  ends comes from a motion.
* `Published3.Links.Slab.exists_motion_iff`: the two notions join the same tangles.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Published3.Links.Slab

variable {n m : ℕ} {T : Canon.Tangle n m} {R : ℝ}

/-- The members of a motion have a common bound. -/
theorem exists_isBound_member (H : T.Motion) :
    ∃ R, ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1), IsBound (H.member hu) R := by
  have hb : Bornology.IsBounded (⋃ c, H.curve c '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Bornology.isBounded_iUnion).2 fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image (H.contDiff c).continuous).isBounded
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨max R 0 + 1, fun u hu => ⟨by positivity, fun p hp => ?_⟩⟩
  have hp' : p ∈ ⋃ c, H.curve c '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [Canon.Tangle.image_eq_iUnion_Icc] at hp
    obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨c, (u, t), ⟨hu, ht⟩, ?_⟩
    exact (congrFun (Canon.Tangle.curve_withCurves (H.admits u hu) c) t).symm
  have h : ∀ i, |p i| < max R 0 + 1 := fun i =>
    ((PiLp.norm_apply_le p i).trans (hR p hp')).trans_lt
      ((le_max_left R 0).trans_lt (lt_add_one _))
  exact ⟨h 0, h 1⟩

/-- The smooth step from `0` to `1` takes its values in the unit interval. -/
theorem smoothTransition_mem (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

/-- The members of a motion as tangles in one box. The time runs over the real line and is moved
into the unit interval by a smooth step. -/
def boxFamily (H : T.Motion)
    (hR : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1), IsBound (H.member hu) R) (s : ℝ) :
    TangleB T.numArcs T.numCircles :=
  toBox (T := H.member (smoothTransition_mem s)) (hR _ _)

/-- **A motion is an isotopy.** The members of a motion form an official isotopy. -/
theorem isTangleIsotopy_boxFamily (H : T.Motion)
    (hR : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1), IsBound (H.member hu) R) :
    IsTangleIsotopy (boxFamily H hR) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hc : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      boxMap R (H.curve c (Real.smoothTransition p.1, p.2)) := fun c =>
    contDiff_boxMap.comp ((H.contDiff c).comp hs)
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun i => hc (.inl i), fun j => hc (.inr j)⟩, fun s i => ?_⟩
  have he : ∀ b : Fin 2, (boxFamily H hR s).arc i ((b : ℕ) : ℝ) =
      (boxFamily H hR 0).arc i ((b : ℕ) : ℝ) := fun b => congrArg (boxMap R)
    (((H.admits _ (smoothTransition_mem s)).arc_endpoint i b).trans
      ((H.admits _ (smoothTransition_mem 0)).arc_endpoint i b).symm)
  exact ⟨by simpa using he 0, by simpa using he 1⟩

/-- The arcs of a family of tangles stand still near their ends during the unit time interval. -/
def StandsStill {a c : ℕ} (F : ℝ → TangleB a c) : Prop :=
  ∃ δ > (0 : ℝ), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
    (F s).arc i t = (F 0).arc i t

/-- The components of a tangle in a box, taken back to the slab. -/
def slabCurve (R : ℝ) (S : TangleB T.numArcs T.numCircles) (c : T.Component) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  slabMap R (S.curve c t)

/-- The velocity of a component does not vanish in the slab either. -/
theorem deriv_slabCurve_ne_zero (hR : 0 < R) (S : TangleB T.numArcs T.numCircles) (c : T.Component)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : deriv (slabCurve R S c) t ≠ 0 := by
  have hs : ContDiff ℝ ∞ (S.curve c) := by
    rcases c with i | j
    exacts [S.arc_contDiff i, S.circle_contDiff j]
  have h0 : deriv (S.curve c) t ≠ 0 := by
    rcases c with i | j
    exacts [S.arc_deriv_ne_zero i t ht, S.circle_deriv_ne_zero j t]
  intro h
  have hd : DifferentiableAt ℝ (slabCurve R S c) t :=
    (contDiff_slabMap.comp hs).differentiable (by simp) t
  have e : S.curve c = fun u => boxMap R (slabCurve R S c u) :=
    funext fun u => (boxMap_slabMap hR _).symm
  rw [e, (hasDerivAt_boxMap hd.hasDerivAt).deriv, h] at h0
  simp at h0

/-- The arcs near their ends, taken back to the slab. -/
theorem slabCurve_arc (h : IsBound T R) {S : TangleB T.numArcs T.numCircles} {i : Fin T.numArcs}
    {t : ℝ} (e : S.arc i t = (toBox h).arc i t) : slabCurve R S (.inl i) t = T.arc i t :=
  (congrArg (slabMap R) e).trans (slabMap_boxMap h.1 _)

/-- The parameters close to an end of the unit interval. -/
theorem near_end {t δ : ℝ} {b : Fin 2} (h : |t - ((b : ℕ) : ℝ)| < δ) : t < δ ∨ 1 - δ < t := by
  rw [abs_lt] at h
  fin_cases b
  · exact Or.inl (by simpa using h.2)
  · have := h.1
    simp only [Nat.cast_one] at this
    exact Or.inr (by linarith)

/-- The components of a tangle in the box, taken back to the slab, make a tangle with the ends of
`T` as soon as the arcs agree with those of `T` near their ends. -/
theorem admits_slabCurve (h : IsBound T R) {S : TangleB T.numArcs T.numCircles}
    (hS : S.height = 1) {δ : ℝ} (hδ : 0 < δ) (hfix : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
      S.arc i t = (toBox h).arc i t) : T.Admits (slabCurve R S) where
  contDiff c := by
    rcases c with i | j
    exacts [contDiff_slabMap.comp (S.arc_contDiff i), contDiff_slabMap.comp (S.circle_contDiff j)]
  periodic j t := congrArg (slabMap R) (S.circle_periodic j t)
  deriv_ne_zero c t ht := deriv_slabCurve_ne_zero h.1 S c ht
  eq_imp c d s hs t ht e := by
    have e' : S.curve c s = S.curve d t := by
      have := congrArg (boxMap R) e
      rwa [slabCurve, slabCurve, boxMap_slabMap h.1, boxMap_slabMap h.1] at this
    rcases c with i | i <;> rcases d with j | j
    · obtain ⟨rfl, rfl⟩ := S.arc_injective i j s hs t ht e'
      exact ⟨rfl, 0, rfl, by simp⟩
    · exact (S.arc_ne_circle i j s hs t e').elim
    · exact (S.arc_ne_circle j i t ht s e'.symm).elim
    · obtain ⟨rfl, k, hk⟩ := S.circle_eq_imp e'.symm
      exact ⟨rfl, k, trivial, by linarith⟩
  arc_mem_slab i t ht := (S.arc_mem_openBox i t ht).2.2.2.2.imp_right (·.trans_eq hS)
  circle_mem_slab i t := (S.circle_mem_openBox i t).2.2.2.2.imp_right (·.trans_eq hS)
  arc_endpoint i b := by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    rw [slabCurve_arc h (hfix i _ hb (near_end (b := b) (by simpa using hδ))), T.arc_endpoint]
  vertical i b := by
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    obtain ⟨ε, hε, hv⟩ := T.vertical_near_endpoint i b
    refine ⟨min δ ε, lt_min hδ hε, fun t ht htb => ?_⟩
    rw [slabCurve_arc h (hfix i _ hb (near_end (b := b) (by simpa using hδ))),
      slabCurve_arc h (hfix i t ht (near_end (htb.trans_le (min_le_left _ _))))]
    exact hv t ht (htb.trans_le (min_le_right _ _))

/-- **An isotopy is a motion.** An official isotopy that starts at the copy of `T` in a box and
keeps the arcs still near their ends is the copy of a motion of `T` in this box. -/
theorem exists_motion (h : IsBound T R) {F : ℝ → TangleB T.numArcs T.numCircles}
    (hF : IsTangleIsotopy F) (hstill : StandsStill F) (h0 : F 0 = toBox h) :
    ∃ H : T.Motion, ∀ c s t, boxMap R (H.curve c (s, t)) = (F s).curve c t := by
  obtain ⟨δ, hδ, hfix⟩ := hstill
  refine ⟨⟨fun c p => slabCurve R (F p.1) c p.2, fun c => ?_, fun s hs => ?_, δ, hδ,
    fun i s hs t ht hc => congrArg (slabMap R) (hfix i s hs t ht hc)⟩,
    fun c s t => boxMap_slabMap h.1 _⟩
  · rcases c with i | j
    exacts [contDiff_slabMap.comp (hF.isSmoothFamily.2.2.1 i),
      contDiff_slabMap.comp (hF.isSmoothFamily.2.2.2 j)]
  · exact admits_slabCurve h ((hF.isSmoothFamily.2.1 s).trans (congrArg TangleB.height h0)) hδ
      fun i t ht hc => (hfix i s hs t ht hc).trans (by rw [h0])

/-- Tangles with the same curves have the same bounds. -/
theorem isBound_withCurves {γ γ' : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)} {hγ : T.Admits γ}
    {hγ' : T.Admits γ'} (e : ∀ c t, γ c t = γ' c t) (h : IsBound (T.withCurves γ hγ) R) :
    IsBound (T.withCurves γ' hγ') R := by
  obtain rfl : γ = γ' := funext fun c => funext (e c)
  exact h

/-- A tangle has the bounds of the tangle with its own curves. -/
theorem isBound_withCurves_curve (h : IsBound (T.withCurves T.curve T.admits_curve) R) :
    IsBound T R := by
  refine ⟨h.1, fun p hp => h.2 p ?_⟩
  rw [Canon.Tangle.image_eq_iUnion_Icc] at hp ⊢
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hp
  exact mem_iUnion.2 ⟨c, t, ht, congrFun (Canon.Tangle.curve_withCurves T.admits_curve c) t⟩

/-- **Motions and isotopies.** A motion leads from `T` to the tangle with the curves `γ` exactly
when, in some box, an official isotopy that keeps the arcs still near their ends leads from the
copy of the one to the copy of the other. -/
theorem exists_motion_iff {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : T.Admits γ) :
    (∃ H : T.Motion, (∀ c t, H.curve c (0, t) = T.curve c t) ∧ ∀ c t, H.curve c (1, t) = γ c t) ↔
      ∃ (R : ℝ) (h : IsBound T R) (h' : IsBound (T.withCurves γ hγ) R)
        (F : ℝ → TangleB T.numArcs T.numCircles),
        IsTangleIsotopy F ∧ StandsStill F ∧ F 0 = toBox h ∧
          F 1 = toBox (T := T.withCurves γ hγ) h' := by
  constructor
  · rintro ⟨H, h0, h1⟩
    obtain ⟨R, hR⟩ := exists_isBound_member H
    have e0 : ∀ c t, H.curve c (Real.smoothTransition 0, t) = T.curve c t := fun c t => by
      rw [Real.smoothTransition.zero, h0]
    have e1 : ∀ c t, H.curve c (Real.smoothTransition 1, t) = γ c t := fun c t => by
      rw [Real.smoothTransition.one, h1]
    obtain ⟨δ, hδ, hfix⟩ := H.fixed
    refine ⟨R, isBound_withCurves_curve (isBound_withCurves e0 (hR _ (smoothTransition_mem 0))),
      isBound_withCurves e1 (hR _ (smoothTransition_mem 1)), boxFamily H hR,
      isTangleIsotopy_boxFamily H hR, ⟨δ, hδ, fun i s _ t ht hc => congrArg (boxMap R)
        ((hfix i _ (smoothTransition_mem s) t ht hc).trans
          (hfix i _ (smoothTransition_mem 0) t ht hc).symm)⟩, ?_, ?_⟩
    · exact TangleB.ext_of rfl rfl (fun i t => congrArg (boxMap R) (e0 (.inl i) t))
        fun j t => congrArg (boxMap R) (e0 (.inr j) t)
    · exact TangleB.ext_of rfl rfl (fun i t => congrArg (boxMap R) (e1 (.inl i) t))
        fun j t => congrArg (boxMap R) (e1 (.inr j) t)
  · rintro ⟨R, h, h', F, hF, hstill, h0, h1⟩
    obtain ⟨H, hH⟩ := exists_motion h hF hstill h0
    refine ⟨H, fun c t => boxMap_injective h.1 ?_, fun c t => boxMap_injective h.1 ?_⟩
    · rw [hH, h0, toBox_curve]
    · rw [hH, h1]
      exact (toBox_curve h' c t).trans (congrArg (boxMap R)
        (congrFun (Canon.Tangle.curve_withCurves hγ c) t))

end Published3.Links.Slab
