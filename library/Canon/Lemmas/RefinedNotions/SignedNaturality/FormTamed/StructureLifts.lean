/-
Fields of linear maps that carry `i` to the members of a path of structures on the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.FramedReps
import Canon.Lemmas.FloerApplications.Signs.Moving.StructureFill

/-!
# Lifting paths of complex structures on the strip

On the strip a path of fields of complex structures is given, which stand still at late times.
Invertible fields on the edges and at late times carry `i` to these structures.  If for the first
member they are the values of such a field on the strip, they are so for every member, by fields
that depend continuously on the parameter.

## Main definitions

* `RefinedNotions.SignedNaturality.IsLift`: fields on the strip with given values on its rim.
* `RefinedNotions.SignedNaturality.IsStructurePath`: paths of structures.
* `RefinedNotions.SignedNaturality.IsRimPath`: paths of structures with fields on the rim.

## Main results

* `RefinedNotions.SignedNaturality.IsRimPath.exists_lifts`: the lift of a path.
* `RefinedNotions.SignedNaturality.IsStructurePath.isRimPath`: fields on the edges and at the ends.
-/

open scoped ContDiff Topology unitInterval
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

/-- The inverses of a continuous field of invertible maps are continuous. -/
theorem continuousOn_inverse {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hf : ContinuousOn f S) (hu : ∀ x ∈ S, IsUnit (f x)) :
    ContinuousOn (fun x => Ring.inverse (f x)) S := fun x hx => by
  obtain ⟨w, hw⟩ := hu x hx
  exact (show ContinuousAt Ring.inverse (f x) from
    hw ▸ w.continuousAt_ringInverse).comp_continuousWithinAt (hf x hx)

/-- The edges of the strip and its points at late times. -/
def stripRim (R : ℝ) : Set (ℝ × ℝ) := {p | p ∈ strip ∧ (p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2|)}

/-- The values of a field that stands still are those in the time between. -/
theorem eq_clamp_of_isStill {E : Type*} {R : ℝ} {f : ℝ × ℝ → E} (hf : IsStill f R) (hR : 0 < R)
    {p : ℝ × ℝ} (hp : p ∈ strip) : f p = f (p.1, max (-R) (min R p.2)) := by
  rcases le_total p.2 (-R) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    exact (hf p.1 hp.1 p.2).1 h
  rcases le_total R p.2 with h' | h'
  · rw [min_eq_left h', max_eq_right (by linarith)]
    exact (hf p.1 hp.1 p.2).2 h'
  · rw [min_eq_right h', max_eq_right h]

/-- The smooth invertible field `g` carries `i` to the structures `κ` on the strip and is `b` on its
rim. -/
structure IsLift (R : ℝ) (κ b g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ g strip
  isUnit : ∀ p ∈ strip, IsUnit (g p)
  map_mulI : ∀ p ∈ strip, κ p * g p = g p * Gauge.mulI d
  eq_rim : ∀ p ∈ stripRim R, g p = b p

/-- Another function with the same values on the strip. -/
theorem IsLift.congr {R : ℝ} {κ b g g' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsLift R κ b g) (hg : ∀ p ∈ strip, g' p = g p) : IsLift R κ b g' :=
  ⟨h.contDiffOn.congr hg, fun p hp => hg p hp ▸ h.isUnit p hp,
    fun p hp => by rw [hg p hp]; exact h.map_mulI p hp,
    fun p hp => (hg p hp.1).trans (h.eq_rim p hp)⟩

/-- The part of a field that carries `i` to a structure near the one it comes from is invertible. -/
theorem isUnit_intertwinePart {A A' G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : A * G = G * Gauge.mulI d) (hu : IsUnit G) (h : IsUnit (1 - A' * A)) :
    IsUnit (intertwinePart A' G) := by
  have e₂ : IsUnit ((1 / 2 : ℝ) • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) :=
    ⟨⟨(1 / 2 : ℝ) • 1, (2 : ℝ) • 1, by ext v : 1; simp [smul_smul],
      by ext v : 1; simp [smul_smul]⟩, rfl⟩
  have e : intertwinePart A' G = ((1 / 2 : ℝ) • 1) * ((1 - A' * A) * G) := by
    rw [intertwinePart, mul_assoc, ← hG, sub_mul, one_mul, mul_assoc]
    ext v : 1
    simp
  exact e ▸ e₂.mul (h.mul hu)

/-- The points of the rim that the filling uses. -/
theorem mem_stripRim {R : ℝ} (hR : 0 < R) {p : ℝ × ℝ} (hp : p ∈ strip) :
    ((0 : ℝ), p.2) ∈ stripRim R ∧ ((1 : ℝ), p.2) ∈ stripRim R ∧ (p.1, -R) ∈ stripRim R ∧
      (p.1, R) ∈ stripRim R :=
  ⟨⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, Or.inl rfl⟩,
    ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, Or.inr (Or.inl rfl)⟩,
    ⟨⟨hp.1, mem_univ _⟩, Or.inr (Or.inr (by simp [abs_of_pos hR]))⟩,
    ⟨⟨hp.1, mem_univ _⟩, Or.inr (Or.inr (by simp [abs_of_pos hR]))⟩⟩

section Edges

variable {R : ℝ}

/-- The values of a filled in field on the edges and at late times. -/
theorem edgeFill_eq (hR : 0 < R) {u v m n : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ t, (t ≤ -R → u t = m 0 ∧ v t = m 1) ∧ (R ≤ t → u t = n 0 ∧ v t = n 1)) :
    (∀ t, edgeFill R u v m n (0, t) = u t ∧ edgeFill R u v m n (1, t) = v t) ∧
      ∀ s t, (t ≤ -R → edgeFill R u v m n (s, t) = m s) ∧
        (R ≤ t → edgeFill R u v m n (s, t) = n s) := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · simp only [edgeFill]
    module
  · simp only [edgeFill]
    module
  · simp only [edgeFill, endStep_of_le hR ht, (h t).1 ht]
    module
  · simp only [edgeFill, endStep_of_ge hR ht, (h t).2 ht]
    module

/-- It is smooth with its values. -/
theorem contDiffOn_edgeFill {u v m n : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hm : ContDiffOn ℝ ∞ m (Icc 0 1)) (hn : ContDiffOn ℝ ∞ n (Icc 0 1)) :
    ContDiffOn ℝ ∞ (edgeFill R u v m n) strip := by
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => endStep R q.2) strip :=
    ((contDiff_endStep R).comp contDiff_snd).contDiffOn
  have hb : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → MapsTo f strip (Icc 0 1) → ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => (1 - endStep R q.2) • m (f q) + endStep R q.2 • n (f q)) strip :=
    fun f hf h => ((contDiffOn_const.sub hs).smul (hm.comp hf.contDiffOn h)).add
      (hs.smul (hn.comp hf.contDiffOn h))
  exact ((hb _ contDiff_fst fun q hq => hq.1).add ((contDiff_const.sub contDiff_fst).contDiffOn.smul
    ((hu.comp contDiff_snd).contDiffOn.sub (hb _ contDiff_const fun _ _ =>
      left_mem_Icc.2 zero_le_one)))).add (contDiff_fst.contDiffOn.smul
    ((hv.comp contDiff_snd).contDiffOn.sub (hb _ contDiff_const fun _ _ =>
      right_mem_Icc.2 zero_le_one)))

/-- It depends continuously on a parameter with its values. -/
theorem continuousOn_edgeFill {K : Set ℝ} {u v m n : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) (K ×ˢ univ))
    (hv : ContinuousOn (fun q : ℝ × ℝ => v q.1 q.2) (K ×ˢ univ))
    (hm : ContinuousOn (fun q : ℝ × ℝ => m q.1 q.2) (K ×ˢ Icc 0 1))
    (hn : ContinuousOn (fun q : ℝ × ℝ => n q.1 q.2) (K ×ˢ Icc 0 1)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => edgeFill R (u q.1) (v q.1) (m q.1) (n q.1) q.2)
      (K ×ˢ strip) := by
  have hs : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => endStep R q.2.2) (K ×ˢ strip) :=
    ((contDiff_endStep R).continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hσ : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => q.2.1) (K ×ˢ strip) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have key : ∀ {w : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {A : Set ℝ} (f : ℝ × ℝ → ℝ),
      ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (K ×ˢ A) → Continuous f → MapsTo f strip A →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => w q.1 (f q.2)) (K ×ˢ strip) := fun f hw hf hm =>
    hw.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, f q.2))
      (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun q hq => ⟨hq.1, hm hq.2⟩
  have hb : ∀ f : ℝ × ℝ → ℝ, Continuous f → MapsTo f strip (Icc 0 1) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (1 - endStep R q.2.2) • m q.1 (f q.2) +
        endStep R q.2.2 • n q.1 (f q.2)) (K ×ˢ strip) := fun f hf h =>
    ((continuousOn_const.sub hs).smul (key f hm hf h)).add (hs.smul (key f hn hf h))
  have h₀ := ((continuousOn_const (c := (1 : ℝ))).sub hσ).smul ((key (fun q => q.2) hu
    continuous_snd fun q _ => mem_univ _).sub (hb (fun _ => 0) continuous_const fun q hq =>
      left_mem_Icc.2 zero_le_one))
  have h₁ := hσ.smul ((key (fun q => q.2) hv continuous_snd fun q _ => mem_univ _).sub
    (hb (fun _ => 1) continuous_const fun q hq => right_mem_Icc.2 zero_le_one))
  exact ((hb (fun q => q.1) continuous_fst fun q hq => hq.1).add h₀).add h₁

end Edges

/-- The field on the strip with the values of `c` on the rim. -/
def rimFill (R : ℝ) (c : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  edgeFill R (fun t => c (0, t)) (fun t => c (1, t)) (fun s => c (s, -R)) fun s => c (s, R)

section Fill

variable {R : ℝ} (hR : 0 < R) {c : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
include hR

/-- It has these values. -/
theorem rimFill_eq (hc : IsStill c R) {p : ℝ × ℝ} (hp : p ∈ stripRim R) :
    rimFill R c p = c p := by
  obtain ⟨s, t⟩ := p
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨e₁, e₂⟩ := edgeFill_eq hR (u := fun t => c (0, t)) (v := fun t => c (1, t))
    (m := fun s => c (s, -R)) (n := fun s => c (s, R)) fun t =>
      ⟨fun ht => ⟨(hc 0 h0 t).1 ht, (hc 1 h1 t).1 ht⟩,
        fun ht => ⟨(hc 0 h0 t).2 ht, (hc 1 h1 t).2 ht⟩⟩
  obtain ⟨⟨hs, -⟩, rfl | rfl | h⟩ := hp
  · exact (e₁ t).1
  · exact (e₁ t).2
  · rcases le_abs'.1 h with h | h
    · exact ((e₂ s t).1 h).trans ((hc s hs t).1 h).symm
    · exact ((e₂ s t).2 h).trans ((hc s hs t).2 h).symm

/-- It depends on these values alone. -/
theorem rimFill_congr {c' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : EqOn c c' (stripRim R))
    {p : ℝ × ℝ} (hp : p ∈ strip) : rimFill R c p = rimFill R c' p := by
  have hb : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → c (s, -R) = c' (s, -R) ∧ c (s, R) = c' (s, R) :=
    fun hs => ⟨h (mem_stripRim hR (p := (_, 0)) ⟨hs, mem_univ _⟩).2.2.1,
      h (mem_stripRim hR (p := (_, 0)) ⟨hs, mem_univ _⟩).2.2.2⟩
  obtain ⟨h0, h1, -⟩ := mem_stripRim hR hp
  simp only [rimFill, edgeFill, h h0, h h1, hb hp.1, hb (left_mem_Icc.2 zero_le_one),
    hb (right_mem_Icc.2 zero_le_one)]

/-- A field whose values on the rim are near one is invertible when it is filled in. -/
theorem isUnit_rimFill (hc : ∀ p ∈ stripRim R, ‖c p - 1‖ < 1 / 5) {p : ℝ × ℝ} (hp : p ∈ strip) :
    IsUnit (rimFill R c p) := by
  have he : endStep R p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have comb : ∀ {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {e r : ℝ}, e ∈ Icc (0 : ℝ) 1 → ‖A‖ < r →
      ‖B‖ < r → ‖(1 - e) • A + e • B‖ < r := fun he hA hB => mem_ball_zero_iff.1
    (convex_ball 0 _ (mem_ball_zero_iff.2 hA) (mem_ball_zero_iff.2 hB) (sub_nonneg.2 he.2) he.1
      (sub_add_cancel _ _))
  have hb : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ‖(1 - endStep R p.2) • (c (s, -R) - 1) + endStep R p.2 • (c (s, R) - 1)‖ < 1 / 5 := fun hs =>
    comb he (hc _ (mem_stripRim hR (p := (_, 0)) ⟨hs, mem_univ _⟩).2.2.1)
      (hc _ (mem_stripRim hR (p := (_, 0)) ⟨hs, mem_univ _⟩).2.2.2)
  have hd : ∀ {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖A‖ < 1 / 5 → ‖B‖ < 1 / 5 →
      ‖A - B‖ < 2 / 5 := fun hA hB => (norm_sub_le _ _).trans_lt (by linarith)
  have e : 1 - rimFill R c p = -(((1 - endStep R p.2) • (c (p.1, -R) - 1) +
      endStep R p.2 • (c (p.1, R) - 1)) + ((1 - p.1) • ((c (0, p.2) - 1) -
        ((1 - endStep R p.2) • (c (0, -R) - 1) + endStep R p.2 • (c (0, R) - 1))) +
      p.1 • ((c (1, p.2) - 1) -
        ((1 - endStep R p.2) • (c (1, -R) - 1) + endStep R p.2 • (c (1, R) - 1))))) := by
    simp only [rimFill, edgeFill]
    module
  obtain ⟨h0, h1, -⟩ := mem_stripRim hR hp
  refine sub_sub_cancel (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (rimFill R c p) ▸
    isUnit_one_sub_of_norm_lt_one ?_
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans_lt ((add_lt_add (hb hp.1) (comb hp.1
    (hd (hc _ h0) (hb (left_mem_Icc.2 zero_le_one)))
    (hd (hc _ h1) (hb (right_mem_Icc.2 zero_le_one))))).trans (by norm_num))

/-- A field whose values on the rim are complex linear is so when it is filled in. -/
theorem commute_rimFill (hc : ∀ p ∈ stripRim R, Commute (c p) (Gauge.mulI d)) {p : ℝ × ℝ}
    (hp : p ∈ strip) : Commute (rimFill R c p) (Gauge.mulI d) := by
  obtain ⟨h0, h1, hm, hn⟩ := mem_stripRim hR hp
  have hb : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      Commute ((1 - endStep R p.2) • c (s, -R) + endStep R p.2 • c (s, R)) (Gauge.mulI d) :=
    fun hs => (commute_smul (hc _ (mem_stripRim hR (p := (_, 0))
      ⟨hs, mem_univ _⟩).2.2.1) _).add_left
        (commute_smul (hc _ (mem_stripRim hR (p := (_, 0)) ⟨hs, mem_univ _⟩).2.2.2) _)
  exact ((hb hp.1).add_left (commute_smul ((hc _ h0).sub_left
    (hb (left_mem_Icc.2 zero_le_one))) _)).add_left (commute_smul ((hc _ h1).sub_left
      (hb (right_mem_Icc.2 zero_le_one))) _)

/-- It is smooth where the values on the rim are. -/
theorem contDiffOn_rimFill (hc : ∀ p ∈ stripRim R, ContDiffWithinAt ℝ ∞ c strip p) :
    ContDiffOn ℝ ∞ (rimFill R c) strip := by
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 → ContDiff ℝ ∞ fun t => c (s, t) := fun s hs h =>
    contDiffOn_univ.1 fun t _ => (hc (s, t) ⟨⟨hs, mem_univ _⟩, h.imp_right Or.inl⟩).comp t
      (contDiff_const.prodMk contDiff_id).contDiffWithinAt fun _ _ => ⟨hs, mem_univ _⟩
  have hm : ∀ t, R ≤ |t| → ContDiffOn ℝ ∞ (fun s => c (s, t)) (Icc 0 1) := fun t ht s hs =>
    ContDiffWithinAt.comp (g := c) (f := fun s : ℝ => (s, t)) s
      (hc (s, t) ⟨⟨hs, mem_univ _⟩, Or.inr (Or.inr ht)⟩)
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ h => ⟨h, mem_univ _⟩
  exact contDiffOn_edgeFill (hu 0 (left_mem_Icc.2 zero_le_one) (Or.inl rfl))
    (hu 1 (right_mem_Icc.2 zero_le_one) (Or.inr rfl)) (hm _ (by rw [abs_neg, abs_of_pos hR]))
    (hm _ (le_abs_self R))

omit c in
/-- It depends continuously on a parameter when the values on the rim do. -/
theorem continuousOn_rimFill {K : Set ℝ} {c : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => c q.1 q.2) (K ×ˢ stripRim R)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => rimFill R (c q.1) q.2) (K ×ˢ strip) := by
  have key : ∀ {A : Set ℝ} (f : ℝ → ℝ × ℝ), Continuous f → MapsTo f A (stripRim R) →
      ContinuousOn (fun q : ℝ × ℝ => c q.1 (f q.2)) (K ×ˢ A) := fun f hf hm =>
    hc.comp (f := fun q : ℝ × ℝ => (q.1, f q.2))
      (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun q hq => ⟨hq.1, hm hq.2⟩
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : ℝ)) ∈ strip := fun s hs => ⟨hs, mem_univ _⟩
  have ht : ∀ t : ℝ, ((0 : ℝ), t) ∈ strip := fun t => ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  exact continuousOn_edgeFill (u := fun a t => c a (0, t)) (v := fun a t => c a (1, t))
    (m := fun a s => c a (s, -R)) (n := fun a s => c a (s, R))
    (key (fun t => (0, t)) (by fun_prop) fun t _ => (mem_stripRim hR (ht t)).1)
    (key (fun t => (1, t)) (by fun_prop) fun t _ => (mem_stripRim hR (ht t)).2.1)
    (key (fun s => (s, -R)) (by fun_prop) fun s h => (mem_stripRim hR (hs s h)).2.2.1)
    (key (fun s => (s, R)) (by fun_prop) fun s h => (mem_stripRim hR (hs s h)).2.2.2)

end Fill

/-- A path of fields `κ a` of complex structures on the strip, which stand still at late times. -/
structure IsStructurePath (R : ℝ) (κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  pos : 0 < R
  continuousOn : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => κ q.1 q.2) (Icc 0 1 ×ˢ strip)
  contDiffOn : ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (κ a) strip
  mul_self : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, κ a p * κ a p = -1
  isStill : ∀ a ∈ Icc (0 : ℝ) 1, IsStill (κ a) R

/-- Such a path and fields `b a` that carry `i` to its members on the rim. -/
structure IsRimPath (R : ℝ) (κ b : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop
    extends IsStructurePath R κ where
  continuousOn_rim : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => b q.1 q.2) (Icc 0 1 ×ˢ strip)
  contDiffOn_rim : ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (b a) strip
  isStill_rim : ∀ a ∈ Icc (0 : ℝ) 1, IsStill (b a) R
  isUnit : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ stripRim R, IsUnit (b a p)
  map_mulI : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ stripRim R, κ a p * b a p = b a p * Gauge.mulI d

/-- A path of invertible fields `w a` on an interval that carry `i` to the structures `k a`. -/
structure IsEdgePath (A : Set ℝ) (k w : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc 0 1 ×ˢ A)
  contDiffOn : ∀ a ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (w a) A
  isUnit : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, IsUnit (w a x)
  map_mulI : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, k a x * w a x = w a x * Gauge.mulI d

section Path

variable {R : ℝ} {κ b : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The factor on the rim by which a lift of `κ a'` is corrected that comes from one of `κ a`. -/
def rimFactor (κ b : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a a' : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (intertwinePart (κ a' p) (b a p)) * b a' p

/-- The structures for `a` and `a'` are so near that lifts are carried from the one to the other. -/
def AreNear (R : ℝ) (κ b : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a a' : ℝ) : Prop :=
  (∀ p ∈ strip, IsUnit (1 - κ a' p * κ a p)) ∧ ∀ p ∈ stripRim R, ‖rimFactor κ b a a' p - 1‖ < 1 / 5

/-- Near every parameter the structures are near. -/
theorem IsRimPath.exists_isOpen (h : IsRimPath R κ b) (a₀ : I) :
    ∃ N : Set I, IsOpen N ∧ a₀ ∈ N ∧ ∀ a ∈ N, ∀ a' ∈ N, AreNear R κ b a a' := by
  set π : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min 1 p.1), p.2) with hπ
  have hπs : ∀ p, π p ∈ strip := fun p =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
  have hπp : ∀ p ∈ strip, π p = p := fun p hp => Prod.ext
    ((congrArg (max 0) (min_eq_right hp.1.2)).trans (max_eq_right hp.1.1)) rfl
  have key : ∀ {c : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (e : I × I → I), Continuous e →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => c q.1 q.2) (Icc 0 1 ×ˢ strip) →
        Continuous fun q : (I × I) × (ℝ × ℝ) => c (e q.1) (π q.2) := fun e he hc =>
    hc.comp_continuous (f := fun q : (I × I) × (ℝ × ℝ) => ((e q.1 : ℝ), π q.2))
      ((continuous_subtype_val.comp (he.comp continuous_fst)).prodMk (by fun_prop))
      fun q => ⟨(e q.1).2, hπs _⟩
  have hκ₁ := key Prod.fst continuous_fst h.continuousOn
  have hκ₂ := key Prod.snd continuous_snd h.continuousOn
  have hb₁ := key Prod.fst continuous_fst h.continuousOn_rim
  have hb₂ := key Prod.snd continuous_snd h.continuousOn_rim
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hs : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R, p ∈ strip := fun p hp => ⟨hp.1, mem_univ _⟩
  have e₁ : ∀ᶠ q in 𝓝 (a₀, a₀), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
      IsUnit (1 - κ q.2 (π p) * κ q.1 (π p)) := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    refine (continuous_const.sub (hκ₂.mul hκ₁)).continuousAt.eventually_mem
      (Units.isOpen.mem_nhds ?_)
    show IsUnit (1 - κ a₀ (π p) * κ a₀ (π p))
    rw [h.mul_self _ a₀.2 _ (hπs p), sub_neg_eq_add]
    exact ⟨⟨1 + 1, (1 / 2 : ℝ) • 1, by ext v : 1; simp [smul_smul, ← two_smul ℝ],
      by ext v : 1; simp [smul_smul, ← two_smul ℝ]⟩, rfl⟩
  have hc : IsClosed {p : ℝ × ℝ | p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2|} :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_le continuous_const (continuous_abs.comp continuous_snd)))
  have e₂ : ∀ᶠ q in 𝓝 (a₀, a₀), ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∩
      {p : ℝ × ℝ | p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2|}, ‖rimFactor κ b q.1 q.2 (π p) - 1‖ < 1 / 5 := by
    refine (hK.inter_right hc).eventually_forall_of_forall_eventually fun p hp => ?_
    have hp' : π p ∈ stripRim R := (hπp p (hs p hp.1)).symm ▸ ⟨hs p hp.1, hp.2⟩
    have hi : intertwinePart (κ a₀ (π p)) (b a₀ (π p)) = b a₀ (π p) :=
      intertwinePart_eq_self (h.map_mulI _ a₀.2 _ hp')
    have hu := h.isUnit _ a₀.2 _ hp'
    have hcont : ContinuousAt (fun q : (I × I) × (ℝ × ℝ) =>
        rimFactor κ b q.1.1 q.1.2 (π q.2)) ((a₀, a₀), p) := by
      obtain ⟨w, hw⟩ := hu
      have hpart : Continuous fun q : (I × I) × (ℝ × ℝ) =>
          intertwinePart (κ q.1.2 (π q.2)) (b q.1.1 (π q.2)) :=
        (hb₁.sub ((hκ₂.mul hb₁).mul continuous_const)).const_smul (1 / 2 : ℝ)
      exact ContinuousAt.mul (ContinuousAt.comp (g := Ring.inverse)
        (hi.trans hw.symm ▸ NormedRing.inverse_continuousAt w) hpart.continuousAt) hb₂.continuousAt
    refine (hcont.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
    show ‖rimFactor κ b a₀ a₀ (π p) - 1‖ < 1 / 5
    rw [rimFactor, hi, Ring.inverse_mul_cancel _ hu]
    norm_num
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (e₁.and e₂)
  refine ⟨interior (u ∩ v), isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem hu hv),
    fun a ha a' ha' => ?_⟩
  obtain ⟨H₁, H₂⟩ := huv (show (a, a') ∈ u ×ˢ v from
    ⟨(interior_subset ha).1, (interior_subset ha').2⟩)
  have hlate : ∀ {c : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ a ∈ Icc (0 : ℝ) 1, IsStill (c a) R) → ∀ (a : I), ∀ p ∈ strip,
        c a p = c a (π (p.1, max (-R) (min R p.2))) := fun hc a p hp =>
    (eq_clamp_of_isStill (hc a a.2) h.pos hp).trans (congrArg _
      (hπp (p.1, max (-R) (min R p.2)) ⟨hp.1, mem_univ _⟩).symm)
  have hmem : ∀ p ∈ strip, (p.1, max (-R) (min R p.2)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R :=
    fun p hp => ⟨hp.1, le_max_left _ _, max_le (by linarith [h.pos]) (min_le_left _ _)⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [hlate h.isStill a p hp, hlate h.isStill a' p hp]
    exact H₁ _ (hmem p hp)
  · rw [rimFactor, hlate h.isStill a' p hp.1, hlate h.isStill_rim a p hp.1,
      hlate h.isStill_rim a' p hp.1]
    refine H₂ _ ⟨hmem p hp.1, hp.2.imp_right (Or.imp_right fun ht => ?_)⟩
    rcases le_abs'.1 ht with ht | ht
    · have : max (-R) (min R p.2) = -R := max_eq_left ((min_le_right _ _).trans ht)
      simp [this, le_abs_self]
    · have : max (-R) (min R p.2) = R := by
        rw [min_eq_left ht]
        exact max_eq_right (by linarith [h.pos])
      simp [this, le_abs_self]

/-- **One step**: a lift for `a₀` is continued to the parameters near it. -/
theorem IsRimPath.exists_step (h : IsRimPath R κ b) {a₀ a₁ : ℝ} (h₀ : 0 ≤ a₀) (h₀₁ : a₀ ≤ a₁)
    (h₁ : a₁ ≤ 1) (hn : ∀ a ∈ Icc a₀ a₁, AreNear R κ b a₀ a)
    {g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hg : IsLift R (κ a₀) (b a₀) g) :
    ∃ G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ p ∈ strip, G a₀ p = g p) ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (Icc a₀ a₁ ×ˢ strip) ∧
      ∀ a ∈ Icc a₀ a₁, IsLift R (κ a) (b a) (G a) := by
  have hI : ∀ a ∈ Icc a₀ a₁, a ∈ Icc (0 : ℝ) 1 := fun a ha => ⟨h₀.trans ha.1, ha.2.trans h₁⟩
  have hI₀ : a₀ ∈ Icc (0 : ℝ) 1 := ⟨h₀, h₀₁.trans h₁⟩
  have hu : ∀ a ∈ Icc a₀ a₁, ∀ p ∈ stripRim R, IsUnit (intertwinePart (κ a p) (b a₀ p)) :=
    fun a ha p hp => isUnit_intertwinePart (h.map_mulI _ hI₀ p hp) (h.isUnit _ hI₀ p hp)
      ((hn a ha).1 p hp.1)
  refine ⟨fun a p => intertwinePart (κ a p) (g p) * rimFill R (rimFactor κ b a₀ a) p,
    fun p hp => ?_, ?_, fun a ha => ⟨?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩⟩
  · have e : EqOn (rimFactor κ b a₀ a₀) (fun _ => 1) (stripRim R) := fun q hq => by
      rw [rimFactor, intertwinePart_eq_self (h.map_mulI _ hI₀ q hq),
        Ring.inverse_mul_cancel _ (h.isUnit _ hI₀ q hq)]
    have e' : rimFill (d := d) R (fun _ => 1) p = 1 := by
      simp only [rimFill, edgeFill]
      module
    show intertwinePart (κ a₀ p) (g p) * rimFill R (rimFactor κ b a₀ a₀) p = g p
    rw [rimFill_congr h.pos e hp, e', mul_one, intertwinePart_eq_self (hg.map_mulI p hp)]
  · have hsub : Icc a₀ a₁ ×ˢ stripRim R ⊆ Icc (0 : ℝ) 1 ×ˢ strip := fun q hq =>
      ⟨hI _ hq.1, hq.2.1⟩
    have hgc := hg.contDiffOn.continuousOn.comp (f := fun q : ℝ × (ℝ × ℝ) => q.2)
      continuous_snd.continuousOn fun q (hq : q ∈ Icc a₀ a₁ ×ˢ strip) => hq.2
    have hbc := (h.contDiffOn_rim _ hI₀).continuousOn.comp (f := fun q : ℝ × (ℝ × ℝ) => q.2)
      continuous_snd.continuousOn fun q (hq : q ∈ Icc a₀ a₁ ×ˢ stripRim R) => hq.2.1
    exact ContinuousOn.mul (ContinuousOn.const_smul (hgc.sub (((h.continuousOn.mono
      (prod_mono_left hI)).mul hgc).mul continuousOn_const)) (1 / 2 : ℝ))
      (continuousOn_rimFill h.pos (ContinuousOn.mul (continuousOn_inverse
        (f := fun q : ℝ × (ℝ × ℝ) => intertwinePart (κ q.1 q.2) (b a₀ q.2))
        (ContinuousOn.const_smul (hbc.sub (((h.continuousOn.mono hsub).mul hbc).mul
          continuousOn_const)) (1 / 2 : ℝ)) fun q hq => hu q.1 hq.1 q.2 hq.2)
        (h.continuousOn_rim.mono hsub)))
  · have hpart : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ f strip →
        ContDiffOn ℝ ∞ (fun p => intertwinePart (κ a p) (f p)) strip := fun hf =>
      (hf.sub (((h.contDiffOn a (hI a ha)).mul hf).mul contDiffOn_const)).const_smul _
    refine (hpart hg.contDiffOn).mul (contDiffOn_rimFill h.pos fun p hp =>
      ContDiffWithinAt.mul ?_ (h.contDiffOn_rim a (hI a ha) p hp.1))
    obtain ⟨w, hw⟩ := hu a ha p hp
    exact (show ContDiffAt ℝ ∞ Ring.inverse (intertwinePart (κ a p) (b a₀ p)) from
      hw ▸ w.contDiffAt_ringInverse).comp_contDiffWithinAt
        (f := fun p => intertwinePart (κ a p) (b a₀ p)) p
        (hpart (h.contDiffOn_rim a₀ hI₀) p hp.1)
  · exact (isUnit_intertwinePart (hg.map_mulI p hp) (hg.isUnit p hp) ((hn a ha).1 p hp)).mul
      (isUnit_rimFill h.pos (hn a ha).2 hp)
  · have hc : Commute (rimFill R (rimFactor κ b a₀ a) p) (Gauge.mulI d) :=
      commute_rimFill h.pos (fun q hq => commute_inverse_mul (hu a ha q hq)
        (mul_intertwinePart (h.mul_self a (hI a ha) q hq.1) _) (h.map_mulI a (hI a ha) q hq)) hp
    rw [← mul_assoc, mul_intertwinePart (h.mul_self a (hI a ha) p hp), mul_assoc, ← hc.eq,
      mul_assoc]
  · have hs : IsStill (rimFactor κ b a₀ a) R := fun s hs t => by
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · simp only [rimFactor, (h.isStill a (hI a ha) s hs t).1 ht,
          (h.isStill_rim a (hI a ha) s hs t).1 ht, (h.isStill_rim a₀ hI₀ s hs t).1 ht]
      · simp only [rimFactor, (h.isStill a (hI a ha) s hs t).2 ht,
          (h.isStill_rim a (hI a ha) s hs t).2 ht, (h.isStill_rim a₀ hI₀ s hs t).2 ht]
    show intertwinePart (κ a p) (g p) * rimFill R (rimFactor κ b a₀ a) p = b a p
    rw [rimFill_eq h.pos hs hp, hg.eq_rim p hp, rimFactor, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hu a ha p hp), one_mul]

/-- **Lifting a path of structures.** A field that carries `i` to the first member of a path of
fields of complex structures on the strip belongs to a path of such fields with given values on the
edges and at late times. -/
theorem IsRimPath.exists_lifts (h : IsRimPath R κ b) {g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hg : IsLift R (κ 0) (b 0) g) :
    ∃ G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ p ∈ strip, G 0 p = g p) ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (Icc 0 1 ×ˢ strip) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, IsLift R (κ a) (b a) (G a) := by
  choose N hN h0 hnear using h.exists_isOpen
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, htN⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hN
    fun a _ => mem_iUnion.2 ⟨a, h0 a⟩
  suffices H : ∀ k : ℕ, ∃ G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ p ∈ strip, G 0 p = g p) ∧
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (Icc 0 (t k : ℝ) ×ˢ strip) ∧
        ∀ a ∈ Icc (0 : ℝ) (t k), IsLift R (κ a) (b a) (G a) by
    have := H n
    rwa [hn n le_rfl] at this
  intro k
  induction k with
  | zero =>
    rw [ht0]
    refine ⟨fun _ => g, fun _ _ => rfl, hg.contDiffOn.continuousOn.comp continuous_snd.continuousOn
      fun q hq => hq.2, fun a ha => ?_⟩
    obtain rfl : a = 0 := le_antisymm ha.2 ha.1
    exact hg
  | succ k ih =>
    obtain ⟨G, hG0, hGc, hG⟩ := ih
    obtain ⟨i, hi⟩ := htN k
    have h01 : (t k : ℝ) ≤ t (k + 1) := htm k.le_succ
    obtain ⟨H, hH0, hHc, hH⟩ := h.exists_step (t k).2.1 h01 (t (k + 1)).2.2
      (fun a ha => hnear i _ (hi ⟨le_rfl, h01⟩)
        ⟨a, (t k).2.1.trans ha.1, ha.2.trans (t (k + 1)).2.2⟩ (hi ⟨ha.1, ha.2⟩))
      (hG _ ⟨(t k).2.1, le_rfl⟩)
    set T : ℝ := (t k : ℝ)
    have hT : (0 : ℝ) ≤ T := (t k).2.1
    have e₁ : ∀ a ≤ T, ∀ p ∈ strip, G (min a T) p + H (max a T) p - G T p = G a p :=
      fun a ha p hp => by rw [min_eq_left ha, max_eq_right ha, hH0 p hp, add_sub_cancel_right]
    have e₂ : ∀ a, T ≤ a → ∀ p ∈ strip, G (min a T) p + H (max a T) p - G T p = H a p :=
      fun a ha p _ => by rw [min_eq_right ha, max_eq_left ha, add_sub_cancel_left]
    refine ⟨fun a p => G (min a T) p + H (max a T) p - G T p,
      fun p hp => (e₁ 0 hT p hp).trans (hG0 p hp), ?_, fun a ha => ?_⟩
    · refine ((hGc.comp (f := fun q : ℝ × (ℝ × ℝ) => (min q.1 T, q.2)) (by fun_prop)
        fun q hq => ⟨⟨le_min hq.1.1 hT, min_le_right _ _⟩, hq.2⟩).add
        (hHc.comp (f := fun q : ℝ × (ℝ × ℝ) => (max q.1 T, q.2)) (by fun_prop)
          fun q hq => ⟨⟨le_max_right _ _, max_le hq.1.2 h01⟩, hq.2⟩)).sub
        (hGc.comp (f := fun q : ℝ × (ℝ × ℝ) => (T, q.2)) (by fun_prop)
          fun q hq => ⟨⟨hT, le_rfl⟩, hq.2⟩)
    · rcases le_total a T with h | h
      · exact (hG a ⟨ha.1, h⟩).congr (e₁ a h)
      · exact (hH a ⟨h, ha.2⟩).congr (e₂ a h)

/-- Paths of fields on the edges and at both ends that fit together are fields on the rim. -/
theorem IsStructurePath.isRimPath (h : IsStructurePath R κ)
    {u v m n : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hu : IsEdgePath univ (fun a t => κ a (0, t)) u)
    (hv : IsEdgePath univ (fun a t => κ a (1, t)) v)
    (hm : IsEdgePath (Icc 0 1) (fun a s => κ a (s, -R)) m)
    (hn : IsEdgePath (Icc 0 1) (fun a s => κ a (s, R)) n)
    (huv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, (t ≤ -R → u a t = m a 0 ∧ v a t = m a 1) ∧
      (R ≤ t → u a t = n a 0 ∧ v a t = n a 1)) :
    IsRimPath R κ fun a => edgeFill R (u a) (v a) (m a) (n a) := by
  have e := fun a ha => edgeFill_eq h.pos (huv a ha)
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ stripRim R, IsUnit (edgeFill R (u a) (v a) (m a) (n a) p) ∧
      κ a p * edgeFill R (u a) (v a) (m a) (n a) p =
        edgeFill R (u a) (v a) (m a) (n a) p * Gauge.mulI d := by
    rintro a ha ⟨s, t⟩ ⟨⟨hs, -⟩, rfl | rfl | ht⟩
    · rw [((e a ha).1 t).1]
      exact ⟨hu.isUnit a ha t (mem_univ _), hu.map_mulI a ha t (mem_univ _)⟩
    · rw [((e a ha).1 t).2]
      exact ⟨hv.isUnit a ha t (mem_univ _), hv.map_mulI a ha t (mem_univ _)⟩
    · rcases le_abs'.1 ht with ht | ht
      · rw [((e a ha).2 s t).1 ht, (h.isStill a ha s hs t).1 ht]
        exact ⟨hm.isUnit a ha s hs, hm.map_mulI a ha s hs⟩
      · rw [((e a ha).2 s t).2 ht, (h.isStill a ha s hs t).2 ht]
        exact ⟨hn.isUnit a ha s hs, hn.map_mulI a ha s hs⟩
  exact ⟨h, continuousOn_edgeFill hu.continuousOn hv.continuousOn hm.continuousOn hn.continuousOn,
    fun a ha => contDiffOn_edgeFill (contDiffOn_univ.1 (hu.contDiffOn a ha))
      (contDiffOn_univ.1 (hv.contDiffOn a ha)) (hm.contDiffOn a ha) (hn.contDiffOn a ha),
    fun a ha s hs t => ⟨fun ht => (((e a ha).2 s t).1 ht).trans (((e a ha).2 s (-R)).1 le_rfl).symm,
      fun ht => (((e a ha).2 s t).2 ht).trans (((e a ha).2 s R).2 le_rfl).symm⟩,
    fun a ha p hp => (key a ha p hp).1, fun a ha p hp => (key a ha p hp).2⟩

end Path

end RefinedNotions.SignedNaturality
