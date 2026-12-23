import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.GeneralPosition
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GenericTimes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# General position of a motion of tangles

Near the ends of the arcs all members of a motion consist of the same short vertical segments,
which meet nothing else. Elsewhere the projection is perturbed by trigonometric polynomials, as
for links, so that every time is generic or one of the three events.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon

/-- The vector over a point of the plane of projection in the plane itself. -/
def frontSection : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

@[simp] lemma frontProjection_frontSection (v : ℝ × ℝ) :
    frontProjection (frontSection v) = v := by
  simp [frontSection, frontProjection_apply]

/-- Jets at a point depend only on the map near it. -/
lemma planeJet_congr {f g : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : f =ᶠ[𝓝 z] g) :
    planeJet f z = planeJet g z := by
  have hd : ∀ {f g : ℝ × ℝ → ℝ × ℝ}, f =ᶠ[𝓝 z] g → partialParam f =ᶠ[𝓝 z] partialParam g :=
    fun h => h.fderiv.mono fun _ e => by rw [partialParam, partialParam, e]
  have ht : ∀ {f g : ℝ × ℝ → ℝ × ℝ}, f =ᶠ[𝓝 z] g → partialTime f z = partialTime g z :=
    fun h => by rw [partialTime, partialTime, h.fderiv.self_of_nhds]
  have h₁ := hd h
  have h₂ := hd h₁
  have h₃ := hd h₂
  rw [planeJet, planeJet, h.self_of_nhds, h₁.self_of_nhds, h₂.self_of_nhds, h₃.self_of_nhds,
    ht h, ht h₁]

namespace Tangle

variable {n m : ℕ} {T : Tangle n m}

/-- The parameters off the end zones of width `η`. -/
def middle (T : Tangle n m) (η : ℝ) : T.Component → Set ℝ :=
  Sum.elim (fun _ => Ioo η (1 - η)) fun _ => univ

lemma isOpen_middle (η : ℝ) (c : T.Component) : IsOpen (T.middle η c) := by
  cases c
  exacts [isOpen_Ioo, isOpen_univ]

namespace Motion

variable (H : T.Motion)

/-- The members are generic off the middles and stand still, vertical, near the ends. -/
theorem exists_margin :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t < η ∨ 1 - η < t →
        H.curve (.inl i) (u, t) = H.curve (.inl i) (0, t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, T.IsGenericOff (fun c t => H.curve c (u, t)) (T.middle η) := by
  obtain ⟨δ, hδ, hfix⟩ := H.fixed
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> norm_num
  have hfix' : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| ≤ ζ →
      H.curve (.inl i) (u, t) 0 = tangleBoundaryPoint (T.endpoint (i, b)) 0 ∧
      H.curve (.inl i) (u, t) 1 = tangleBoundaryPoint (T.endpoint (i, b)) 1 ∧
      H.curve (.inl i) (u, t) = H.curve (.inl i) (0, t) := by
    refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
    obtain ⟨ε, hε, hv⟩ := (H.admits 0 h0).vertical i b
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with ζ hζ u hu t ht htb
    obtain ⟨hζδ, hζε⟩ := lt_min_iff.1 (lt_of_le_of_lt htb hζ.2)
    have hst : H.curve (.inl i) (u, t) = H.curve (.inl i) (0, t) := hfix i u hu t ht (by
      fin_cases b <;> simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at hζδ ⊢
      · exact Or.inl (lt_of_le_of_lt (le_abs_self t) hζδ)
      · exact Or.inr (by linarith [(abs_lt.1 hζδ).1]))
    obtain ⟨e₀, e₁⟩ := hv t ht hζε
    rw [(H.admits 0 h0).arc_endpoint i b] at e₀ e₁
    exact ⟨by rw [hst]; exact e₀, by rw [hst]; exact e₁, hst⟩
  -- the heights near the ends
  have hz : ∀ d > (0 : ℝ), ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ i (b : Fin 2), ∀ t,
      |t - ((b : ℕ) : ℝ)| ≤ ζ →
      |H.curve (.inl i) (0, t) 2 - tangleBoundaryPoint (T.endpoint (i, b)) 2| < d := by
    intro d hd
    refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
    have hc : Continuous fun t => H.curve (.inl i) (0, t) 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (H.contDiff_apply (.inl i) 0).continuous
    obtain ⟨ε, hε, hball⟩ := Metric.continuous_iff.1 hc ((b : ℕ) : ℝ) d hd
    filter_upwards [Ioo_mem_nhdsGT hε] with ζ hζ t ht
    have := hball t (lt_of_le_of_lt ht hζ.2)
    rwa [Real.dist_eq, (H.admits 0 h0).arc_endpoint i b] at this
  obtain ⟨ζ, ⟨hζz, hζf⟩, hζ⟩ := ((hz (1 / 2) (by norm_num)).and hfix').and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) |>.exists
  -- the other points keep away from the faces
  let K : T.Component → Set ℝ := Sum.elim (fun _ => Icc ζ (1 - ζ)) fun _ => Icc 0 1
  obtain ⟨d, hd, hlow⟩ : ∃ d > (0 : ℝ), ∀ c, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ K c,
      H.curve c w 2 ∈ Icc d (1 - d) := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ c, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ K c,
        H.curve c w 2 ∈ Icc d (1 - d) := by
      refine eventually_all.2 fun c => eventually_forall_of_prod_nhdsWithin
        (isCompact_Icc.prod (by cases c <;> exact isCompact_Icc)) fun w hw => ?_
      have hmem : H.curve c w 2 ∈ Ioo (0 : ℝ) 1 := by
        rcases c with i | i
        · exact (H.admits _ hw.1).arc_mem_slab i w.2
            ⟨lt_of_lt_of_le hζ.1 hw.2.1, by linarith [hw.2.2, hζ.1]⟩
        · exact (H.admits _ hw.1).circle_mem_slab i w.2
      have hc : Continuous fun p : ℝ × ℝ × ℝ => H.curve c p.2 2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          ((H.contDiff c).continuous.comp continuous_snd)
      refine Eventually.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds) ?_
      rw [← nhds_prod_eq]
      have h₁ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, w), p.1 < H.curve c p.2 2 :=
        continuous_fst.continuousAt.eventually_lt hc.continuousAt hmem.1
      have h₂ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, w), H.curve c p.2 2 < 1 - p.1 :=
        hc.continuousAt.eventually_lt (continuous_const.sub continuous_fst).continuousAt
          (by simpa using hmem.2)
      exact h₁.mp (h₂.mono fun p h₂ h₁ => ⟨h₁.le, h₂.le⟩)
    obtain ⟨d, hd, hd₀⟩ :=
      (this.and (eventually_mem_nhdsWithin : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0)).exists
    exact ⟨d, hd₀, hd⟩
  obtain ⟨η, hηd, hη⟩ :=
    ((hz d hd).and (eventually_mem_set.2 (Ioo_mem_nhdsGT hζ.1))).exists
  refine ⟨η, hη.1, hη.2.trans hζ.2, fun i u hu t ht h => ?_, fun u hu => ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| ≤ ζ := by
      rcases h with h | h
      · exact ⟨0, by simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
                     rw [abs_of_nonneg ht.1]; linarith [hη.2]⟩
      · exact ⟨1, by simp only [Fin.val_one, Nat.cast_one]
                     rw [abs_of_nonpos (by linarith [ht.2])]; linarith [hη.2]⟩
    exact (hζf i b u hu t ht hb).2.2
  -- a parameter of an end zone shares its projection only with itself
  have halone : ∀ c d' s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → t ∉ T.middle η d' →
      frontProjection (H.curve c (u, s)) = frontProjection (H.curve d' (u, t)) →
      H.curve c (u, s) = H.curve d' (u, t) := by
    intro c d' s t hs ht htm he
    rcases d' with j | j
    swap
    · exact absurd (mem_univ t) htm
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| ≤ η := by
      rcases not_and_or.1 htm with h | h
      · exact ⟨0, by simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
                     rw [abs_of_nonneg ht.1]; linarith⟩
      · exact ⟨1, by simp only [Fin.val_one, Nat.cast_one]
                     rw [abs_of_nonpos (by linarith [ht.2])]; linarith⟩
    obtain ⟨x₁, y₁, f₁⟩ := hζf j b u hu t ht (hb.trans hη.2.le)
    obtain ⟨hx, hzz⟩ := Prod.ext_iff.1 he
    simp only [frontProjection_apply] at hx hzz
    have hzt := hηd j b t hb
    rw [← f₁] at hzt
    have hp : ∀ p : Fin n ⊕ Fin m, tangleBoundaryPoint p 2 = 0 ∨ tangleBoundaryPoint p 2 = 1 := by
      rintro (i | i) <;> simp [tangleBoundaryPoint]
    by_cases hsK : s ∈ K c
    · have := hlow c (u, s) ⟨hu, hsK⟩
      rw [abs_lt] at hzt
      rcases hp (T.endpoint (j, b)) with h | h <;> rw [h] at hzt <;>
        linarith [this.1, this.2, hzt.1, hzt.2, hzz]
    rcases c with i | i
    swap
    · exact absurd hs hsK
    obtain ⟨b', hb'⟩ : ∃ b' : Fin 2, |s - ((b' : ℕ) : ℝ)| ≤ ζ := by
      rcases not_and_or.1 (show ¬ (ζ ≤ s ∧ s ≤ 1 - ζ) from hsK) with h | h
      · exact ⟨0, by simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
                     rw [abs_of_nonneg hs.1]; linarith⟩
      · exact ⟨1, by simp only [Fin.val_one, Nat.cast_one]
                     rw [abs_of_nonpos (by linarith [hs.2])]; linarith⟩
    obtain ⟨x₂, y₂, f₂⟩ := hζf i b' u hu s hs hb'
    have hzs := hζz i b' s hb'
    rw [← f₂] at hzs
    have hzt' := hζz j b t (hb.trans hη.2.le)
    rw [← f₁] at hzt'
    have hsame : tangleBoundaryPoint (T.endpoint (i, b')) =
        tangleBoundaryPoint (T.endpoint (j, b)) := by
      ext q
      fin_cases q
      · exact x₂.symm.trans (hx.trans x₁)
      · rcases T.endpoint (i, b') with p | p <;> rcases T.endpoint (j, b) with p' | p' <;>
          simp [tangleBoundaryPoint]
      · show tangleBoundaryPoint _ 2 = tangleBoundaryPoint _ 2
        rw [abs_lt] at hzs hzt'
        rcases hp (T.endpoint (i, b')) with h | h <;> rcases hp (T.endpoint (j, b)) with h' | h' <;>
          rw [h] at hzs ⊢ <;> rw [h'] at hzt' ⊢ <;> linarith
    ext q
    fin_cases q
    · exact hx
    · exact y₂.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hsame).trans y₁.symm)
    · exact hzz
  refine ⟨fun c t ht htm hzero => ?_, fun p q hp hq hn hm hne => ?_,
    fun p q r hp hq hr hn h₁ h₂ => ?_⟩
  · rcases c with i | i
    swap
    · exact htm (mem_univ t)
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| < ζ := by
      rcases not_and_or.1 htm with h | h
      · exact ⟨0, by simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
                     rw [abs_of_nonneg ht.1]; linarith [hη.2]⟩
      · exact ⟨1, by simp only [Fin.val_one, Nat.cast_one]
                     rw [abs_of_nonpos (by linarith [ht.2])]; linarith [hη.2]⟩
    refine (H.admits u hu).deriv_ne_zero (.inl i) t ht ?_
    obtain ⟨hx, hz⟩ := Prod.ext_iff.1 hzero
    simp only [frontProjection_apply, Prod.fst_zero, Prod.snd_zero] at hx hz
    ext q
    fin_cases q
    · exact hx
    · refine (uniqueDiffOn_Icc_zero_one _ ht).eq_deriv _
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          ((H.contDiff_apply (.inl i) u).differentiable (by simp) t).hasDerivAt).hasDerivWithinAt)
        ((hasDerivWithinAt_const _ _ (tangleBoundaryPoint (T.endpoint (i, b)) 1)
          ).congr_of_eventuallyEq ?_ (hζf i b u hu t ht hb.le).2.1)
      have hnhd : {s : ℝ | |s - ((b : ℕ) : ℝ)| < ζ} ∈ 𝓝[Icc 0 1] t :=
        nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hb)
      filter_upwards [self_mem_nhdsWithin, hnhd] with s hs hsb
      exact (hζf i b u hu s hs hsb.le).2.1
    · exact hz
  · rcases not_and_or.1 hn with h | h
    · exact absurd (halone _ _ _ _ hq hp h hm.symm).symm hne
    · exact absurd (halone _ _ _ _ hp hq h hm) hne
  · rcases not_and_or.1 hn with h | h
    · exact Or.inl (halone _ _ _ _ hq hp h h₁.symm).symm
    rcases not_and_or.1 h with h | h
    · exact Or.inl (halone _ _ _ _ hp hq h h₁)
    · exact Or.inr (Or.inl (halone _ _ _ _ hp hr h h₂))

/-- An interior time at which the degenerations of plane curves are excluded is generic or one
event. -/
theorem isGeneric_or_event {η : ℝ} (hη : 0 < η)
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, T.IsGenericOff (fun c t => H.curve c (u, t)) (T.middle η))
    (e : T.Component ≃ Fin (T.numArcs + T.numCircles))
    {f : Fin (T.numArcs + T.numCircles) → ℝ × ℝ → ℝ × ℝ}
    (hN : CurveFamily.IsNondegenerate f)
    (hf : ∀ c τ, ∀ t ∈ T.middle η c, f (e c) =ᶠ[𝓝 (τ, t)] H.plane c)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (H.member (Ioo_subset_Icc_self hτ)).IsGeneric ∨ (∃ x, H.IsCuspAt τ x) ∨
      (∃ a b, H.IsTangencyAt τ a b) ∨ ∃ a, H.IsTripleAt τ a := by
  have hI : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  have hoffτ := hoff τ hI
  let P : T.Component × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => H.curve p.1 (τ, p.2)
  let J : T.Component × ℝ → Fin 6 → ℝ × ℝ := fun p => planeJet (H.plane p.1) (τ, p.2)
  have hvel : ∀ (p : T.Component × ℝ),
      frontProjection (deriv (fun s => H.curve p.1 (τ, s)) p.2) = J p 1 := fun p =>
    (H.partialParam_plane _ _ _).symm
  have avoid : ∀ {k q N : ℕ} {E : CurveFamily.Equations k q N}, CurveFamily.Avoids f E →
      ∀ pts : Fin k → T.Component × ℝ,
      (∀ l, (pts l).2 ∈ Icc (0 : ℝ) 1 ∧ (pts l).2 ∈ T.middle η (pts l).1) →
      (∀ l l', l < l' → P (pts l) ≠ P (pts l')) → ∀ μ : Fin q → ℝ,
      ¬ ∀ r, E μ r (fun l => J (pts l)) = 0 := by
    intro k q N E hE pts hin hne μ h
    refine hE τ hτ (fun l => (e (pts l).1, (pts l).2)) (fun l l' hl => ?_) μ fun r => ?_
    · rintro ⟨h₁, j, hj⟩
      refine hne l l' hl ?_
      rcases hs : pts l with ⟨c, s⟩
      rcases ht : pts l' with ⟨c', t⟩
      obtain rfl : c = c' := by simpa [hs, ht] using e.injective h₁
      simp only [hs, ht] at hj
      subst hj
      rcases c with i | i
      · obtain rfl : j = 0 := by
          have e₁ := (hin l).2
          have e₂ := (hin l').2
          rw [hs] at e₁
          rw [ht] at e₂
          have a₁ : (-1 : ℝ) < j := by linarith [e₁.2, e₂.1, hη, e₁.1, e₂.2]
          have a₂ : (j : ℝ) < 1 := by linarith [e₁.1, e₂.2, hη, e₁.2, e₂.1]
          norm_cast at a₁ a₂
          omega
        rw [Int.cast_zero, add_zero]
      · exact ((H.admits τ hI).add_period (c := .inr i) (k := j) trivial s).symm
    · rw [show (fun l => planeJet (f (e (pts l).1)) (τ, (pts l).2)) = fun l => J (pts l) from
        funext fun l => planeJet_congr (hf _ τ _ (hin l).2)]
      exact h r
  -- what the genericity off the middles gives
  have hin₁ : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → J p 1 = 0 → p.2 ∈ T.middle η p.1 :=
    fun p hp h => by_contra fun hn => hoffτ.immersed p.1 p.2 hp hn ((hvel p).trans h)
  have hin₂ : ∀ p q : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
      J p 0 = J q 0 → P p ≠ P q → planeCross (J p 1) (J q 1) = 0 →
      p.2 ∈ T.middle η p.1 ∧ q.2 ∈ T.middle η q.1 := fun p q hp hq hm hne h =>
    by_contra fun hn => hoffτ.transverse p q hp hq hn hm hne (by rw [hvel, hvel]; exact h)
  have hin₃ : ∀ p q r : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
      r.2 ∈ Icc (0 : ℝ) 1 → J p 0 = J q 0 → J p 0 = J r 0 → P p ≠ P q → P p ≠ P r → P q ≠ P r →
      p.2 ∈ T.middle η p.1 ∧ q.2 ∈ T.middle η q.1 ∧ r.2 ∈ T.middle η r.1 :=
    fun p q r hp hq hr h₁ h₂ n₁ n₂ n₃ => by_contra fun hn => by
      rcases hoffτ.double p q r hp hq hr hn h₁ h₂ with h | h | h
      exacts [n₁ h, n₂ h, n₃ h]
  have harc : ∀ p : T.Component × ℝ, p.2 ∈ T.middle η p.1 → ∀ i, p.1 = .inl i →
      p.2 ∈ Ioo (0 : ℝ) 1 := fun p hp i hi => by
    rw [hi] at hp
    exact ⟨hη.trans hp.1, by linarith [hp.2]⟩
  have smul_of : ∀ {v w : ℝ × ℝ}, w ≠ 0 → planeCross v w = 0 → ∃ c : ℝ, v = c • w :=
    fun hw h => CurveFamily.exists_eq_smul_of_planeCross_eq_zero hw
      (by simp only [Link.planeCross] at h ⊢; linarith)
  by_cases himm : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → J p 1 ≠ 0
  swap
  · -- a cusp
    push Not at himm
    obtain ⟨x, hx, hx₁⟩ := himm
    have hxm := hin₁ x hx hx₁
    have hbr : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → J p 0 = J x 0 → P p = P x :=
      fun p hp he => by
        by_contra hne
        obtain ⟨-, hpm⟩ := hin₂ x p hx hp he.symm (Ne.symm hne)
          (by rw [hx₁]; simp [Link.planeCross])
        exact avoid hN.cuspOnBranch ![x, p]
          (by simp [-mem_Icc, Fin.forall_fin_two, hx, hp, hxm, hpm])
          (by simpa [Fin.forall_fin_two] using Ne.symm hne) ![]
          (by simp [-mem_Icc, Fin.forall_fin_two, CurveFamily.cuspOnBranch, hx₁, he])
    have hevt : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → P p = P x →
        p.2 ∈ H.eventSet τ ![x] p.1 := fun p hp he => ⟨hp, 0, he⟩
    have hw : J x 2 ≠ 0 := fun h => avoid hN.flatCusp ![x]
      (by simp [-mem_Icc, hx, hxm]) (by simp) ![]
      (by simp [-mem_Icc, Fin.forall_fin_two, CurveFamily.flatCusp, hx₁, h])
    refine Or.inr (Or.inl ⟨x, ⟨hτ, by simp [-mem_Icc, hx], ?_, fun l l' _ => Subsingleton.elim l l',
      fun l l' => by rw [Subsingleton.elim l l'], fun l c t ht he => ?_, ?_⟩, hx₁, fun h => ?_,
      fun h => ?_⟩)
    · simpa using harc x hxm
    · exact hevt (c, t) ht (hbr (c, t) ht (by rw [Subsingleton.elim l 0] at he; exact he))
    · refine ⟨fun c t ht hn h0 => ?_, fun p q hp hq hn hm hne h0 => ?_,
        fun p q r hp hq hr hn h₁ h₂ => ?_⟩
      · rw [hvel (c, t)] at h0
        have hne : P x ≠ P (c, t) := fun e => hn (hevt (c, t) ht e.symm)
        exact avoid hN.twoCusps ![x, (c, t)]
          (by simp [-mem_Icc, Fin.forall_fin_two, hx, ht, hxm, hin₁ (c, t) ht h0])
          (by simpa [Fin.forall_fin_two] using hne) ![]
          (by simp [-mem_Icc, Fin.forall_fin_two, CurveFamily.twoCusps, hx₁, h0])
      · rw [hvel, hvel] at h0
        obtain ⟨hpm, hqm⟩ := hin₂ p q hp hq hm hne h0
        have hpx : P x ≠ P p := fun e => hne ((e.symm.trans
          (hbr q hq (hm.symm.trans (congrArg frontProjection e.symm))).symm))
        have hqx : P x ≠ P q := fun e => hne ((hbr p hp (hm.trans (congrArg frontProjection
          e.symm))).trans e)
        have hq1 : J q 1 ≠ 0 := fun e => avoid hN.twoCusps ![x, q]
          (by simp [-mem_Icc, Fin.forall_fin_two, hx, hq, hxm, hqm])
          (by simpa [Fin.forall_fin_two] using hqx)
          ![] (by simp [-mem_Icc, Fin.forall_fin_two, CurveFamily.twoCusps, hx₁, e])
        obtain ⟨c, hc⟩ := smul_of hq1 h0
        exact avoid hN.cuspWithTangency ![x, p, q]
          (by simp [-mem_Icc, Fin.forall_fin_succ, hx, hp, hq, hxm, hpm, hqm])
          (by simp [-mem_Icc, Fin.forall_fin_succ, hpx, hqx]; exact hne) ![c]
          (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.cuspWithTangency, hx₁, hc,
            show J p 0 = J q 0 from hm])
      · by_contra! hne
        obtain ⟨n₁, n₂, n₃⟩ := hne
        obtain ⟨hpm, hqm, hrm⟩ := hin₃ p q r hp hq hr h₁ h₂ n₁ n₂ n₃
        have hpx : P x ≠ P p := fun e => n₁ (e.symm.trans
          (hbr q hq (h₁.symm.trans (congrArg frontProjection e.symm))).symm)
        have hqx : P x ≠ P q := fun e => n₁ ((hbr p hp (h₁.trans (congrArg frontProjection
          e.symm))).trans e)
        have hrx : P x ≠ P r := fun e => n₂ ((hbr p hp (h₂.trans (congrArg frontProjection
          e.symm))).trans e)
        exact avoid hN.cuspWithTriple ![x, p, q, r]
          (by simp [-mem_Icc, Fin.forall_fin_succ, hx, hp, hq, hr, hxm, hpm, hqm, hrm])
          (by simp [-mem_Icc, Fin.forall_fin_succ, hpx, hqx, hrx]; exact ⟨⟨n₁, n₂⟩, n₃⟩) ![]
          (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.cuspWithTriple, hx₁,
            show J q 0 = J p 0 from h₁.symm, show J r 0 = J p 0 from h₂.symm])
    · obtain ⟨c, hc⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero (v := J x 3) hw h
      exact avoid hN.degenerateCusp ![x] (by simp [-mem_Icc, hx, hxm]) (by simp) ![c]
        (by simp [-mem_Icc, Fin.forall_fin_two, CurveFamily.degenerateCusp, hx₁, hc])
    · obtain ⟨c, hc⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero (v := J x 5) hw h
      exact avoid hN.slowCusp ![x] (by simp [-mem_Icc, hx, hxm]) (by simp) ![c]
        (by simp [-mem_Icc, Fin.forall_fin_two, CurveFamily.slowCusp, hx₁, hc])
  by_cases hcr : ∀ p q : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
      J p 0 = J q 0 → P p ≠ P q → planeCross (J p 1) (J q 1) ≠ 0
  swap
  · -- a tangency
    push Not at hcr
    obtain ⟨a, b, ha, hb, hab, hne, hc0⟩ := hcr
    obtain ⟨ham, hbm⟩ := hin₂ a b ha hb hab hne hc0
    obtain ⟨k, hk⟩ := smul_of (himm b hb) hc0
    have hbr : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → J p 0 = J a 0 →
        P p = P a ∨ P p = P b := fun p hp he => by
      by_contra! hn
      obtain ⟨-, -, hpm⟩ := hin₃ a b p ha hb hp hab he.symm hne (Ne.symm hn.1) (Ne.symm hn.2)
      exact avoid hN.tangencyOnBranch ![a, b, p]
        (by simp [-mem_Icc, Fin.forall_fin_succ, ha, hb, hp, ham, hbm, hpm])
        (by simp [-mem_Icc, Fin.forall_fin_succ, hne, Ne.symm hn.1, Ne.symm hn.2]) ![k]
        (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.tangencyOnBranch, hk, ← hab, he])
    have hevt : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → P p = P a ∨ P p = P b →
        p.2 ∈ H.eventSet τ ![a, b] p.1 := fun p hp he => ⟨hp, by
      rcases he with he | he
      exacts [⟨0, he⟩, ⟨1, he⟩]⟩
    have hout : ∀ p : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → p.2 ∉ H.eventSet τ ![a, b] p.1 →
        J p 0 ≠ J a 0 ∧ P a ≠ P p ∧ P b ≠ P p := fun p hp hn =>
      ⟨fun e => hn (hevt p hp (hbr p hp e)), fun e => hn (hevt p hp (Or.inl e.symm)),
        fun e => hn (hevt p hp (Or.inr e.symm))⟩
    refine Or.inr (Or.inr (Or.inl ⟨a, b, ⟨hτ, ?_, ?_, ?_, ?_, fun l c t ht he => ?_, ?_⟩,
      himm a ha, himm b hb, ⟨k, hk, fun h => ?_⟩, fun h => ?_⟩))
    · simp [-mem_Icc, Fin.forall_fin_two, ha, hb]
    · simpa [Fin.forall_fin_two] using ⟨harc a ham, harc b hbm⟩
    · simp [-mem_Icc, Fin.forall_fin_two, P] at hne ⊢
      exact ⟨hne, Ne.symm hne⟩
    · simp [-mem_Icc, Fin.forall_fin_two, show H.plane a.1 (τ, a.2) = H.plane b.1 (τ, b.2) from hab]
    · refine hevt (c, t) ht (hbr (c, t) ht ?_)
      fin_cases l
      exacts [he, he.trans hab.symm]
    · refine ⟨fun c t ht _ h0 => himm (c, t) ht ((hvel (c, t)).symm.trans h0),
        fun p q hp hq hn hm hpq h0 => ?_, fun p q r hp hq hr hn h₁ h₂ => ?_⟩
      · rw [hvel, hvel] at h0
        obtain ⟨hpm, hqm⟩ := hin₂ p q hp hq hm hpq h0
        have hpa : J p 0 ≠ J a 0 := fun e => hn
          ⟨hevt p hp (hbr p hp e), hevt q hq (hbr q hq ((show J p 0 = J q 0 from hm).symm.trans e))⟩
        obtain ⟨l, hl⟩ := smul_of (himm q hq) h0
        refine avoid hN.twoTangencies ![a, b, p, q]
          (by simp [-mem_Icc, Fin.forall_fin_succ, ha, hb, hp, hq, ham, hbm, hpm, hqm]) ?_ ![k, l]
          (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.twoTangencies, hk, hl, hab,
            show J p 0 = J q 0 from hm])
        have ea : ∀ y : T.Component × ℝ, J y 0 = J p 0 → P a ≠ P y ∧ P b ≠ P y := fun y hy =>
          ⟨fun e => hpa (hy.symm.trans (congrArg frontProjection e.symm)),
            fun e => hpa (hy.symm.trans ((congrArg frontProjection e.symm).trans hab.symm))⟩
        simp [-mem_Icc, Fin.forall_fin_succ, hne, ea p rfl, ea q hm.symm]
        exact hpq
      · by_contra! hd
        obtain ⟨n₁, n₂, n₃⟩ := hd
        obtain ⟨hpm, hqm, hrm⟩ := hin₃ p q r hp hq hr h₁ h₂ n₁ n₂ n₃
        by_cases hpa : J p 0 = J a 0
        · rcases hbr p hp hpa with e | e <;>
            rcases hbr q hq ((show J p 0 = J q 0 from h₁).symm.trans hpa) with e' | e' <;>
            rcases hbr r hr ((show J p 0 = J r 0 from h₂).symm.trans hpa) with e'' | e'' <;>
            first
              | exact n₁ (e.trans e'.symm)
              | exact n₂ (e.trans e''.symm)
              | exact n₃ (e'.trans e''.symm)
        have ea : ∀ y : T.Component × ℝ, J y 0 = J p 0 → P a ≠ P y ∧ P b ≠ P y := fun y hy =>
          ⟨fun e => hpa (hy.symm.trans (congrArg frontProjection e.symm)),
            fun e => hpa (hy.symm.trans ((congrArg frontProjection e.symm).trans hab.symm))⟩
        refine avoid hN.tangencyWithTriple ![a, b, p, q, r]
          (by simp [-mem_Icc, Fin.forall_fin_succ, ha, hb, hp, hq, hr, ham, hbm, hpm, hqm,
            hrm]) ?_ ![k]
          (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.tangencyWithTriple, hk, hab,
            show J q 0 = J p 0 from h₁.symm, show J r 0 = J p 0 from h₂.symm])
        simp [-mem_Icc, Fin.forall_fin_succ, hne, ea p rfl, ea q h₁.symm, ea r h₂.symm]
        exact ⟨⟨n₁, n₂⟩, n₃⟩
    · obtain ⟨l, hl⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero
        (v := J a 2 - k ^ 2 • J b 2) (himm b hb) h
      exact avoid hN.osculation ![a, b] (by simp [-mem_Icc, Fin.forall_fin_two, ha, hb, ham, hbm])
        (by simpa [Fin.forall_fin_two] using hne) ![k, l]
        (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.osculation, hk, hab, hl])
    · obtain ⟨l, hl⟩ := CurveFamily.exists_eq_smul_of_planeCross_eq_zero
        (v := J a 4 - J b 4) (himm b hb) h
      exact avoid hN.slowTangency ![a, b] (by simp [-mem_Icc, Fin.forall_fin_two, ha, hb, ham, hbm])
        (by simpa [Fin.forall_fin_two] using hne) ![k, l]
        (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.slowTangency, hk, hab, hl])
  by_cases h3 : ∀ p q r : T.Component × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 →
      r.2 ∈ Icc (0 : ℝ) 1 → J p 0 = J q 0 → J p 0 = J r 0 → P p = P q ∨ P p = P r ∨ P q = P r
  · exact Or.inl ((H.isGeneric_member_iff hI).2
      ⟨fun c t ht _ h0 => himm (c, t) ht ((hvel (c, t)).symm.trans h0),
        fun p q hp hq _ hm hne h0 => hcr p q hp hq hm hne (by rwa [hvel, hvel] at h0),
        fun p q r hp hq hr _ => h3 p q r hp hq hr⟩)
  -- a triple point
  push Not at h3
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, n₁, n₂, n₃⟩ := h3
  have hy : ∀ x y : T.Component × ℝ, J x 0 = J y 0 → P x 1 = P y 1 → P x = P y := fun x y he h => by
    obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 (show frontProjection (P x) = frontProjection (P y) from he)
    ext i
    fin_cases i
    exacts [h₀, h, h₂]
  obtain ⟨a, haI, hameet, hover⟩ : ∃ a : Fin 3 → T.Component × ℝ,
      (∀ l, (a l).2 ∈ Icc (0 : ℝ) 1) ∧ (∀ l l', J (a l) 0 = J (a l') 0) ∧
      ∀ l l', l < l' → P (a l) 1 < P (a l') 1 := by
    have mk : ∀ x y z : T.Component × ℝ, x.2 ∈ Icc (0 : ℝ) 1 → y.2 ∈ Icc (0 : ℝ) 1 →
        z.2 ∈ Icc (0 : ℝ) 1 → J x 0 = J p 0 → J y 0 = J p 0 → J z 0 = J p 0 →
        P x 1 < P y 1 → P y 1 < P z 1 →
        ∃ a : Fin 3 → T.Component × ℝ, (∀ l, (a l).2 ∈ Icc (0 : ℝ) 1) ∧
          (∀ l l', J (a l) 0 = J (a l') 0) ∧ ∀ l l', l < l' → P (a l) 1 < P (a l') 1 :=
      fun x y z hx hy hz jx jy jz l₁ l₂ => ⟨![x, y, z],
        by simp [-mem_Icc, Fin.forall_fin_succ, hx, hy, hz],
        by simp [-mem_Icc, Fin.forall_fin_succ, jx, jy, jz],
        by simp [Fin.forall_fin_succ]; exact ⟨⟨l₁, l₁.trans l₂⟩, l₂⟩⟩
    have dpq : P p 1 ≠ P q 1 := fun h => n₁ (hy p q hpq h)
    have dpr : P p 1 ≠ P r 1 := fun h => n₂ (hy p r hpr h)
    have dqr : P q 1 ≠ P r 1 := fun h => n₃ (hy q r (hpq.symm.trans hpr) h)
    rcases dpq.lt_or_gt with a₁ | a₁ <;> rcases dpr.lt_or_gt with a₂ | a₂ <;>
      rcases dqr.lt_or_gt with a₃ | a₃
    · exact mk p q r hp hq hr rfl hpq.symm hpr.symm a₁ a₃
    · exact mk p r q hp hr hq rfl hpr.symm hpq.symm a₂ a₃
    · linarith
    · exact mk r p q hr hp hq hpr.symm rfl hpq.symm a₂ a₁
    · exact mk q p r hq hp hr hpq.symm rfl hpr.symm a₁ a₂
    · linarith
    · exact mk q r p hq hr hp hpq.symm hpr.symm rfl a₃ a₂
    · exact mk r q p hr hq hp hpr.symm hpq.symm rfl a₃ a₁
  have hainj : ∀ l l', P (a l) = P (a l') → l = l' := fun l l' he => by
    rcases lt_trichotomy l l' with h | h | h
    exacts [absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he) (hover l l' h).ne, h,
      absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he) (hover l' l h).ne']
  have hcn : ∀ l l', l ≠ l' → P (a l) ≠ P (a l') := fun l l' h e => h (hainj l l' e)
  have ham : ∀ l, (a l).2 ∈ T.middle η (a l).1 := by
    obtain ⟨m₀, m₁, m₂⟩ := hin₃ (a 0) (a 1) (a 2) (haI 0) (haI 1) (haI 2) (hameet 0 1)
      (hameet 0 2) (hcn _ _ (by decide)) (hcn _ _ (by decide)) (hcn _ _ (by decide))
    simp [-mem_Icc, Fin.forall_fin_succ, m₀, m₁, m₂]
  have hbr : ∀ x : T.Component × ℝ, x.2 ∈ Icc (0 : ℝ) 1 → J x 0 = J (a 0) 0 →
      x.2 ∈ H.eventSet τ a x.1 := fun x hx he => by
    by_contra hn
    have hne : ∀ l, P x ≠ P (a l) := fun l e => hn ⟨hx, l, e⟩
    obtain ⟨hxm, -, -⟩ := hin₃ x (a 0) (a 1) hx (haI 0) (haI 1) he (he.trans (hameet 0 1))
      (hne 0) (hne 1) (hcn _ _ (by decide))
    exact avoid hN.quadruplePoint ![a 0, a 1, a 2, x]
      (by simp [-mem_Icc, Fin.forall_fin_succ, haI, ham, hx, hxm])
      (by simp [-mem_Icc, Fin.forall_fin_succ, hcn, fun l => Ne.symm (hne l)]) ![]
      (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.quadruplePoint, he, hameet 1 0,
        hameet 2 0])
  refine Or.inr (Or.inr (Or.inr ⟨a, ⟨hτ, haI, fun l => harc _ (ham l), hainj, hameet,
    fun l c t ht he => hbr (c, t) ht (he.trans (hameet l 0)), ?_⟩, fun l l' hll =>
      hcr _ _ (haI l) (haI l') (hameet l l') (hcn l l' hll), hover, ?_⟩))
  · refine ⟨fun c t ht _ h0 => himm (c, t) ht ((hvel (c, t)).symm.trans h0),
      fun x y hx hy _ hm hne h0 => hcr x y hx hy hm hne (by rwa [hvel, hvel] at h0),
      fun x y z hx hy hz hn h₁ h₂ => ?_⟩
    by_contra! hd
    obtain ⟨d₁, d₂, d₃⟩ := hd
    by_cases hx0 : J x 0 = J (a 0) 0
    · exact hn ⟨hbr x hx hx0, hbr y hy ((show J x 0 = J y 0 from h₁).symm.trans hx0),
        hbr z hz ((show J x 0 = J z 0 from h₂).symm.trans hx0)⟩
    obtain ⟨hxm, hym, hzm⟩ := hin₃ x y z hx hy hz h₁ h₂ d₁ d₂ d₃
    have ea : ∀ w : T.Component × ℝ, J w 0 = J x 0 → ∀ l, P (a l) ≠ P w := fun w hw l e =>
      hx0 (hw.symm.trans ((congrArg frontProjection e.symm).trans (hameet l 0)))
    refine avoid hN.twoTriples ![a 0, a 1, a 2, x, y, z]
      (by simp [-mem_Icc, Fin.forall_fin_succ, haI, ham, hx, hy, hz, hxm, hym, hzm]) ?_ ![]
      (by simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.twoTriples, hameet 1 0, hameet 2 0,
        show J y 0 = J x 0 from h₁.symm, show J z 0 = J x 0 from h₂.symm])
    simp [-mem_Icc, Fin.forall_fin_succ, hcn, ea x rfl, ea y h₁.symm, ea z h₂.symm]
    exact ⟨⟨d₁, d₂⟩, d₃⟩
  · rintro ⟨α, hα⟩
    exact avoid hN.slowTriple ![a 0, a 1, a 2] (by simp [-mem_Icc, Fin.forall_fin_succ, haI, ham])
      (by simp [-mem_Icc, Fin.forall_fin_succ, hcn]) α (by
        have e₁ := hameet 1 0
        have e₂ := hameet 2 0
        have v₁ := hα 1
        have v₂ := hα 2
        simp [J, planeJet] at e₁ e₂
        simp [-mem_Icc, Fin.forall_fin_succ, CurveFamily.slowTriple, J, planeJet, e₁, e₂, v₁, v₂])

/-- Any motion has perturbations that keep both ends, the parts near the ends of the arcs and a
property that persists near every member, and whose inner times are generic or one of the three
events. -/
theorem exists_perturbation {P : (T.Component → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}
    (hP : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ {Z : Type} {l : Filter Z}
      {f : Z → T.Component → ℝ → EuclideanSpace ℝ (Fin 3)},
      T.TendsToCurves f l (fun c t => H.curve c (u₀, t)) → ∀ᶠ z in l, P (f z)) :
    ∃ G : T.Motion, (∀ c u t, u * (1 - u) = 0 → G.curve c (u, t) = H.curve c (u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, P fun c t => G.curve c (u, t)) ∧
      (∀ τ, ∀ hτ : τ ∈ Ioo (0 : ℝ) 1, (G.member (Ioo_subset_Icc_self hτ)).IsGeneric ∨
        (∃ x, G.IsCuspAt τ x) ∨ (∃ a b, G.IsTangencyAt τ a b) ∨ ∃ a, G.IsTripleAt τ a) ∧
      ∃ δ > (0 : ℝ), ∀ i, ∀ u t : ℝ, t ≤ δ ∨ 1 - δ ≤ t →
        G.curve (.inl i) (u, t) = H.curve (.inl i) (u, t) := by
  obtain ⟨η, hη, hη', hstill, hoff⟩ := H.exists_margin
  let M := T.numArcs + T.numCircles
  let e : T.Component ≃ Fin M := finSumFinEquiv
  let χ : T.Component → ℝ → ℝ := Sum.elim
    (fun _ t => Real.smoothTransition ((t - η / 2) / (η / 2)) *
      Real.smoothTransition ((1 - η / 2 - t) / (η / 2))) fun _ _ => 1
  have hχc : ∀ c, ContDiff ℝ ∞ (χ c) := by
    rintro (i | i)
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
    · exact contDiff_const
  have hχ₁ : ∀ c, ∀ t ∈ T.middle η c, χ c t = 1 := by
    rintro (i | i) t ht
    · show Real.smoothTransition _ * Real.smoothTransition _ = 1
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
        rw [le_div_iff₀ (by linarith)] <;> linarith [ht.1, ht.2]
    · rfl
  have hχ₀ : ∀ i t, t ≤ η / 2 ∨ 1 - η / 2 ≤ t → χ (.inl i) t = 0 := by
    intro i t ht
    show Real.smoothTransition _ * Real.smoothTransition _ = 0
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)), zero_mul]
    · rw [mul_comm, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) (by linarith)), zero_mul]
  let γ : PerturbCoefficients M → T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p c z =>
    H.curve c z + χ c z.2 • frontSection (perturbDeriv 0 p (e c) z)
  have hγ : ∀ c, ContDiff ℝ ∞ fun q : PerturbCoefficients M × ℝ × ℝ => γ q.1 c q.2 := fun c =>
    ((H.contDiff c).comp contDiff_snd).add (((hχc c).comp (contDiff_snd.comp contDiff_snd)).smul
      (frontSection.contDiff.comp (contDiff_perturbDeriv_uncurry 0 (e c))))
  have hends : ∀ p c t u, u * (1 - u) = 0 → γ p c (u, t) = H.curve c (u, t) := fun p c t u hu => by
    simp [γ, perturbDeriv, hu]
  have hedge : ∀ p i, ∀ u t : ℝ, t ≤ η / 2 ∨ 1 - η / 2 ≤ t →
      γ p (.inl i) (u, t) = H.curve (.inl i) (u, t) := fun p i u t ht => by simp [γ, hχ₀ i t ht]
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ≤ η / 2 ∨ 1 - η / 2 ≤ ((b : ℕ) : ℝ) := fun b => by
    fin_cases b
    exacts [Or.inl (by simp; linarith), Or.inr (by simp; linarith)]
  -- small perturbations give motions generic off the middles
  have hgood : ∀ᶠ p in 𝓝 (0 : PerturbCoefficients M), ∀ u ∈ Icc (0 : ℝ) 1,
      T.Admits (fun c t => γ p c (u, t)) ∧
        T.IsGenericOff (fun c t => γ p c (u, t)) (T.middle η) ∧ P (fun c t => γ p c (u, t)) := by
    refine eventually_forall_of_prod_nhdsWithin isCompact_Icc fun u₀ hu₀ => ?_
    have hle : 𝓝 (0 : PerturbCoefficients M) ×ˢ 𝓝[Icc (0 : ℝ) 1] u₀ ≤ 𝓝 (0, u₀) := by
      rw [nhds_prod_eq (X := PerturbCoefficients M) (Y := ℝ)]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    have hzero : (fun c t => γ (0, u₀).1 c ((0, u₀).2, t)) = fun c t => H.curve c (u₀, t) := by
      simp [γ, perturbDeriv, trigDeriv]
    have hl := (tendsToCurves_nhds (T := T)
      (f := fun (z : PerturbCoefficients M × ℝ) c t => γ z.1 c (z.2, t))
      (fun c => (hγ c).comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))) (0, u₀)).mono hle
    simp only [hzero] at hl
    have hI : ∀ᶠ z in 𝓝 (0 : PerturbCoefficients M) ×ˢ 𝓝[Icc (0 : ℝ) 1] u₀,
        z.2 ∈ Icc (0 : ℝ) 1 := tendsto_snd.eventually self_mem_nhdsWithin
    have hsm : ∀ (z : PerturbCoefficients M × ℝ) (c : T.Component),
        ContDiff ℝ ∞ fun t => γ z.1 c (z.2, t) := fun z c =>
      (hγ c).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hper : ∀ᶠ z in 𝓝 (0 : PerturbCoefficients M) ×ˢ 𝓝[Icc (0 : ℝ) 1] u₀,
        ∀ i, Periodic (fun t => γ z.1 (.inr i) (z.2, t)) 1 := hI.mono fun z hz i t => by
      have h := (H.admits z.2 hz).periodic i t
      simp [γ, χ, perturbDeriv, h, periodic_trigDeriv 0 z.1.1 (e (.inr i)) t,
        periodic_trigDeriv 0 z.1.2 (e (.inr i)) t]
    have hd : ∀ᶠ z in 𝓝 (0 : PerturbCoefficients M) ×ˢ 𝓝[Icc (0 : ℝ) 1] u₀,
        ∀ c, Differentiable ℝ fun t => γ z.1 c (z.2, t) :=
      Eventually.of_forall fun z c => (hsm z c).differentiable (by simp)
    refine (hl.eventually_admits (H.admits u₀ hu₀) hd hper (Eventually.of_forall hsm)
      (hI.mono fun z hz i b => ?_) (hI.mono fun z hz i b => ?_)).and
      ((hl.eventually_isGenericOff (H.admits u₀ hu₀) hd hper (fun c => isOpen_middle η c)
        (hoff u₀ hu₀)).and (hP u₀ hu₀ hl))
    · rw [hedge _ _ _ _ (hb b)]
      exact (H.admits z.2 hz).arc_endpoint i b
    · obtain ⟨ε, hε, hv⟩ := (H.admits z.2 hz).vertical i b
      refine ⟨min ε (η / 2), lt_min hε (by linarith), fun t ht htb => ?_⟩
      obtain ⟨h₁, h₂⟩ := lt_min_iff.1 htb
      rw [abs_lt] at h₂
      rw [hedge _ _ _ t (by fin_cases b <;> simp at h₂ <;> [left; right] <;> linarith),
        hedge _ _ _ ((b : ℕ) : ℝ) (hb b)]
      exact hv t ht h₁
  obtain ⟨p, hp, hN⟩ : ∃ p, (∀ u ∈ Icc (0 : ℝ) 1, T.Admits (fun c t => γ p c (u, t)) ∧
      T.IsGenericOff (fun c t => γ p c (u, t)) (T.middle η) ∧ P (fun c t => γ p c (u, t))) ∧
      CurveFamily.IsNondegenerate (perturbPlane (fun i => H.plane (e.symm i)) p) := by
    rcases isEmpty_or_nonempty (Fin M) with _ | _
    · refine ⟨0, hgood.self_of_nhds, ?_⟩
      constructor <;> exact fun _ _ pts => isEmptyElim (pts 0).1
    · obtain ⟨p, hp, hp'⟩ := (dense_compl_of_dimH_lt_finrank
        (CurveFamily.dimH_setOf_not_isNondegenerate fun i => H.contDiff_plane (e.symm i))
        ).inter_open_nonempty _ isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 hgood⟩
      have h2 := interior_subset hp
      exact ⟨p, h2, not_not.1 hp'⟩
  let G : T.Motion :=
    { curve := γ p
      contDiff := fun c => (hγ c).comp (contDiff_const.prodMk contDiff_id)
      admits := fun u hu => (hp u hu).1
      fixed := ⟨η / 2, by linarith, fun i u hu t ht h => by
        have h' : t ≤ η / 2 ∨ 1 - η / 2 ≤ t := h.imp le_of_lt le_of_lt
        rw [hedge p i u t h', hedge p i 0 t h']
        exact hstill i u hu t ht (h.imp (fun h => by linarith) fun h => by linarith)⟩ }
  refine ⟨G, fun c u t hu => hends p c t u hu, fun u hu => (hp u hu).2.2, fun τ hτ =>
    G.isGeneric_or_event hη (fun u hu => (hp u hu).2.1) e hN (fun c σ t ht => ?_) hτ,
    η / 2, by linarith, hedge p⟩
  filter_upwards [continuous_snd.continuousAt.eventually_mem
    ((isOpen_middle η c).mem_nhds ht)] with z hz
  simp [perturbPlane, G, γ, plane, hχ₁ c _ hz, map_add]

/-- A motion that is generic at both ends can be replaced by one in general position with the
same ends, which moves the arcs near their ends as before. -/
theorem exists_isInGeneralPosition {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1} {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1}
    (hg₀ : (H.member h₀).IsGeneric) (hg₁ : (H.member h₁).IsGeneric) :
    ∃ G : T.Motion, G.IsInGeneralPosition ∧ G.member h₀ = H.member h₀ ∧
      G.member h₁ = H.member h₁ ∧ ∃ δ > (0 : ℝ), ∀ i, ∀ u t : ℝ, t ≤ δ ∨ 1 - δ ≤ t →
        G.curve (.inl i) (u, t) = H.curve (.inl i) (u, t) := by
  obtain ⟨G, hends, -, hev, hedge⟩ := H.exists_perturbation (P := fun _ => True)
    fun _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial
  have hmem : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), u * (1 - u) = 0 → G.member hu = H.member hu :=
    fun u hu h => by simp [member, fun c t => hends c u t h]
  refine ⟨G, fun τ hτ => ?_, hmem 0 h₀ (by simp), hmem 1 h₁ (by simp), hedge⟩
  rcases eq_or_ne τ 0 with rfl | hτ₀
  · exact Or.inl (hmem 0 hτ (by simp) ▸ hg₀)
  rcases eq_or_ne τ 1 with rfl | hτ₁
  · exact Or.inl (hmem 1 hτ (by simp) ▸ hg₁)
  exact hev τ ⟨hτ.1.lt_of_ne hτ₀.symm, hτ.2.lt_of_ne hτ₁⟩

end Motion

end Tangle

end Canon
