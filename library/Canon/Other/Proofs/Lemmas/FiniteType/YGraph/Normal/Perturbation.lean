import Canon.Other.Proofs.Lemmas.Braid.Braiding.FarOrigin
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Insertion
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.LayoutShear
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse

/-!
# Layouts give pairs of crossings on generic centred links

A layout seen along a generic direction near the vertical, from an origin far to the left, is a
link in general position with pairs of crossings on arcs that turn anticlockwise. So a family of
homology spheres presented by the heights of a layout has an alternating sum spanned by insertion
brackets.

## Main results

* `Canon.Link.SwitchLayout.surgeryAlternatingSum_mem_span`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology Manifold

namespace Canon.Link.SwitchLayout

open BraidGroup
open GeneralPosition (tilt shearLink)

/-- A property that holds near each point of an interval holds on nearby intervals. -/
private theorem eventually_forall_mem_Icc {X : Type*} [TopologicalSpace X] {x₀ : X}
    {a b : X → ℝ} (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) (hab : a x₀ < b x₀)
    {g : X → ℝ → Prop}
    (h : ∀ t ∈ Icc (a x₀) (b x₀), ∀ᶠ z in 𝓝 (x₀, t), g z.1 z.2) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (a x) (b x), g x t := by
  have hlt := ha.eventually_lt hb hab
  have := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x l => g x ((1 - l) * a x + l * b x)) fun l hl => by
      have hc : ContinuousAt (fun z : X × ℝ => (z.1, (1 - z.2) * a z.1 + z.2 * b z.1)) (x₀, l) :=
        continuousAt_fst.prodMk (((continuousAt_const.sub continuousAt_snd).mul
          (ha.comp' continuousAt_fst)).add (continuousAt_snd.mul (hb.comp' continuousAt_fst)))
      exact hc.tendsto.eventually (h _ ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩)
  filter_upwards [this, hlt] with x hx hx' t ht
  have hpos : 0 < b x - a x := by linarith
  have := hx ((t - a x) / (b x - a x)) ⟨div_nonneg (by linarith [ht.1]) hpos.le,
    (div_le_one hpos).2 (by linarith [ht.2])⟩
  rwa [show (1 - (t - a x) / (b x - a x)) * a x + (t - a x) / (b x - a x) * b x = t by
    field_simp; ring] at this

variable {L : Link} {d : ℕ} (P : L.SwitchLayout d)

/-- Along some generic direction near the vertical the crossings of the pairs are still there,
with the same properties, and so they are along all directions between it and the vertical. -/
private theorem exists_nearby :
    ∃ (w : ℝ × ℝ) (σ : Fin d → Bool → ℝ × ℝ), (shearLink L w).IsGeneric ∧
      (∀ i k, cond k (σ i false).1 (σ i false).2 < cond k (σ i true).1 (σ i true).2 ∧
        cond k (σ i true).1 (σ i true).2 < cond k (σ i false).1 (σ i false).2 + 1) ∧
      (∀ i k, ∀ t ∈ Icc (cond k (σ i false).1 (σ i false).2) (cond k (σ i true).1 (σ i true).2),
        0 < (tilt w (deriv (L.curve (cond k (P.upper i) (P.lower i))) t)).2) ∧
      (∀ i k j l, i ≠ j →
        ∀ t ∈ Icc (cond k (σ i false).1 (σ i false).2) (cond k (σ i true).1 (σ i true).2),
        ∀ t' ∈ Icc (cond l (σ j false).1 (σ j false).2) (cond l (σ j true).1 (σ j true).2),
          (tilt w (L.curve (cond k (P.upper i) (P.lower i)) t)).2 ≠
            (tilt w (L.curve (cond l (P.upper j) (P.lower j)) t')).2) ∧
      (∀ i b, tilt w (L.curve (P.upper i) (σ i b).1) = tilt w (L.curve (P.lower i) (σ i b).2) ∧
        L.curve (P.lower i) (σ i b).2 2 < L.curve (P.upper i) (σ i b).1 2) ∧
      (∀ i, planeCross (tilt w (deriv (L.curve (P.upper i)) (σ i false).1))
          (tilt w (deriv (L.curve (P.lower i)) (σ i false).2)) *
        planeCross (tilt w (deriv (L.curve (P.upper i)) (σ i true).1))
          (tilt w (deriv (L.curve (P.lower i)) (σ i true).2)) < 0) ∧
      (∀ S i, i ∉ S → ∀ b,
        P.height S (P.upper i) (σ i b).1 < P.height S (P.lower i) (σ i b).2) ∧
      (∀ S, ∀ p q : Fin L.numComponents × ℝ,
        tilt w (L.curve p.1 p.2) = tilt w (L.curve q.1 q.2) → ¬SameParam p q →
          L.curve p.1 p.2 2 < L.curve q.1 q.2 2 → P.height S q.1 q.2 < P.height S p.1 p.2 →
            ∃ i ∉ S, ∃ b, q.1 = P.upper i ∧ ∃ k : ℤ, q.2 = (σ i b).1 + k) ∧
      ∀ S, ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ p q : Fin L.numComponents × ℝ,
          tilt (u • w) (L.curve p.1 p.2) = tilt (u • w) (L.curve q.1 q.2) → ¬SameParam p q →
            P.height S p.1 p.2 ≠ P.height S q.1 q.2) ∧
        ∀ c t, (∀ᶠ r in 𝓝 t, P.height S c r = L.curve c r 2) ∨
          tilt (u • w) (deriv (L.curve c) t) ≠ 0 := by
  classical
  choose σ hσ0 hσc hσeq N hN huniq using P.exists_crossing
  -- the arcs of the pairs
  let cp : Fin d → Bool → Fin L.numComponents := fun i k => cond k (P.upper i) (P.lower i)
  let τ : Fin d → Bool → Bool → ℝ × ℝ → ℝ := fun i k b w => cond k (σ i b w).1 (σ i b w).2
  have hτc : ∀ i k b, ContinuousAt (τ i k b) 0 := fun i k b => by
    cases k
    exacts [continuousAt_snd.comp (hσc i b), continuousAt_fst.comp (hσc i b)]
  have hτ0 : ∀ i k b, τ i k b 0 = cond k (P.upperTime i b) (P.lowerTime i b) := fun i k b => by
    cases k <;> simp [τ, hσ0]
  have hτlt : ∀ i k, τ i k false 0 < τ i k true 0 ∧ τ i k true 0 < τ i k false 0 + 1 :=
      fun i k => by
    rw [hτ0, hτ0]
    cases k
    exacts [⟨P.lower_lt i, P.lower_lt_add_one i⟩, ⟨P.upper_lt i, P.upper_lt_add_one i⟩]
  have hrise : ∀ i k, ∀ t ∈ Icc (τ i k false 0) (τ i k true 0),
      0 < (deriv (L.shadow (cp i k)) t).2 := fun i k => by
    rw [hτ0, hτ0]
    cases k
    exacts [P.rise_lower i, P.rise_upper i]
  -- what holds near the vertical
  have elt : ∀ᶠ w in 𝓝 0, ∀ i k, τ i k false w < τ i k true w ∧
      τ i k true w < τ i k false w + 1 := eventually_all.2 fun i => eventually_all.2 fun k =>
    ((hτc i k false).eventually_lt (hτc i k true) (hτlt i k).1).and
      ((hτc i k true).eventually_lt ((hτc i k false).add continuousAt_const) (hτlt i k).2)
  have erise : ∀ᶠ w in 𝓝 0, ∀ i k, ∀ t ∈ Icc (τ i k false w) (τ i k true w),
      0 < (tilt w (deriv (L.curve (cp i k)) t)).2 :=
    eventually_all.2 fun i => eventually_all.2 fun k =>
      eventually_forall_mem_Icc (hτc i k false) (hτc i k true) (hτlt i k).1 fun t ht =>
        (continuous_snd.comp (continuous_tilt_deriv (cp i k))).continuousAt.eventually
          (eventually_gt_nhds (by simpa [tilt_zero_deriv] using hrise i k t ht))
  have hsep : ∀ i k j l, i ≠ j → ∀ t ∈ Icc (τ i k false 0) (τ i k true 0),
      ∀ t' ∈ Icc (τ j l false 0) (τ j l true 0),
        (L.shadow (cp i k) t).2 ≠ (L.shadow (cp j l) t').2 := fun i k j l hij t ht t' ht' => by
    rw [hτ0, hτ0] at ht ht'
    refine P.ordinate_ne i j hij _ ?_ _ ?_
    · cases k
      exacts [.inr ⟨t, ht, rfl⟩, .inl ⟨t, ht, rfl⟩]
    · cases l
      exacts [.inr ⟨t', ht', rfl⟩, .inl ⟨t', ht', rfl⟩]
  have eord : ∀ᶠ w in 𝓝 0, ∀ i k j l, i ≠ j → ∀ t ∈ Icc (τ i k false w) (τ i k true w),
      ∀ t' ∈ Icc (τ j l false w) (τ j l true w),
        (tilt w (L.curve (cp i k) t)).2 ≠ (tilt w (L.curve (cp j l) t')).2 := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun j =>
      eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hij => ?_
    refine eventually_forall_mem_Icc (hτc i k false) (hτc i k true) (hτlt i k).1 fun t ht => ?_
    have hf : ∀ b, ContinuousAt (fun z : (ℝ × ℝ) × ℝ => τ j l b z.1) ((0 : ℝ × ℝ), t) := fun b =>
      ContinuousAt.comp (g := τ j l b) (f := Prod.fst) (x := ((0 : ℝ × ℝ), t)) (hτc j l b)
        continuousAt_fst
    refine eventually_forall_mem_Icc (x₀ := ((0 : ℝ × ℝ), t))
      (a := fun z => τ j l false z.1) (b := fun z => τ j l true z.1)
      (g := fun z t' => (tilt z.1 (L.curve (cp i k) z.2)).2 ≠ (tilt z.1 (L.curve (cp j l) t')).2)
      (hf false) (hf true)
      (hτlt j l).1 fun t' ht' => ?_
    have h₁ := (continuous_tilt_curve (cp i k)).snd.comp
      (continuous_fst : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ => x.1)
    have h₂ := (continuous_tilt_curve (cp j l)).snd.comp
      (f := fun x : ((ℝ × ℝ) × ℝ) × ℝ => (x.1.1, x.2)) (by fun_prop)
    exact ((h₁.sub h₂).continuousAt.eventually_ne (y := 0) (x := (((0 : ℝ × ℝ), t), t'))
      (by simpa [tilt_zero_curve, sub_eq_zero] using hsep i k j l hij t ht t' ht')).mono
        fun z hz e => hz (sub_eq_zero.2 e)
  have cz : ∀ c, Continuous fun t => L.curve c t 2 := fun c =>
    ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).comp (L.smooth c).continuous
  have cu : ∀ i b, ContinuousAt (fun w => (σ i b w).1) 0 := fun i b => hτc i true b
  have cl : ∀ i b, ContinuousAt (fun w => (σ i b w).2) 0 := fun i b => hτc i false b
  have ehigh : ∀ᶠ w in 𝓝 0, ∀ i b,
      L.curve (P.lower i) (σ i b w).2 2 < L.curve (P.upper i) (σ i b w).1 2 :=
    eventually_all.2 fun i => eventually_all.2 fun b =>
      ((cz _).continuousAt.comp' (cl i b)).eventually_lt ((cz _).continuousAt.comp' (cu i b))
        (by simpa [hσ0] using P.higher i b)
  have esw : ∀ᶠ w in 𝓝 0, ∀ S i, i ∉ S → ∀ b,
      P.height S (P.upper i) (σ i b w).1 < P.height S (P.lower i) (σ i b w).2 :=
    eventually_all.2 fun S => eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
      eventually_all.2 fun b =>
        ((P.contDiff_height S _).continuous.continuousAt.comp' (cu i b)).eventually_lt
          ((P.contDiff_height S _).continuous.continuousAt.comp' (cl i b))
          (by simpa [hσ0] using P.switched S i hi b)
  have ecross : ∀ᶠ w in 𝓝 0, ∀ i,
      planeCross (tilt w (deriv (L.curve (P.upper i)) (σ i false w).1))
          (tilt w (deriv (L.curve (P.lower i)) (σ i false w).2)) *
        planeCross (tilt w (deriv (L.curve (P.upper i)) (σ i true w).1))
          (tilt w (deriv (L.curve (P.lower i)) (σ i true w).2)) < 0 := by
    refine eventually_all.2 fun i => ?_
    have hv : ∀ c (f : ℝ × ℝ → ℝ), ContinuousAt f 0 →
        ContinuousAt (fun w => tilt w (deriv (L.curve c) (f w))) 0 := fun c f hf =>
      (continuous_tilt_deriv c).continuousAt.comp₂ continuousAt_id hf
    have hp : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ => planeCross x.1 x.2 := by
      simp only [planeCross]; fun_prop
    exact ContinuousAt.eventually_lt
      ((hp.continuousAt.comp₂ (hv _ _ (cu i false)) (hv _ _ (cl i false))).mul
        (hp.continuousAt.comp₂ (hv _ _ (cu i true)) (hv _ _ (cl i true))))
      continuousAt_const (by simpa [hσ0, tilt_zero_deriv] using P.cross_mul_cross_neg i)
  have eeq : ∀ᶠ w in 𝓝 0, ∀ i b,
      tilt w (L.curve (P.upper i) (σ i b w).1) = tilt w (L.curve (P.lower i) (σ i b w).2) :=
    eventually_all.2 fun i => eventually_all.2 (hσeq i)
  have euniq := eventually_all.2 fun i => eventually_all.2 (huniq i)
  have efam := eventually_all.2 fun S =>
    (P.eventually_separates S hN).and (P.eventually_eq_or_immersed S)
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff_ball.1
    (elt.and (erise.and (eord.and (ehigh.and (esw.and (ecross.and (eeq.and (euniq.and efam))))))))
  obtain ⟨w, hw, hgen⟩ :=
    GeneralPosition.exists_mem_isGeneric_shearLink L Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ⟩
  obtain ⟨hlt, hris, hord, hhigh, hsw, hcross, heq, hun, hfam⟩ := hall w hw
  refine ⟨w, fun i b => σ i b w, hgen, hlt, hris, hord, fun i b => ⟨heq i b, hhigh i b⟩, hcross,
    hsw, fun S p q h hne hz hh => ?_, fun S u hu => ?_⟩
  · obtain ⟨i, hi, b, hpl, hqu, k, l, hkl⟩ := ((hfam S).1 p q h hne).2 hz hh
    have := hun i b _ hkl (by
      rw [L.curve_add_int, L.curve_add_int, ← hqu, ← hpl]
      exact h.symm)
    refine ⟨i, hi, b, hqu, -k, ?_⟩
    have := congrArg Prod.fst this
    simp only at this ⊢
    push_cast; linarith
  · have hu' : u • w ∈ Metric.ball (0 : ℝ × ℝ) δ := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hu.2).trans_lt hw
    obtain ⟨-, -, -, -, -, -, -, -, hfam'⟩ := hall _ hu'
    exact ⟨fun p q h hne => ((hfam' S).1 p q h hne).1, (hfam' S).2⟩

/-- From a far origin the pairs seen along such a direction are pairs of crossings of a centred
link in general position, switched by the heights. -/
private theorem exists_switchPairs :
    ∃ w o : ℝ × ℝ, ∃ (_ : ((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).IsGeneric)
      (P' : ((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).SwitchPairs d),
      ((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).IsCentred ∧
      ∀ S, ((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).SeparatesDoublePoints
          (P.height S) ∧ P'.IsSwitching S (P.height S) ∧
        ∀ u ∈ Icc (0 : ℝ) 1,
          (∀ p q : Fin L.numComponents × ℝ,
            tilt (u • w) (L.curve p.1 p.2) = tilt (u • w) (L.curve q.1 q.2) → ¬SameParam p q →
              P.height S p.1 p.2 ≠ P.height S q.1 q.2) ∧
          ∀ c t, (∀ᶠ r in 𝓝 t, P.height S c r = L.curve c r 2) ∨
            tilt (u • w) (deriv (L.curve c) t) ≠ 0 := by
  classical
  obtain ⟨w, σ, hgen, hlt, hris, hord, heq, hcross, hsw, hflip, hfam⟩ := exists_nearby P
  obtain ⟨o, hg, hc, harc, hne⟩ := Braiding.exists_farOrigin hgen
    (fun x : Fin d × Bool => cond x.2 (P.upper x.1) (P.lower x.1))
    (fun x => cond x.2 (σ x.1 false).1 (σ x.1 false).2)
    (fun x => cond x.2 (σ x.1 true).1 (σ x.1 true).2)
    fun x t ht =>
      (hris x.1 x.2 t ht).trans_eq
        (congrArg Prod.snd (GeneralPosition.deriv_shadow_shearLink L w _ t)).symm
  set L' := (shearLink L w).move (.translation !₂[-o.1, -o.2, 0])
  have hs : ∀ (c : Fin L.numComponents) t, L'.shadow c t = tilt w (L.curve c t) - o := fun c t => by
    rw [← GeneralPosition.shadow_shearLink]
    ext <;> simp [L', Link.shadow, Link.move, AmbientIsotopy.translation, sub_eq_add_neg]
  have hd : ∀ (c : Fin L.numComponents) t,
      deriv (L'.shadow c) t = tilt w (deriv (L.curve c) t) := fun c t => by
    rw [funext (hs c), deriv_sub_const, ← funext (GeneralPosition.shadow_shearLink L w c),
      GeneralPosition.deriv_shadow_shearLink]
  have hz : ∀ (c : Fin L.numComponents) t, L'.curve c t 2 = L.curve c t 2 := fun c t => by
    simp [L', Link.move, shearLink, GeneralPosition.shearBy, AmbientIsotopy.translation]
  have hseen : ∀ i, ∀ Q ∈ L'.shadow (P.upper i) '' Icc (σ i false).1 (σ i true).1 ∪
      L'.shadow (P.lower i) '' Icc (σ i false).2 (σ i true).2,
      ∃ k, ∃ t ∈ Icc (cond k (σ i false).1 (σ i false).2) (cond k (σ i true).1 (σ i true).2),
        Q = tilt w (L.curve (cond k (P.upper i) (P.lower i)) t) - o := by
    rintro i Q (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [⟨true, t, ht, hs _ _⟩, ⟨false, t, ht, hs _ _⟩]
  have hturn : ∀ i k,
      ∀ t ∈ Icc (cond k (σ i false).1 (σ i false).2) (cond k (σ i true).1 (σ i true).2),
        0 < L'.turn (cond k (P.upper i) (P.lower i)) t := fun i k t ht => by
    show 0 < planeCross (L'.shadow _ t) (deriv (L'.shadow _) t)
    exact (harc (i, k) t ht).2.trans_eq (congrArg₂ planeCross
      ((congrArg (· - o) (GeneralPosition.shadow_shearLink L w _ t)).trans (hs _ t).symm)
      ((GeneralPosition.deriv_shadow_shearLink L w _ t).trans (hd _ t).symm))
  let P' : L'.SwitchPairs d :=
    { upper := P.upper
      lower := P.lower
      upperStart := fun i => (σ i false).1
      upperStop := fun i => (σ i true).1
      lowerStart := fun i => (σ i false).2
      lowerStop := fun i => (σ i true).2
      ne := P.ne
      upper_lt := fun i => (hlt i true).1
      upper_lt_add_one := fun i => (hlt i true).2
      lower_lt := fun i => (hlt i false).1
      lower_lt_add_one := fun i => (hlt i false).2
      shadow_start :=
          fun i => (hs _ _).trans ((congrArg (· - o) (heq i false).1).trans (hs _ _).symm)
      shadow_stop := fun i => (hs _ _).trans ((congrArg (· - o) (heq i true).1).trans (hs _ _).symm)
      higher_start := fun i => by rw [hz, hz]; exact (heq i false).2
      higher_stop := fun i => by rw [hz, hz]; exact (heq i true).2
      cross_mul_cross_neg := fun i => by
        rw [hd, hd, hd, hd]; exact hcross i
      turn_upper := fun i => hturn i true
      turn_lower := fun i => hturn i false
      halfPlane := fun i => ⟨(1, 0), fun Q hQ => by
        obtain ⟨k, t, ht, rfl⟩ := hseen i Q hQ
        have := (harc (i, k) t ht).1.trans_eq
          (congrArg Prod.fst (GeneralPosition.shadow_shearLink L w _ t))
        simp only [one_mul, zero_mul, add_zero, Prod.fst_sub, sub_pos]
        exact this⟩
      not_sameRay := fun i j hij Q hQ Q' hQ' h => by
        obtain ⟨k, t, ht, rfl⟩ := hseen i Q hQ
        obtain ⟨l, t', ht', rfl⟩ := hseen j Q' hQ'
        have hsh : ∀ (c : Fin L.numComponents) r,
            (shearLink L w).shadow c r = tilt w (L.curve c r) :=
          GeneralPosition.shadow_shearLink L w
        refine hne (i, k) (j, l) (fun r hr r' hr' e => hord i k j l hij r hr r' hr'
          ((congrArg Prod.snd (hsh _ r)).symm.trans (e.trans (congrArg Prod.snd (hsh _ r')))))
          t ht t' ht' ?_
        exact (congrArg₂ planeCross (congrArg (· - o) (hsh _ t))
          (congrArg (· - o) (hsh _ t'))).trans (sameRay_prod_iff.1 h).1 }
  refine ⟨w, o, hg, P', hc, fun S => ?_⟩
  have htilt : ∀ {p q : Fin L.numComponents × ℝ}, L'.shadow p.1 p.2 = L'.shadow q.1 q.2 →
      tilt w (L.curve p.1 p.2) = tilt w (L.curve q.1 q.2) := fun h =>
    sub_left_inj.1 ((hs _ _).symm.trans (h.trans (hs _ _)))
  have hS : ∀ p q : Fin L.numComponents × ℝ,
      tilt w (L.curve p.1 p.2) = tilt w (L.curve q.1 q.2) → ¬SameParam p q →
        P.height S p.1 p.2 ≠ P.height S q.1 q.2 := by
    simpa using (hfam S 1 ⟨zero_le_one, le_rfl⟩).1
  refine ⟨fun p q hp hq h e => ?_, fun p q h hpq => ?_, hfam S⟩
  · by_contra hne'
    refine hS p q (htilt h) (fun hsame => hne' (Prod.ext hsame.1 ?_)) e
    obtain ⟨k, hk⟩ := hsame.2
    have hk₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hp.1, hp.2, hq.1, hq.2]
    have hk₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.1, hp.2, hq.1, hq.2]
    have : k = 0 := by
      have := Int.cast_lt.1 hk₁
      have := Int.cast_lt.1 hk₂
      omega
    simp [hk, this]
  · have hne' : ¬SameParam p q := fun e => hpq.ne (by rw [L'.curve_eq_of_sameParam e])
    replace hpq : L.curve p.1 p.2 2 < L.curve q.1 q.2 2 :=
      (hz p.1 p.2).symm.trans_lt (hpq.trans_eq (hz q.1 q.2))
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨i, hi, hqu, k, hk⟩ := hq
      obtain ⟨b, hb⟩ : ∃ b, q.2 = (σ i b).1 + k := by
        rcases hk with hk | hk
        exacts [⟨false, hk⟩, ⟨true, hk⟩]
      have hqr : L'.shadow p.1 p.2 = L'.shadow (P.lower i) (σ i b).2 := by
        rw [h, hqu, hb, L'.shadow_add_int]
        exact (hs _ _).trans ((congrArg (· - o) (heq i b).1).trans (hs _ _).symm)
      rcases hg.sameParam_or (r := (P.lower i, (σ i b).2)) h hqr with e | e | e
      · exact absurd e hne'
      · obtain ⟨hp₁, l, hl⟩ := e
        have hper := P.periodic_height S
        rw [hqu, hb, show p.2 = (σ i b).2 - l by simp only at hl; linarith, hp₁]
        simp only [P']
        rw [← mul_one (l : ℝ), (hper _).sub_int_mul_eq, ← mul_one (k : ℝ), (hper _).int_mul k _]
        exact hsw S i hi b
      · exact absurd (hqu.symm.trans e.1) (P.ne i)
    · rcases lt_or_gt_of_ne (hS p q (htilt h) hne') with h' | h'
      · exact h'
      · obtain ⟨i, hi, b, hqu, k, hk⟩ := hflip S p q (htilt h) hne' hpq h'
        refine absurd ⟨i, hi, hqu, k, ?_⟩ hq
        cases b
        exacts [.inl hk, .inr hk]

/-- Heights over a layout, seen along a nearby direction about any origin, are those of a link,
reached from the curves of the layout with these heights by an ambient isotopy. -/
private theorem exists_isotopy_raised (S : Finset (Fin d)) (w o : ℝ × ℝ)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ p q : Fin L.numComponents × ℝ,
        tilt (u • w) (L.curve p.1 p.2) = tilt (u • w) (L.curve q.1 q.2) → ¬SameParam p q →
          P.height S p.1 p.2 ≠ P.height S q.1 q.2) ∧
      ∀ c t, (∀ᶠ r in 𝓝 t, P.height S c r = L.curve c r 2) ∨
        tilt (u • w) (deriv (L.curve c) t) ≠ 0) :
    ∃ (M : Link) (e : Fin L.numComponents ≃ Fin M.numComponents) (ψ : AmbientIsotopy),
      (∀ c, M.curve (e c) = P.raised S c) ∧ ∀ c t, ψ.toFun 1 (P.raised S c t) =
        !₂[(tilt w (L.curve c t)).1 - o.1, (tilt w (L.curve c t)).2 - o.2, P.height S c t] := by
  let H : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun c u t =>
    !₂[(tilt (u • w) (L.curve c t)).1 - u * o.1, (tilt (u • w) (L.curve c t)).2 - u * o.2,
      P.height S c t]
  have hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c)) := fun c => by
    have h₁ := contDiff_euclidean.1 (L.smooth c)
    have h₂ := P.contDiff_height S c
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [H, tilt, uncurry_def] <;> fun_prop
  have hlink : ∀ u ∈ Icc (0 : ℝ) 1, ∃ M : Link, ∃ e : Fin L.numComponents ≃ Fin M.numComponents,
      ∀ c, M.curve (e c) = H c u := fun u hu => by
    obtain ⟨hne, himm⟩ := hfam u hu
    have hs : ∀ c, ContDiff ℝ ∞ (H c u) := fun c =>
      (hH c).comp (contDiff_const.prodMk contDiff_id)
    refine ⟨⟨L.numComponents, fun c => H c u, hs, fun c t => ?_, fun c t h0 => ?_,
      fun c c' s t h => ?_⟩, Equiv.refl _, fun c => rfl⟩
    · simp [H, L.periodic c t, P.periodic_height S c t]
    · have hd : ∀ j : Fin 3, HasDerivAt (fun r => L.curve c r j) (deriv (L.curve c) t j) t :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
          ((L.smooth c).differentiable (by simp) t).hasDerivAt
      have hcoord : ∀ j : Fin 3, HasDerivAt (fun r => H c u r j) 0 t := fun j => by
        have := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
          ((hs c).differentiable (by simp) t).hasDerivAt
        rwa [h0, map_zero] at this
      have h₀ := (hcoord 0).unique (((hd 0).add ((hd 2).const_mul (u • w).1)).sub_const (u * o.1))
      have h₁ := (hcoord 1).unique (((hd 1).add ((hd 2).const_mul (u • w).2)).sub_const (u * o.2))
      have hX : tilt (u • w) (deriv (L.curve c) t) = 0 := Prod.ext h₀.symm h₁.symm
      rcases himm c t with h | h
      · have h₂ : deriv (L.curve c) t 2 = 0 :=
          (hd 2).unique ((hcoord 2).congr_of_eventuallyEq (h.mono fun r hr => by simp [H, hr]))
        simp [tilt, h₂, Prod.ext_iff] at hX
        exact L.deriv_ne_zero c t (by ext j; fin_cases j <;> simp [hX.1, hX.2, h₂])
      · exact h hX
    · by_contra hne'
      have e := fun j : Fin 3 => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
      refine hne (c, s) (c', t) ?_ hne' (by simpa [H] using e 2)
      exact Prod.ext (by simpa [H] using e 0) (by simpa [H] using e 1)
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_family hH (a := 0) (b := 1) fun u hu =>
    hlink u (by rwa [uIcc_of_le zero_le_one] at hu)
  obtain ⟨M, e, he⟩ := hlink 0 ⟨le_rfl, zero_le_one⟩
  have h0 : ∀ c, H c 0 = P.raised S c := fun c => funext fun t => by
    ext j
    fin_cases j <;> simp [H, raised, tilt]
  exact ⟨M, e, ψ, fun c => (he c).trans (h0 c), fun c t => by
    rw [← h0 c, hψ c t]; simp [H]⟩

/-- The curves of the moved shadow with the heights of a set. -/
private theorem curve_withHeight (S : Finset (Fin d)) (w o : ℝ × ℝ)
    (hg : ((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).IsGeneric)
    (hsep : ((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).SeparatesDoublePoints
      (P.height S)) (c : Fin L.numComponents) (t : ℝ) :
    (((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).withHeight hg (P.height S)
      (P.contDiff_height S) (P.periodic_height S) hsep).curve c t =
      !₂[(tilt w (L.curve c t)).1 - o.1, (tilt w (L.curve c t)).2 - o.2, P.height S c t] := by
  ext j
  fin_cases j <;> simp [tilt, Link.withHeight, Link.move, shearLink, GeneralPosition.shearBy,
    AmbientIsotopy.translation, sub_eq_add_neg]

/-- A framed link with the heights of a set over the moved shadow presents the member of the set. -/
private theorem isSurgeryPresentation_of_raised (φ : Fin L.numComponents → ℤ)
    (N : Finset (Fin d) → OrientedHomologySphere)
    (hN : ∀ (S : Finset (Fin d)) (F : SpatialFramedLink)
      (ε : Fin L.numComponents ≃ Fin F.numComponents),
      (∀ c, F.curve (ε c) = P.raised S c ∧ F.framingNumber (ε c) = φ c) →
        F.IsSurgeryPresentation (N S).orientation)
    (S : Finset (Fin d)) (w o : ℝ × ℝ)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ p q : Fin L.numComponents × ℝ,
        tilt (u • w) (L.curve p.1 p.2) = tilt (u • w) (L.curve q.1 q.2) → ¬SameParam p q →
          P.height S p.1 p.2 ≠ P.height S q.1 q.2) ∧
      ∀ c t, (∀ᶠ r in 𝓝 t, P.height S c r = L.curve c r 2) ∨
        tilt (u • w) (deriv (L.curve c) t) ≠ 0)
    (G : SpatialFramedLink) (ε : Fin L.numComponents ≃ Fin G.numComponents)
    (hG : ∀ c t, G.curve (ε c) t =
      !₂[(tilt w (L.curve c t)).1 - o.1, (tilt w (L.curve c t)).2 - o.2, P.height S c t])
    (hφ : ∀ c, G.framingNumber (ε c) = φ c) : G.IsSurgeryPresentation (N S).orientation := by
  obtain ⟨M, e, ψ, he, hψ⟩ := exists_isotopy_raised P S w o hfam
  obtain ⟨v, hv, hvn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply M (φ ∘ e.symm)
  have hM : (⟨M, v, hv⟩ : SpatialFramedLink).IsSurgeryPresentation (N S).orientation :=
    hN S _ e fun c => ⟨he c, (hvn (e c)).trans (congrArg φ (e.symm_apply_apply c))⟩
  set F₀ : SpatialFramedLink := ⟨M, v, hv⟩
  have hr : ∀ k : Fin M.numComponents,
      ψ.toFun 1 '' range (M.curve k) = range (G.curve ((e.symm.trans ε) k)) := fun k => by
    obtain ⟨c, rfl⟩ := e.surjective k
    rw [he, ← range_comp, Equiv.trans_apply, e.symm_apply_apply]
    exact congrArg range (funext fun t => (hψ c t).trans (hG c t).symm)
  have hn : ∀ k : Fin M.numComponents,
      G.framingNumber ((e.symm.trans ε) k) = F₀.framingNumber k := fun k => by
    rw [Equiv.trans_apply, hφ]
    exact (hvn k).symm
  have hiso : F₀.IsIsotopicUnoriented G :=
    SpatialFramedLink.isIsotopicUnoriented_of_image (F := F₀) (G := G) (e.symm.trans ε) ψ hr hn
  exact SpatialFramedLink.IsSurgeryPresentation.of_isIsotopicUnoriented hM hiso.symm

/-- A family of homology spheres presented by the heights of a layout, with one choice of framing
numbers, has an alternating sum spanned by insertion brackets. -/
theorem surgeryAlternatingSum_mem_span (φ : Fin L.numComponents → ℤ)
    (N : Finset (Fin d) → OrientedHomologySphere)
    (hN : ∀ (S : Finset (Fin d)) (F : SpatialFramedLink)
      (ε : Fin L.numComponents ≃ Fin F.numComponents),
      (∀ c, F.curve (ε c) = P.raised S c ∧ F.framingNumber (ε c) = φ c) →
        F.IsSurgeryPresentation (N S).orientation) :
    surgeryAlternatingSum ℚ N ∈ Submodule.span ℚ (insertionBrackets d) := by
  obtain ⟨w, o, hg, P', hc, hS⟩ := exists_switchPairs P
  refine P'.surgeryAlternatingSum_mem_span hg hc φ N fun S => ?_
  obtain ⟨hsep, hsw, hfam⟩ := hS S
  obtain ⟨v', hv', hvn'⟩ := SpatialFramedLink.exists_framingNumber_eq_apply
    (((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).withHeight hg (P.height S)
      (P.contDiff_height S) (P.periodic_height S) hsep) φ
  exact ⟨P.height S, P.contDiff_height S, P.periodic_height S, hsep, v', hv', N S, hsw, hvn',
    isSurgeryPresentation_of_raised P φ N hN S w o hfam
      ⟨((shearLink L w).move (.translation !₂[-o.1, -o.2, 0])).withHeight hg (P.height S)
        (P.contDiff_height S) (P.periodic_height S) hsep, v', hv'⟩
      (Equiv.refl _) (fun c t => curve_withHeight P S w o hg hsep c t) hvn', rfl⟩

end Canon.Link.SwitchLayout

end
