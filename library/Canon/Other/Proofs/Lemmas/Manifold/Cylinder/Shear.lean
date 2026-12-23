import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Shears of a band of the cylinder

A shear of the band `S¹ × [lo, hi]` is a homeomorphism of the cylinder `S¹ × ℝ` that is the
identity below the band and a homeomorphism of the circle factor above it. Shears of one band
compose, an embedding of the band onto itself that fixes the bottom pointwise extends to a shear,
and monotone changes of the level that are fixed outside the band are shears.
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Canon

/-- The closed band `S¹ × [lo, hi]` of the cylinder. -/
def cylinderBand (lo hi : ℝ) : Set (Circle × ℝ) := univ ×ˢ Icc lo hi

lemma mem_cylinderBand {lo hi : ℝ} {x : Circle × ℝ} :
    x ∈ cylinderBand lo hi ↔ lo ≤ x.2 ∧ x.2 ≤ hi := by simp [cylinderBand]

lemma isCompact_cylinderBand (lo hi : ℝ) : IsCompact (cylinderBand lo hi) :=
  isCompact_univ.prod isCompact_Icc

/-- A shear of the band `S¹ × [lo, hi]`: the identity below it, a homeomorphism of the circle
factor above it. -/
structure IsBandShear (lo hi : ℝ) (g : Circle × ℝ ≃ₜ Circle × ℝ) : Prop where
  apply_of_le : ∀ x : Circle × ℝ, x.2 ≤ lo → g x = x
  exists_top : ∃ Q : Circle ≃ₜ Circle, ∀ x : Circle × ℝ, hi ≤ x.2 → g x = (Q x.1, x.2)

namespace IsBandShear

variable {lo hi lo' hi' : ℝ} {g h : Circle × ℝ ≃ₜ Circle × ℝ}

protected lemma refl (lo hi : ℝ) : IsBandShear lo hi (Homeomorph.refl (Circle × ℝ)) :=
  ⟨fun _ _ => rfl, ⟨Homeomorph.refl Circle, fun _ _ => rfl⟩⟩

lemma mono (hg : IsBandShear lo hi g) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : IsBandShear lo' hi' g :=
  ⟨fun x hx => hg.apply_of_le x (hx.trans h₁),
    hg.exists_top.imp fun _ hQ x hx => hQ x (h₂.trans hx)⟩

protected lemma trans (hg : IsBandShear lo hi g) (hh : IsBandShear lo hi h) :
    IsBandShear lo hi (g.trans h) := by
  obtain ⟨Q, hQ⟩ := hg.exists_top
  obtain ⟨R, hR⟩ := hh.exists_top
  refine ⟨fun x hx => ?_, Q.trans R, fun x hx => ?_⟩
  · rw [g.trans_apply h, hg.apply_of_le x hx, hh.apply_of_le x hx]
  · rw [g.trans_apply h, hQ x hx, hR (Q x.1, x.2) hx]
    rfl

lemma snd_le_iff (hg : IsBandShear lo hi g) {x : Circle × ℝ} {c : ℝ} (hc : c ≤ lo) :
    (g x).2 ≤ c ↔ x.2 ≤ c := by
  refine ⟨fun h => ?_, fun h => (hg.apply_of_le x (h.trans hc)).symm ▸ h⟩
  rwa [g.injective (hg.apply_of_le (g x) (h.trans hc))] at h

lemma le_snd_iff (hg : IsBandShear lo hi g) {x : Circle × ℝ} {c : ℝ} (hc : hi ≤ c) :
    c ≤ (g x).2 ↔ c ≤ x.2 := by
  obtain ⟨Q, hQ⟩ := hg.exists_top
  refine ⟨fun h => ?_, fun h => (hQ x (hc.trans h)).symm ▸ h⟩
  have : g (Q.symm (g x).1, (g x).2) = g x := by
    rw [hQ (Q.symm (g x).1, (g x).2) (hc.trans h), Q.apply_symm_apply]
  exact (congrArg Prod.snd (g.injective this)).symm ▸ h

lemma lo_lt_snd_iff (hg : IsBandShear lo hi g) {x : Circle × ℝ} : lo < (g x).2 ↔ lo < x.2 := by
  simpa only [not_le] using not_congr (hg.snd_le_iff (x := x) le_rfl)

lemma snd_lt_hi_iff (hg : IsBandShear lo hi g) {x : Circle × ℝ} : (g x).2 < hi ↔ x.2 < hi := by
  simpa only [not_le] using not_congr (hg.le_snd_iff (x := x) le_rfl)

lemma snd_mem_Ioo_iff (hg : IsBandShear lo hi g) {x : Circle × ℝ} :
    (g x).2 ∈ Ioo lo hi ↔ x.2 ∈ Ioo lo hi :=
  and_congr hg.lo_lt_snd_iff hg.snd_lt_hi_iff

end IsBandShear

/-- An injective self-map of the closed band, onto it, that fixes the bottom pointwise and maps
the top into the top extends to a shear. -/
theorem exists_isBandShear_of_image_eq {lo hi : ℝ} (hlh : lo < hi) {F : Circle × ℝ → Circle × ℝ}
    (hF : ContinuousOn F (cylinderBand lo hi)) (hinj : InjOn F (cylinderBand lo hi))
    (him : F '' cylinderBand lo hi = cylinderBand lo hi) (hbot : ∀ u, F (u, lo) = (u, lo))
    (htop : ∀ u, (F (u, hi)).2 = hi) :
    ∃ g : Circle × ℝ ≃ₜ Circle × ℝ, IsBandShear lo hi g ∧ EqOn g F (cylinderBand lo hi) := by
  classical
  have hmem : ∀ u, (u, hi) ∈ cylinderBand lo hi := fun u => mem_cylinderBand.2 ⟨hlh.le, le_rfl⟩
  have hmem' : ∀ u, (u, lo) ∈ cylinderBand lo hi := fun u => mem_cylinderBand.2 ⟨le_rfl, hlh.le⟩
  let q : Circle → Circle := fun u => (F (u, hi)).1
  have hqF : ∀ u, F (u, hi) = (q u, hi) := fun u => Prod.ext rfl (htop u)
  have hqc : Continuous q :=
    continuous_fst.comp (hF.comp_continuous (by fun_prop) hmem)
  have hqi : Injective q := fun u v huv =>
    congrArg Prod.fst (hinj (hmem u) (hmem v) (by rw [hqF, hqF, huv]))
  let Q : Circle ≃ₜ Circle := hqc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective q ⟨hqi, surjective_of_injective_circle hqc hqi⟩)
  have hQ : ∀ u, Q u = q u := fun _ => rfl
  have hQs : ∀ u, F (Q.symm u, hi) = (u, hi) := fun u => by
    rw [hqF, ← hQ, Q.apply_symm_apply]
  let G := invFunOn F (cylinderBand lo hi)
  have hGc : ContinuousOn G (cylinderBand lo hi) := by
    have h := continuousOn_invFunOn (isCompact_cylinderBand lo hi) hF hinj
    rwa [him] at h
  have hGm : MapsTo G (cylinderBand lo hi) (cylinderBand lo hi) := fun x hx =>
    invFunOn_mem (him.symm ▸ hx : x ∈ F '' cylinderBand lo hi)
  have hFG : ∀ x ∈ cylinderBand lo hi, F (G x) = x := fun x hx =>
    invFunOn_eq (him.symm ▸ hx : x ∈ F '' cylinderBand lo hi)
  have hGF : ∀ x ∈ cylinderBand lo hi, G (F x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  -- the pieces agree on the edges of the band
  have glue : ∀ {F : Circle × ℝ → Circle × ℝ} {Q : Circle ≃ₜ Circle},
      ContinuousOn F (cylinderBand lo hi) → (∀ u, F (u, lo) = (u, lo)) →
      (∀ u, F (u, hi) = (Q u, hi)) →
      Continuous fun x : Circle × ℝ =>
        if x.2 ≤ lo then x else if x.2 ≤ hi then F x else (Q x.1, x.2) := by
    intro F Q hF hb ht
    have hcov : (univ : Set (Circle × ℝ)) =
        ({x | x.2 ≤ lo} ∪ cylinderBand lo hi) ∪ {x | hi ≤ x.2} := by
      refine (eq_univ_of_forall fun x => ?_).symm
      rcases le_total x.2 lo with h | h
      · exact Or.inl (Or.inl h)
      · exact (le_total x.2 hi).imp (fun h' => Or.inr (mem_cylinderBand.2 ⟨h, h'⟩)) id
    let P : Circle × ℝ → Circle × ℝ := fun x =>
      if x.2 ≤ lo then x else if x.2 ≤ hi then F x else (Q x.1, x.2)
    show Continuous P
    rw [← continuousOn_univ, hcov]
    have hA : IsClosed {x : Circle × ℝ | x.2 ≤ lo} := isClosed_le continuous_snd continuous_const
    refine ((continuousOn_id.congr (g := P) fun x hx => if_pos hx).union_of_isClosed
      (hF.congr (g := P) fun x hx => ?_) hA
      (isCompact_cylinderBand lo hi).isClosed).union_of_isClosed
      (((Q.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn.congr (g := P)
        fun x hx => ?_)
      (hA.union (isCompact_cylinderBand lo hi).isClosed)
      (isClosed_le continuous_const continuous_snd)
    · obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx
      simp only [P]
      rcases h₁.lt_or_eq with h | h
      · rw [if_neg h.not_ge, if_pos h₂]
      · rw [if_pos h.ge, show x = (x.1, lo) from Prod.ext rfl h.symm, hb]
    · have hx' : hi ≤ x.2 := hx
      simp only [P]
      rw [if_neg (hlh.trans_le hx').not_ge]
      rcases hx'.lt_or_eq with h | h
      · rw [if_neg h.not_ge]
        rfl
      · rw [if_pos h.ge, show x = (x.1, hi) from Prod.ext rfl h.symm, ht]
        rfl
  -- the two maps are inverse to each other
  have inv : ∀ {F G : Circle × ℝ → Circle × ℝ} {Q R : Circle ≃ₜ Circle},
      MapsTo F (cylinderBand lo hi) (cylinderBand lo hi) →
      (∀ x ∈ cylinderBand lo hi, G (F x) = x) → (∀ u, G (u, lo) = (u, lo)) →
      (∀ u, G (u, hi) = (R u, hi)) → (∀ u, R (Q u) = u) →
      LeftInverse (fun x : Circle × ℝ =>
          if x.2 ≤ lo then x else if x.2 ≤ hi then G x else (R x.1, x.2))
        (fun x : Circle × ℝ =>
          if x.2 ≤ lo then x else if x.2 ≤ hi then F x else (Q x.1, x.2)) := by
    intro F G Q R hm hGF hb ht hRQ x
    by_cases h₁ : x.2 ≤ lo
    · simp [h₁]
    by_cases h₂ : x.2 ≤ hi
    · have hx := mem_cylinderBand.2 ⟨(not_le.1 h₁).le, h₂⟩
      obtain ⟨-, h₃⟩ := mem_cylinderBand.1 (hm hx)
      simp only [if_neg h₁, if_pos h₂]
      by_cases h₄ : (F x).2 ≤ lo
      · have heq : (F x).2 = lo := h₄.antisymm (mem_cylinderBand.1 (hm hx)).1
        have := hGF x hx
        rw [show F x = ((F x).1, lo) from Prod.ext rfl heq, hb] at this
        exact absurd (congrArg Prod.snd this).ge h₁
      · rw [if_neg h₄, if_pos h₃, hGF x hx]
    · simp [h₁, h₂, hRQ]
  have hbG : ∀ u, G (u, lo) = (u, lo) := fun u =>
    (congrArg G (hbot u)).symm.trans (hGF _ (hmem' u))
  have htG : ∀ u, G (u, hi) = (Q.symm u, hi) := fun u =>
    (congrArg G (hQs u)).symm.trans (hGF _ (hmem _))
  have hFm : MapsTo F (cylinderBand lo hi) (cylinderBand lo hi) := fun x hx =>
    him ▸ mem_image_of_mem F hx
  refine ⟨{
      toFun := fun x => if x.2 ≤ lo then x else if x.2 ≤ hi then F x else (Q x.1, x.2)
      invFun := fun x => if x.2 ≤ lo then x else if x.2 ≤ hi then G x else (Q.symm x.1, x.2)
      left_inv := inv hFm hGF hbG htG Q.symm_apply_apply
      right_inv := inv hGm hFG hbot hqF Q.apply_symm_apply
      continuous_toFun := glue hF hbot hqF
      continuous_invFun := glue hGc hbG htG }, ⟨fun x hx => if_pos hx, Q, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · show (if x.2 ≤ lo then x else if x.2 ≤ hi then F x else (Q x.1, x.2)) = (Q x.1, x.2)
    rw [if_neg (hlh.trans_le hx).not_ge]
    split
    · rename_i h
      have h' : x.2 = hi := le_antisymm h hx
      rw [show x = (x.1, hi) from Prod.ext rfl h', hqF]
      rfl
    · rfl
  · obtain ⟨h₁, h₂⟩ := mem_cylinderBand.1 hx
    show (if x.2 ≤ lo then x else if x.2 ≤ hi then F x else (Q x.1, x.2)) = F x
    split
    · rename_i h
      rw [show x = (x.1, lo) from Prod.ext rfl (le_antisymm h h₁), hbot]
    · rfl

/-- A level can be moved inside the band by a monotone change of the level that is fixed outside
the band and affine on either side of that level. -/
theorem exists_levelShift {lo hi a b : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ (∀ s, s ∉ Ioo lo hi → f s = s) ∧
      (∀ s ∈ Icc lo a, f s = s + (b - a) * ((s - lo) / (a - lo))) ∧
      ∀ s ∈ Icc a hi, f s = s + (b - a) * ((hi - s) / (hi - a)) := by
  obtain ⟨h₁, h₂⟩ := ha
  obtain ⟨h₃, h₄⟩ := hb
  set φ : ℝ → ℝ := fun s => (b - a) * ((s - lo) / (a - lo)) with hφ
  set χ : ℝ → ℝ := fun s => (b - a) * ((hi - s) / (hi - a)) with hχ
  set f : ℝ → ℝ := fun s =>
    s + (b - a) * max 0 (min ((s - lo) / (a - lo)) ((hi - s) / (hi - a))) with hf
  have hφm : StrictMono fun s => s + φ s := fun s t hst => by
    have h : (t + φ t) - (s + φ s) = (t - s) * ((b - lo) / (a - lo)) := by
      have := (sub_pos.2 h₁).ne'
      simp only [hφ]; field_simp; ring
    nlinarith [mul_pos (sub_pos.2 hst) (div_pos (sub_pos.2 h₃) (sub_pos.2 h₁))]
  have hχm : StrictMono fun s => s + χ s := fun s t hst => by
    have h : (t + χ t) - (s + χ s) = (t - s) * ((hi - b) / (hi - a)) := by
      have := (sub_pos.2 h₂).ne'
      simp only [hχ]; field_simp; ring
    nlinarith [mul_pos (sub_pos.2 hst) (div_pos (sub_pos.2 h₄) (sub_pos.2 h₂))]
  have hfm : StrictMono f := by
    rcases le_total 0 (b - a) with hc | hc
    · have hmono : StrictMono fun s => max s (min (s + φ s) (s + χ s)) := fun s t hst =>
        max_lt_max hst (min_lt_min (hφm hst) (hχm hst))
      convert hmono using 1
      funext s
      simp only [hf, hφ, hχ, mul_max_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc, mul_zero,
        ← max_add_add_left, ← min_add_add_left, add_zero]
    · have hmono : StrictMono fun s => min s (max (s + φ s) (s + χ s)) := fun s t hst =>
        min_lt_min hst (max_lt_max (hφm hst) (hχm hst))
      convert hmono using 1
      funext s
      simp only [hf, hφ, hχ]
      have hmul : ∀ x y : ℝ, (b - a) * max x y = min ((b - a) * x) ((b - a) * y) := fun x y => by
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hc)]
        · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hc)]
      have hmul' : ∀ x y : ℝ, (b - a) * min x y = max ((b - a) * x) ((b - a) * y) := fun x y => by
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h hc)]
        · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h hc)]
      rw [hmul, hmul', mul_zero, ← min_add_add_left, add_zero, ← max_add_add_left]
  have hout : ∀ s, s ∉ Ioo lo hi → f s = s := fun s hs => by
    have : min ((s - lo) / (a - lo)) ((hi - s) / (hi - a)) ≤ 0 := by
      rcases le_or_gt s lo with h | h
      · exact min_le_of_left_le
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      · exact min_le_of_right_le
          (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 fun h' => hs ⟨h, h'⟩])
            (by linarith))
    simp only [hf]
    rw [max_eq_left this, mul_zero, add_zero]
  have hfc : Continuous f := by fun_prop
  have hsurj : Surjective f := hfc.surjective
    (tendsto_id.congr' (eventually_atTop.2 ⟨hi, fun s hs =>
      (hout s fun h => h.2.not_ge hs).symm⟩))
    (tendsto_id.congr' (eventually_atBot.2 ⟨lo, fun s hs =>
      (hout s fun h => h.1.not_ge hs).symm⟩))
  refine ⟨(hfm.orderIsoOfSurjective f hsurj).toHomeomorph, hfm, hout, fun s hs => ?_,
    fun s hs => ?_⟩
  · show f s = _
    have hA : (s - lo) / (a - lo) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hs.2])
    have hB : 1 ≤ (hi - s) / (hi - a) := (one_le_div (by linarith)).2 (by linarith [hs.2])
    simp only [hf]
    rw [min_eq_left (hA.trans hB), max_eq_right (div_nonneg (by linarith [hs.1]) (by linarith))]
  · show f s = _
    have hA : 1 ≤ (s - lo) / (a - lo) := (one_le_div (by linarith)).2 (by linarith [hs.1])
    have hB : (hi - s) / (hi - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hs.1])
    simp only [hf]
    rw [min_eq_right (hB.trans hA), max_eq_right (div_nonneg (by linarith [hs.2]) (by linarith))]

/-- An interval of levels can be moved onto another one inside the band, affinely, by a monotone
change of the level that is fixed outside the band. -/
theorem exists_levelIntervalMove {lo hi p q p' q' : ℝ} (hp : lo < p) (hpq : p < q) (hq : q < hi)
    (hp' : lo < p') (hpq' : p' < q') (hq' : q' < hi) :
    ∃ m : ℝ ≃ₜ ℝ, StrictMono m ∧ (∀ s, s ∉ Ioo lo hi → m s = s) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        m ((p + q) / 2 + t * ((q - p) / 2)) = (p' + q') / 2 + t * ((q' - p') / 2) := by
  obtain ⟨f, hf, hfo, -, hfr⟩ := exists_levelShift (a := p) ⟨hp, hpq.trans hq⟩
    (b := p') ⟨hp', hpq'.trans hq'⟩
  have hfp : f p = p' := by
    rw [hfr p ⟨le_rfl, (hpq.trans hq).le⟩, div_self (by linarith)]
    ring
  set q₁ := f q with hq₁
  have hq₁' : p' < q₁ ∧ q₁ < hi :=
    ⟨hfp ▸ hf hpq, (hf hq).trans_eq (hfo hi fun h => lt_irrefl _ h.2)⟩
  obtain ⟨k, hk, hko, hkl, -⟩ := exists_levelShift (a := q₁) (b := q') (lo := p') (hi := hi)
    hq₁' ⟨hpq', hq'⟩
  refine ⟨f.trans k, hk.comp hf, fun s hs => ?_, fun t ht => ?_⟩
  · show k (f s) = s
    rw [hfo s hs]
    exact hko s fun h => hs ⟨hp'.trans h.1, h.2⟩
  · set s := (p + q) / 2 + t * ((q - p) / 2) with hs
    have hps : p ≤ s := by rw [hs]; nlinarith [ht.1]
    have hsq : s ≤ q := by rw [hs]; nlinarith [ht.2]
    show k (f s) = _
    rw [hkl (f s) ⟨hfp ▸ hf.monotone hps, hf.monotone hsq⟩, hq₁, hfr s ⟨hps, hsq.trans hq.le⟩,
      hfr q ⟨hpq.le, hq.le⟩, hs]
    have h₅ : hi - p ≠ 0 := by linarith
    have h₆ : hi - p' ≠ 0 := by linarith
    have h₇ : q - p ≠ 0 := by linarith
    have e : q + (p' - p) * ((hi - q) / (hi - p)) - p' = (q - p) * ((hi - p') / (hi - p)) := by
      field_simp
      ring
    rw [e, show (p + q) / 2 + t * ((q - p) / 2) +
        (p' - p) * ((hi - ((p + q) / 2 + t * ((q - p) / 2))) / (hi - p)) - p' =
        (q - p) * ((hi - p') / (hi - p)) * ((1 + t) / 2) by field_simp; ring,
      mul_div_cancel_left₀ _ (mul_ne_zero h₇ (div_ne_zero h₆ h₅))]
    field_simp
    ring

/-- A change of the level, fixed outside the band, is a shear of it. -/
theorem isBandShear_levelChange {lo hi : ℝ} {m : ℝ ≃ₜ ℝ}
    (hm : ∀ s, s ∉ Ioo lo hi → m s = s) :
    IsBandShear lo hi ((Homeomorph.refl Circle).prodCongr m) :=
  ⟨fun _ hx => Prod.ext rfl (hm _ fun h => (h.1.trans_le hx).false),
    Homeomorph.refl Circle, fun _ hx => Prod.ext rfl (hm _ fun h => (hx.trans_lt h.2).false)⟩

end Canon

end
