import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.Band.Calculus
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Site.Crossing
import Canon.Other.Proofs.Lemmas.Knot.Site.Traversal

/-!
# Surgery at a site drawn as a crossing

A surgery at one site that runs along the field of the model there follows the caps from the
entering ends of the strands to the leaving ones. When the sites are drawn as crossings it is in
general position and its other sites are still drawn as crossings.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical projection as a linear map. -/
private def planeMap : E3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)

/-- A component within the points of a component is the whole of it. -/
lemma Link.range_eq_of_subset {L L' : Link} {i : Fin L.numComponents} {j : Fin L'.numComponents}
    (h : range (L.curve i) ⊆ range (L'.curve j)) : range (L.curve i) = range (L'.curve j) := by
  obtain ⟨r, g, hg⟩ := exists_circleReparam (L.smooth i) (L'.smooth j) (L.periodic i)
    (L'.periodic j) (L.deriv_ne_zero i) (L'.deriv_ne_zero j)
    (fun s t e => (L.eq_imp _ _ s t e).2) (fun s t e => (L'.eq_imp _ _ s t e).2) h
  refine h.antisymm ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, rfl⟩ := g.surjective u
  exact ⟨_, hg t⟩

namespace BandConfiguration

variable {X Y : Link} {ι κ : Type*} {C : BandConfiguration X ι} {i : ι}

lemma fderiv_siteShadow (p v : E3) :
    fderiv ℝ (C.siteShadow i) p v =
      (fderiv ℝ ((C.place i).toFun 1) p v 0, fderiv ℝ ((C.place i).toFun 1) p v 1) :=
  congrArg (fun T => T v) (planeMap.hasFDerivAt.comp p
    (((C.place i).smooth_at 1).differentiable (by simp) p).hasFDerivAt).fderiv

/-- The strand of a site is read in the parameter of the link from any parameter of its middle,
increasing in the direction of the model. -/
theorem exists_window (i : ι) {σ : ℝ} (hσ : σ ^ 2 = 1) {k : Fin X.numComponents} {t₀ : ℝ}
    (h : X.curve k t₀ = (C.place i).toFun 1 (strandPoint σ 0)) :
    ∃ φ : ℝ → ℝ, φ 0 = t₀ ∧ ContinuousOn φ (Icc (-√3) √3) ∧ StrictMonoOn φ (Icc (-√3) √3) ∧
      ∀ y ∈ Icc (-√3) √3, X.curve k (φ y) = (C.place i).toFun 1 (strandPoint σ y) := by
  have hd : ∀ y, HasDerivAt (fun y => (C.place i).toFun 1 (strandPoint σ y))
      (fderiv ℝ ((C.place i).toFun 1) (strandPoint σ y) (σ • EuclideanSpace.single 1 1)) y :=
    fun y => (((C.place i).smooth_at 1).differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_strandPoint σ y)
  obtain ⟨φ, hc, h0, hφ⟩ := X.exists_lift (a₀ := 0) (a := -√3) (b := √3)
    ⟨neg_nonpos.2 (Real.sqrt_nonneg 3), Real.sqrt_nonneg 3⟩
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y hy => (C.toFun_mem_image_iff (strandPoint_mem hσ hy).1).2 (strandPoint_mem hσ hy)) h
  refine ⟨φ, h0, hc, Link.strictMonoOn_lift hc hφ fun y hy => ?_, hφ⟩
  have hy' := Ioo_subset_Icc_self hy
  obtain ⟨a, ha, hv⟩ := C.direction i _ (strandPoint_mem hσ hy') k _ (hφ y hy')
  rw [(strandPoint_apply σ y).1] at ha
  refine ⟨σ / a, ?_, ?_⟩
  · have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    rw [show σ / a = a * σ / a ^ 2 by field_simp]
    positivity
  · rw [hv, smul_smul, div_mul_cancel₀ _ fun h : a = 0 => by simp [h] at ha, ← map_smul]
    exact hd y

/-- Outside the open site the surgery at the site has the points of the link. -/
lemma IsSurgery.mem_image_iff_of_notMem_openSite (hY : C.IsSurgery {i} Y) {x : E3}
    (hx : x ∉ C.openSite i) : x ∈ Y.image ↔ x ∈ X.image := by
  rw [hY.1]
  exact C.mem_surgeryImage_iff_of_notMem_core fun j hj hc => hx <| by
    rw [Finset.mem_singleton.1 hj] at hc
    exact image_mono siteCore_subset_ball hc

/-- The points of the surgery in the site are the caps. -/
lemma IsSurgery.toFun_mem_image_iff_caps (hY : C.IsSurgery {i} Y) {p : E3}
    (hp : p ∈ closedBall (0 : E3) 2) :
    (C.place i).toFun 1 p ∈ Y.image ↔ p ∈ siteCaps := by
  rw [hY.1]
  exact C.toFun_mem_surgeryImage_iff (Finset.mem_singleton_self i) hp

section directed

variable (hY : C.IsSurgery {i} Y)
  (hopen : ∀ p ∈ ball (0 : E3) 2, ∀ k s, Y.curve k s = (C.place i).toFun 1 p →
    ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) s = r • fderiv ℝ ((C.place i).toFun 1) p (siteField p))
  (hout : ∀ k l s t, Y.curve k s = X.curve l t → X.curve l t ∉ C.openSite i →
    ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) s = r • deriv (X.curve l) t)

include hY hopen hout

/-- In the closed site the surgery runs along the field of the model. -/
lemma exists_velocity_caps {p : E3} (hp : p ∈ closedBall (0 : E3) 2) {k : Fin Y.numComponents}
    {s : ℝ} (h : Y.curve k s = (C.place i).toFun 1 p) :
    p ∈ siteCaps ∧ ∃ r : ℝ, 0 < r ∧
      deriv (Y.curve k) s = r • fderiv ℝ ((C.place i).toFun 1) p (siteField p) := by
  have hcap := (hY.toFun_mem_image_iff_caps hp).1 (mem_iUnion.2 ⟨k, s, h⟩)
  refine ⟨hcap, ?_⟩
  by_cases hb : p ∈ ball (0 : E3) 2
  · exact hopen p hb k s h
  obtain ⟨hstr, hc, -, -⟩ := siteCaps_outside_ball hcap hb
  obtain ⟨l, t, hlt⟩ := mem_iUnion.1 ((C.toFun_mem_image_iff (i := i) hp).2 hstr)
  obtain ⟨r, hr, hr'⟩ := hout k l s t (h.trans hlt.symm) fun ⟨q, hq, hqe⟩ =>
    hb ((C.place i).injective_at 1 (hqe.trans hlt) ▸ hq)
  obtain ⟨a, ha, ha'⟩ := C.exists_deriv_eq_smul_siteField hstr hc hlt
  exact ⟨r * a, mul_pos hr ha, by rw [hr', ha', smul_smul]⟩

/-- In the model the surgery is a curve along the field. -/
lemma hasDerivAt_invFun {k : Fin Y.numComponents} {s : ℝ}
    (h : (C.place i).invFun 1 (Y.curve k s) ∈ closedBall (0 : E3) 2) :
    (C.place i).invFun 1 (Y.curve k s) ∈ siteCaps ∧ ∃ r : ℝ, 0 < r ∧
      HasDerivAt (fun u => (C.place i).invFun 1 (Y.curve k u))
        (r • siteField ((C.place i).invFun 1 (Y.curve k s))) s := by
  set p := (C.place i).invFun 1 (Y.curve k s) with hp
  have hps : Y.curve k s = (C.place i).toFun 1 p := ((C.place i).right_inv 1 _).symm
  obtain ⟨hcap, r, hr, hd⟩ := exists_velocity_caps hY hopen hout h hps
  refine ⟨hcap, r, hr, ?_⟩
  have := (((C.place i).smooth_inv_at 1).differentiable (by simp)
    (Y.curve k s)).hasFDerivAt.comp_hasDerivAt s
      ((Y.smooth k).differentiable (by simp) s).hasDerivAt
  rwa [hd, map_smul, hps, (C.place i).fderiv_invFun_comp] at this

/-- From the open site the surgery first leaves at the leaving end of a strand, through the
open site. -/
theorem exists_exit_site {k : Fin Y.numComponents} {s : ℝ}
    (hs : Y.curve k s ∈ C.openSite i) :
    ∃ e, s < e ∧ (∀ t ∈ Ico s e, Y.curve k t ∈ C.openSite i) ∧
      ∃ σ : ℝ, σ ^ 2 = 1 ∧ Y.curve k e = (C.place i).toFun 1 (strandPoint σ √3) := by
  have hmem : ∀ {x : E3} {S : Set E3}, (C.place i).invFun 1 x ∈ S →
      x ∈ (C.place i).toFun 1 '' S := fun {x S} h => ⟨_, h, (C.place i).right_inv 1 x⟩
  obtain ⟨u, hu⟩ := hY.exists_notMem_site k
  obtain ⟨p, hp, hps⟩ := hs
  obtain ⟨e, hse, hbef, σ, hσ, he⟩ :=
    exists_exit (c := fun t => (C.place i).invFun 1 (Y.curve k t)) (s := s)
      (((C.place i).smooth_inv_at 1).continuous.comp (Y.smooth k).continuous)
      (fun t ht => (hasDerivAt_invFun hY hopen hout ht).1)
      (fun t ht => (hasDerivAt_invFun hY hopen hout ht).2)
      (by simpa only [← hps, (C.place i).left_inv] using hp)
      ⟨u + ⌈s - u⌉, by linarith [Int.le_ceil (s - u)], fun hb =>
        hu i (Finset.mem_singleton_self i) (hmem (ball_subset_closedBall
          (by rwa [Y.curve_add_int] at hb)))⟩
  refine ⟨e, hse, fun t ht => hmem (hbef t ht), σ, hσ, ?_⟩
  rw [← he]
  exact ((C.place i).right_inv 1 _).symm

/-- From the entering end of a strand the surgery runs through the open site to the leaving end
of the other strand. -/
theorem exists_cap {σ : ℝ} (hσ : σ ^ 2 = 1) {k : Fin Y.numComponents} {s : ℝ}
    (hs : Y.curve k s = (C.place i).toFun 1 (strandPoint σ (-√3))) :
    ∃ e, s < e ∧ (∀ t ∈ Ioo s e, Y.curve k t ∈ C.openSite i) ∧
      Y.curve k e = (C.place i).toFun 1 (strandPoint (-σ) √3) := by
  set c : ℝ → E3 := fun t => (C.place i).invFun 1 (Y.curve k t) with hc
  have hcs : c s = strandPoint σ (-√3) := by simp only [hc, hs, (C.place i).left_inv]
  have h3 : (-√3) ^ 2 = (3 : ℝ) := by rw [neg_sq, Real.sq_sqrt (by norm_num)]
  obtain ⟨hcap, hout', hxy⟩ := strandPoint_mem_siteCaps hσ h3
  obtain ⟨-, r, hr, hd⟩ := hasDerivAt_invFun hY hopen hout (k := k) (s := s)
    (show c s ∈ _ from hcs.symm ▸ hcap.1)
  obtain ⟨u, hsu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_mem_ball_of_entry (c := c) hr (hcs ▸ hcap) (hcs ▸ hout')
      (by rw [hcs, hxy]; simp) hd)
  have hsm : (s + u) / 2 ∈ Ioo s u := ⟨by linarith [mem_Ioi.1 hsu], by linarith [mem_Ioi.1 hsu]⟩
  obtain ⟨e, hte, hbef, σ', hσ', he⟩ := exists_exit_site hY hopen hout (k := k) (s := (s + u) / 2)
    ⟨_, hu hsm, (C.place i).right_inv 1 _⟩
  have hopen' : ∀ t ∈ Ioo s e, Y.curve k t ∈ C.openSite i := fun t ht => by
    rcases le_or_gt ((s + u) / 2) t with h | h
    · exact hbef t ⟨h, ht.2⟩
    · exact ⟨_, hu ⟨ht.1, h.trans hsm.2⟩, (C.place i).right_inv 1 _⟩
  refine ⟨e, hsm.1.trans hte, hopen', ?_⟩
  have hce : c e = strandPoint σ' √3 := by simp only [hc, he, (C.place i).left_inv]
  have hsign := mul_pos_of_forall_mem_siteCaps (c := c) (hsm.1.trans hte).le
    (((C.place i).smooth_inv_at 1).continuous.comp (Y.smooth k).continuous : Continuous c)
    fun t ht => by
      refine (hasDerivAt_invFun hY hopen hout ?_).1
      rcases ht.1.eq_or_lt with rfl | h₁
      · exact show c s ∈ _ from hcs.symm ▸ hcap.1
      rcases ht.2.eq_or_lt with rfl | h₂
      · show c t ∈ _
        rw [hce]
        exact (strandPoint_mem hσ' ⟨by linarith [Real.sqrt_nonneg 3], le_rfl⟩).1
      obtain ⟨q, hq, hqe⟩ := hopen' t ⟨h₁, h₂⟩
      show (C.place i).invFun 1 _ ∈ _
      rw [← hqe, (C.place i).left_inv]
      exact ball_subset_closedBall hq
  rw [hcs, hce, (strandPoint_apply _ _).2.1, (strandPoint_apply _ _).2.1] at hsign
  rw [he]
  congr
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hσ'.trans hσ.symm) with h | h
  · rw [h] at hsign
    nlinarith [mul_self_nonneg (√3 * σ)]
  · exact h

end directed

namespace IsCrossingConfiguration

variable {s : Bool}

/-- Where the projection of the surgery meets itself, both points are points of the link outside
the site. -/
theorem notMem_site_of_shadow_eq (hC : C.IsCrossingConfiguration s) (hY : C.IsSurgery {i} Y)
    {k l : Fin Y.numComponents} {a b : ℝ} (h : Y.shadow k a = Y.shadow l b)
    (hne : Y.curve k a ≠ Y.curve l b) : Y.curve k a ∉ C.site i ∧ Y.curve l b ∉ C.site i := by
  have key : ∀ {k l : Fin Y.numComponents} {a b : ℝ}, Y.shadow k a = Y.shadow l b →
      Y.curve k a ∈ C.site i → Y.curve k a = Y.curve l b := by
    intro k l a b h ha
    obtain ⟨p, hp, hpa⟩ := ha
    have hcap := (hY.toFun_mem_image_iff_caps hp).1 (hpa ▸ mem_iUnion.2 ⟨k, a, rfl⟩)
    have hsh : C.siteShadow i p = Y.shadow l b := by
      rw [← h]
      simp [siteShadow, Link.shadow, hpa]
    obtain ⟨q, hq, hqb⟩ : Y.curve l b ∈ C.site i := by
      by_contra hb
      exact hb <| hC.column i _ ((hY.mem_image_iff_of_notMem (S := {i}) fun j hj => by
        rwa [Finset.mem_singleton.1 hj]).1 (mem_iUnion.2 ⟨l, b, rfl⟩)) ⟨p, .inr hcap, hsh⟩
    have hcap' := (hY.toFun_mem_image_iff_caps hq).1 (hqb ▸ mem_iUnion.2 ⟨l, b, rfl⟩)
    rw [← hpa, ← hqb, hC.injOn_caps i hcap hcap'
      (hsh.trans (by simp [siteShadow, Link.shadow, hqb]))]
  exact ⟨fun ha => hne (key h ha), fun hb => hne (key h.symm hb).symm⟩

/-- The surgery at a site drawn as a crossing is in general position. -/
theorem isGeneric_surgery (hC : C.IsCrossingConfiguration s) (hY : C.IsSurgery {i} Y)
    (hopen : ∀ p ∈ ball (0 : E3) 2, ∀ k u, Y.curve k u = (C.place i).toFun 1 p →
      ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) u = r • fderiv ℝ ((C.place i).toFun 1) p (siteField p))
    (hout : ∀ k l u t, Y.curve k u = X.curve l t → X.curve l t ∉ C.openSite i →
      ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) u = r • deriv (X.curve l) t) : Y.IsGeneric := by
  -- off the site the shadow of the surgery runs as that of the link
  have hX : ∀ k u, Y.curve k u ∉ C.site i → ∃ l t, X.curve l t = Y.curve k u ∧
      ∃ r : ℝ, 0 < r ∧ deriv (Y.shadow k) u = r • deriv (X.shadow l) t := by
    intro k u hu
    have ho : Y.curve k u ∉ C.openSite i := fun h => hu (C.openSite_subset_site i h)
    obtain ⟨l, t, hlt⟩ := mem_iUnion.1
      ((hY.mem_image_iff_of_notMem_openSite ho).1 (mem_iUnion.2 ⟨k, u, rfl⟩))
    obtain ⟨r, hr, hd⟩ := hout k l u t hlt.symm (hlt ▸ ho)
    exact ⟨l, t, hlt, r, hr, by simp [Link.deriv_shadow, hd]⟩
  have hne : ∀ {p q : Fin Y.numComponents × ℝ}, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → Y.curve p.1 p.2 ≠ Y.curve q.1 q.2 := fun {p q} hp hq h e =>
    h (Y.eq_of_sameParam_of_mem hp hq (Y.eq_imp _ _ _ _ e))
  refine ⟨fun k u => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hpq hsh => ?_⟩
  · by_cases hu : Y.curve k u ∈ C.site i
    · obtain ⟨p, hp, hpe⟩ := hu
      obtain ⟨hcap, a, ha, hd⟩ := exists_velocity_caps hY hopen hout hp hpe.symm
      have := hC.immersed_caps i p hcap
      rw [fderiv_siteShadow] at this
      simpa [Link.deriv_shadow, hd, ha.ne'] using this
    · obtain ⟨l, t, -, a, ha, hd⟩ := hX k u hu
      rw [hd]
      exact smul_ne_zero ha.ne' (hC.generic.immersed l t)
  · by_contra! hc
    obtain ⟨h₁, h₂⟩ := hC.notMem_site_of_shadow_eq hY hpq (hne hp hq hc.1)
    obtain ⟨-, h₃⟩ := hC.notMem_site_of_shadow_eq hY hpr (hne hp hr hc.2.1)
    obtain ⟨l₁, t₁, e₁, -⟩ := hX _ _ h₁
    obtain ⟨l₂, t₂, e₂, -⟩ := hX _ _ h₂
    obtain ⟨l₃, t₃, e₃, -⟩ := hX _ _ h₃
    rcases hC.generic.sameParam_or (p := (l₁, t₁)) (q := (l₂, t₂)) (r := (l₃, t₃))
      (by simpa [Link.shadow, e₁, e₂] using hpq) (by simpa [Link.shadow, e₁, e₃] using hpr)
      with h | h | h
    · exact hne hp hq hc.1 (e₁.symm.trans ((X.curve_eq_of_sameParam h).symm.trans e₂))
    · exact hne hp hr hc.2.1 (e₁.symm.trans ((X.curve_eq_of_sameParam h).symm.trans e₃))
    · exact hne hq hr hc.2.2 (e₂.symm.trans ((X.curve_eq_of_sameParam h).symm.trans e₃))
  · obtain ⟨h₁, h₂⟩ := hC.notMem_site_of_shadow_eq hY hsh (hne hp hq hpq)
    obtain ⟨l₁, t₁, e₁, a, ha, d₁⟩ := hX _ _ h₁
    obtain ⟨l₂, t₂, e₂, b, hb, d₂⟩ := hX _ _ h₂
    have hd : ∀ l t, deriv (X.shadow l) t = deriv (X.shadow l) (Int.fract t) := fun l t => by
      conv_lhs => rw [← Int.fract_add_floor t, X.deriv_shadow_add_int]
    have hm : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hfc : ∀ l t, X.curve l (Int.fract t) = X.curve l t := fun l t => by
      conv_rhs => rw [← Int.fract_add_floor t, X.curve_add_int]
    have := hC.generic.transverse (l₁, Int.fract t₁) (l₂, Int.fract t₂) (hm _) (hm _)
      (fun e => hne hp hq hpq (by
        rw [← e₁, ← e₂, ← hfc l₁, ← hfc l₂]
        exact congrArg (fun w : Fin X.numComponents × ℝ => X.curve w.1 w.2) e))
      (by simpa [Link.shadow, hfc, e₁, e₂] using hsh)
    rw [← hd, ← hd] at this
    rw [d₁, d₂]
    simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    intro h0
    apply this
    have hab : a * b * ((deriv (X.shadow l₁) t₁).1 * (deriv (X.shadow l₂) t₂).2 -
        (deriv (X.shadow l₁) t₁).2 * (deriv (X.shadow l₂) t₂).1) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 hab).resolve_left (mul_pos ha hb).ne'

/-- After the surgery at a site drawn as a crossing the other sites are still drawn as
crossings. -/
theorem residual_surgery (hC : C.IsCrossingConfiguration s) {hY : C.IsSurgery {i} Y}
    (hg : Y.IsGeneric) (f : κ ↪ ι) (hf : ∀ j, f j ∉ ({i} : Finset ι)) :
    (C.residual hY f hf).IsCrossingConfiguration s where
  generic := hg
  column j x hx ht := by
    by_cases hxi : x ∈ C.site i
    · obtain ⟨p, hp, rfl⟩ := hxi
      exact absurd ht (disjoint_left.1 (hC.disjoint_trace (i := i) (j := f j)
        fun e => hf j (by simp [← e]))
          ⟨p, .inr ((hY.toFun_mem_image_iff_caps hp).1 hx), rfl⟩)
    · exact hC.column (f j) x ((hY.mem_image_iff_of_notMem (S := {i}) fun k hk => by
        rwa [Finset.mem_singleton.1 hk]).1 hx) ht
  disjoint_trace _ _ h := hC.disjoint_trace (f.injective.ne h)
  injOn_caps j := hC.injOn_caps (f j)
  immersed_caps j := hC.immersed_caps (f j)
  crossing j := hC.crossing (f j)
  higher j := hC.higher (f j)
  sign j := hC.sign (f j)
  eq_or_middle j := hC.eq_or_middle (f j)

end IsCrossingConfiguration

end BandConfiguration

end Canon
