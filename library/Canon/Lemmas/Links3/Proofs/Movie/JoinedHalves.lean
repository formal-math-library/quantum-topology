import Canon.Bridge.Proofs.Knot.Movie.Exist.Part
import Canon.Lemmas.Links3.Proofs.Movie.TimeChange
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarRest
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieHalves

/-!
# Isotopic halves of a cobordism

When a cobordism is made of two collared halves, and each half is isotopic relative to its boundary
to some other cobordism, then the whole is isotopic to a cobordism whose halves run like these two,
slowing down towards the middle.  So movies of the halves make a movie of the whole.

## Main results

* `Published3.Links.exists_isotopic_alongHalves`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Published3.Links

open Canon Canon.LinkCobordism SeamPinch

variable {L₀ L₁ L₂ L : Link} {a c δ : ℝ}

/-- The time at which a half of the slab is, read at double speed, when time is pinched at one
half: the lower half for `a = 0` and the upper half for `a = 1`. -/
def pinchedTime (hδ : 0 < δ) (a : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun t => 2 * (1 / 2 + pinch δ (t - 1 / 2)) - a)
    (fun s t h => by
      have := strictMono_pinch hδ (sub_lt_sub_right h (1 / 2))
      show 2 * (1 / 2 + pinch δ (s - 1 / 2)) - a < 2 * (1 / 2 + pinch δ (t - 1 / 2)) - a
      linarith)
    fun t => by
      obtain ⟨u, hu⟩ := surjective_pinch hδ ((t + a) / 2 - 1 / 2)
      refine ⟨u + 1 / 2, ?_⟩
      show 2 * (1 / 2 + pinch δ (u + 1 / 2 - 1 / 2)) - a = t
      rw [add_sub_cancel_right, hu]
      ring

/-- The pinched time, read at double speed. -/
theorem pinchedTime_apply (hδ : 0 < δ) (a t : ℝ) :
    pinchedTime hδ a t = 2 * (1 / 2 + pinch δ (t - 1 / 2)) - a := rfl

/-- The pinched time is smooth. -/
theorem contDiff_pinchedTime (hδ : 0 < δ) (a : ℝ) : ContDiff ℝ ∞ (pinchedTime hδ a) :=
  (contDiff_const.mul (contDiff_const.add
    (contDiff_pinch.comp (contDiff_id.sub contDiff_const)))).sub contDiff_const

/-- The speed of the pinched time. -/
theorem hasDerivAt_pinchedTime (hδ : 0 < δ) (a t : ℝ) :
    HasDerivAt (pinchedTime hδ a) (2 * deriv (pinch δ) (t - 1 / 2)) t := by
  have h := (contDiff_pinch (δ := δ)).differentiable (by simp) (t - 1 / 2)
  exact ((((h.hasDerivAt.comp t ((hasDerivAt_id t).sub_const (1 / 2))).const_add
    (1 / 2)).const_mul 2).sub_const a).congr_deriv (by simp)

/-- Where the cobordism is a product, a change of speed of the time keeps positive frames. -/
theorem isPositiveFrame_of_isProductAt {U : LinkCobordism L₀ L₂} {t t' : ℝ}
    (H : U.IsProductAt L t) (H' : U.IsProductAt L t') (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 3)}
    {u v : SpaceTime} (h : U.IsPositiveFrame (x, t') (u.1, c * u.2) (v.1, c * v.2)) :
    U.IsPositiveFrame (x, t) u v := by
  obtain ⟨hx, hu, hv, hpos⟩ := (H'.pos_iff _ _ _).1 h
  rw [H'.mem_span_iff x hx] at hu hv
  refine (H.pos_iff _ _ _).2 ⟨hx, (H.mem_span_iff x hx u).2 hu, (H.mem_span_iff x hx v).2 hv, ?_⟩
  rw [Product.form_apply] at hpos ⊢
  refine (mul_pos_iff_of_pos_left hc).1 ?_
  linarith

/-- A change of speed of the time near a time at which the cobordism is a product keeps positive
frames. -/
theorem isPositiveFrame_of_pinch (hδ : 0 < δ) {U : LinkCobordism L₀ L₂}
    (H : ∀ t ∈ Icc (1 / 2 - δ) (1 / 2 + δ), U.IsProductAt L t) {x : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (ht : t ≠ 1 / 2) {u v : SpaceTime}
    (h : U.IsPositiveFrame (x, 1 / 2 + pinch δ (t - 1 / 2)) (u.1, deriv (pinch δ) (t - 1 / 2) * u.2)
      (v.1, deriv (pinch δ) (t - 1 / 2) * v.2)) : U.IsPositiveFrame (x, t) u v := by
  by_cases hlt : δ < |t - 1 / 2|
  · have hd : deriv (pinch δ) (t - 1 / 2) = 1 := by
      rw [EventuallyEq.deriv_eq (f := id) ?_, deriv_id']
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hlt)] with v hv
      exact pinch_eq_self hδ hv.le
    rw [pinch_eq_self hδ hlt.le, hd, one_mul, one_mul, add_sub_cancel] at h
    exact h
  have h' := abs_le.1 (not_lt.1 hlt)
  have hm := (strictMono_pinch hδ).monotone
  have h1 := (hm h'.1).trans' (pinch_eq_self hδ (u := -δ) (by rw [abs_neg, abs_of_pos hδ])).ge
  have h2 := (hm h'.2).trans (pinch_eq_self hδ (u := δ) (by rw [abs_of_pos hδ])).le
  exact isPositiveFrame_of_isProductAt (H t ⟨by linarith, by linarith⟩)
    (H _ ⟨by linarith, by linarith⟩) (deriv_pinch_pos hδ (sub_ne_zero.2 ht)) h

/-- The map of space-time that reads a half of the slab at double speed, with pinched time. -/
def pinchedHalf (hδ : 0 < δ) (a : ℝ) (p : SpaceTime) : SpaceTime := (p.1, pinchedTime hδ a p.2)

/-- The differential of the map that reads a half of the slab. -/
theorem fderiv_pinchedHalf (hδ : 0 < δ) (a : ℝ) (p u : SpaceTime) :
    fderiv ℝ (pinchedHalf hδ a) p u = (u.1, 2 * deriv (pinch δ) (p.2 - 1 / 2) * u.2) := by
  have h : HasFDerivAt (pinchedHalf hδ a) _ p := hasFDerivAt_fst.prodMk
    ((hasDerivAt_pinchedTime hδ a p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  rw [h.fderiv]
  simp

/-- The map that reads a half of the slab is differentiable. -/
theorem differentiable_pinchedHalf (hδ : 0 < δ) (a : ℝ) : Differentiable ℝ (pinchedHalf hδ a) :=
  (contDiff_fst.prodMk ((contDiff_pinchedTime hδ a).comp contDiff_snd)).differentiable (by simp)

/-- Two cobordisms that are carried to two others, the first half of one corresponding to the
second: if the changes correspond, the half of the third runs like the fourth. -/
theorem agreesAlong_pinchedTime (hδ : 0 < δ) (ha : a = 0 ∨ a = 1) {K₀ K₁ M : Link}
    {S T : LinkCobordism K₀ K₁} {U W : LinkCobordism L₀ L₂} {e f : SpaceTime ≃ SpaceTime}
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f.symm) (hW : e '' U.carrier = W.carrier)
    (hWpos : ∀ p u v, U.IsPositiveFrame p u v →
      W.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v))
    (hT : f '' S.carrier = T.carrier)
    (hTpos : ∀ p u v, S.IsPositiveFrame p u v →
      T.IsPositiveFrame (f p) (fderiv ℝ f p u) (fderiv ℝ f p v)) {J : Set ℝ}
    (hJ : ∀ t ∈ J, t ≠ 1 / 2 → J ∈ 𝓝 t) (hJe : ∀ p, (e p).2 ∈ J ↔ p.2 ∈ J)
    (hmid : ∀ p, (e p).2 = 1 / 2 ↔ p.2 = 1 / 2)
    (hJt : ∀ t ∈ Icc (0 : ℝ) 1, (pinchedTime hδ a).symm t ∈ J)
    (hconj : ∀ p, p.2 ∈ J → pinchedHalf hδ a (e p) = f (pinchedHalf hδ a p))
    (hmem : ∀ p, p.2 ∈ J → (p ∈ U.carrier ↔ pinchedHalf hδ a p ∈ S.carrier))
    (hpos : ∀ p u v, p.2 ∈ J → p.2 ≠ 1 / 2 → S.IsPositiveFrame (pinchedHalf hδ a p)
      (fderiv ℝ (pinchedHalf hδ a) p u) (fderiv ℝ (pinchedHalf hδ a) p v) →
        U.IsPositiveFrame p u v)
    (hWM : W.IsSliceAt (1 / 2) M) (hTM : T.IsSliceAt (1 - a) M) :
    AgreesAlong T W 0 1 (pinchedTime hδ a).symm := by
  set θ := pinchedTime hδ a with hθdef
  have hθm : θ (1 / 2) = 1 - a := by
    rw [hθdef, pinchedTime_apply, sub_self, pinch_zero]
    ring
  have hJe' : ∀ q, q.2 ∈ J → (e.symm q).2 ∈ J := fun q hq =>
    (hJe _).1 (by rwa [e.apply_symm_apply])
  have hW' : ∀ q, q.2 ∈ J → (q ∈ W.carrier ↔ pinchedHalf hδ a q ∈ T.carrier) := fun q hq => by
    rw [← hW, mem_image_equiv, hmem _ (hJe' q hq), ← hT, mem_image_equiv]
    have := hconj _ (hJe' q hq)
    rw [e.apply_symm_apply] at this
    rw [this, f.symm_apply_apply]
  have hsymm : ∀ (x : EuclideanSpace ℝ (Fin 3)) t, pinchedHalf hδ a (x, θ.symm t) = (x, t) :=
    fun x t => Prod.ext rfl (θ.apply_symm_apply t)
  have hmemT : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ((x, θ.symm t) ∈ W.carrier ↔ (x, t) ∈ T.carrier) :=
    fun x t ht => by rw [hW' _ (hJt t ht), hsymm]
  refine ⟨contDiff_pinchedTime hδ a, fun t ht => ?_, hmemT, fun t ht N hN => ?_⟩
  · show 0 < deriv θ (θ.symm t)
    rw [(hasDerivAt_pinchedTime hδ a _).deriv]
    refine mul_pos two_pos (deriv_pinch_pos hδ (sub_ne_zero.2 fun h => ?_))
    have : t = 1 - a := by rw [← hθm, ← h, θ.apply_symm_apply]
    rcases ha with rfl | rfl
    · exact ht.2.ne (by rw [this, sub_zero])
    · exact ht.1.ne (by rw [this, sub_self])
  by_cases hm : θ.symm t = 1 / 2
  · rw [hm]
    have : t = 1 - a := by rw [← hθm, ← hm, θ.apply_symm_apply]
    exact hTM.transfer (this ▸ hN) hWM
  refine ⟨(Set.ext fun x => hmemT x t ht).trans hN.1, fun i s => ?_⟩
  obtain ⟨w, hw, hwpos⟩ := hN.2 i s
  set q : SpaceTime := (N.curve i s, θ.symm t) with hq
  set p := e.symm q with hp
  have hqJ : q.2 ∈ J := hJt t ht
  have hpJ : p.2 ∈ J := hJe' q hqJ
  have hc : 0 < 2 * deriv (pinch δ) (q.2 - 1 / 2) :=
    mul_pos two_pos (deriv_pinch_pos hδ (sub_ne_zero.2 hm))
  have hΦq : pinchedHalf hδ a q = (N.curve i s, t) := hsymm _ t
  have hΦp : f.symm (pinchedHalf hδ a q) = pinchedHalf hδ a p := by
    rw [f.symm_apply_eq, ← hconj p hpJ, hp, e.apply_symm_apply]
  have hd := differentiable_pinchedHalf hδ a
  have he1 := he.differentiable (by simp)
  have he2 := he'.differentiable (by simp)
  have hf2 := hf'.differentiable (by simp)
  -- the differentials of the two ways from the third to the second
  have hcomp : ∀ u, fderiv ℝ f.symm (pinchedHalf hδ a q) (fderiv ℝ (pinchedHalf hδ a) q u) =
      fderiv ℝ (pinchedHalf hδ a) p (fderiv ℝ e.symm q u) := fun u => by
    have h1 := (hf2 (pinchedHalf hδ a q)).hasFDerivAt.comp q (hd q).hasFDerivAt
    have h2 := (hd p).hasFDerivAt.comp q (he2 q).hasFDerivAt
    have hev : (f.symm ∘ pinchedHalf hδ a) =ᶠ[𝓝 q] (pinchedHalf hδ a ∘ e.symm) := by
      filter_upwards [continuous_snd.continuousAt.eventually (hJ _ hqJ hm)] with r hr
      show f.symm (pinchedHalf hδ a r) = pinchedHalf hδ a (e.symm r)
      rw [f.symm_apply_eq, ← hconj _ (hJe' r hr), e.apply_symm_apply]
    exact congrArg (fun A : SpaceTime →L[ℝ] SpaceTime => A u)
      (h1.unique (h2.congr_of_eventuallyEq hev))
  have hS := isPositiveFrame_symm (hf.differentiable (by simp)) hf2 hT hTpos
    (q := pinchedHalf hδ a q) (u := w) (v := (deriv (N.curve i) s, 0)) (by rwa [hΦq])
  set w' : SpaceTime := (w.1, w.2 / (2 * deriv (pinch δ) (q.2 - 1 / 2)))
  have hw' : w = fderiv ℝ (pinchedHalf hδ a) q w' := by
    rw [fderiv_pinchedHalf]
    exact Prod.ext rfl (mul_div_cancel₀ _ hc.ne').symm
  have hv' : ((deriv (N.curve i) s, 0) : SpaceTime) =
      fderiv ℝ (pinchedHalf hδ a) q (deriv (N.curve i) s, 0) := by
    rw [fderiv_pinchedHalf, mul_zero]
  rw [hw', hv', hcomp, hcomp, hΦp] at hS
  refine ⟨w', div_pos hw hc, ?_⟩
  have hpm : p.2 ≠ 1 / 2 := fun h => hm (by
    have := (hmid p).2 h
    rwa [hp, e.apply_symm_apply] at this)
  have := hWpos _ _ _ (hpos p _ _ hpJ hpm hS)
  rwa [hp, EndFixed.fderiv_fderiv_symm he1 he2, EndFixed.fderiv_fderiv_symm he1 he2,
    e.apply_symm_apply] at this

/-- A family of maps of space-time that fixes the space at a time and keeps its two sides keeps the
slice at that time. -/
theorem isSliceAt_of_isSeamFamily {U W : LinkCobordism L₀ L₂} {A : ℝ → SpaceTime ≃ SpaceTime}
    (hA : IsSeamFamily c A) (hW : A 1 '' U.carrier = W.carrier)
    (hpos : ∀ p u v, U.IsPositiveFrame p u v →
      W.IsPositiveFrame (A 1 p) (fderiv ℝ (A 1) p u) (fderiv ℝ (A 1) p v))
    (h : U.IsSliceAt c L) : W.IsSliceAt c L := by
  refine ⟨(Set.ext fun x => ?_).trans h.1, fun i s => ?_⟩
  · show (x, c) ∈ W.carrier ↔ (x, c) ∈ U.carrier
    rw [← hW, mem_image_equiv, hA.symm_eq_self]
  obtain ⟨w, hw, hwpos⟩ := h.2 i s
  set x := L.curve i s
  have hd : Differentiable ℝ (A 1) := (contDiff_apply_one hA.contDiff).differentiable (by simp)
  have hflat : ∀ v, fderiv ℝ (A 1) (x, c) (v, 0) = (v, 0) :=
    EndFixed.fderiv_horizontal (hd _) (hA.eq_self 1)
  obtain ⟨k, hk, hk0, hkv⟩ := hA.exists_slope_pos
  have hup : (fderiv ℝ (A 1) (x, c) (0, 1)).2 = k ((1, x), 0) := by
    have h1 : HasDerivAt (fun r : ℝ => (A 1 (x, c + r)).2) (fderiv ℝ (A 1) (x, c) (0, 1)).2 0 := by
      have hl : HasDerivAt (fun r : ℝ => ((x, c + r) : SpaceTime)) (0, 1) 0 :=
        (hasDerivAt_const 0 x).prodMk ((hasDerivAt_id (0 : ℝ)).const_add c)
      exact ((hd (x, c)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).snd
    have h2 : HasDerivAt (fun r : ℝ => c + r * k ((1, x), r)) (k ((1, x), 0)) 0 := by
      have hk' : HasDerivAt (fun r : ℝ => k ((1, x), r)) _ 0 :=
        ((hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasDerivAt
      simpa using ((hasDerivAt_id (0 : ℝ)).mul hk').const_add c
    exact h1.unique (by simpa only [hkv (1, x)] using h2)
  have hrise : (fderiv ℝ (A 1) (x, c) w).2 = w.2 * k ((1, x), 0) := by
    have hsplit : w = (w.1, 0) + w.2 • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    conv_lhs => rw [hsplit, map_add, map_smul, hflat]
    simp [hup]
  have := hpos _ _ _ hwpos
  rw [hflat, hA.eq_self] at this
  exact ⟨_, hrise ▸ mul_pos hw (hk0 _), this⟩

section Halves

variable {S T : LinkCobordism L₀ L₁} {S' T' : LinkCobordism L₁ L₂} {U : LinkCobordism L₀ L₂}

/-- The points of a lower half, also before the slab. -/
theorem mem_lower_iff (hU : U.HasHalves S S') (x : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : s ≤ 1) :
    (x, s / 2) ∈ U.carrier ↔ (x, s) ∈ S.carrier := by
  rcases le_or_gt 0 s with h | h
  · have := hU.agreesRetimed_lower.mem x s ⟨h, hs⟩
    rwa [add_zero, one_div_mul_eq_div] at this
  · exact iff_of_false (fun hm => by linarith [(U.mem_slab _ hm).1])
      fun hm => by linarith [(S.mem_slab _ hm).1]

/-- The points of an upper half, also after the slab. -/
theorem mem_upper_iff (hU : U.HasHalves S S') (x : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    (x, (1 + s) / 2) ∈ U.carrier ↔ (x, s) ∈ S'.carrier := by
  rcases le_or_gt s 1 with h | h
  · have := hU.agreesRetimed_upper.mem x s ⟨hs, h⟩
    rwa [show (1 / 2 : ℝ) * s + 1 / 2 = (1 + s) / 2 by ring] at this
  · exact iff_of_false (fun hm => by linarith [(U.mem_slab _ hm).2])
      fun hm => by linarith [(S'.mem_slab _ hm).2]

/-- A cobordism with collared halves is a product about the middle. -/
theorem exists_isProductAt_middle (hU : U.HasHalves S S') (hS : S.IsCollared)
    (hS' : S'.IsCollared) : U.IsSliceAt (1 / 2) L₁ ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ t ∈ Icc (1 / 2 - δ) (1 / 2 + δ), U.IsProductAt L₁ t := by
  obtain ⟨ε, hε, hSc⟩ := hS
  obtain ⟨ε', hε', hSc'⟩ := hS'
  have hmid : U.IsSliceAt (1 / 2) L₁ := by
    have := hU.agreesRetimed_lower.isSliceAt 1 ⟨zero_le_one, le_rfl⟩ L₁ S.slice_one
    rwa [mul_one, add_zero] at this
  set η := min (min ε ε' / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos (lt_min hε hε')) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have h1 : η ≤ ε / 2 := (min_le_left _ _).trans (by linarith [min_le_left ε ε'])
  have h2 : η ≤ ε' / 2 := (min_le_left _ _).trans (by linarith [min_le_right ε ε'])
  refine ⟨hmid, η / 2, half_pos hη, by linarith, fun t ht => ?_⟩
  refine U.isProductAt_of_open (U := Ioo (1 / 2 - η) (1 / 2 + η)) isOpen_Ioo isPreconnected_Icc
    (fun r hr => ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by linarith [hr.1], by linarith [hr.2]⟩)
    (fun x r hr => ?_) (t₀ := 1 / 2) ⟨by linarith, by linarith⟩ hmid ht
  rcases le_or_gt r (1 / 2) with h | h
  · rw [← (hSc x (2 * r)).2 ⟨by linarith [hr.1.1], by linarith⟩,
      ← mem_lower_iff hU x (by linarith), mul_div_cancel_left₀ r two_ne_zero]
  · rw [← (hSc' x (2 * r - 1)).1 ⟨by linarith, by linarith [hr.1.2]⟩,
      ← mem_upper_iff hU x (by linarith), show (1 + (2 * r - 1)) / 2 = r by ring]

/-- The pinch of time keeps a cobordism that is a product about the middle. -/
theorem mem_pinch_iff {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ t ∈ Icc (1 / 2 - δ) (1 / 2 + δ), U.IsProductAt L t) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : (x, 1 / 2 + pinch δ (t - 1 / 2)) ∈ U.carrier ↔ (x, t) ∈ U.carrier := by
  by_cases h : δ ≤ |t - 1 / 2|
  · rw [pinch_eq_self hδ h, add_sub_cancel]
  have h' := abs_lt.1 (not_le.1 h)
  have hm := (strictMono_pinch hδ).monotone
  have h1 := (hm h'.1.le).trans' (pinch_eq_self hδ (u := -δ) (by rw [abs_neg, abs_of_pos hδ])).ge
  have h2 := (hm h'.2.le).trans (pinch_eq_self hδ (u := δ) (by rw [abs_of_pos hδ])).le
  rw [(H _ ⟨by linarith, by linarith⟩).mem_iff x, ← (H t ⟨by linarith, by linarith⟩).mem_iff x]

end Halves

/-- The lower half of an isotopy relative to the boundary keeps the two sides of the middle. -/
theorem isSeamFamily_lower {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2)
    (hG : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm q.2) (h0 : F 0 = Equiv.refl SpaceTime)
    (hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1))
    (hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) :
    IsSeamFamily (1 / 2) (halved 0 F) := by
  refine ⟨contDiff_halved hF, contDiff_halved_symm hG, fun s x => ?_, fun s p => ?_⟩
  · show ((F s (x, 2 * (1 / 2) - 0)).1, ((F s (x, 2 * (1 / 2) - 0)).2 + 0) / 2) = _
    norm_num [(hends s x).2]
  · show ((F s (p.1, 2 * p.2 - 0)).2 + 0) / 2 < 1 / 2 ↔ p.2 < 1 / 2
    have hne : (F s (p.1, 2 * p.2 - 0)).2 = 1 ↔ 2 * p.2 - 0 = 1 := by
      constructor <;> intro h'
      · have e : F s (p.1, 2 * p.2 - 0) = F s ((F s (p.1, 2 * p.2 - 0)).1, 1) := by
          rw [(hends s _).2]; exact Prod.ext rfl h'
        exact congrArg Prod.snd ((F s).injective e)
      · rw [h', (hends s _).2]
    have hs := (side_iff hF h0 hslab s (p.1, 2 * p.2 - 0)).2
    constructor <;> intro h'
    · rcases (hs.1 (by linarith)).lt_or_eq with h'' | h''
      · linarith
      · linarith [hne.2 h'']
    · rcases (hs.2 (show 2 * p.2 - 0 ≤ 1 by linarith)).lt_or_eq with h'' | h''
      · linarith
      · linarith [hne.1 h'']

/-- The upper half of an isotopy relative to the boundary keeps the two sides of the middle. -/
theorem isSeamFamily_upper {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2)
    (hG : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm q.2) (h0 : F 0 = Equiv.refl SpaceTime)
    (hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1))
    (hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) :
    IsSeamFamily (1 / 2) (halved 1 F) := by
  refine ⟨contDiff_halved hF, contDiff_halved_symm hG, fun s x => ?_, fun s p => ?_⟩
  · show ((F s (x, 2 * (1 / 2) - 1)).1, ((F s (x, 2 * (1 / 2) - 1)).2 + 1) / 2) = _
    norm_num [(hends s x).1]
  · show ((F s (p.1, 2 * p.2 - 1)).2 + 1) / 2 < 1 / 2 ↔ p.2 < 1 / 2
    have hs := (side_iff hF h0 hslab s (p.1, 2 * p.2 - 1)).1
    constructor <;> intro h'
    · linarith [hs.1 (by linarith)]
    · linarith [hs.2 (show 2 * p.2 - 1 < 0 by linarith)]

/-- **Isotopic halves.**  A cobordism whose collared halves are isotopic, relative to the boundary,
to two others is isotopic to a cobordism whose halves run like these two. -/
theorem exists_isotopic_alongHalves {S T : LinkCobordism L₀ L₁} {S' T' : LinkCobordism L₁ L₂}
    {U : LinkCobordism L₀ L₂} (hU : U.HasHalves S S') (hS : S.IsCollared) (hS' : S'.IsCollared)
    (h : S.IsIsotopicRelBoundary T) (h' : S'.IsIsotopicRelBoundary T') :
    ∃ (W : LinkCobordism L₀ L₂) (ψ ψ' : ℝ ≃o ℝ), U.IsIsotopicRelBoundary W ∧
      AgreesAlong T W 0 1 ψ ∧ AgreesAlong T' W 0 1 ψ' ∧
      ψ 0 = 0 ∧ ψ 1 = 1 / 2 ∧ ψ' 0 = 1 / 2 ∧ ψ' 1 = 1 := by
  obtain ⟨hmid, δ, hδ, hδ4, hprod⟩ := exists_isProductAt_middle hU hS hS'
  obtain ⟨F, hF, hG, hF0, hends, hslab, himg, hpos⟩ := h
  obtain ⟨F', hF', hG', hF0', hends', hslab', himg', hpos'⟩ := h'
  have hA := isSeamFamily_lower hF hG hF0 hends hslab
  have hB := isSeamFamily_upper hF' hG' hF0' hends' hslab'
  set K : ℝ → SpaceTime ≃ SpaceTime := joined hδ hA hB
  have hK : IsSeamFamily (1 / 2) K := ⟨hA.contDiff_joined hδ hB, by
    simp only [K, joined_symm]
    exact hA.symm.contDiff_joined hδ hB.symm, joined_seam hδ hA hB, joined_lt_iff hδ hA hB⟩
  -- the joined family reads as the given ones in the two halves
  have hlow : ∀ s p, p.2 ≤ 1 / 2 → pinchedHalf hδ 0 (K s p) = F s (pinchedHalf hδ 0 p) :=
    fun s p hp => by
      show rescale 0 (pinchTime (1 / 2) hδ (K s p)) = F s (rescale 0 (pinchTime (1 / 2) hδ p))
      rw [pinchTime_joined_of_le hδ hA hB hp, halved, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.apply_symm_apply]
  have hupp : ∀ s p, 1 / 2 ≤ p.2 → pinchedHalf hδ 1 (K s p) = F' s (pinchedHalf hδ 1 p) :=
    fun s p hp => by
      show rescale 1 (pinchTime (1 / 2) hδ (K s p)) = F' s (rescale 1 (pinchTime (1 / 2) hδ p))
      rcases hp.lt_or_eq with hp | hp
      · rw [pinchTime_joined_of_lt hδ hA hB hp, halved, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply]
      · rw [show p = (p.1, 1 / 2) from Prod.ext rfl hp.symm, hK.eq_self, pinchTime_seam]
        simp [rescale_apply, (hends' s p.1).1]
  have h00 : pinchedTime hδ 0 0 = 0 := by
    rw [pinchedTime_apply, pinch_eq_self hδ (le_trans (by linarith) (neg_le_abs _))]
    norm_num
  have hm : ∀ a, pinchedTime hδ a (1 / 2) = 1 - a := fun a => by
    rw [pinchedTime_apply, sub_self, pinch_zero, add_zero, mul_one_div_cancel two_ne_zero]
  have h0m : pinchedTime hδ 0 (1 / 2) = 1 := (hm 0).trans (sub_zero 1)
  have h1m : pinchedTime hδ 1 (1 / 2) = 0 := (hm 1).trans (sub_self 1)
  have h11 : pinchedTime hδ 1 1 = 1 := by
    rw [pinchedTime_apply, pinch_eq_self hδ (le_trans (by linarith) (le_abs_self _))]
    norm_num
  have hinj : ∀ a, Function.Injective (pinchedHalf hδ a) := fun a p q hpq => by
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    exact Prod.ext h1 ((pinchedTime hδ a).injective h2)
  have hKends : ∀ s x, K s (x, 0) = (x, 0) ∧ K s (x, 1) = (x, 1) := fun s x => by
    have e0 : pinchedHalf hδ 0 (x, 0) = (x, 0) := Prod.ext rfl h00
    have e1 : pinchedHalf hδ 1 (x, 1) = (x, 1) := Prod.ext rfl h11
    exact ⟨hinj 0 (by rw [hlow s _ (by norm_num), e0, (hends s x).1]),
      hinj 1 (by rw [hupp s _ (by norm_num), e1, (hends' s x).2])⟩
  have hKslab : ∀ s p, (K s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by
    rcases le_or_gt p.2 (1 / 2) with hp | hp
    · have hp' : (K s p).2 ≤ 1 / 2 := (hK.le_iff s p).2 hp
      have h1 : (pinchedHalf hδ 0 (K s p)).2 < 0 ↔ (pinchedHalf hδ 0 p).2 < 0 := by
        rw [hlow s p hp]
        exact (side_iff hF hF0 hslab s _).1
      have h2 : ∀ q : SpaceTime, (pinchedHalf hδ 0 q).2 < 0 ↔ q.2 < 0 := fun q => by
        have := (pinchedTime hδ 0).lt_iff_lt (x := q.2) (y := 0)
        rwa [h00] at this
      rw [h2, h2] at h1
      rw [mem_Icc, mem_Icc, ← not_lt, ← not_lt (a := p.2), h1]
      exact and_congr_right fun _ => iff_of_true (by linarith) (by linarith)
    · have hp' : 1 / 2 < (K s p).2 := not_le.1 (mt (hK.le_iff s p).1 (not_le.2 hp))
      have h1 : (pinchedHalf hδ 1 (K s p)).2 ≤ 1 ↔ (pinchedHalf hδ 1 p).2 ≤ 1 := by
        rw [hupp s p hp.le]
        exact (side_iff hF' hF0' hslab' s _).2
      have h2 : ∀ q : SpaceTime, (pinchedHalf hδ 1 q).2 ≤ 1 ↔ q.2 ≤ 1 := fun q => by
        have := (pinchedTime hδ 1).le_iff_le (x := q.2) (y := 1)
        rwa [h11] at this
      rw [h2, h2] at h1
      rw [mem_Icc, mem_Icc, h1]
      exact and_congr_left fun _ => iff_of_true (by linarith) (by linarith)
  have hK0 : K 0 = Equiv.refl SpaceTime := Equiv.ext fun p => by
    rcases le_or_gt p.2 (1 / 2) with hp | hp
    · exact hinj 0 (by rw [hlow 0 p hp, hF0]; rfl)
    · exact hinj 1 (by rw [hupp 0 p hp.le, hF0']; rfl)
  obtain ⟨W, hW⟩ : ∃ W, W = U.map (K 1) (contDiff_apply_one hK.contDiff)
    (contDiff_symm_apply_one hK.contDiff_symm) (hKends 1) (hKslab 1) := ⟨_, rfl⟩
  have hWc : K 1 '' U.carrier = W.carrier := by rw [hW]; rfl
  have hWp : ∀ p u v, U.IsPositiveFrame p u v →
      W.IsPositiveFrame (K 1 p) (fderiv ℝ (K 1) p u) (fderiv ℝ (K 1) p v) := fun p u v hp => by
    rw [hW]
    exact U.isPositiveFrame_map_apply _ _ _ _ hp
  have hWm := isSliceAt_of_isSeamFamily hK hWc hWp hmid
  have he := contDiff_apply_one hK.contDiff
  have he' := contDiff_symm_apply_one hK.contDiff_symm
  refine ⟨W, (pinchedTime hδ 0).symm, (pinchedTime hδ 1).symm,
    hW ▸ U.isIsotopicRelBoundary_map K hK.contDiff hK.contDiff_symm hK0 hKends hKslab,
    agreesAlong_pinchedTime hδ (.inl rfl) he he' (contDiff_apply_one hF)
      (contDiff_symm_apply_one hG) hWc hWp himg hpos (J := Iic (1 / 2))
      (fun t ht hne => Iic_mem_nhds (ht.lt_of_ne hne)) (hK.le_iff 1) (hK.eq_seam_iff 1)
      (fun t ht => ?_) (hlow 1) (fun p hp => ?_) (fun p u v hp hne hS => ?_) hWm
      (by rw [sub_zero]; exact T.slice_one),
    agreesAlong_pinchedTime hδ (.inr rfl) he he' (contDiff_apply_one hF')
      (contDiff_symm_apply_one hG') hWc hWp himg' hpos' (J := Ici (1 / 2))
      (fun t ht hne => Ici_mem_nhds (lt_of_le_of_ne ht hne.symm)) (fun p => ?_) (hK.eq_seam_iff 1)
      (fun t ht => ?_) (hupp 1) (fun p hp => ?_) (fun p u v hp hne hS => ?_) hWm
      (by rw [sub_self]; exact T'.slice_zero),
    ?_, ?_, ?_, ?_⟩
  · exact ((pinchedTime hδ 0).symm_apply_le).2 (ht.2.trans_eq h0m.symm)
  · have hs : pinchedTime hδ 0 p.2 ≤ 1 := ((pinchedTime hδ 0).monotone hp).trans_eq h0m
    refine Iff.trans ?_ (mem_lower_iff hU p.1 hs)
    rw [← mem_pinch_iff hδ hprod p.1 p.2, pinchedTime_apply, sub_zero,
      mul_div_cancel_left₀ _ two_ne_zero]
  · refine isPositiveFrame_of_pinch hδ hprod hne ?_
    have := hU.2.1 _ _ _ hS
    have e : (pinchedHalf hδ 0 p).2 / 2 = 1 / 2 + pinch δ (p.2 - 1 / 2) := by
      show (2 * (1 / 2 + pinch δ (p.2 - 1 / 2)) - 0) / 2 = _
      ring
    simp only [e, fderiv_pinchedHalf, mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
    exact this
  · exact not_lt.symm.trans ((not_congr (hK.lt_iff 1 p)).trans not_lt)
  · exact ((pinchedTime hδ 1).le_symm_apply).2 (h1m.trans_le ht.1)
  · have hs : 0 ≤ pinchedTime hδ 1 p.2 := h1m.ge.trans ((pinchedTime hδ 1).monotone hp)
    refine Iff.trans ?_ (mem_upper_iff hU p.1 hs)
    rw [← mem_pinch_iff hδ hprod p.1 p.2, pinchedTime_apply, add_sub_cancel,
      mul_div_cancel_left₀ _ two_ne_zero]
  · refine isPositiveFrame_of_pinch hδ hprod hne ?_
    have := hU.2.2 _ _ _ hS
    have e : (1 + (pinchedHalf hδ 1 p).2) / 2 = 1 / 2 + pinch δ (p.2 - 1 / 2) := by
      show (1 + (2 * (1 / 2 + pinch δ (p.2 - 1 / 2)) - 1)) / 2 = _
      ring
    simp only [e, fderiv_pinchedHalf, mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
    exact this
  · exact (OrderIso.symm_apply_eq _).2 h00.symm
  · exact (OrderIso.symm_apply_eq _).2 h0m.symm
  · exact (OrderIso.symm_apply_eq _).2 h1m.symm
  · exact (OrderIso.symm_apply_eq _).2 h11.symm

end Published3.Links
