import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Moving one component of a link, also inside a window of parameters

One component of a link that moves through embedded curves clear of the others is carried along by
an ambient isotopy. In particular, if one component moves inside a window of parameters through
embedded arcs that stand still near the ends of the window and stay clear of the rest of the link,
an ambient isotopy carries the link onto the moved one, parameter by parameter.

## Main results

* `Canon.Link.exists_ambientIsotopy_component`
* `Canon.Link.exists_ambientIsotopy_window`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The curve `f` of period one with the arc `g` in place of its part over `[r, r + w]`. -/
def windowCurve (r w : ℝ) (g f : ℝ → E3) (t : ℝ) : E3 :=
  if Int.fract (t - r) ≤ w then g (Int.fract (t - r)) else f t

variable {r w δ : ℝ} {f : ℝ → E3}

/-- A periodic curve at the reduced parameter. -/
lemma apply_add_fract (hf : Periodic f 1) (t : ℝ) : f (r + Int.fract (t - r)) = f t := by
  rw [Int.fract, show r + (t - r - (⌊t - r⌋ : ℝ)) = t - (⌊t - r⌋ : ℤ) * 1 by ring,
    hf.sub_int_mul_eq]

lemma periodic_windowCurve (g : ℝ → E3) (hf : Periodic f 1) : Periodic (windowCurve r w g f) 1 :=
  fun t => by
    rw [windowCurve, windowCurve, show t + 1 - r = t - r + 1 by ring, Int.fract_add_one, hf]

variable {G : ℝ → ℝ → E3}

/-- Near a parameter the moved curve is the old one or a translate of the arc. -/
lemma windowCurve_eventually (hw : 0 < w) (hw' : w < 1) (hδ : 0 < δ) (hf : Periodic f 1)
    (hgerm : ∀ s, ∀ u ∈ Icc 0 w, u ≤ δ ∨ w - δ ≤ u → G s u = f (r + u)) (s₀ t₀ : ℝ) :
    ((fun q : ℝ × ℝ => windowCurve r w (G q.1) f q.2) =ᶠ[𝓝 (s₀, t₀)] fun q => f q.2) ∨
    (Int.fract (t₀ - r) ∈ Ioo 0 w ∧
      (fun q : ℝ × ℝ => windowCurve r w (G q.1) f q.2) =ᶠ[𝓝 (s₀, t₀)]
        fun q => G q.1 (q.2 - r - ⌊t₀ - r⌋)) := by
  set τ := Int.fract (t₀ - r) with hτ
  have hs : ∀ {p : ℝ → Prop}, (∀ᶠ t in 𝓝 t₀, p t) → ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, t₀), p q.2 :=
    fun h => (continuous_snd.tendsto (s₀, t₀)).eventually h
  by_cases h : 0 < τ ∧ τ < w
  · refine .inr ⟨h, ?_⟩
    filter_upwards [hs (Ioo_mem_nhds (show r + ⌊t₀ - r⌋ < t₀ by rw [hτ, Int.fract] at h; linarith)
      (show t₀ < r + ⌊t₀ - r⌋ + w by rw [hτ, Int.fract] at h; linarith))] with q hq
    have e : Int.fract (q.2 - r) = q.2 - r - ⌊t₀ - r⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith [hq.1], by linarith [hq.2], ⌊t₀ - r⌋, by ring⟩
    rw [windowCurve, e, if_pos (by linarith [hq.2])]
  · refine .inl ?_
    have hd : ∀ᶠ t in 𝓝 t₀, Int.fract (t - r) ≤ δ ∨ w - δ ≤ Int.fract (t - r) := by
      rw [not_and_or, not_lt, not_lt] at h
      have h0 := Int.fract_nonneg (t₀ - r)
      have h1 := Int.fract_lt_one (t₀ - r)
      rcases h with h | h
      · have e : (⌊t₀ - r⌋ : ℝ) = t₀ - r := by
          rw [Int.fract] at h0
          rw [hτ, Int.fract] at h
          linarith
        set c := min δ (1 - w)
        have hc : 0 < c := lt_min hδ (by linarith)
        filter_upwards [Ioo_mem_nhds (show t₀ - c < t₀ by linarith)
          (show t₀ < t₀ + c by linarith)] with t ht
        have c1 : c ≤ δ := min_le_left _ _
        have c2 : c ≤ 1 - w := min_le_right _ _
        rcases le_or_gt t₀ t with h' | h'
        · left
          rw [(Int.fract_eq_iff.2 ⟨by linarith, by linarith [ht.2], ⌊t₀ - r⌋, by rw [e]; ring⟩ :
            Int.fract (t - r) = t - t₀)]
          linarith [ht.2]
        · right
          rw [(Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith, ⌊t₀ - r⌋ - 1,
            by push_cast; rw [e]; ring⟩ : Int.fract (t - r) = t - t₀ + 1)]
          linarith [ht.1]
      · set c := min δ (min τ (1 - τ))
        have hc : 0 < c := lt_min hδ (lt_min (hw.trans_le h) (by linarith))
        filter_upwards [Ioo_mem_nhds (show t₀ - c < t₀ by linarith)
          (show t₀ < t₀ + c by linarith)] with t ht
        have c1 : c ≤ δ := min_le_left _ _
        have c2 : c ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
        have c3 : c ≤ 1 - τ := (min_le_right _ _).trans (min_le_right _ _)
        right
        rw [(Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2], ⌊t₀ - r⌋,
          by rw [hτ, Int.fract]; ring⟩ : Int.fract (t - r) = t - t₀ + τ)]
        linarith [ht.1]
    filter_upwards [hs hd] with q hq
    rw [windowCurve]
    split_ifs with hle
    · rw [hgerm _ _ ⟨Int.fract_nonneg _, hle⟩ hq, apply_add_fract hf]
    · rfl

lemma contDiff_windowCurve (hw : 0 < w) (hw' : w < 1) (hδ : 0 < δ) (hfs : ContDiff ℝ ∞ f)
    (hf : Periodic f 1) (hG : ContDiff ℝ ∞ (uncurry G))
    (hgerm : ∀ s, ∀ u ∈ Icc 0 w, u ≤ δ ∨ w - δ ≤ u → G s u = f (r + u)) :
    ContDiff ℝ ∞ (uncurry fun s => windowCurve r w (G s) f) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s₀, t₀⟩ => ?_
  rcases windowCurve_eventually hw hw' hδ hf hgerm s₀ t₀ with h | ⟨-, h⟩
  · exact (hfs.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq h
  · exact (hG.comp (contDiff_fst.prodMk
      ((contDiff_snd.sub contDiff_const).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq h

namespace Link

/-- **Moving one component**: if the component `k` moves through embedded curves `C s` that avoid
the rest of the link, an ambient isotopy carries the link onto one with the last curve in its
place. -/
theorem exists_ambientIsotopy_component (L : Link) (k : Fin L.numComponents) {C : ℝ → ℝ → E3}
    (hC : ContDiff ℝ ∞ (uncurry C)) (hper : ∀ s, Periodic (C s) 1)
    (hderiv : ∀ s t, deriv (C s) t ≠ 0)
    (hinj : ∀ s x y, C s x = C s y → ∃ n : ℤ, y = x + n)
    (hrest : ∀ s x i, i ≠ k → ∀ y, C s x ≠ L.curve i y) (h0 : C 0 = L.curve k) :
    ∃ (L' : Link) (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → L'.curve (e i) = L.curve i) ∧ L'.curve (e k) = C 1 ∧
      ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) t := by
  classical
  set H : Fin L.numComponents → ℝ → ℝ → E3 := fun i s => if i = k then C s else L.curve i with hH
  have hk : ∀ s, H k s = C s := fun s => if_pos rfl
  have hi : ∀ i, i ≠ k → ∀ s, H i s = L.curve i := fun i h s => if_neg h
  have hsm : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := fun i => by
    rcases eq_or_ne i k with rfl | h
    · rw [funext hk]; exact hC
    · rw [funext (hi i h)]; exact (L.smooth i).comp contDiff_snd
  have hfam : ∀ s, ∃ (M : Link) (ε : Fin L.numComponents ≃ Fin M.numComponents),
      ∀ i, M.curve (ε i) = H i s := fun s => by
    refine ⟨⟨L.numComponents, fun i => H i s,
      fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id), fun i => ?_, fun i t => ?_,
      fun i j x y hxy => ?_⟩, Equiv.refl _, fun i => rfl⟩
    · rcases eq_or_ne i k with rfl | h
      · rw [hk]; exact hper s
      · rw [hi i h]; exact L.periodic i
    · rcases eq_or_ne i k with rfl | h
      · rw [hk]; exact hderiv s t
      · rw [hi i h]; exact L.deriv_ne_zero i t
    · rcases eq_or_ne i k with rfl | hik <;> rcases eq_or_ne j i with hj | hj
      · subst hj
        rw [hk] at hxy
        exact ⟨rfl, hinj s x y hxy⟩
      · rw [hk, hi j hj s] at hxy
        exact absurd hxy (hrest s x j hj y)
      · subst hj
        rw [hi _ hik s] at hxy
        exact L.eq_imp _ _ x y hxy
      · rw [hi i hik s] at hxy
        rcases eq_or_ne j k with rfl | hjk
        · rw [hk] at hxy
          exact absurd hxy.symm (hrest s y i hik x)
        · rw [hi j hjk s] at hxy
          exact L.eq_imp _ _ x y hxy
  obtain ⟨L', e, he⟩ := hfam 1
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_family hsm (a := 0) (b := 1) fun s _ => hfam s
  refine ⟨L', e, ψ, fun i h => (he i).trans (hi i h 1), (he k).trans (hk 1), fun i t => ?_⟩
  have e0 : H i 0 = L.curve i := by
    rcases eq_or_ne i k with rfl | h
    exacts [(hk 0).trans h0, hi i h 0]
  rw [← e0, hψ, he]

/-- **Moving inside a window**: if the component `k` moves inside the window `[r, r + w]` through
embedded arcs `G s` that stand still near its ends and avoid the rest of the link, an ambient
isotopy carries the link onto one with the last arc in the window. -/
theorem exists_ambientIsotopy_window (L : Link) (k : Fin L.numComponents) (hw : 0 < w)
    (hw' : w < 1) (hδ : 0 < δ) (hG : ContDiff ℝ ∞ (uncurry G))
    (hgerm : ∀ s, ∀ u ∈ Icc 0 w, u ≤ δ ∨ w - δ ≤ u → G s u = L.curve k (r + u))
    (h0 : ∀ u ∈ Icc 0 w, G 0 u = L.curve k (r + u))
    (hderiv : ∀ s, ∀ u ∈ Ioo 0 w, deriv (G s) u ≠ 0)
    (hinj : ∀ s, InjOn (G s) (Icc 0 w))
    (hself : ∀ s, ∀ u ∈ Icc 0 w, ∀ v ∈ Ioo w 1, G s u ≠ L.curve k (r + v))
    (hrest : ∀ s, ∀ u ∈ Icc 0 w, ∀ i, i ≠ k → ∀ t, G s u ≠ L.curve i t) :
    ∃ (L' : Link) (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy),
      (∀ i, i ≠ k → L'.curve (e i) = L.curve i) ∧
      L'.curve (e k) = windowCurve r w (G 1) (L.curve k) ∧
      ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) t := by
  have hmem : ∀ s t,
      (∃ u ∈ Icc 0 w, windowCurve r w (G s) (L.curve k) t = G s u ∧ u = Int.fract (t - r)) ∨
      (Int.fract (t - r) ∈ Ioo w 1 ∧
        windowCurve r w (G s) (L.curve k) t = L.curve k (r + Int.fract (t - r))) := fun s t => by
    rw [windowCurve]
    split_ifs with hle
    · exact .inl ⟨_, ⟨Int.fract_nonneg _, hle⟩, rfl, rfl⟩
    · exact .inr ⟨⟨not_le.1 hle, Int.fract_lt_one _⟩, (apply_add_fract (L.periodic k) t).symm⟩
  have hshift : ∀ {x y : ℝ}, Int.fract (x - r) = Int.fract (y - r) → ∃ n : ℤ, y = x + n :=
    fun {x y} h => ⟨⌊y - r⌋ - ⌊x - r⌋, by rw [Int.fract, Int.fract] at h; push_cast; linarith⟩
  refine exists_ambientIsotopy_component L k
    (contDiff_windowCurve hw hw' hδ (L.smooth k) (L.periodic k) hG hgerm)
    (fun s => periodic_windowCurve _ (L.periodic k)) (fun s t => ?_) (fun s x y hxy => ?_)
    (fun s x i hi y hxy => ?_) (funext fun t => ?_)
  · rcases windowCurve_eventually hw hw' hδ (L.periodic k) hgerm s t with he | ⟨hτ, he⟩
    · have he' : windowCurve r w (G s) (L.curve k) =ᶠ[𝓝 t] L.curve k :=
        ((continuous_const (y := s)).prodMk continuous_id).tendsto t |>.eventually he
      rw [he'.deriv_eq]
      exact L.deriv_ne_zero k t
    · have he' : windowCurve r w (G s) (L.curve k) =ᶠ[𝓝 t]
          fun x => G s (x - r - (⌊t - r⌋ : ℝ)) :=
        ((continuous_const (y := s)).prodMk continuous_id).tendsto t |>.eventually he
      rw [he'.deriv_eq,
        show (fun x => G s (x - r - (⌊t - r⌋ : ℝ))) =
          fun x => G s (x - (r + (⌊t - r⌋ : ℝ))) from funext fun x => by rw [sub_sub],
        deriv_comp_sub_const, ← sub_sub]
      exact hderiv s _ hτ
  · rcases hmem s x with ⟨u, hu, ex, eu⟩ | ⟨hu, ex⟩ <;>
      rcases hmem s y with ⟨v, hv, ey, ev⟩ | ⟨hv, ey⟩ <;> rw [ex, ey] at hxy
    · exact hshift (eu ▸ ev ▸ hinj s hu hv hxy)
    · exact absurd hxy (hself s u hu _ hv)
    · exact absurd hxy.symm (hself s v hv _ hu)
    · rw [apply_add_fract (L.periodic _), apply_add_fract (L.periodic _)] at hxy
      exact (L.eq_imp _ _ x y hxy).2
  · rcases hmem s x with ⟨u, hu, ex, -⟩ | ⟨-, ex⟩ <;> rw [ex] at hxy
    · exact hrest s u hu i hi y hxy
    · exact hi (L.eq_imp _ _ _ _ hxy).1.symm
  · rcases hmem 0 t with ⟨u, hu, e, eu⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [h0 u hu, eu]; exact apply_add_fract (L.periodic k) t
    · exact apply_add_fract (L.periodic k) t

end Link

end Canon

end
