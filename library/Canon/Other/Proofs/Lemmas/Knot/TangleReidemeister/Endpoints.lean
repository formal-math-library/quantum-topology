import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GenericTimes
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.ImageEq
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From an isotopy of tangles to a motion

An isotopy fixed outside the slab may move points arbitrarily close to the faces, while the arcs
of a motion stand still near their ends. The slab is pushed vertically into a narrower one: this
changes each diagram by an isotopy of the plane, and the pushed isotopy fixes a neighbourhood of
the faces.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon

/-- A change of height: the first two coordinates are kept, the third is changed by `f`. -/
def mapHeight (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, f (x 2)]

section mapHeight

variable {f g : ℝ → ℝ} (x : EuclideanSpace ℝ (Fin 3))

@[simp] lemma mapHeight_zero : mapHeight f x 0 = x 0 := by simp [mapHeight]

@[simp] lemma mapHeight_one : mapHeight f x 1 = x 1 := by simp [mapHeight]

@[simp] lemma mapHeight_two : mapHeight f x 2 = f (x 2) := by simp [mapHeight]

lemma mapHeight_mapHeight : mapHeight f (mapHeight g x) = mapHeight (f ∘ g) x := by
  simp [mapHeight]

lemma mapHeight_eq_self (h : f (x 2) = x 2) : mapHeight f x = x := by
  ext k
  fin_cases k <;> simp [h]

lemma contDiff_mapHeight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → ℝ → ℝ}
    {γ : X → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ (uncurry φ)) (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun p => mapHeight (φ p) (γ p) := by
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hγ
  · simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hγ
  · simpa [Function.comp_def, Function.uncurry] using hφ.comp (contDiff_id.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hγ))

lemma contDiff_mapHeight_const (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mapHeight f) :=
  contDiff_mapHeight (φ := fun _ : EuclideanSpace ℝ (Fin 3) => f)
    (hf.comp contDiff_snd) contDiff_id

lemma mapHeight_bijective (hf : Bijective f) : Bijective (mapHeight f) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have := fun k => congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v k) h
    ext k
    fin_cases k
    · simpa using this 0
    · simpa using this 1
    · exact hf.1 (by simpa using this 2)
  · obtain ⟨z, hz⟩ := hf.2 (y 2)
    exact ⟨mapHeight (fun _ => z) y, by rw [mapHeight_mapHeight, mapHeight_eq_self]; simpa⟩

/-- The projected velocity of a curve after a change of height. -/
lemma frontProjection_deriv_mapHeight (hf : ContDiff ℝ ∞ f) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) : frontProjection (deriv (fun u => mapHeight f (γ u)) t) =
      (deriv γ t 0, deriv f (γ t 2) * deriv γ t 2) := by
  have hd := (((contDiff_mapHeight_const hf).comp hγ).differentiable (by simp) t).hasDerivAt
  have hk : ∀ k : Fin 3, HasDerivAt (fun u => γ u k) (deriv γ t k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt
  have h := frontProjection.hasFDerivAt.comp_hasDerivAt t hd
  refine h.unique ?_
  simpa [Function.comp_def, frontProjection_apply] using
    (hk 0).prodMk (((hf.differentiable (by simp) _).hasDerivAt).comp t (hk 2))

end mapHeight

namespace Tangle

variable {n m : ℕ} {T T' : Tangle n m}

/-- New curves from a change of space that keeps the slab and the vertical lines near its
faces. -/
theorem Admits.comp {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.Admits γ)
    {Ψ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΦ : ContDiff ℝ ∞ Φ) (hinv : LeftInverse Φ Ψ)
    (hslab : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∈ Ioo (0 : ℝ) 1 → Ψ x 2 ∈ Ioo (0 : ℝ) 1)
    (hend : ∀ p : Fin n ⊕ Fin m, Ψ (tangleBoundaryPoint p) = tangleBoundaryPoint p)
    {η : ℝ} (hη : 0 < η)
    (hline : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∉ Icc η (1 - η) → Ψ x 0 = x 0 ∧ Ψ x 1 = x 1) :
    T.Admits fun c t => Ψ (γ c t) where
  contDiff c := hΨ.comp (h.contDiff c)
  periodic i t := congrArg Ψ (h.periodic i t)
  deriv_ne_zero c t ht h0 := by
    refine h.deriv_ne_zero c t ht ?_
    have h1 := ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hΨ.comp (h.contDiff c)).differentiable (by simp) t).hasDerivAt).deriv
    rwa [show deriv (Ψ ∘ γ c) t = 0 from h0, map_zero,
      show Φ ∘ Ψ ∘ γ c = γ c from funext fun u => hinv _] at h1
  eq_imp c d s hs t ht he := h.eq_imp c d s hs t ht (hinv.injective he)
  arc_mem_slab i t ht := hslab _ (h.arc_mem_slab i t ht)
  circle_mem_slab i t := hslab _ (h.circle_mem_slab i t)
  arc_endpoint i b := by rw [h.arc_endpoint i b, hend]
  vertical i b := by
    obtain ⟨ε, hε, H⟩ := h.vertical i b
    have hz : Continuous fun t => γ (.inl i) t 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (h.contDiff _).continuous
    have hout : γ (.inl i) ((b : ℕ) : ℝ) 2 ∈ (Icc η (1 - η))ᶜ := by
      rw [h.arc_endpoint i b]
      rcases T.endpoint (i, b) with a | a <;> simp [tangleBoundaryPoint] <;> intro <;> linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hz.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hout))
    refine ⟨min ε δ, lt_min hε hδ, fun t ht hd => ?_⟩
    obtain ⟨h0, h1⟩ := hline _ (hball (y := t)
      (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _)))
    obtain ⟨k0, k1⟩ := hline _ hout
    obtain ⟨e0, e1⟩ := H t ht (hd.trans_le (min_le_left _ _))
    exact ⟨h0.trans (e0.trans k0.symm), h1.trans (e1.trans k1.symm)⟩

/-- The points of a tangle with new curves. -/
lemma image_withCurves {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.Admits γ) :
    (T.withCurves γ h).image = ⋃ c, γ c '' Icc (0 : ℝ) 1 := by
  rw [image_eq_iUnion_Icc]
  exact iUnion_congr fun c => congrArg (· '' Icc (0 : ℝ) 1) (curve_withCurves h c)

/-- A change of height with positive derivative keeps generic projections. -/
theorem IsGenericOff.mapHeight {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : T.IsGenericOff γ fun _ => ∅)
    (hγ : ∀ c, ContDiff ℝ ∞ (γ c)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, 0 < deriv f z) :
    T.IsGenericOff (fun c t => Canon.mapHeight f (γ c t)) fun _ => ∅ := by
  have hd := fun c => frontProjection_deriv_mapHeight hf (hγ c)
  have hm : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, frontProjection (Canon.mapHeight f x) =
      frontProjection (Canon.mapHeight f y) → frontProjection x = frontProjection y := by
    intro x y he
    simp only [frontProjection_apply, mapHeight_zero, mapHeight_two, Prod.mk.injEq] at he ⊢
    exact ⟨he.1, (strictMono_of_deriv_pos hpos).injective he.2⟩
  have hcon : ∀ {x y : EuclideanSpace ℝ (Fin 3)},
      x = y → Canon.mapHeight f x = Canon.mapHeight f y :=
    fun e => congrArg _ e
  refine ⟨fun c t ht hn h0 => h.immersed c t ht hn ?_, fun p q hp hq hn he hne => ?_,
    fun p q r hp hq hr hn h₁ h₂ => ?_⟩
  · rw [hd, Prod.ext_iff] at h0
    rw [frontProjection_apply]
    exact Prod.ext h0.1 ((mul_eq_zero.1 h0.2).resolve_left (hpos _).ne')
  · have hz : γ p.1 p.2 2 = γ q.1 q.2 2 := congrArg Prod.snd (hm he)
    have := h.transverse p q hp hq hn (hm he) fun e => hne (hcon e)
    refine fun h0 => this ?_
    simp only [Link.planeCross, hd, frontProjection_apply, hz] at h0 ⊢
    exact mul_left_cancel₀ (hpos (γ q.1 q.2 2)).ne' (by linear_combination h0)
  · exact (h.double p q r hp hq hr hn (hm h₁) (hm h₂)).imp hcon fun e => e.imp hcon hcon

/-- Near the faces of the slab a tangle consists of vertical segments at its ends. -/
theorem eventually_mem_image_iff (T : Tangle n m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∉ Icc ε (1 - ε) →
      (x ∈ T.image ↔ x 2 ∈ Icc (0 : ℝ) 1 ∧ ∃ p : Fin n ⊕ Fin m,
        x 0 = tangleBoundaryPoint p 0 ∧ x 1 = tangleBoundaryPoint p 1 ∧
          |x 2 - tangleBoundaryPoint p 2| < ε) := by
  have hz : ∀ c, Continuous fun t => T.curve c t 2 := fun c =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (T.contDiff_curve c).continuous
  have hP : ∀ p : Fin n ⊕ Fin m, tangleBoundaryPoint p 2 = 0 ∨ tangleBoundaryPoint p 2 = 1 := by
    rintro (a | a) <;> simp [tangleBoundaryPoint]
  -- the ends have vertical neighbourhoods
  choose e he hve using T.vertical_near_endpoint
  have hnear : ∀ i (b : Fin 2), ∃ δ > (0 : ℝ), ∀ t, |t - ((b : ℕ) : ℝ)| < δ →
      |T.arc i t 2 - tangleBoundaryPoint (T.endpoint (i, b)) 2| < 1 / 4 := fun i b => by
    rw [← T.arc_endpoint i b]
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hz (.inl i)).continuousAt (1 / 4) (by norm_num)
    exact ⟨δ, hδ, fun t ht => h (x := t) ht⟩
  choose d hd hd' using hnear
  obtain ⟨κ, hκpos, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 2 ∧ ∀ i (b : Fin 2), κ < e i b ∧ κ < d i b := by
    have h : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ < 1 / 2 ∧ ∀ i b, κ < e i b ∧ κ < d i b :=
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_all.2 fun i =>
        eventually_all.2 fun b => (eventually_lt_nhds (he i b)).and
          (eventually_lt_nhds (hd i b)))).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h).exists
  let K : T.Component → Set ℝ := Sum.elim (fun _ => Icc κ (1 - κ)) fun _ => Icc 0 1
  have hK : ∀ c, ∀ t ∈ K c, T.curve c t 2 ∈ Ioo (0 : ℝ) 1 := by
    rintro (i | i) t ht
    · exact T.arc_mem_slab i t ⟨lt_of_lt_of_le hκpos ht.1, by linarith [ht.2]⟩
    · exact T.circle_mem_slab i t
  have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ∀ t ∈ K c, ε < T.curve c t 2 ∧ T.curve c t 2 < 1 - ε := by
    refine eventually_all.2 fun c => eventually_forall_of_prod_nhdsWithin
      (show IsCompact (K c) by cases c <;> exact isCompact_Icc) fun t ht => ?_
    refine Eventually.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact ((continuous_fst.continuousAt).eventually_lt ((hz c).comp continuous_snd).continuousAt
      (hK c t ht).1).and (((hz c).comp continuous_snd).continuousAt.eventually_lt
        (continuous_const.sub continuous_fst).continuousAt
        (show T.curve c t 2 < 1 - (0 : ℝ) by simpa using (hK c t ht).2))
  -- the vertical piece at an end covers a segment
  have hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : Fin n ⊕ Fin m, ∀ z ∈ Icc (0 : ℝ) 1,
      |z - tangleBoundaryPoint p 2| < ε → ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 3,
        T.curve c t k = if k = 2 then z else tangleBoundaryPoint p k := by
    refine eventually_all.2 fun p => ?_
    obtain ⟨⟨i, b⟩, rfl⟩ := T.endpoint.surjective p
    obtain ⟨t₁, ht₁, ht₁e, hseg⟩ : ∃ t₁ ∈ Ioo (0 : ℝ) 1, |t₁ - ((b : ℕ) : ℝ)| < e i b ∧
        uIcc ((b : ℕ) : ℝ) t₁ ⊆ Icc (0 : ℝ) 1 := by
      have := (hκ.2 i b).1
      fin_cases b
      · exact ⟨κ, ⟨hκpos, by linarith [hκ.1]⟩, by simpa [abs_of_pos hκpos] using this,
          uIcc_subset_Icc (by simp) ⟨hκpos.le, by linarith [hκ.1]⟩⟩
      · exact ⟨1 - κ, ⟨by linarith [hκ.1], by linarith⟩,
          by simpa [abs_of_pos hκpos] using this,
          uIcc_subset_Icc (by simp) ⟨by linarith [hκ.1], by linarith⟩⟩
    have hp : T.arc i ((b : ℕ) : ℝ) = tangleBoundaryPoint (T.endpoint (i, b)) := T.arc_endpoint i b
    have hin := T.arc_mem_slab i t₁ ht₁
    have hne : 0 < |T.arc i t₁ 2 - tangleBoundaryPoint (T.endpoint (i, b)) 2| := by
      rcases hP (T.endpoint (i, b)) with h | h <;> rw [h, abs_pos, sub_ne_zero]
      exacts [hin.1.ne', hin.2.ne]
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hne)] with ε hε z hzI hzd
    have hmem : z ∈ uIcc (tangleBoundaryPoint (T.endpoint (i, b)) 2) (T.arc i t₁ 2) := by
      rcases hP (T.endpoint (i, b)) with h | h <;> rw [h] at hzd hε ⊢
      · rw [uIcc_of_le hin.1.le]
        rw [sub_zero, abs_of_nonneg hzI.1] at hzd
        rw [sub_zero, abs_of_pos hin.1] at hε
        exact ⟨hzI.1, (hzd.trans hε).le⟩
      · rw [uIcc_of_ge hin.2.le]
        rw [abs_of_nonpos (by linarith [hzI.2])] at hzd
        rw [abs_of_neg (by linarith [hin.2])] at hε
        exact ⟨by linarith, hzI.2⟩
    rw [← hp] at hmem
    obtain ⟨t, ht, htz⟩ :=
      intermediate_value_uIcc (f := fun t => T.arc i t 2) (hz (.inl i)).continuousOn hmem
    have htI := hseg ht
    obtain ⟨e0, e1⟩ := hve i b t htI (lt_of_le_of_lt (abs_sub_left_of_mem_uIcc ht) ht₁e)
    refine ⟨.inl i, t, htI, fun k => ?_⟩
    show T.arc i t k = _
    fin_cases k
    · simpa [hp] using e0
    · simpa [hp] using e1
    · simpa using htz
  have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 4 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [hA, hB, hhalf] with ε hA hB hhalf x hx
  rw [image_eq_iUnion_Icc]
  refine ⟨fun hm => ?_, fun ⟨hxI, p, h0, h1, h2⟩ => ?_⟩
  · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hm
    have hnK : t ∉ K c := fun h => hx ⟨(hA c t h).1.le, (hA c t h).2.le⟩
    rcases c with i | i
    swap
    · exact absurd ht hnK
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| < κ := by
      by_cases h : t < κ
      · exact ⟨0, by simpa [abs_of_nonneg ht.1] using h⟩
      · refine ⟨1, ?_⟩
        have : ¬ t ≤ 1 - κ := fun h' => hnK ⟨not_lt.1 h, h'⟩
        simp only [Fin.val_one, Nat.cast_one]
        rw [abs_lt]
        constructor <;> linarith [ht.2]
    have htI : T.arc i t 2 ∈ Icc (0 : ℝ) 1 := by
      rcases ht.1.eq_or_lt with rfl | h
      · have := T.arc_endpoint i 0
        simp only [Fin.val_zero, Nat.cast_zero] at this
        rw [this]
        rcases hP (T.endpoint (i, 0)) with h | h <;> simp [h]
      rcases ht.2.eq_or_lt with rfl | h'
      · have := T.arc_endpoint i 1
        simp only [Fin.val_one, Nat.cast_one] at this
        rw [this]
        rcases hP (T.endpoint (i, 1)) with h | h <;> simp [h]
      exact Ioo_subset_Icc_self (T.arc_mem_slab i t ⟨h, h'⟩)
    obtain ⟨e0, e1⟩ := hve i b t ht (hb.trans (hκ.2 i b).1)
    rw [T.arc_endpoint i b] at e0 e1
    refine ⟨htI, T.endpoint (i, b), e0, e1, ?_⟩
    have hq := abs_lt.1 (hd' i b t (hb.trans (hκ.2 i b).2))
    change T.arc i t 2 ∉ Icc ε (1 - ε) at hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    show |T.arc i t 2 - _| < ε
    rw [abs_lt]
    rcases hP (T.endpoint (i, b)) with h | h <;> rw [h] at hq ⊢ <;> rcases hx with hx | hx <;>
      constructor <;> linarith [htI.1, htI.2]
  · obtain ⟨c, t, ht, hk⟩ := hB p (x 2) hxI h2
    refine mem_iUnion.2 ⟨c, t, ht, ?_⟩
    ext k
    rw [hk k]
    fin_cases k <;> simp [h0, h1]

/-- Near the faces, whether a point is on a tangle depends only on its horizontal position and on
the face, and is the same for all tangles. -/
theorem eventually_mem_image_congr (T T' : Tangle n m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ x y : EuclideanSpace ℝ (Fin 3), x 0 = y 0 → x 1 = y 1 →
        (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨ (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) →
        (x ∈ T.image ↔ y ∈ T.image)) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 3), x 0 = y 0 → x 1 = y 1 →
        (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨ (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) →
        (x ∈ T'.image ↔ y ∈ T'.image)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∉ Icc ε (1 - ε) → (x ∈ T.image ↔ x ∈ T'.image) := by
  filter_upwards [T.eventually_mem_image_iff, T'.eventually_mem_image_iff,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds]
    with ε hT hT' hε
  have key : ∀ x y : EuclideanSpace ℝ (Fin 3), x 0 = y 0 → x 1 = y 1 →
      (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨ (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) →
      ((x 2 ∈ Icc (0 : ℝ) 1 ∧ ∃ p : Fin n ⊕ Fin m, x 0 = tangleBoundaryPoint p 0 ∧
          x 1 = tangleBoundaryPoint p 1 ∧ |x 2 - tangleBoundaryPoint p 2| < ε) →
        (y 2 ∈ Icc (0 : ℝ) 1 ∧ ∃ p : Fin n ⊕ Fin m, y 0 = tangleBoundaryPoint p 0 ∧
          y 1 = tangleBoundaryPoint p 1 ∧ |y 2 - tangleBoundaryPoint p 2| < ε)) ∧
      x 2 ∉ Icc ε (1 - ε) := by
    intro x y h0 h1 hor
    refine ⟨?_, fun h => ?_⟩
    rintro ⟨-, p, e0, e1, hp⟩
    refine ⟨?_, p, h0 ▸ e0, h1 ▸ e1, ?_⟩
    · rcases hor with ⟨-, h⟩ | ⟨-, h⟩ <;> constructor <;> linarith [h.1, h.2]
    · rw [abs_lt] at hp ⊢
      rcases p with a | a <;> simp [tangleBoundaryPoint] at hp ⊢ <;>
        rcases hor with ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> linarith [h.1, h.2, h'.1, h'.2]
    · rcases hor with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith [h.1, h.2, h'.1, h'.2]
  have flip : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨
      (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) → (y 2 ∈ Ioo 0 ε ∧ x 2 ∈ Ioo 0 ε) ∨
      (y 2 ∈ Ioo (1 - ε) 1 ∧ x 2 ∈ Ioo (1 - ε) 1) := fun h => h.imp And.symm And.symm
  refine ⟨fun x y h0 h1 h => ?_, fun x y h0 h1 h => ?_, fun x hx => (hT x hx).trans (hT' x hx).symm⟩
  · obtain ⟨hxy, hx⟩ := key x y h0 h1 h
    obtain ⟨hyx, hy⟩ := key y x h0.symm h1.symm (flip h)
    exact (hT x hx).trans ((Iff.intro hxy hyx).trans (hT y hy).symm)
  · obtain ⟨hxy, hx⟩ := key x y h0 h1 h
    obtain ⟨hyx, hy⟩ := key y x h0.symm h1.symm (flip h)
    exact (hT' x hx).trans ((Iff.intro hxy hyx).trans (hT' y hy).symm)

end Tangle

/-- For small `η` an increasing diffeomorphism of the line that fixes the complement of the unit
interval agrees on `[ε, 1 - ε]` with the affine map onto `[η, 1 - η]`, and is joined linearly to
the identity through such diffeomorphisms. -/
theorem exists_slabSqueeze {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry g) ∧
      (∀ z, g 0 z = z) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (g s) z) ∧
      (∀ s z, z ∉ Ioo (0 : ℝ) 1 → g s z = z) ∧
      ∀ z ∈ Icc ε (1 - ε), g 1 z = η + (1 - 2 * η) * z := by
  set σ : ℝ → ℝ := Real.smoothTransition
  let w : ℝ → ℝ := fun z => (1 - 2 * z) * (σ (z / ε) * σ ((1 - z) / ε))
  have hwd : ContDiff ℝ ∞ w := (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
    ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
  have hw0 : ∀ z, z ∉ Ioo (0 : ℝ) 1 → w z = 0 := fun z hz => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · simp [w, σ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hz hε.le)]
    · simp [w, σ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - z ≤ 0) hε.le)]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hwd.continuous_deriv (by simp)).continuousOn
  have hwM : ∀ z, |deriv w z| ≤ |M| := fun z => by
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hM z hz).trans (le_abs_self M)
    · have he : w =ᶠ[𝓝 z] fun _ => (0 : ℝ) := eventually_of_mem
        (isClosed_Icc.isOpen_compl.mem_nhds hz) fun y hy =>
          hw0 y fun h => hy (Ioo_subset_Icc_self h)
      simp [he.deriv_eq]
  set η := 1 / (4 * (|M| + 1))
  have hη : 0 < η := by positivity
  have hηM : η * |M| < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  refine ⟨η, hη, one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg M]),
    fun s z => z + s * η * w z,
    contDiff_snd.add ((contDiff_fst.mul contDiff_const).mul (hwd.comp contDiff_snd)),
    fun z => by simp, fun s hs z => ?_, fun s z hz => by simp [hw0 z hz], fun z hz => ?_⟩
  · have h : HasDerivAt (fun z => z + s * η * w z) (1 + s * η * deriv w z) z :=
      (hasDerivAt_id z).add (((hwd.differentiable (by simp) z).hasDerivAt).const_mul (s * η))
    rw [h.deriv]
    have : |s * η * deriv w z| ≤ η * |M| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_pos hη]
      exact mul_le_mul (mul_le_of_le_one_left hη.le hs.2) (hwM z) (abs_nonneg _) hη.le
    linarith [neg_abs_le (s * η * deriv w z)]
  · simp only [w, σ, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 hz.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (show ε ≤ 1 - z by linarith [hz.2]))]
    ring

section fixed

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ z, 0 < deriv f z)
  (hout : ∀ z, z ∉ Ioo (0 : ℝ) 1 → f z = z)
include hf hpos hout

lemma bijective_of_fixed : Bijective f := by
  refine ⟨(strictMono_of_deriv_pos hpos).injective, fun y => ?_⟩
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · obtain ⟨z, -, hz⟩ := intermediate_value_Icc zero_le_one hf.continuous.continuousOn
      (show y ∈ Icc (f 0) (f 1) by
        rw [hout 0 (by simp), hout 1 (by simp)]; exact Ioo_subset_Icc_self hy)
    exact ⟨z, hz⟩
  · exact ⟨y, hout y hy⟩

omit hf in
lemma mem_Ioo_iff_of_fixed (z : ℝ) : f z ∈ Ioo (0 : ℝ) 1 ↔ z ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    exact hn (hout z hn ▸ h)
  · have hm := strictMono_of_deriv_pos hpos
    exact ⟨(hout 0 (by simp)).symm ▸ hm h.1, (hout 1 (by simp)).symm ▸ hm h.2⟩

lemma Tangle.admits_mapHeight {n m : ℕ} (R : Tangle n m) :
    R.Admits fun c t => mapHeight f (R.curve c t) := by
  obtain ⟨φ, hφ, hinv⟩ : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ LeftInverse φ f := by
    let o := (strictMono_of_deriv_pos hpos).orderIsoOfSurjective _
      (bijective_of_fixed hf hpos hout).2
    exact ⟨o.symm, o.toHomeomorph.contDiff_symm_deriv (f' := deriv f) (fun t => (hpos t).ne')
      (fun t => (hf.differentiable (by simp) t).hasDerivAt) hf, o.symm_apply_apply⟩
  exact R.admits_curve.comp (contDiff_mapHeight_const hf) (contDiff_mapHeight_const hφ)
    (fun x => by rw [mapHeight_mapHeight, mapHeight_eq_self _ (by simp [hinv (x 2)])])
    (fun x hx => by simpa using (mem_Ioo_iff_of_fixed hpos hout (x 2)).2 hx)
    (fun p => mapHeight_eq_self _
      (hout _ (by rcases p with a | a <;> simp [tangleBoundaryPoint])))
    zero_lt_one fun x _ => ⟨mapHeight_zero x, mapHeight_one x⟩

end fixed

/-- Squeezing the unit interval onto `[η, 1 - η]` undoes stretching. -/
lemma mapHeight_squeeze_stretch {η : ℝ} (hη : η ≤ 1 / 4) (x : EuclideanSpace ℝ (Fin 3)) :
    mapHeight (fun z => η + (1 - 2 * η) * z) (mapHeight (fun z => (z - η) / (1 - 2 * η)) x) =
      x := by
  rw [mapHeight_mapHeight, mapHeight_eq_self]
  simp only [comp_apply]
  rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - 2 * η ≠ 0)]
  ring

/-- Stretching `[η, 1 - η]` onto the unit interval undoes squeezing. -/
lemma mapHeight_stretch_squeeze {η : ℝ} (hη : η ≤ 1 / 4) (x : EuclideanSpace ℝ (Fin 3)) :
    mapHeight (fun z => (z - η) / (1 - 2 * η)) (mapHeight (fun z => η + (1 - 2 * η) * z) x) =
      x := by
  rw [mapHeight_mapHeight, mapHeight_eq_self]
  simp only [comp_apply, add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ (by linarith)

/-- Two sets that are vertical and equal near the faces, the second the image of the first under
a bijection fixed off the open slab, correspond after squeezing under the conjugated bijection. -/
theorem image_squeeze_conj {A B : Set (EuclideanSpace ℝ (Fin 3))}
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : Bijective Ψ)
    (hfix : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∉ Ioo (0 : ℝ) 1 → Ψ x = x) (hAB : Ψ '' A = B)
    {ε η : ℝ} (hε : 0 < ε)
    (hε4 : ε < 1 / 4) (hη : 0 < η) (hη4 : η ≤ 1 / 4) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ z, 0 < deriv f z) (hout : ∀ z, z ∉ Ioo (0 : ℝ) 1 → f z = z)
    (hzone : ∀ z ∈ Icc ε (1 - ε), f z = η + (1 - 2 * η) * z)
    (hA : ∀ x y : EuclideanSpace ℝ (Fin 3), x 0 = y 0 → x 1 = y 1 →
      (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨ (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) →
      (x ∈ A ↔ y ∈ A))
    (hB : ∀ x y : EuclideanSpace ℝ (Fin 3), x 0 = y 0 → x 1 = y 1 →
      (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨ (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) →
      (x ∈ B ↔ y ∈ B))
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∉ Icc ε (1 - ε) → (x ∈ A ↔ x ∈ B)) :
    (fun x => mapHeight (fun z => η + (1 - 2 * η) * z)
        (Ψ (mapHeight (fun z => (z - η) / (1 - 2 * η)) x))) '' (mapHeight f '' A) =
      mapHeight f '' B := by
  have hd : (0 : ℝ) < 1 - 2 * η := by linarith
  set E := fun z : ℝ => η + (1 - 2 * η) * z
  set E' := fun z : ℝ => (z - η) / (1 - 2 * η)
  set P := fun x => mapHeight E (Ψ (mapHeight E' x))
  have hPbij : Bijective P :=
    (show Bijective (mapHeight E) from bijective_iff_has_inverse.2
      ⟨_, mapHeight_stretch_squeeze hη4, mapHeight_squeeze_stretch hη4⟩).comp
    (hΨ.comp (bijective_iff_has_inverse.2
      ⟨_, mapHeight_squeeze_stretch hη4, mapHeight_stretch_squeeze hη4⟩))
  have hE' : ∀ z, E' z ∈ Ioo (0 : ℝ) 1 ↔ z ∈ Ioo η (1 - η) := fun z => by
    simp only [mem_Ioo, E', lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> intro h <;> constructor <;> linarith
  have hPout : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∉ Ioo η (1 - η) → P x = x := fun x hx => by
    show mapHeight E (Ψ (mapHeight E' x)) = x
    rw [hfix _ (by simpa [hE'] using hx)]
    exact mapHeight_squeeze_stretch hη4 x
  -- inside, membership in a squeezed set is seen through the stretch
  have hin : ∀ C : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ x y : EuclideanSpace ℝ (Fin 3), x 0 = y 0 → x 1 = y 1 →
      (x 2 ∈ Ioo 0 ε ∧ y 2 ∈ Ioo 0 ε) ∨ (x 2 ∈ Ioo (1 - ε) 1 ∧ y 2 ∈ Ioo (1 - ε) 1) →
      (x ∈ C ↔ y ∈ C)) → ∀ x : EuclideanSpace ℝ (Fin 3), f (x 2) ∈ Ioo η (1 - η) →
      (x ∈ C ↔ mapHeight E' (mapHeight f x) ∈ C) := by
    intro C hC x hx
    by_cases hxI : x 2 ∈ Icc ε (1 - ε)
    · rw [mapHeight_mapHeight, mapHeight_eq_self]
      rw [comp_apply, hzone _ hxI]
      simp only [E', add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hd.ne'
    refine hC _ _ (by simp) (by simp) ?_
    simp only [mapHeight_two]
    have hm := strictMono_of_deriv_pos hpos
    have hx1 : x 2 ∈ Ioo (0 : ℝ) 1 := (mem_Ioo_iff_of_fixed hpos hout _).1
      (Ioo_subset_Ioo hη.le (by linarith) hx)
    have hx2 := (hE' _).2 hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hxI
    rcases hxI with h | h
    · refine Or.inl ⟨⟨hx1.1, h⟩, hx2.1, ?_⟩
      have := hm h
      rw [hzone ε ⟨le_rfl, by linarith⟩] at this
      simp only [E', div_lt_iff₀ hd]
      linarith
    · refine Or.inr ⟨⟨h, hx1.2⟩, ?_, hx2.2⟩
      have := hm h
      rw [hzone (1 - ε) ⟨by linarith, le_rfl⟩] at this
      simp only [E', lt_div_iff₀ hd]
      linarith
  have hinj := (mapHeight_bijective (bijective_of_fixed hf hpos hout)).1
  have key : ∀ x : EuclideanSpace ℝ (Fin 3), P (mapHeight f x) ∈ mapHeight f '' B ↔ x ∈ A := by
    intro x
    by_cases hx : f (x 2) ∈ Ioo η (1 - η)
    · obtain ⟨x', hx'⟩ := (mapHeight_bijective (bijective_of_fixed hf hpos hout)).2
        (P (mapHeight f x))
      have hx'I : f (x' 2) ∈ Ioo η (1 - η) := by
        have := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) hx'
        simp only [mapHeight_two] at this
        rw [this]
        by_contra hn
        have hy : mapHeight f x 2 ∉ Ioo η (1 - η) := hPbij.1 (hPout _ hn) ▸ hn
        simp [hx] at hy
      rw [← hx', hinj.mem_set_image, hin B hB x' hx'I, hx', hin A hA x hx, ← hAB,
        ← hΨ.1.mem_set_image (s := A)]
      show mapHeight E' (mapHeight E _) ∈ Ψ '' A ↔ _
      rw [show mapHeight E' (mapHeight E (Ψ (mapHeight E' (mapHeight f x)))) =
        Ψ (mapHeight E' (mapHeight f x)) from mapHeight_stretch_squeeze hη4 _]
    · rw [hPout _ (by simpa using hx), hinj.mem_set_image]
      refine (hsame x fun h => hx ?_).symm
      rw [hzone _ h]
      constructor <;> nlinarith [h.1, h.2]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (key x).2 hx
  · obtain ⟨z, rfl⟩ := hPbij.2 y
    obtain ⟨x, rfl⟩ := (mapHeight_bijective (bijective_of_fixed hf hpos hout)).2 z
    exact mem_image_of_mem _ (mem_image_of_mem _ ((key x).1 hy))

namespace Tangle

variable {n m : ℕ} {T T' : Tangle n m}

/-- The diagram of a tangle is isotopic to that of the tangle squeezed by a family of changes of
height. -/
theorem isDiagramIsotopic_mapHeight (hT : T.IsGeneric) {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (uncurry g)) (h0 : ∀ z, g 0 z = z)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (g s) z)
    (hout : ∀ s z, z ∉ Ioo (0 : ℝ) 1 → g s z = z)
    (h : T.Admits fun c t => Canon.mapHeight (g 1) (T.curve c t)) :
    (T.withCurves _ h).IsGeneric ∧ T.IsDiagramIsotopic (T.withCurves _ h) := by
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1,
      T.IsGenericOff (fun c t => Canon.mapHeight (g s) (T.curve c t)) fun _ => ∅ := fun s hs =>
    (isGeneric_iff_isGenericOff.1 hT).mapHeight T.contDiff_curve (hgs s) (hpos s hs)
  refine ⟨(isGeneric_withCurves_iff _).2 (hgen 1 ⟨zero_le_one, le_rfl⟩), ?_⟩
  obtain ⟨F, a, b, ea, eb, hFa, hFb, hFg, hF0, hF1⟩ := isDiagramIsotopic_of_family
    (γ := fun c (p : ℝ × ℝ) => Canon.mapHeight (g p.1) (T.curve c p.2))
    (fun c => contDiff_mapHeight (φ := fun p : ℝ × ℝ => g p.1)
      (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      ((T.contDiff_curve c).comp contDiff_snd))
    (fun s hs => T.admits_mapHeight (hgs s) (hpos s hs) (hout s)) hgen
  refine ⟨F, a, b, ea, eb, hFa, hFb, hFg, hF0.trans ?_, hF1⟩
  rw [image_withCurves, image_eq_iUnion_Icc]
  exact iUnion_congr fun c => image_congr fun t _ => mapHeight_eq_self _ (h0 _)

/-- The circles keep away from the faces of the slab. -/
lemma eventually_circle_mem_Icc (T : Tangle n m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i t, T.circle i t 2 ∈ Icc ε (1 - ε) := by
  refine eventually_all.2 fun i => ?_
  have hz : Continuous fun p : ℝ × ℝ => T.circle i p.2 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((T.contDiff_circle i).continuous.comp continuous_snd)
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, T.circle i t 2 ∈ Icc ε (1 - ε) := by
    refine eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t _ => ?_
    refine Eventually.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact ((continuous_fst.continuousAt.eventually_lt hz.continuousAt
      (T.circle_mem_slab i t).1).and (hz.continuousAt.eventually_lt
        (continuous_const.sub continuous_fst).continuousAt
        (by simpa using (T.circle_mem_slab i t).2))).mono fun p hp => ⟨hp.1.le, hp.2.le⟩
  filter_upwards [h] with ε hε t
  have := hε _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rwa [Int.fract, ← mul_one ((⌊t⌋ : ℤ) : ℝ), (T.periodic_circle i).sub_int_mul_eq ⌊t⌋] at this

/-- An isotopy fixed off the open slab, pushed into a narrower slab, is a motion from the squeezed
first tangle to curves with the points of the squeezed second one, which runs along its circles
as the isotopy says. -/
theorem exists_squeezed_motion (ψ : AmbientIsotopy)
    (hfix : ∀ τ x, x 2 ∉ Ioo (0 : ℝ) 1 → ψ.toFun τ x = x)
    (hψ : ψ.toFun 1 '' T.image = T'.image) :
    ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry g) ∧ (∀ z, g 0 z = z) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (g s) z) ∧
      (∀ s z, z ∉ Ioo (0 : ℝ) 1 → g s z = z) ∧
      ∃ H : T.Motion, (∀ c t, H.curve c (0, t) = Canon.mapHeight (g 1) (T.curve c t)) ∧
        (H.member (u := 1) ⟨zero_le_one, le_rfl⟩).image = Canon.mapHeight (g 1) '' T'.image ∧
        ∀ i j s t, ψ.toFun 1 (T.circle i t) = T'.circle j s →
          H.curve (.inr i) (1, t) = Canon.mapHeight (g 1) (T'.circle j s) := by
  obtain ⟨ε, ⟨hA, hB, hsame⟩, ⟨hcT, hcT'⟩, hε, hε4⟩ := ((eventually_mem_image_congr T T').and
    ((T.eventually_circle_mem_Icc.and T'.eventually_circle_mem_Icc).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)))))).exists
  obtain ⟨η, hη, hη4, g, hg, hg0, hgpos, hgout, hgzone⟩ := exists_slabSqueeze (ε := ε) hε
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg1 : ContDiff ℝ ∞ (g 1) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hadm : ∀ R : Tangle n m, R.Admits fun c t => Canon.mapHeight (g 1) (R.curve c t) :=
    fun R => R.admits_mapHeight hg1 (hgpos 1 h01) (hgout 1)
  let E : ℝ → ℝ := fun z => η + (1 - 2 * η) * z
  let E' : ℝ → ℝ := fun z => (z - η) / (1 - 2 * η)
  let P : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun τ x =>
    Canon.mapHeight E (ψ.toFun τ (Canon.mapHeight E' x))
  have hE : ContDiff ℝ ∞ (Canon.mapHeight E) :=
    contDiff_mapHeight_const (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hE' : ContDiff ℝ ∞ (Canon.mapHeight E') :=
    contDiff_mapHeight_const ((contDiff_id.sub contDiff_const).div_const _)
  have hPd : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => P p.1 p.2 :=
    hE.comp (ψ.smooth.comp (contDiff_fst.prodMk (hE'.comp contDiff_snd)))
  have hd : (0 : ℝ) < 1 - 2 * η := by linarith
  have hPout : ∀ τ (x : EuclideanSpace ℝ (Fin 3)), x 2 ∉ Ioo η (1 - η) → P τ x = x :=
    fun τ x hx => by
    show Canon.mapHeight E (ψ.toFun τ (Canon.mapHeight E' x)) = x
    rw [hfix τ _ fun h => hx ?_]
    · exact mapHeight_squeeze_stretch hη4 x
    · simp only [mapHeight_two, E', mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd] at h
      exact ⟨by linarith, by linarith⟩
  have hPinv : ∀ τ, LeftInverse
      (fun x => Canon.mapHeight E (ψ.invFun τ (Canon.mapHeight E' x))) (P τ) := fun τ x => by
    show Canon.mapHeight E (ψ.invFun τ (Canon.mapHeight E' (Canon.mapHeight E _))) = x
    rw [show ∀ v, Canon.mapHeight E' (Canon.mapHeight E v) = v from mapHeight_stretch_squeeze hη4,
      ψ.left_inv]
    exact mapHeight_squeeze_stretch hη4 x
  have hPadm : ∀ τ ∈ Icc (0 : ℝ) 1,
      T.Admits fun c t => P τ (Canon.mapHeight (g 1) (T.curve c t)) := fun τ _ =>
    (hadm T).comp (hPd.comp (contDiff_const.prodMk contDiff_id))
      (hE.comp ((ψ.smooth_inv.comp (contDiff_const.prodMk hE')))) (hPinv τ)
      (fun x hx => by
        by_contra hn
        exact hn (by rwa [(hPinv τ).injective (hPout τ _ fun h =>
          hn (Ioo_subset_Ioo hη.le (by linarith) h))]))
      (fun p => hPout τ _ (by
        rcases p with a | a <;> simp [tangleBoundaryPoint] <;> intro <;> linarith))
      hη fun x hx => by
        rw [hPout τ x fun h => hx (Ioo_subset_Icc_self h)]
        exact ⟨rfl, rfl⟩
  obtain ⟨δ, hδ, hδfix⟩ : ∃ δ > (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
      g 1 (T.arc i t 2) ∉ Ioo η (1 - η) := by
    have hc : ∀ i, Continuous fun t => g 1 (T.arc i t 2) := fun i =>
      hg1.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (T.contDiff_arc i).continuous)
    have hev : ∀ i, ∀ b : Fin 2, ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), g 1 (T.arc i t 2) ∈ (Icc η (1 - η))ᶜ :=
      fun i b => (hc i).continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds (by
        show g 1 (T.arc i ((b : ℕ) : ℝ) 2) ∈ _
        rw [T.arc_endpoint i b]
        rcases T.endpoint (i, b) with a | a <;>
          simp [tangleBoundaryPoint, hgout 1 0, hgout 1 1] <;> intro <;> linarith))
    choose d hd hball using fun i b => Metric.eventually_nhds_iff.1 (hev i b)
    obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i b, δ < d i b :=
      ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0).and
        ((eventually_all.2 fun i => eventually_all.2 fun b =>
          eventually_lt_nhds (hd i b)).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨δ, hδ, fun i t ht hor hm => ?_⟩
    rcases hor with h | h
    · exact hball i 0 (y := t) (by
        simpa [Real.dist_eq, abs_of_nonneg ht.1] using h.trans (hδd i 0)) (Ioo_subset_Icc_self hm)
    · exact hball i 1 (y := t) (by
        simp only [Fin.val_one, Nat.cast_one, Real.dist_eq]
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith [hδd i 1]) (Ioo_subset_Icc_self hm)
  let H : T.Motion :=
    { curve := fun c p => P p.1 (Canon.mapHeight (g 1) (T.curve c p.2))
      contDiff := fun c => hPd.comp (contDiff_fst.prodMk
        ((contDiff_mapHeight_const hg1).comp ((T.contDiff_curve c).comp contDiff_snd)))
      admits := hPadm
      fixed := ⟨δ, hδ, fun i u _ t ht hor => by
        have hn : Canon.mapHeight (g 1) (T.curve (.inl i) t) 2 ∉ Ioo η (1 - η) := by
          simpa [curve] using hδfix i t ht hor
        show P u _ = P 0 _
        rw [hPout u _ hn, hPout 0 _ hn]⟩ }
  refine ⟨g, hg, hg0, hgpos, hgout, H, fun c t => ?_, ?_, fun i j s t he => ?_⟩
  · show Canon.mapHeight E (ψ.toFun 0 _) = _
    rw [ψ.map_zero]
    exact mapHeight_squeeze_stretch hη4 _
  · rw [← image_squeeze_conj (Ψ := ψ.toFun 1)
      ⟨LeftInverse.injective (ψ.left_inv 1), fun y => ⟨_, ψ.right_inv 1 y⟩⟩ (hfix 1) hψ hε hε4
      hη hη4 hg1 (hgpos 1 h01) (hgout 1) hgzone hA hB hsame]
    simp only [Motion.member, image_withCurves, T.image_eq_iUnion_Icc, image_iUnion, image_image]
    rfl
  · have hmid : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 ∈ Icc ε (1 - ε) →
        Canon.mapHeight (g 1) x = Canon.mapHeight E x :=
      fun x hx => by simp [Canon.mapHeight, E, hgzone _ hx]
    show Canon.mapHeight E (ψ.toFun 1
      (Canon.mapHeight E' (Canon.mapHeight (g 1) (T.circle i t)))) = _
    rw [hmid _ (hcT i t), mapHeight_stretch_squeeze hη4, he, ← hmid _ (hcT' j s)]

/-- An isotopy of unoriented generic tangles gives a motion between tangles with diagrams
isotopic to theirs. -/
theorem exists_motion_of_isIsotopicUnoriented (hT : T.IsGeneric) (hT' : T'.IsGeneric)
    (h : T.IsIsotopicUnoriented T') :
    ∃ H : T.Motion, (H.member (u := 0) ⟨le_rfl, zero_le_one⟩).IsGeneric ∧
      (H.member (u := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric ∧
      T.IsDiagramIsotopic (H.member (u := 0) ⟨le_rfl, zero_le_one⟩) ∧
      T'.IsDiagramIsotopic (H.member (u := 1) ⟨zero_le_one, le_rfl⟩) := by
  obtain ⟨ψ, hfix, hψ⟩ := isIsotopicUnoriented_iff_exists_image.1 h
  obtain ⟨g, hg, hg0, hgpos, hgout, H, hstart, hend, -⟩ := exists_squeezed_motion ψ hfix hψ
  have hg1 : ContDiff ℝ ∞ (g 1) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hadm : ∀ R : Tangle n m, R.Admits fun c t => Canon.mapHeight (g 1) (R.curve c t) :=
    fun R => R.admits_mapHeight hg1 (hgpos 1 ⟨zero_le_one, le_rfl⟩) (hgout 1)
  have himage : ∀ R : Tangle n m,
      (R.withCurves _ (hadm R)).image = Canon.mapHeight (g 1) '' R.image := fun R => by
    rw [image_withCurves, R.image_eq_iUnion_Icc, image_iUnion]
    simp only [image_image]
  have hH0 : (H.member (u := 0) ⟨le_rfl, zero_le_one⟩).image =
      (T.withCurves _ (hadm T)).image := by
    simp only [Motion.member, image_withCurves, hstart]
  have hH1 := hend.trans (himage T').symm
  obtain ⟨hg₀, F, a, b, ea, eb, h₁, h₂, h₃, h₄, h₅⟩ :=
    isDiagramIsotopic_mapHeight hT hg hg0 hgpos hgout (hadm T)
  obtain ⟨hg₁, F', a', b', ea', eb', h₁', h₂', h₃', h₄', h₅'⟩ :=
    isDiagramIsotopic_mapHeight hT' hg hg0 hgpos hgout (hadm T')
  exact ⟨H, hg₀.of_image_eq hH0.symm, hg₁.of_image_eq hH1.symm,
    ⟨F, a, b, ea, eb, h₁, h₂, h₃, h₄, h₅.trans hH0.symm⟩,
    ⟨F', a', b', ea', eb', h₁', h₂', h₃', h₄', h₅'.trans hH1.symm⟩⟩

end Tangle

end Canon
