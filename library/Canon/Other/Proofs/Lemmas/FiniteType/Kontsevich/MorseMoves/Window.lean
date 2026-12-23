import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Interval
import Mathlib.Data.Set.Card

/-!
# Changing the height inside one window

In a window any two Morse heights with as many critical points are joined by a Morse deformation:
a change of parameter matches the critical points, and then the segment of heights stays Morse.
So a relation that holds along Morse deformations and across one insertion of a zigzag in each
monotone window relates any two Morse heights in a window.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

variable {n : ℕ}

/-- An equivalence relation on families of curves that holds along Morse deformations and, in
every monotone window, across some insertion of two critical points. -/
structure IsMoveInvariant
    (R : (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop) :
    Prop where
  equivalence : Equivalence R
  deformation : ∀ γ γ', MorseDeformation γ γ' → R γ γ'
  zigzag : ∀ γ i a b J, IsMorseCurves γ → IsWindow γ i a b J →
    (∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) →
    ∃ G, IsWindowHeight γ i a b J G ∧ IsMorseCurves (replaceHeight γ i G) ∧
      {s ∈ Icc a b | deriv G s = 0}.ncard = 2 ∧ R γ (replaceHeight γ i G)

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} {a b a' b' : ℝ} {J : Set ℝ}
  {G G₁ G₂ : ℝ → ℝ}

/-- A part of a window is a window. -/
lemma IsWindow.mono (hW : IsWindow γ i a b J) (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b) :
    IsWindow γ i a' b' J where
  lt := hab
  lt_add_one := by linarith [hW.lt_add_one]
  convex := hW.convex
  mem s hs := hW.mem s (Icc_subset_Icc ha hb hs)
  horizontal_deriv s hs := hW.horizontal_deriv s (Icc_subset_Icc ha hb hs)
  room j t s hs := hW.room j t s (Icc_subset_Icc ha hb hs)

/-- A window stays one when the height inside it changes. -/
lemma IsWindow.replaceHeight (hW : IsWindow γ i a b J) (hγ : IsLinkCurves γ)
    (hG : IsWindowHeight γ i a b J G) : IsWindow (Kontsevich.replaceHeight γ i G) i a b J := by
  have hp : ∀ (j) (t : ℝ) (k : ℤ), γ j (t + k) = γ j t := fun j t k => by
    simpa using (hγ.periodic j).int_mul k t
  have hh : ∀ j t, horizontal (Kontsevich.replaceHeight γ i G j t) = horizontal (γ j t) := by
    intro j t
    rcases eq_or_ne j i with rfl | hj
    · simpa using congrFun (horizontal_withHeight (γ j) G) t
    · rw [replaceHeight_of_ne γ hj]
  refine ⟨hW.lt, hW.lt_add_one, hW.convex, fun s hs => ?_, ?_, fun j t s hs he hJ => ?_⟩
  · simpa [height, withHeight] using hG.mapsTo hs
  · simpa using hW.horizontal_deriv
  · rw [hh, hh] at he
    refine hW.room j t s hs he ?_
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨k, hk | hk⟩ := exists_int_mem_window a b t
      · simpa [hp] using hW.mem _ hk
      · have hg := hG.periodic.int_mul k t
        simp only [mul_one] at hg
        rw [← hp j t k, show height (γ j (t + k)) = G (t + k) from
          (hG.eqOn (Ioo_subset_Icc_self hk)).symm, hg]
        simpa [height, withHeight] using hJ
    · rwa [replaceHeight_of_ne γ hj] at hJ

/-- The height itself may be put into a window. -/
lemma IsWindow.isWindowHeight_self (hW : IsWindow γ i a b J) (hγ : IsLinkCurves γ) :
    IsWindowHeight γ i a b J (height ∘ γ i) :=
  ⟨contDiff_euclidean.1 (hγ.smooth i) 2, fun t => congrArg height (hγ.periodic i t),
    fun _ _ => rfl, fun s hs => hW.mem s hs⟩

/-- A height that may be put into a window has the slope of the old one outside it and at its two
ends. -/
lemma IsWindowHeight.deriv_eq (hG : IsWindowHeight γ i a b J G) (hγ : IsLinkCurves γ)
    (hab : b < a + 1) {s : ℝ} (hs : s ∈ Icc b (a + 1)) :
    deriv G s = deriv (height ∘ γ i) s := by
  have h₁ := ((hG.smooth.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt
    (s := Icc b (a + 1))
  have hh : ContDiff ℝ ∞ (height ∘ γ i) := contDiff_euclidean.1 (hγ.smooth i) 2
  have h₂ := ((hh.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt
    (s := Icc b (a + 1))
  exact (uniqueDiffOn_Icc hab s hs).eq_deriv _ (h₁.congr (fun x hx => (hG.eqOn hx).symm)
    (hG.eqOn hs).symm) h₂

/-- A height that may be put into a window has the slope of the old one at its start. -/
lemma IsWindowHeight.deriv_left (hG : IsWindowHeight γ i a b J G) (hγ : IsLinkCurves γ)
    (hab : b < a + 1) : deriv G a = deriv (height ∘ γ i) a := by
  have h := hG.deriv_eq hγ hab (s := a + 1) ⟨hab.le, le_rfl⟩
  rwa [← deriv_comp_add_const, ← deriv_comp_add_const, funext hG.periodic,
    show (fun x => (height ∘ γ i) (x + 1)) = height ∘ γ i from
      funext fun x => congrArg height (hγ.periodic i x)] at h

/-- The curves with a new height in a window are Morse exactly when the critical points of the
height inside are non-degenerate. -/
theorem IsWindow.isMorseCurves_replaceHeight (hW : IsWindow γ i a b J) (hγ : IsMorseCurves γ)
    (hG : IsWindowHeight γ i a b J G)
    (h : ∀ s ∈ Icc a b, deriv G s = 0 → deriv (deriv G) s ≠ 0) :
    IsMorseCurves (Kontsevich.replaceHeight γ i G) := by
  refine ⟨hW.isLinkCurves_replaceHeight hγ.toIsLinkCurves hG, fun j s => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [replaceHeight_self, height_withHeight]
    obtain ⟨k, hk⟩ := exists_int_mem_window a b s
    have e₁ : deriv G (s + k) = deriv G s := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext fun x => by simpa using hG.periodic.int_mul k x)
    have e₂ : deriv (deriv G) (s + k) = deriv (deriv G) s := by
      rw [← deriv_comp_add_const]
      refine congrArg (deriv · s) (funext fun x => ?_)
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · x) (funext fun y => by simpa using hG.periodic.int_mul k y)
    rw [← e₁, ← e₂]
    rcases hk with hk | hk
    · exact h _ hk
    · have he : G =ᶠ[𝓝 (s + k)] height ∘ γ j := by
        filter_upwards [isOpen_Ioo.mem_nhds hk] with x hx using hG.eqOn (Ioo_subset_Icc_self hx)
      rw [he.deriv_eq, he.deriv.deriv_eq]
      exact hγ.morse j _
  · rw [replaceHeight_of_ne γ hj]
    exact hγ.morse j s

/-- A zero of a Morse height's derivative is simple. -/
lemma morse_of_isMorseCurves_replaceHeight (h : IsMorseCurves (Kontsevich.replaceHeight γ i G))
    {s : ℝ} (hs : deriv G s = 0) : deriv (deriv G) s ≠ 0 := by
  simpa using h.morse i s (by simpa using hs)

/-- A function with only simple zeros has finitely many in a compact interval. -/
lemma finite_zeros {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ s ∈ Icc a b, f s = 0 → deriv f s ≠ 0) : {s ∈ Icc a b | f s = 0}.Finite := by
  refine (isCompact_Icc.inter_right (isClosed_eq hf.continuous continuous_const)).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro x hx
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [(hf x).hasDerivAt.eventually_ne (c := 0) (h x hx.1 hx.2)] with y hy hy'
  exact hy hy'.2

variable (hγ : IsMorseCurves γ) (hW : IsWindow γ i a b J)
  (ha : deriv (height ∘ γ i) a ≠ 0) (hb : deriv (height ∘ γ i) b ≠ 0)

include hγ hW ha hb

/-- The critical points of an allowed height lie inside the window. -/
lemma critical_subset (hG : IsWindowHeight γ i a b J G) :
    {s ∈ Icc a b | deriv G s = 0} ⊆ Ioo a b := by
  rintro s ⟨⟨h₁, h₂⟩, h0⟩
  refine ⟨h₁.lt_of_ne fun e => ha ?_, h₂.lt_of_ne fun e => hb ?_⟩
  · rw [← hG.deriv_left hγ.toIsLinkCurves hW.lt_add_one, e, h0]
  · rw [← hG.deriv_eq hγ.toIsLinkCurves hW.lt_add_one ⟨le_rfl, hW.lt_add_one.le⟩, ← e, h0]

/-- The two slopes at the ends of a window give the parity of the number of critical points of a
Morse height in it. -/
lemma parity_critical (hG : IsWindowHeight γ i a b J G)
    (hM : IsMorseCurves (Kontsevich.replaceHeight γ i G)) :
    0 < deriv (height ∘ γ i) a * deriv (height ∘ γ i) b *
      (-1) ^ {s ∈ Icc a b | deriv G s = 0}.ncard := by
  have hd : Differentiable ℝ (deriv G) :=
    (contDiff_infty_iff_deriv.1 hG.smooth).2.differentiable (by simp)
  have hf := finite_zeros (a := a) (b := b) hd fun s _ =>
    morse_of_isMorseCurves_replaceHeight hM
  rw [ncard_eq_toFinset_card _ hf, ← hG.deriv_left hγ.toIsLinkCurves hW.lt_add_one,
    ← hG.deriv_eq hγ.toIsLinkCurves hW.lt_add_one ⟨le_rfl, hW.lt_add_one.le⟩]
  exact mul_pos_neg_one_pow_card hW.lt hd hf.toFinset
    (fun x hx => by simp [hx.1, hx.2]) (by simpa using critical_subset hγ hW ha hb hG) fun x hx =>
    morse_of_isMorseCurves_replaceHeight hM (hf.mem_toFinset.1 hx).2

variable {R : (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) →
    (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}

omit hW ha hb in
/-- A smooth family of allowed Morse heights gives a Morse deformation. -/
lemma deformation_of_heights {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (uncurry g))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves (Kontsevich.replaceHeight γ i (g u))) :
    MorseDeformation (Kontsevich.replaceHeight γ i (g 0))
      (Kontsevich.replaceHeight γ i (g 1)) := by
  refine ⟨fun j u => Kontsevich.replaceHeight γ i (g u) j, fun j => ?_, h,
    fun j => ⟨rfl, rfl⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simp only [replaceHeight_self]
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    · exact (contDiff_euclidean.1 (hγ.smooth j) 0).comp contDiff_snd
    · exact (contDiff_euclidean.1 (hγ.smooth j) 1).comp contDiff_snd
    · exact hg
  · simp only [replaceHeight_of_ne γ hj]
    exact (hγ.smooth j).comp contDiff_snd

/-- Two Morse heights in a window with as many critical points in it are joined by two Morse
deformations: a change of parameter, then a segment of heights. -/
theorem exists_deformations_of_ncard_eq (h₁ : IsWindowHeight γ i a b J G₁)
    (hM₁ : IsMorseCurves (Kontsevich.replaceHeight γ i G₁)) (h₂ : IsWindowHeight γ i a b J G₂)
    (hM₂ : IsMorseCurves (Kontsevich.replaceHeight γ i G₂))
    (hcard : {s ∈ Icc a b | deriv G₁ s = 0}.ncard = {s ∈ Icc a b | deriv G₂ s = 0}.ncard) :
    ∃ γ', MorseDeformation (Kontsevich.replaceHeight γ i G₁) γ' ∧
      MorseDeformation γ' (Kontsevich.replaceHeight γ i G₂) := by
  have hd : ∀ {G}, IsWindowHeight γ i a b J G → Differentiable ℝ (deriv G) := fun hG =>
    (contDiff_infty_iff_deriv.1 hG.smooth).2.differentiable (by simp)
  have hf₁ := finite_zeros (a := a) (b := b) (hd h₁) fun s _ =>
    morse_of_isMorseCurves_replaceHeight hM₁
  have hf₂ := finite_zeros (a := a) (b := b) (hd h₂) fun s _ =>
    morse_of_isMorseCurves_replaceHeight hM₂
  obtain ⟨φ, hid, hφ⟩ := exists_circleReparam_image hW.lt hW.lt_add_one
    (S := hf₂.toFinset) (T := hf₁.toFinset) (by simpa using critical_subset hγ hW ha hb h₂)
    (by simpa using critical_subset hγ hW ha hb h₁)
    (by rw [← ncard_eq_toFinset_card _ hf₂, ← ncard_eq_toFinset_card _ hf₁, hcard])
  -- slide the critical points
  set ψ : ℝ → ℝ → ℝ := fun u t => (1 - u) * t + u * φ.toFun t with hψ
  have sψ : ContDiff ℝ ∞ (uncurry ψ) := ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (φ.smooth.comp contDiff_snd))
  have fb : φ.toFun b = b := hid ⟨le_rfl, hW.lt_add_one.le⟩
  have fa : φ.toFun a = a := by
    have := φ.map_add_one a
    rw [hid ⟨hW.lt_add_one.le, le_rfl⟩, id] at this
    linarith
  have hψd : ∀ u t, HasDerivAt (ψ u) ((1 - u) * 1 + u * deriv φ.toFun t) t := fun u t =>
    ((hasDerivAt_id t).const_mul (1 - u)).add ((φ.differentiable t).hasDerivAt.const_mul u)
  have hψpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (1 - u) * 1 + u * deriv φ.toFun t := fun u hu t => by
    rcases hu.1.eq_or_lt with rfl | h
    · simp
    · nlinarith [φ.deriv_pos t, hu.2, mul_pos h (φ.deriv_pos t)]
  have hGψ : ∀ u ∈ Icc (0 : ℝ) 1, IsWindowHeight γ i a b J (G₁ ∘ ψ u) ∧
      IsMorseCurves (Kontsevich.replaceHeight γ i (G₁ ∘ ψ u)) ∧
      ∀ t, deriv (G₁ ∘ ψ u) t = 0 ↔ deriv G₁ (ψ u t) = 0 := by
    intro u hu
    have sm : ContDiff ℝ ∞ (ψ u) := sψ.comp (contDiff_const.prodMk contDiff_id)
    have hder : deriv (G₁ ∘ ψ u) =
        fun t => deriv G₁ (ψ u t) * ((1 - u) * 1 + u * deriv φ.toFun t) := funext fun t =>
      ((h₁.smooth.differentiable (by simp) (ψ u t)).hasDerivAt.comp t (hψd u t)).deriv
    have hiff : ∀ t, deriv (G₁ ∘ ψ u) t = 0 ↔ deriv G₁ (ψ u t) = 0 := fun t => by
      simp only [hder, mul_eq_zero, (hψpos u hu t).ne', or_false]
    have hG : IsWindowHeight γ i a b J (G₁ ∘ ψ u) := by
      refine ⟨h₁.smooth.comp sm, fun t => ?_, fun t ht => ?_, fun t ht => h₁.mapsTo ?_⟩
      · simp only [comp, hψ, φ.map_add_one]
        rw [← h₁.periodic ((1 - u) * t + u * φ.toFun t)]; ring_nf
      · simp only [comp, hψ, hid ht, id]
        rw [← show (1 - u) * t + u * t = t by ring]
        simpa [show (1 - u) * t + u * t = t by ring] using h₁.eqOn ht
      · have l₁ := φ.strictMono.monotone ht.1
        have l₂ := φ.strictMono.monotone ht.2
        rw [fa] at l₁; rw [fb] at l₂
        exact ⟨by simp only [hψ]; nlinarith [hu.1, hu.2, ht.1],
          by simp only [hψ]; nlinarith [hu.1, hu.2, ht.2]⟩
    refine ⟨hG, hW.isMorseCurves_replaceHeight hγ hG fun t _ h0 => ?_, hiff⟩
    have z := (hiff t).1 h0
    have hfac : Differentiable ℝ fun t => (1 - u) * 1 + u * deriv φ.toFun t := by
      have := (contDiff_infty_iff_deriv.1 φ.smooth).2.differentiable (by simp)
      fun_prop
    have h2 := ((((hd h₁) (ψ u t)).hasDerivAt.comp t (hψd u t)).fun_mul
      (hfac t).hasDerivAt).deriv
    simp only [comp] at h2
    rw [hder, h2]
    simp only [z, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (morse_of_isMorseCurves_replaceHeight hM₁ z)
      (hψpos u hu t).ne') (hψpos u hu t).ne'
  have R₁ : MorseDeformation (Kontsevich.replaceHeight γ i G₁)
      (Kontsevich.replaceHeight γ i (G₁ ∘ φ.toFun)) := by
    have := deformation_of_heights hγ (g := fun u => G₁ ∘ ψ u)
      (h₁.smooth.comp sψ) fun u hu => (hGψ u hu).2.1
    have e₀ : G₁ ∘ ψ 0 = G₁ := by funext t; simp [hψ]
    have e₁ : G₁ ∘ ψ 1 = G₁ ∘ φ.toFun := by funext t; simp [hψ]
    rwa [e₀, e₁] at this
  obtain ⟨hG₃, hM₃, hz₃⟩ := hGψ 1 (right_mem_Icc.2 zero_le_one)
  have e₁ : G₁ ∘ ψ 1 = G₁ ∘ φ.toFun := by funext t; simp [hψ]
  rw [e₁] at hG₃ hM₃ hz₃
  -- then the segment of heights
  have hsame : ∀ s ∈ Icc a b, deriv (G₁ ∘ φ.toFun) s = 0 ↔ deriv G₂ s = 0 := by
    intro s hs
    have hmem : φ.toFun s ∈ Icc a b :=
      ⟨fa ▸ φ.strictMono.monotone hs.1, fb ▸ φ.strictMono.monotone hs.2⟩
    rw [hz₃ s, show ψ 1 s = φ.toFun s by simp [hψ]]
    simpa [hs.1, hs.2, hmem.1, hmem.2] using (hφ s hs).symm
  have hsign := mul_pos_of_same_zeros (hd hG₃) (hd h₂) hsame
    (fun s _ => morse_of_isMorseCurves_replaceHeight hM₃)
    (fun s _ => morse_of_isMorseCurves_replaceHeight hM₂) (by
      rw [hG₃.deriv_left hγ.toIsLinkCurves hW.lt_add_one,
        h₂.deriv_left hγ.toIsLinkCurves hW.lt_add_one]
      exact mul_self_pos.2 ha)
  refine ⟨_, R₁, ?_⟩
  have hg : ∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves (Kontsevich.replaceHeight γ i
      fun t => (1 - u) * (G₁ ∘ φ.toFun) t + u * G₂ t) := by
    intro u hu
    have hG : IsWindowHeight γ i a b J fun t => (1 - u) * (G₁ ∘ φ.toFun) t + u * G₂ t := by
      refine ⟨(contDiff_const.mul hG₃.smooth).add (contDiff_const.mul h₂.smooth),
        fun t => by simp only [hG₃.periodic t, h₂.periodic t],
        fun t ht => by simp only [hG₃.eqOn ht, h₂.eqOn ht]; ring,
        fun t ht => hW.convex (hG₃.mapsTo ht) (h₂.mapsTo ht) (by linarith [hu.2]) hu.1 (by ring)⟩
    refine hW.isMorseCurves_replaceHeight hγ hG fun s hs h0 => ?_
    have D : deriv (fun t => (1 - u) * (G₁ ∘ φ.toFun) t + u * G₂ t) =
        fun t => (1 - u) * deriv (G₁ ∘ φ.toFun) t + u * deriv G₂ t := funext fun t =>
      (((hG₃.smooth.differentiable (by simp) t).hasDerivAt.const_mul _).fun_add
        ((h₂.smooth.differentiable (by simp) t).hasDerivAt.const_mul u)).deriv
    rw [D] at h0 ⊢
    rw [((((hd hG₃) s).hasDerivAt.const_mul (1 - u)).fun_add
      ((((hd h₂) s).hasDerivAt).const_mul u)).deriv]
    simp only at h0
    have key : ∀ x y : ℝ, 0 < x * y → (1 - u) * x + u * y ≠ 0 := fun x y hxy e => by
      rcases hu.1.eq_or_lt with rfl | h
      · simp at e; simp [e] at hxy
      · have : (1 - u) * (x * y) + u * (y * y) = 0 := by linear_combination y * e
        nlinarith [hu.2, mul_pos h (mul_self_pos.2 (right_ne_zero_of_mul hxy.ne'))]
    by_cases z : deriv G₂ s = 0
    · exact key _ _ ((hsign s hs).2 z)
    · exact absurd h0 (key _ _ ((hsign s hs).1 z))
  have := deformation_of_heights hγ
    (g := fun u t => (1 - u) * (G₁ ∘ φ.toFun) t + u * G₂ t)
    (((contDiff_const.sub contDiff_fst).mul (hG₃.smooth.comp contDiff_snd)).add
      (contDiff_fst.mul (h₂.smooth.comp contDiff_snd))) hg
  simpa [Function.comp_def] using this

omit hb in
/-- Two more critical points can be put into a window. -/
theorem exists_rel_ncard_add_two (hR : IsMoveInvariant R) (hG : IsWindowHeight γ i a b J G)
    (hM : IsMorseCurves (Kontsevich.replaceHeight γ i G)) :
    ∃ G', IsWindowHeight γ i a b J G' ∧ IsMorseCurves (Kontsevich.replaceHeight γ i G') ∧
      {s ∈ Icc a b | deriv G' s = 0}.ncard = {s ∈ Icc a b | deriv G s = 0}.ncard + 2 ∧
      R (Kontsevich.replaceHeight γ i G) (Kontsevich.replaceHeight γ i G') := by
  have hc : Continuous (deriv G) := (contDiff_infty_iff_deriv.1 hG.smooth).2.continuous
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne
    (by rwa [hG.deriv_left hγ.toIsLinkCurves hW.lt_add_one] : deriv G a ≠ 0))
  set e := min δ (b - a) / 4 with he
  have he0 : 0 < e := by have := lt_min hδ (sub_pos.2 hW.lt); positivity
  have heb : 4 * e ≤ b - a := by have := min_le_right δ (b - a); linarith
  have heδ : 4 * e ≤ δ := by have := min_le_left δ (b - a); linarith
  have hW' := (hW.replaceHeight hγ.toIsLinkCurves hG).mono (a' := a + e) (b' := a + 2 * e)
    (by linarith) (by linarith) (by linarith)
  have hmono : ∀ s ∈ Icc (a + e) (a + 2 * e), deriv G s ≠ 0 := fun s hs =>
    hδ' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  obtain ⟨G', hG', hM', hcard, hrel⟩ :=
    hR.zigzag _ i _ _ J hM hW' (fun s hs => by simpa using hmono s hs)
  have eG : Kontsevich.replaceHeight (Kontsevich.replaceHeight γ i G) i G' =
      Kontsevich.replaceHeight γ i G' := by
    simp [Kontsevich.replaceHeight]; rfl
  rw [eG] at hM' hrel
  have hout : EqOn G' G (Icc (a + 2 * e) (a + e + 1)) := fun t ht => by
    have := hG'.eqOn ht
    rwa [replaceHeight_self, height_withHeight] at this
  have hout' : EqOn G' G (Icc (a + 2 * e - 1) (a + e)) := fun t ht => by
    rw [← hG'.periodic t, ← hG.periodic t]
    exact hout ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hG'' : IsWindowHeight γ i a b J G' := by
    refine ⟨hG'.smooth, hG'.periodic, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hout ⟨by linarith [ht.1], by linarith [ht.2]⟩, hG.eqOn ht]
    · rcases le_or_gt t (a + e) with h | h
      · rw [hout' ⟨by linarith [ht.1, hW.lt_add_one], h⟩]; exact hG.mapsTo ht
      rcases le_or_gt t (a + 2 * e) with h' | h'
      · exact hG'.mapsTo ⟨h.le, h'⟩
      · rw [hout ⟨h'.le, by linarith [ht.2, hW.lt_add_one]⟩]; exact hG.mapsTo ht
  refine ⟨G', hG'', hM', ?_, hrel⟩
  have hsplit : {s ∈ Icc a b | deriv G' s = 0} =
      {s ∈ Icc (a + e) (a + 2 * e) | deriv G' s = 0} ∪ {s ∈ Icc a b | deriv G s = 0} := by
    ext s
    simp only [mem_union, mem_ofPred_eq]
    by_cases hs : s ∈ Icc (a + e) (a + 2 * e)
    · have : s ∈ Icc a b := Icc_subset_Icc (by linarith) (by linarith) hs
      simp [hs, this, hmono s hs]
    · suffices hd : s ∈ Icc a b → deriv G' s = deriv G s by
        simp only [hs, false_and, false_or]
        exact and_congr_right fun h => by rw [hd h]
      intro hI
      refine EventuallyEq.deriv_eq ?_
      rcases not_and_or.1 hs with h | h
      · filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (a + 2 * e - 1) (a + e) from
          ⟨by linarith [hI.1, hW.lt_add_one], not_le.1 h⟩)] with x hx using
          hout' (Ioo_subset_Icc_self hx)
      · filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (a + 2 * e) (a + e + 1) from
          ⟨not_le.1 h, by linarith [hI.2, hW.lt_add_one]⟩)] with x hx using
          hout (Ioo_subset_Icc_self hx)
  rw [hsplit, ncard_union_eq (disjoint_left.2 fun s h h' => hmono s h.1 h'.2)
    (finite_of_ncard_ne_zero (by rw [hcard]; norm_num))
    (finite_zeros ((contDiff_infty_iff_deriv.1 hG.smooth).2.differentiable (by simp))
      fun s _ => morse_of_isMorseCurves_replaceHeight hM), hcard, add_comm]

/-- Any two Morse heights in a window are related. -/
theorem rel_of_window (hR : IsMoveInvariant R) (h₁ : IsWindowHeight γ i a b J G₁)
    (hM₁ : IsMorseCurves (Kontsevich.replaceHeight γ i G₁)) (h₂ : IsWindowHeight γ i a b J G₂)
    (hM₂ : IsMorseCurves (Kontsevich.replaceHeight γ i G₂)) :
    R (Kontsevich.replaceHeight γ i G₁) (Kontsevich.replaceHeight γ i G₂) := by
  have climb : ∀ (l : ℕ) G, IsWindowHeight γ i a b J G →
      IsMorseCurves (Kontsevich.replaceHeight γ i G) →
      ∃ G', IsWindowHeight γ i a b J G' ∧ IsMorseCurves (Kontsevich.replaceHeight γ i G') ∧
        {s ∈ Icc a b | deriv G' s = 0}.ncard = {s ∈ Icc a b | deriv G s = 0}.ncard + 2 * l ∧
        R (Kontsevich.replaceHeight γ i G) (Kontsevich.replaceHeight γ i G') := by
    intro l
    induction l with
    | zero => exact fun G hG hM => ⟨G, hG, hM, rfl, hR.equivalence.refl _⟩
    | succ l ih =>
      intro G hG hM
      obtain ⟨G', hG', hM', hc, hr⟩ := ih G hG hM
      obtain ⟨G'', hG'', hM'', hc', hr'⟩ := exists_rel_ncard_add_two hγ hW ha hR hG' hM'
      exact ⟨G'', hG'', hM'', by rw [hc', hc]; ring, hR.equivalence.trans hr hr'⟩
  set k₁ := {s ∈ Icc a b | deriv G₁ s = 0}.ncard
  set k₂ := {s ∈ Icc a b | deriv G₂ s = 0}.ncard
  have hpar : k₁ % 2 = k₂ % 2 := by
    have p₁ := parity_critical hγ hW ha hb h₁ hM₁
    have p₂ := parity_critical hγ hW ha hb h₂ hM₂
    rcases Nat.even_or_odd k₁ with e₁ | e₁ <;> rcases Nat.even_or_odd k₂ with e₂ | e₂ <;>
      simp only [k₁, k₂] at e₁ e₂ ⊢ <;>
      first
      | rw [Nat.even_iff.1 e₁, Nat.even_iff.1 e₂]
      | rw [Nat.odd_iff.1 e₁, Nat.odd_iff.1 e₂]
      | (simp only [e₁.neg_one_pow, e₂.neg_one_pow] at p₁ p₂; linarith)
  obtain ⟨G₁', hG₁', hM₁', hc₁, hr₁⟩ := climb (max k₁ k₂ / 2 - k₁ / 2) G₁ h₁ hM₁
  obtain ⟨G₂', hG₂', hM₂', hc₂, hr₂⟩ := climb (max k₁ k₂ / 2 - k₂ / 2) G₂ h₂ hM₂
  obtain ⟨γ', d₁, d₂⟩ :=
    exists_deformations_of_ncard_eq hγ hW ha hb hG₁' hM₁' hG₂' hM₂' (by omega)
  exact hR.equivalence.trans hr₁ (hR.equivalence.trans (hR.deformation _ _ d₁)
    (hR.equivalence.trans (hR.deformation _ _ d₂) (hR.equivalence.symm hr₂)))

end Canon.Kontsevich
