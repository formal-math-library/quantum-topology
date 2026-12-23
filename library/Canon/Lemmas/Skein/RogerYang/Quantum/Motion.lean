/-
Motions of space around the axis of a ball as isotopies of links.
-/
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup

/-!
# Motions inside a ball around a line over a puncture

A compactly supported isotopy of `ℝ³` which keeps the third axis, pushed through a ball with a
line over a puncture as axis, keeps every line over a puncture and the order of heights on it, so
it moves a link to an isotopic link, which has as many arcs.  The ball may run upside down along
its axis.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsMotion.of_fst_apply`: what it takes to be a motion.
* `Skein.RogerYang.Quantum.IsLinkParam.comp_motion`: parameters moved by a motion.
* `Skein.RogerYang.Quantum.IsLineBall`: an injective ball with a line over a puncture as axis.
* `Skein.RogerYang.Quantum.IsLineBall.exists_motion`: the motion of such a ball.
* `Skein.RogerYang.Quantum.IsLineBall.exists_link_motion`: the moved link.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- A smooth family of diffeomorphisms of the thickened surface which keeps the lines over the
punctures and the order of heights on them. -/
structure IsMotion (V : Set Sbar)
    (Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ)) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
    fun z : ℝ × Sbar × ℝ => Ξ z.1 z.2
  apply_zero : ∀ x, Ξ 0 x = x
  fst_mem_iff : ∀ s x, (Ξ s x).1 ∈ V ↔ x.1 ∈ V
  fst_apply : ∀ s x, x.1 ∈ V → (Ξ s x).1 = x.1
  strictMono : ∀ s, ∀ w ∈ V, StrictMono fun y : ℝ => (Ξ s (w, y)).2

variable {Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ)}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Parameters of a link moved by a motion are parameters of a link. -/
theorem IsLinkParam.comp_motion (h : IsLinkParam V c a) (hΞ : IsMotion V Ξ) (s : ℝ) :
    IsLinkParam V (fun i => Ξ s ∘ c i) (fun j => Ξ s ∘ a j) := by
  obtain ⟨⟨b1, b2, b3, b4, -⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hs := (Ξ s).contMDiff
  have hd : ∀ x, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Ξ s) x) :=
    fun x => ((Ξ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨⟨fun i => hs.comp (b1 i), fun i t u => congrArg (Ξ s) (b2 i t u), fun i t u hu => ?_,
      fun i i' t u t' u' hu hu' e => b4 i i' t u t' u' hu hu' ((Ξ s).injective e),
      fun i t u _ => BoundarylessManifold.isInteriorPoint⟩, ?_,
    fun j => hs.comp_contMDiffOn (h3 j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => h5 j j' p hp p' hp' ((Ξ s).injective e),
    fun j p hp => (hΞ.fst_mem_iff s _).trans (h6 j p hp), fun j t ht u hu => ?_,
    fun j t ht u hu u' hu' hlt => ?_, ?_⟩
  · rw [mfderiv_comp _ (hs.mdifferentiableAt (by simp)) ((b1 i).mdifferentiableAt (by simp))]
    exact (hd _).comp (b3 i t u hu)
  · rintro _ ⟨i, t, u, hu, rfl⟩ hV
    exact h2 _ ⟨i, t, u, hu, rfl⟩ ((hΞ.fst_mem_iff s _).1 hV)
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn p hp
    rw [mfderiv_comp_mfderivWithin _ (hs.mdifferentiableAt (by simp))
      ((h3 j p hp).mdifferentiableWithinAt (by simp)) hu]
    exact (hd _).comp (h4 j p hp)
  · have hmem : ∀ u ∈ Icc (-1 : ℝ) 1, (a j (t, u)).1 ∈ V := fun u hu =>
      (h6 j (t, u) ⟨by rcases ht with rfl | rfl <;> norm_num, hu⟩).2 ht
    simp only [comp_apply, hΞ.fst_apply s _ (hmem u hu),
      hΞ.fst_apply s _ (hmem 0 (by norm_num))]
    exact h7 j t ht u hu
  · have hmem : (a j (t, u)).1 ∈ V :=
      (h6 j (t, u) ⟨by rcases ht with rfl | rfl <;> norm_num, hu⟩).2 ht
    have he : (a j (t, u')).1 = (a j (t, u)).1 := (h7 j t ht u' hu').trans (h7 j t ht u hu).symm
    have := hΞ.strictMono s _ hmem (h8 j t ht hu hu' hlt)
    simp only [comp_apply] at this ⊢
    rwa [show ((a j (t, u)).1, (a j (t, u')).2) = a j (t, u') from Prod.ext he.symm rfl] at this
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact disjoint_image_of_injective (Ξ s).injective h9

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A smooth family of diffeomorphisms from the identity which keeps every line over a puncture
is a motion: the order of heights on the lines cannot change. -/
theorem IsMotion.of_fst_apply
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × Sbar × ℝ => Ξ z.1 z.2)
    (h0 : ∀ x, Ξ 0 x = x) (hiff : ∀ s x, (Ξ s x).1 ∈ V ↔ x.1 ∈ V)
    (hfst : ∀ s x, x.1 ∈ V → (Ξ s x).1 = x.1) : IsMotion V Ξ := by
  refine ⟨hΞ, h0, hiff, hfst, fun s w hw => ?_⟩
  have hcont : Continuous fun q : ℝ × ℝ => (Ξ q.1 (w, q.2)).2 :=
    continuous_snd.comp (hΞ.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  have hinj : ∀ t, Injective fun y : ℝ => (Ξ t (w, y)).2 := fun t y y' e => by
    have e' : Ξ t (w, y) = Ξ t (w, y') :=
      Prod.ext ((hfst t (w, y) hw).trans (hfst t (w, y') hw).symm) e
    exact congrArg Prod.snd ((Ξ t).injective e')
  have hc : ∀ t, Continuous fun y : ℝ => (Ξ t (w, y)).2 := fun t =>
    hcont.comp (continuous_const.prodMk continuous_id)
  refine ((hc s).strictMono_of_inj (hinj s)).resolve_right fun hanti => ?_
  have h1 : (Ξ s (w, 1)).2 - (Ξ s (w, 0)).2 < 0 := sub_neg.2 (hanti zero_lt_one)
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := s) (b := 0)
    (f := fun t => (Ξ t (w, 1)).2 - (Ξ t (w, 0)).2)
    ((hcont.comp (continuous_id.prodMk continuous_const)).sub
      (hcont.comp (continuous_id.prodMk continuous_const))).continuousOn
    (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨h1.le, by simp [h0]⟩))
  exact one_ne_zero (hinj t (sub_eq_zero.1 ht))

/-- A moved link: the image of the link, isotopic to it, with as many arcs. -/
theorem IsMotion.exists_link (hΞ : IsMotion V Ξ) (L : Link V) :
    ∃ L' : Link V, L'.1 = Ξ 1 '' L.1 ∧ LinkClass.mk L = LinkClass.mk L' ∧
      ∀ N, HasArcsBelow N L → HasArcsBelow N L' := by
  obtain ⟨n, m, c, a, h, e⟩ := L.2
  have hset : ∀ {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (s : ℝ),
      bandSystemSet (fun i => Ξ s ∘ c i) (fun j => Ξ s ∘ a j) = Ξ s '' bandSystemSet c a :=
    fun c a s => TangleStack.bandSystemSet_comp (Ξ s) c a
  refine ⟨⟨Ξ 1 '' L.1, n, m, _, _, IsLinkParam.comp_motion h hΞ 1,
      (congrArg (Ξ 1 '' ·) e).trans (hset c a 1).symm⟩, rfl,
    Quot.sound ⟨n, m, fun u i => Ξ u ∘ c i, fun u j => Ξ u ∘ a j, ⟨fun i => ?_, fun j => ?_⟩,
      fun u _ => IsLinkParam.comp_motion h hΞ u, ?_, ?_⟩, ?_⟩
  · exact hΞ.contMDiff.comp (contDiff_fst.contMDiff.prodMk ((h.1.1 i).comp contDiff_snd.contMDiff))
  · exact hΞ.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · rw [hset, e]
    simp [hΞ.apply_zero]
  · change Ξ 1 '' L.1 = _
    rw [hset, e]
  · rintro N ⟨n', m', c', a', hm, h', e'⟩
    exact ⟨n', m', _, _, hm, IsLinkParam.comp_motion h' hΞ 1,
      (congrArg (Ξ 1 '' ·) e').trans (hset c' a' 1).symm⟩

variable {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- An injective oriented ball with the line over the puncture `v` as axis, which meets no other
line over a puncture.  An axis ball is one, and so is an axis ball turned upside down. -/
structure IsLineBall (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) : Prop where
  isOrientedBall : IsOrientedBall (thickenedOrientation o) φ
  injective : Injective φ
  mem_iff : ∀ p, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0
  fst_axis : ∀ z : ℝ, (φ !₂[0, 0, z]).1 = v

omit [T2Space Sbar] in
theorem IsAxisBall.isLineBall (hφ : IsAxisBall o V v φ) : IsLineBall o V v φ :=
  ⟨hφ.isOrientedBall, hφ.injective, hφ.mem_iff, hφ.fst_axis⟩

omit [T2Space Sbar] in
/-- A ball around a line over a puncture is a local diffeomorphism. -/
theorem IsLineBall.isLocalDiffeomorph (hφ : IsLineBall o V v φ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ :=
  isLocalDiffeomorph_of_preserves hφ.isOrientedBall.1 hφ.isOrientedBall.2.1

/-- **The motion of a ball around a line over a puncture.**  A compactly supported
isotopy of `ℝ³` which keeps the axis gives a motion that acts on the ball as the isotopy and fixes
the points outside the image of the support. -/
theorem IsLineBall.exists_motion (hφ : IsLineBall o V v φ)
    {D : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hD : Fibred.IsCompactIsotopy D K)
    (haxis : ∀ s p, (D s p 0 = 0 ∧ D s p 1 = 0) ↔ (p 0 = 0 ∧ p 1 = 0)) :
    ∃ Ξ, IsMotion V Ξ ∧ (∀ s p, Ξ s (φ p) = φ (D s p)) ∧
      ∀ s x, x ∉ φ '' K → Ξ s x = x := by
  obtain ⟨Ξ, hΞ, h0, hval, hout⟩ := Fibred.exists_diffeomorph_family_of_isCompactIsotopy
    hφ.injective hφ.isLocalDiffeomorph hD
  have hfix : ∀ s x, x ∉ range φ → Ξ s x = x := fun s x hx =>
    hout s x fun h => hx (image_subset_range φ K h)
  have hv : ∀ p, p 0 = 0 ∧ p 1 = 0 → (φ p).1 = v := fun p hp => by
    have e : p = !₂[0, 0, p 2] := by ext k; fin_cases k <;> simp [hp]
    rw [e]
    exact hφ.fst_axis _
  have hfst : ∀ s x, x.1 ∈ V → (Ξ s x).1 = x.1 := fun s x hx => by
    by_cases hr : x ∈ range φ
    · obtain ⟨p, rfl⟩ := hr
      have hp := (hφ.mem_iff p).1 hx
      rw [hval, hv _ hp, hv _ ((haxis s p).2 hp)]
    · rw [hfix s x hr]
  refine ⟨Ξ, IsMotion.of_fst_apply hΞ h0 (fun s x => ?_) hfst, hval, hout⟩
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    rw [hval, hφ.mem_iff, hφ.mem_iff]
    exact haxis s p
  · rw [hfix s x hr]

/-- **Moving a link in a ball around a line over a puncture.**  An isotopy supported in
the standard ball moves a link to an isotopic link with as many arcs, equal to it outside the ball
and moved by the last map of the isotopy inside. -/
theorem IsLineBall.exists_link_motion (hφ : IsLineBall o V v φ)
    {D : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hD : Fibred.IsCompactIsotopy D K)
    (hK : K ⊆ standardBall)
    (haxis : ∀ s p, (D s p 0 = 0 ∧ D s p 1 = 0) ↔ (p 0 = 0 ∧ p 1 = 0))
    (L : Link V) {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : L.1 ∩ φ '' standardBall = φ '' A) (hB : D 1 '' A = B) :
    ∃ (Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ))
      (L' : Link V), IsMotion V Ξ ∧ L'.1 = Ξ 1 '' L.1 ∧ (∀ p, Ξ 1 (φ p) = φ (D 1 p)) ∧
      (∀ x, x ∉ φ '' standardBall → Ξ 1 x = x) ∧
      L'.1 ∩ φ '' standardBall = φ '' B ∧ L'.1 \ φ '' standardBall = L.1 \ φ '' standardBall ∧
      LinkClass.mk L = LinkClass.mk L' ∧ ∀ N, HasArcsBelow N L → HasArcsBelow N L' := by
  obtain ⟨Ξ, hΞ, hval, hout⟩ := hφ.exists_motion hD haxis
  obtain ⟨L', hL', hmk, harcs⟩ := hΞ.exists_link L
  have hfix : ∀ x, x ∉ φ '' standardBall → Ξ 1 x = x :=
    fun x hx => hout 1 x fun h => hx (image_mono hK h)
  have hinj : Injective (Ξ 1 : Sbar × ℝ → Sbar × ℝ) := (Ξ 1).injective
  have hsurj : Surjective (Ξ 1 : Sbar × ℝ → Sbar × ℝ) := (Ξ 1).surjective
  have hball : Ξ 1 '' (φ '' standardBall) = φ '' standardBall := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      exact hn ((hinj (hfix _ hn)).symm ▸ hx)
    · obtain ⟨y, rfl⟩ := (Ξ 1).surjective x
      refine ⟨y, ?_, rfl⟩
      by_contra hn
      exact hn (hfix y hn ▸ hx)
  refine ⟨Ξ, L', hΞ, hL', hval 1, hfix, ?_, ?_, hmk, harcs⟩
  · rw [hL']
    conv_lhs => rw [← hball]
    rw [← image_inter hinj, hA, image_image, ← hB, image_image]
    simp only [hval]
  · rw [hL']
    conv_lhs => rw [← hball]
    rw [← image_sdiff hinj]
    refine (image_congr fun x hx => hfix x hx.2).trans (image_id _)

end Skein.RogerYang.Quantum
