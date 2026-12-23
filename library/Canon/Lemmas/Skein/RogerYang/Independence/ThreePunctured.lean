/-
Reduced links of the sphere with three punctures are determined by their ends.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Skein.RogerYang.Independence.ArcLoop
import Canon.Lemmas.Skein.RogerYang.Independence.DiscArc
import Canon.Lemmas.Skein.RogerYang.Independence.Layers
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Manifold.Orientation.Sphere

/-!
# The sphere with three punctures

The sphere without a point is a plane.  So on the sphere with three punctures every simple loop
bounds a disc with at most one puncture, and the arcs between two given punctures are isotopic in
the plane left by the third.  Hence a reduced link has no loop and at most one arc, and its class
is determined by its ends.

## Main statements

* `Skein.RogerYang.exists_planeEmbedding_compl`: the sphere without a point is a plane.
* `Skein.RogerYang.mk_eq_of_three_punctures`: reduced links with the same ends have one class.
-/

open scoped Manifold ContDiff Topology
open Set Topology Teichmuller

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- **A sphere without a point is a plane.** -/
theorem exists_planeEmbedding_compl (o : Manifold.Orientation (𝓡 2) Sbar)
    (h : Surface.IsOfType Sbar 0 0 0) (w : Sbar) :
    ∃ e : ℂ → Sbar, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) ∧ range e = {w}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hS : Surface.IsOfType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  obtain ⟨E, -⟩ := Surface.exists_diffeomorph_of_isOfType (Manifold.sphereOrientation 2) o hS h
  let v := E.symm w
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (E ∘ Manifold.sphereBall (n := 2) v ∘ L) := fun z =>
    IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph z)
        (Manifold.isLocalDiffeomorph_sphereBall v (L z))) (E.isLocalDiffeomorph _)
  refine ⟨E ∘ Manifold.sphereBall (n := 2) v ∘ L,
    hloc.isLocalHomeomorph.isOpenEmbedding_of_injective
    (E.injective.comp ((Manifold.injective_sphereBall v).comp L.injective)), hloc.contMDiff,
    fun z => ?_, ?_⟩
  · rw [← IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe hloc (x := z) (by simp)]
    exact (hloc.mfderivToContinuousLinearEquiv (by simp) z).injective
  · rw [range_comp, L.surjective.range_comp, Manifold.range_sphereBall,
      show ⇑E '' {v}ᶜ = (⇑E '' {v})ᶜ from image_compl_eq E.bijective, image_singleton,
      E.apply_symm_apply]

variable [T2Space Sbar] {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {n : ℕ}

/-- In the sphere every simple loop bounds a disc with at most one of three punctures. -/
theorem exists_disc_of_loop (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι 0 3) {k : ℝ → Sbar} (hk : Continuous k)
    (hper : Function.Periodic k 1) (hinj : ∀ s t, k s = k t → ∃ m : ℤ, t = s + m)
    (hmem : ∀ s, k s ∈ range ι) :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧
      (d '' {z | ‖(z : ℂ)‖ < 1} \ range ι).Subsingleton := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hT, -, hfin, hcard⟩ := hS
  obtain ⟨u, v, w, huv, huw, hvw, hV⟩ := ncard_eq_three.1 hcard
  have key : ∀ p ∈ (range ι)ᶜ, ∃ J : Set Sbar, IsOpen J ∧ IsPreconnected J ∧ p ∉ J ∧
      Disjoint J (range k) ∧ closure J ⊆ J ∪ range k ∧
      ∀ a ∈ (range ι)ᶜ, ∀ b ∈ (range ι)ᶜ, a ≠ p → b ≠ p → a ≠ b → a ∈ J ∧ b ∈ J := by
    intro p hp
    obtain ⟨e, heo, -, -, hre⟩ := exists_planeEmbedding_compl o hT p
    have hsub : ∀ s, k s ∈ range e := fun s => by
      rw [hre]
      exact fun h => hp (h ▸ hmem s)
    choose γ hγ using hsub
    let χ : Circle → ℂ := fun z => γ (Classical.choose (Circle.exp_surjective z) / (2 * Real.pi))
    have hγp : Function.Periodic γ 1 := fun s => heo.injective ((hγ _).trans ((hper s).trans
      (hγ s).symm))
    have hγc : Continuous γ := heo.continuous_iff.2 (by
      rw [show e ∘ γ = k from funext hγ]
      exact hk)
    have hχ : ∀ t : ℝ, χ (Circle.exp t) = γ (t / (2 * Real.pi)) := fun t => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Classical.choose_spec
        (Circle.exp_surjective (Circle.exp t)))
      show γ (_ / (2 * Real.pi)) = _
      rw [hm, add_div, mul_div_assoc,
        div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), mul_one]
      simpa using hγp.int_mul m (t / (2 * Real.pi))
    have hχc : Continuous χ := by
      refine (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
        Circle.exp.continuous Circle.exp_surjective).continuous_iff.2 ?_
      rw [show χ ∘ Circle.exp = fun t => γ (t / (2 * Real.pi)) from funext hχ]
      exact hγc.comp (continuous_id.div_const _)
    have hχi : Function.Injective χ := by
      intro a b hab
      obtain ⟨s, rfl⟩ := Circle.exp_surjective a
      obtain ⟨t, rfl⟩ := Circle.exp_surjective b
      rw [hχ, hχ] at hab
      obtain ⟨m, hm⟩ := hinj _ _ ((hγ _).symm.trans ((congrArg e hab).trans (hγ _)))
      refine (Circle.exp_eq_exp.2 ⟨m, ?_⟩).symm
      field_simp at hm
      linarith
    have hrange : e '' range χ = range k := by
      rw [← range_comp]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, (hγ _).symm⟩
      · rintro _ ⟨s, rfl⟩
        refine ⟨Circle.exp (2 * Real.pi * s), ?_⟩
        rw [Function.comp_apply, hχ, mul_div_cancel_left₀ _
          (mul_ne_zero two_ne_zero Real.pi_ne_zero), hγ]
    obtain ⟨f, hf, himg, hcell⟩ := Jordan.exists_isEmbedding_closedBall hχc hχi
    have hdisj : Disjoint (e '' Jordan.inside (range χ)) (range k) := by
      rw [← hrange, disjoint_image_iff heo.injective]
      exact Jordan.disjoint_inside _
    have hball : e '' (f '' {z | ‖(z : ℂ)‖ < 1}) ⊆ e '' Jordan.inside (range χ) := by
      refine image_mono fun y hy => ?_
      have hyc : y ∈ Jordan.cell (range χ) := hcell ▸ image_subset_range _ _ hy
      refine hyc.resolve_right fun hyr => ?_
      rw [← himg] at hyr
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', hzz⟩ := hyr
      exact (ne_of_lt hz) (hf.injective hzz ▸ hz')
    refine ⟨e '' Jordan.inside (range χ),
      heo.isOpenMap _ (Jordan.isOpen_inside (isCompact_range hχc).isClosed),
      ((Jordan.isConnected_inside_range hχc hχi).isPreconnected.image _
        heo.continuous.continuousOn), fun hpJ => ?_, hdisj, ?_, fun a ha b hb hap hbp hab => ?_⟩
    · exact hre.le (image_subset_range _ _ hpJ) rfl
    · have hc : IsClosed (e '' Jordan.cell (range χ)) := by
        rw [← hcell]
        exact ((isCompact_range hf.continuous).image heo.continuous).isClosed
      refine (closure_minimal (image_mono (Jordan.inside_subset_cell _)) hc).trans ?_
      rw [Jordan.cell, image_union, hrange]
    obtain ⟨y, y', hy, hy', hne⟩ : ∃ y, ∃ y', y ∈ e '' (f '' {z | ‖(z : ℂ)‖ < 1}) \ range ι ∧
        y' ∈ e '' (f '' {z | ‖(z : ℂ)‖ < 1}) \ range ι ∧ y ≠ y' := by
      have h1 := hno ⟨e ∘ f, heo.continuous.comp hf.continuous⟩ (heo.isEmbedding.comp hf) (by
        rw [ContinuousMap.coe_mk, image_comp, himg, hrange])
      obtain ⟨y, hy, y', hy', hne⟩ := h1
      simp only [ContinuousMap.coe_mk, image_comp] at hy hy'
      exact ⟨y, y', hy, hy', hne⟩
    have hsub' : ∀ z ∈ e '' (f '' {z | ‖(z : ℂ)‖ < 1}) \ range ι,
        z ∈ e '' Jordan.inside (range χ) ∧ z ∈ ({u, v, w} : Set Sbar) ∧ z ≠ p := fun z hz =>
      ⟨hball hz.1, hV ▸ hz.2, fun h => hre.le (image_subset_range _ _ hz.1) h⟩
    obtain ⟨hyJ, hy3, hyp⟩ := hsub' y hy
    obtain ⟨hy'J, hy'3, hy'p⟩ := hsub' y' hy'
    rw [hV] at hp ha hb
    simp only [mem_insert_iff, mem_singleton_iff] at hp ha hb hy3 hy'3
    constructor
    · by_cases hay : a = y
      · exact hay ▸ hyJ
      · by_cases hay' : a = y'
        · exact hay' ▸ hy'J
        · grind
    · by_cases hby : b = y
      · exact hby ▸ hyJ
      · by_cases hby' : b = y'
        · exact hby' ▸ hy'J
        · grind
  have hu : u ∈ (range ι)ᶜ := hV ▸ by simp
  have hv : v ∈ (range ι)ᶜ := hV ▸ by simp
  have hw : w ∈ (range ι)ᶜ := hV ▸ by simp
  obtain ⟨J, hJo, hJc, hJw, hJd, -, hJ⟩ := key w hw
  obtain ⟨J', hJ'o, -, hJ'u, hJ'd, hJ'cl, hJ'⟩ := key u hu
  obtain ⟨huJ, hvJ⟩ := hJ u hu v hv huw hvw huv
  have hvJ' := (hJ' v hv w hw huv.symm huw.symm hvw).1
  refine hJ'u (hJc.subset_of_closure_inter_subset hJ'o ⟨v, hvJ, hvJ'⟩ ?_ huJ)
  rintro y ⟨hy, hyJ⟩
  exact (hJ'cl hy).resolve_right fun hy' => disjoint_left.1 hJd hyJ hy'

open ArcDetermined in
omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [TopologicalSpace U] in
/-- A regular arc inside a set that meets the punctures only in the ends of the arc is flat. -/
theorem isFlatArc_of_injOn {V : Set Sbar} {δ : ℝ → Sbar} {a b : Sbar} (ha : a ∈ V) (hb : b ∈ V)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ δ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) δ (Icc 0 1) t ≠ 0)
    (hi : InjOn δ (Icc 0 1)) (h0 : δ 0 = a) (h1 : δ 1 = b)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ V → δ t = a ∨ δ t = b) : IsFlatArc V δ := by
  refine ⟨hsm, hd, hi, fun t ht => ⟨fun htV => ?_, ?_⟩⟩
  · rcases hV t ht htV with h | h
    · exact Or.inl (hi ht (left_mem_Icc.2 zero_le_one) (h.trans h0.symm))
    · exact Or.inr (hi ht (right_mem_Icc.2 zero_le_one) (h.trans h1.symm))
  · rintro (rfl | rfl)
    exacts [h0.symm ▸ ha, h1.symm ▸ hb]

open ArcDetermined in
omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [TopologicalSpace U] in
/-- The reverse of a flat arc is flat. -/
theorem isFlatArc_reverse {δ : ℝ → Sbar} {V : Set Sbar} (h : IsFlatArc V δ) :
    IsFlatArc V fun t => δ (1 - t) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hreg : IsRegularArc δ 0 1 := ⟨zero_lt_one, h.contMDiffOn, fun t ht e =>
    h.mfderivWithin_ne t ht (ContinuousLinearMap.ext_ring e), h.injOn⟩
  have hrev : IsRegularArc (fun t => δ (-1 * t + 1)) 0 1 :=
    hreg.comp_affine (a' := 0) (b' := 1) zero_lt_one (by norm_num)
      fun t ht => by simpa [neg_add_eq_sub] using hm t ht
  have e : (fun t : ℝ => δ (1 - t)) = fun t => δ (-1 * t + 1) :=
    funext fun t => congrArg δ (by ring)
  rw [e]
  refine isFlatArc_of_injOn (a := δ 1) (b := δ 0) ((h.mem_iff 1 (by norm_num)).2 (Or.inr rfl))
    ((h.mem_iff 0 (by norm_num)).2 (Or.inl rfl)) hrev.contMDiffOn
    (fun t ht h0 => hrev.mfderivWithin_ne_zero t ht (by rw [h0]; rfl)) hrev.injOn
    (by norm_num) (by norm_num) fun t ht htV => ?_
  have ht' : -1 * t + 1 ∈ Icc (0 : ℝ) 1 := by simpa [neg_add_eq_sub] using hm t ht
  rcases (h.mem_iff _ ht').1 htV with h | h
  · exact Or.inr (congrArg δ h)
  · exact Or.inl (congrArg δ h)

open ArcDetermined in
/-- **Reduced links with the same ends on the sphere with three punctures have one class.** -/
theorem mk_eq_of_three_punctures (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι 0 3) {L L' : Link (range ι)ᶜ} {p q p' q' : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}
    {c' : Fin p' → ℝ × ℝ → Sbar × ℝ} {a' : Fin q' → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless c a) (he : IsEssentialParam L c a) (ha : Span.HasSimpleEnds a)
    (hL' : L'.IsCrossingless c' a') (he' : IsEssentialParam L' c' a')
    (ha' : Span.HasSimpleEnds a')
    (hends : (range fun e : Fin q × Bool => Straighten.endPoint (a e.1) e.2) =
      range fun e : Fin q' × Bool => Straighten.endPoint (a' e.1) e.2) :
    LinkClass.mk L = LinkClass.mk L' := by
  obtain ⟨h, -, eL⟩ := mk_eq_layer hL ha
  obtain ⟨h', -, eL'⟩ := mk_eq_layer hL' ha'
  rw [eL, eL']
  have hnoloop : ∀ {r : ℕ} {k : Fin r → ℝ → Sbar} {s : ℕ} {δ : Fin s → ℝ → Sbar},
      IsCurveSystem (range ι)ᶜ k δ →
      (∀ i, ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range (k i) ∧
        (d '' {z | ‖(z : ℂ)‖ < 1} \ range ι).Subsingleton) → r = 0 := by
    intro r k s δ hk hne
    by_contra hr
    let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    exact hne i (exists_disc_of_loop o hS (hk.loop i).contMDiff.continuous (hk.loop i).periodic
      (hk.loop i).inj fun t => not_not.1 ((hk.loop i).not_mem t))
  obtain rfl := hnoloop h he.2.2
  obtain rfl := hnoloop h' he'.2.2
  have hE : ∀ {s : ℕ} {b : Fin s → ℝ × ℝ → Sbar × ℝ}, Span.HasSimpleEnds b →
      (range fun e : Fin s × Bool => Straighten.endPoint (b e.1) e.2).ncard = 2 * s :=
    fun {s b} hb => by rw [ncard_range_of_injective hb]; simp [mul_comm]
  obtain rfl : q = q' := by
    have h1 := hE ha
    rw [hends, hE ha'] at h1
    omega
  have hq : q ≤ 1 := by
    have hsub : (range fun e : Fin q × Bool => Straighten.endPoint (a e.1) e.2) ⊆ (range ι)ᶜ := by
      rintro _ ⟨e, rfl⟩
      have hcore := core_endPoint (a e.1) (t := if e.2 then 1 else 0) (by cases e.2 <;> simp)
      have hv := ((h.arc e.1).mem_iff (if e.2 then 1 else 0) (by cases e.2 <;> simp)).2
        (by cases e.2 <;> simp)
      rw [hcore] at hv
      cases hb : e.2 <;> simpa [hb] using hv
    have h1 := ncard_le_ncard hsub hS.2.2.1
    rw [hE ha, hS.2.2.2] at h1
    omega
  interval_cases q
  · exact congrArg LinkClass.mk (layer_congr h h' (fun i => i.elim0) fun j => j.elim0)
  set δ := core (a 0) with hδ
  have hδ0 : δ 0 = Straighten.endPoint (a 0) false := core_endPoint (a 0) (Or.inl rfl) |>.trans
    (by simp)
  have hδ1 : δ 1 = Straighten.endPoint (a 0) true := core_endPoint (a 0) (Or.inr rfl) |>.trans
    (by simp)
  have h0' : core (a' 0) 0 = Straighten.endPoint (a' 0) false :=
    core_endPoint (a' 0) (Or.inl rfl) |>.trans (by simp)
  have h1' : core (a' 0) 1 = Straighten.endPoint (a' 0) true :=
    core_endPoint (a' 0) (Or.inr rfl) |>.trans (by simp)
  -- the other parametrisation runs the same way
  obtain ⟨δ', hδ', hδ'0, hδ'1, hδ'im⟩ : ∃ δ' : ℝ → Sbar, IsFlatArc (range ι)ᶜ δ' ∧ δ' 0 = δ 0 ∧
      δ' 1 = δ 1 ∧ δ' '' Icc 0 1 = core (a' 0) '' Icc 0 1 := by
    have hmem : ∀ b, ∃ b', Straighten.endPoint (a 0) b = Straighten.endPoint (a' 0) b' :=
      fun b => by
        obtain ⟨⟨j, b'⟩, hb⟩ : Straighten.endPoint (a 0) b ∈
            range fun e : Fin 1 × Bool => Straighten.endPoint (a' e.1) e.2 :=
          hends ▸ ⟨(0, b), rfl⟩
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact ⟨b', hb.symm⟩
    obtain ⟨b₀, hb₀⟩ := hmem false
    obtain ⟨b₁, hb₁⟩ := hmem true
    have hne : b₀ ≠ b₁ := fun e => by
      have := @ha ((0 : Fin 1), false) (0, true) (hb₀.trans (e ▸ hb₁.symm))
      simp at this
    cases b₀ <;> cases b₁ <;> try exact absurd rfl hne
    · exact ⟨core (a' 0), h'.arc 0, by rw [hδ0, h0', hb₀], by rw [hδ1, h1', hb₁], rfl⟩
    · refine ⟨fun t => core (a' 0) (1 - t), isFlatArc_reverse (h'.arc 0),
        by simp only [sub_zero]; rw [hδ0, h1', hb₀],
        by simp only [sub_self]; rw [hδ1, h0', hb₁], ?_⟩
      rw [show (fun t => core (a' 0) (1 - t)) = core (a' 0) ∘ fun t => 1 - t from rfl, image_comp,
        image_const_sub_Icc]
      norm_num
  have hsys' : IsCurveSystem (range ι)ᶜ (fun i => core (c' i)) (fun _ : Fin 1 => δ') :=
    ⟨fun i => i.elim0, fun _ => hδ'⟩
  rw [show layer h' = layer hsys' from layer_congr h' hsys' (fun i => i.elim0) fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hδ'im.symm]
  -- the plane left by the third puncture
  have hδV : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ (range ι)ᶜ → δ t = δ 0 ∨ δ t = δ 1 := fun t ht hv => by
    rcases ((h.arc 0).mem_iff t ht).1 hv with e | e
    exacts [Or.inl (congrArg δ e), Or.inr (congrArg δ e)]
  have hd0 : δ 0 ∈ (range ι)ᶜ := ((h.arc 0).mem_iff 0 (by norm_num)).2 (Or.inl rfl)
  have hd1 : δ 1 ∈ (range ι)ᶜ := ((h.arc 0).mem_iff 1 (by norm_num)).2 (Or.inr rfl)
  have hd01 : δ 0 ≠ δ 1 := fun e =>
    zero_ne_one ((h.arc 0).injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
  obtain ⟨w, hw, hw0, hw1, hthree⟩ : ∃ w ∈ (range ι)ᶜ, w ≠ δ 0 ∧ w ≠ δ 1 ∧
      ∀ y ∈ (range ι)ᶜ, y ≠ w → y = δ 0 ∨ y = δ 1 := by
    obtain ⟨-, -, hfin, hcard⟩ := hS
    obtain ⟨u, v, w, huv, huw, hvw, hV⟩ := ncard_eq_three.1 hcard
    rw [hV] at hd0 hd1 ⊢
    simp only [mem_insert_iff, mem_singleton_iff] at hd0 hd1 ⊢
    rcases hd0 with e0 | e0 | e0 <;> rcases hd1 with e1 | e1 | e1 <;>
      first
      | exact absurd (e0.trans e1.symm) hd01
      | exact ⟨u, Or.inl rfl, by grind, by grind, by grind⟩
      | exact ⟨v, Or.inr (Or.inl rfl), by grind, by grind, by grind⟩
      | exact ⟨w, Or.inr (Or.inr rfl), by grind, by grind, by grind⟩
  obtain ⟨e, heo, hes, hed, hre⟩ := exists_planeEmbedding_compl o hS.1 w
  have hmaps : ∀ {δ₀ : ℝ → Sbar}, IsFlatArc (range ι)ᶜ δ₀ → δ₀ 0 = δ 0 → δ₀ 1 = δ 1 →
      MapsTo δ₀ (Icc 0 1) (range e) := by
    intro δ₀ h₀ e0 e1 t ht
    rw [hre]
    intro hwt
    rw [mem_singleton_iff] at hwt
    rcases (h₀.mem_iff t ht).1 (by rw [hwt]; exact hw) with rfl | rfl
    exacts [hw0 (hwt.symm.trans e0), hw1 (hwt.symm.trans e1)]
  have hinjd : ∀ {δ₀ : ℝ → Sbar}, IsFlatArc (range ι)ᶜ δ₀ → ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) δ₀ (Icc 0 1) t) := by
    intro δ₀ h₀ t ht (x : ℝ) (y : ℝ) hxy
    by_contra hne
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) δ₀ (Icc 0 1) t
    refine h₀.mfderivWithin_ne t ht ?_
    show D = 0
    refine ContinuousLinearMap.ext_ring ?_
    have hxy' : D (x : ℝ) = D (y : ℝ) := hxy
    have h2 : D (((x : ℝ) - y) • (1 : ℝ)) = 0 := by
      rw [smul_eq_mul, mul_one, map_sub, hxy', sub_self]
    rw [map_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨H, hH, hHs, hH0, hH1⟩ := Independence.exists_arc_isotopy heo hes hed
    (h.arc 0).contMDiffOn (h.arc 0).injOn (hinjd (h.arc 0)) (hmaps (h.arc 0) rfl rfl)
    hδ'.contMDiffOn hδ'.injOn (hinjd hδ') (hmaps hδ' hδ'0 hδ'1) hδ'0.symm hδ'1.symm
  have hsysH : ∀ u ∈ Icc (0 : ℝ) 1, IsCurveSystem (range ι)ᶜ
      (fun i : Fin 0 => Fin.elim0 (α := ℝ → Sbar) i) (fun _ : Fin 1 => H u) := by
    refine fun u _ => ⟨fun i => i.elim0, fun _ => ?_⟩
    obtain ⟨hi, hd, e0, e1, hr⟩ := hHs u
    refine isFlatArc_of_injOn hd0 hd1 ?_ (fun t ht hz => ?_) hi e0 e1 fun t ht hv =>
      hthree _ hv fun hw' => hre.le (hr t) hw'
    · exact hH.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun t ht => ⟨trivial, ht⟩
    · have := @hd t ht (1 : ℝ) 0 (by rw [hz]; rfl)
      exact one_ne_zero (α := ℝ) this
  have hfam := mk_layer_eq_of_family (Γ := fun _ i => Fin.elim0 (α := ℝ → Sbar) i)
    (Δ := fun u _ => H u) (fun i => i.elim0) (fun _ => hH) hsysH
  rw [show layer h = layer (hsysH 0 (left_mem_Icc.2 zero_le_one)) from
      layer_congr _ _ (fun i => i.elim0) fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact (image_congr fun t ht => (hH0 ht)).symm,
    show layer hsys' = layer (hsysH 1 (right_mem_Icc.2 zero_le_one)) from
      layer_congr _ _ (fun i => i.elim0) fun j => (image_congr fun t ht => (hH1 ht)).symm]
  exact hfam

end Skein.RogerYang
