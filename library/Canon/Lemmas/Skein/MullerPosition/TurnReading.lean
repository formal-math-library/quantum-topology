/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TurnAngle
import Canon.Lemmas.Skein.MullerPosition.TurnBand
import Canon.Lemmas.Skein.Wall.ConvexFraming

/-!
# Every germ is framed by turning bands

A germ of a tangle with immersed shadows whose arcs are vertical ribbons near their ends is, up
to a homotopy of its framing, a system of turning bands over its cores: the angle is that of the
transversal in the frame of the normal field and the vertical.

## Main results

* `Skein.KRel.exists_isTurn_angle`: the angles.
* `Skein.KRel.IsTangleGerm.exists_turn_framingHomotopic`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Manifold

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {δ w : ℝ} {Φs : Fin n ⊕ Fin m → ℝ × ℝ → S}

/-- At a parameter in the middle the band of a core is smooth and its shadow runs along the
field. -/
theorem IsTangleGerm.middle_data (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ)
    {Φ : ℝ × ℝ → S} {k : Fin n ⊕ Fin m} (hΦ : IsNormalField (coreShadow c a k) (midDom δ k) Φ)
    {s : ℝ} (hs : s ∈ midDom (n := n) (m := m) δ k) :
    coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) ∧
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k) (s, 0) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (s, 0)) ∧
      ∀ᶠ r in 𝓝 s, (Sum.elim c a k (r, 0)).1 = Φ (r, 0) := by
  have hn : coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
    prod_mem_nhds (Filter.mem_of_superset ((isOpen_innerDom k).mem_nhds
      (midDom_subset_innerDom hδ.le k hs)) (innerDom_subset k)) Filter.univ_mem
  have hsm := (IsTangleGerm.contMDiffOn_sum (γ := Sum.elim c a) hg k).contMDiffAt hn
  refine ⟨hn, hsm, ?_, ?_⟩
  · have h := hg.injective_modelDerivWithin k
      (innerDom_subset k (midDom_subset_innerDom hδ.le k hs))
    rw [modelDerivWithin, mfderivWithin_of_mem_nhds hn] at h
    exact h
  · filter_upwards [(isOpen_midDom δ k).mem_nhds hs] with r hr
    rw [hΦ.core r hr]
    cases k <;> rfl

/-- Where the band is a vertical ribbon its direction is the vertical. -/
theorem turnCoord_of_vertical {g : ℝ × ℝ → S × ℝ} {γ : ℝ → S} {η : ℝ → ℝ} {Φ : ℝ × ℝ → S}
    {s : ℝ} (hev : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), g q = (γ q.1, η q.1 + q.2))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s) (hη : DifferentiableAt ℝ η s) :
    turnSide g Φ s = 0 ∧ turnUp g Φ s = 1 := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
    hasFDerivAt_fst
  set Γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s with hΓ
  have h1 := hγ.hasMFDerivAt.comp (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ) hfst.hasMFDerivAt
  have hV : shadowVec (fun q => (g q).1) s (0, 1) = 0 := by
    rw [shadowVec, (h1.congr_of_eventuallyEq (hev.mono fun q hq => congrArg Prod.fst hq)).mfderiv]
    exact Γ.map_zero
  have h2 := ((hη.hasDerivAt.hasFDerivAt).comp (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ)
    hfst).fun_add (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((s, 0) : ℝ × ℝ)))
  have hH : fderiv ℝ (fun q => (g q).2) (s, 0) (0, 1) = 1 := by
    rw [(h2.congr_of_eventuallyEq (hev.mono fun q hq => congrArg Prod.snd hq)).fderiv]
    simp
  constructor
  · rw [turnSide, hV]
    simp [Diagram.planeDet]
  · rw [turnUp, turnAlong, hV, hH]
    simp [Diagram.planeDet]

/-- The transversal of a turning band in the middle. -/
theorem IsTangleGerm.bandVec_turnBands_snd (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ)
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    {φ : Fin n ⊕ Fin m → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ midDom (n := n) (m := m) δ k) :
    bandVec (turnBands c a δ Φs φ k) s (0, 1) =
      (sin (φ k s) • shadowVec (Φs k) s (0, 1), cos (φ k s)) := by
  have hn : coreDom (n := n) (m := m) k ∈ 𝓝 s :=
    Filter.mem_of_superset ((isOpen_innerDom k).mem_nhds (midDom_subset_innerDom hδ.le k hs))
      (innerDom_subset k)
  have hd := hasMFDerivAt_turnBand (γ := coreShadow c a k) (η := fun s => (core c a k s).2)
    (φ := φ k) (isOpen_midDom δ k) hs ((hΦ k).contMDiff.mdifferentiable (by simp) _)
    (((hg.contDiffOn_coreHeight k).differentiableOn (by simp)).differentiableAt hn)
    ((hφ k).differentiable (by simp) s)
  rw [bandVec, show turnBands c a δ Φs φ k = turnBand _ _ _ _ _ from rfl, hd.mfderiv]
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φs k) (s, 0) with hL
  refine Prod.ext ?_ ?_
  · show L (0, sin (φ k s) • (1 : ℝ)) = sin (φ k s) • L (0, 1)
    rw [← L.map_smul]
    simp
  · show deriv (fun s => (core c a k s).2) s • (0 : ℝ) + cos (φ k s) • (1 : ℝ) = cos (φ k s)
    simp

variable [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differentials of a periodic map along the core are periodic. -/
theorem mfderiv_add_one_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : ℝ × ℝ → M} (hf : MDifferentiable 𝓘(ℝ, ℝ × ℝ) J f)
    (hper : ∀ s u, f (s + 1, u) = f (s, u)) (s : ℝ) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J f (s + 1, 0) v : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) J f (s, 0) v := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + 1, q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, 0) :=
    ((hasFDerivAt_fst.add_const (1 : ℝ)).prodMk hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
  have h := ((hf (s + 1, 0)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ) hd.hasMFDerivAt).mfderiv
  rw [show f ∘ (fun q : ℝ × ℝ => (q.1 + 1, q.2)) = f from funext fun q => hper q.1 q.2] at h
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L v) h).symm

/-- **The angles of a germ.**  Along every core the two coordinates of the transversal have a
smooth angle with a whole number of full turns, which vanishes near the start of an arc. -/
theorem exists_isTurn_angle (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ) (hδw : 4 * δ ≤ w)
    (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
      a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s))
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    (hper : ∀ i s u, Φs (Sum.inl i) (s + 1, u) = Φs (Sum.inl i) (s, u)) :
    ∃ (φ : Fin n ⊕ Fin m → ℝ → ℝ) (N : Fin n ⊕ Fin m → ℤ), IsTurn δ φ N ∧
      ∀ k, ∀ s ∈ midDom (n := n) (m := m) δ k, ∃ r : ℝ, 0 < r ∧
        turnUp (Sum.elim c a k) (Φs k) s = r * cos (φ k s) ∧
        turnSide (Sum.elim c a k) (Φs k) s = r * sin (φ k s) := by
  have hmd : ∀ k s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φs k) (s, 0) := fun k s =>
    (hΦ k).contMDiff.mdifferentiable (by simp) _
  have hsmooth : ∀ k, ∀ s ∈ midDom (n := n) (m := m) δ k,
      ContDiffAt ℝ ∞ (turnUp (Sum.elim c a k) (Φs k)) s ∧
      ContDiffAt ℝ ∞ (turnSide (Sum.elim c a k) (Φs k)) s ∧
      (turnUp (Sum.elim c a k) (Φs k) s ≠ 0 ∨ turnSide (Sum.elim c a k) (Φs k) s ≠ 0) := by
    intro k s hs
    obtain ⟨-, hsm, hinj, hcore⟩ := hg.middle_data hδ (hΦ k) hs
    have hΦs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Φs k) (s, 0) := (hΦ k).contMDiff _
    exact ⟨contDiffAt_turnUp hsm hΦs ((hΦ k).injective s hs) hcore,
      contDiffAt_turnSide hsm hΦs ((hΦ k).injective s hs) hcore,
      turnCoord_ne_zero (hsm.mdifferentiableAt (by simp)) hinj (hmd k s) ((hΦ k).injective s hs)
        hcore⟩
  have hloop : ∀ i, ∃ (φ : ℝ → ℝ) (z : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ s, φ (s + 1) = φ s + z * (2 * π)) ∧ ∀ s, ∃ r : ℝ, 0 < r ∧
        turnUp (c i) (Φs (Sum.inl i)) s = r * cos (φ s) ∧
        turnSide (c i) (Φs (Sum.inl i)) s = r * sin (φ s) := by
    intro i
    have hc : MDifferentiable 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c i) :=
      (hg.closed.1 i).mdifferentiable (by simp)
    have hΦp : ∀ s v, shadowVec (Φs (Sum.inl i)) (s + 1) v = shadowVec (Φs (Sum.inl i)) s v :=
      mfderiv_add_one_of_periodic ((hΦ _).contMDiff.mdifferentiable (by simp)) (hper i)
    have hVp : ∀ s v, shadowVec (fun q => (c i q).1) (s + 1) v =
        shadowVec (fun q => (c i q).1) s v :=
      mfderiv_add_one_of_periodic (fun q => (hc q).fst) fun s u =>
        congrArg Prod.fst (hg.closed.2.1 i s u)
    have hHp : ∀ s v, fderiv ℝ (fun q => (c i q).2) (s + 1, 0) v =
        fderiv ℝ (fun q => (c i q).2) (s, 0) v := fun s v => by
      have h := mfderiv_add_one_of_periodic (fun q => (hc q).snd)
        (fun s u => congrArg Prod.snd (hg.closed.2.1 i s u)) s v
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h
      exact h
    exact exists_loopAngle
      (contDiff_iff_contDiffAt.2 fun s => (hsmooth (Sum.inl i) s (mem_univ s)).1)
      (contDiff_iff_contDiffAt.2 fun s => (hsmooth (Sum.inl i) s (mem_univ s)).2.1)
      (fun s => (hsmooth (Sum.inl i) s (mem_univ s)).2.2)
      fun s => by simp only [turnUp, turnSide, turnAlong, hΦp, hVp, hHp, and_self]
  have harc : ∀ j, ∃ (φ : ℝ → ℝ) (z : ℤ), ContDiff ℝ ∞ φ ∧ (∀ s ≤ 2 * δ, φ s = 0) ∧
      (∀ s, 1 - 2 * δ ≤ s → φ s = z * (2 * π)) ∧ ∀ s ∈ Ioo δ (1 - δ), ∃ r : ℝ, 0 < r ∧
        turnUp (a j) (Φs (Sum.inr j)) s = r * cos (φ s) ∧
        turnSide (a j) (Φs (Sum.inr j)) s = r * sin (φ s) := by
    intro j
    classical
    set p : ℝ → ℝ := fun s => if s ∈ Ioo δ (1 - δ) then turnUp (a j) (Φs (Sum.inr j)) s else 1
      with hp
    set q : ℝ → ℝ := fun s => if s ∈ Ioo δ (1 - δ) then turnSide (a j) (Φs (Sum.inr j)) s else 0
      with hq
    have hend : ∀ s, s < w ∨ 1 - w < s → p s = 1 ∧ q s = 0 := by
      intro s hs
      by_cases hmid : s ∈ Ioo δ (1 - δ)
      · have hin : s ∈ innerDom (n := n) (m := m) (Sum.inr j) :=
          midDom_subset_innerDom hδ.le (Sum.inr j) hmid
        have hn : coreDom (n := n) (m := m) (Sum.inr j) ∈ 𝓝 s :=
          Filter.mem_of_superset ((isOpen_innerDom _).mem_nhds hin) (innerDom_subset _)
        have hev : ∀ᶠ x in 𝓝 ((s, 0) : ℝ × ℝ), a j x =
            (coreShadow c a (Sum.inr j) x.1, (core c a (Sum.inr j) x.1).2 + x.2) := by
          have hO : IsOpen {r : ℝ | r < w ∨ 1 - w < r} :=
            (isOpen_Iio (a := w)).union (isOpen_Ioi (a := 1 - w))
          filter_upwards [(hO.preimage continuous_fst).mem_nhds hs,
            continuous_fst.continuousAt.preimage_mem_nhds hn] with x hx hx'
          exact hvert j x.1 hx' (hx.imp le_of_lt le_of_lt) x.2
        obtain ⟨h1, h2⟩ := turnCoord_of_vertical (Φ := Φs (Sum.inr j)) hev
          (((hg.contMDiffOn_coreShadow _).contMDiffAt hn).mdifferentiableAt (by simp))
          (((hg.contDiffOn_coreHeight _).differentiableOn (by simp)).differentiableAt hn)
        simp only [hp, hq, if_pos hmid]
        exact ⟨h2, h1⟩
      · simp only [hp, hq, if_neg hmid]
        exact ⟨trivial, trivial⟩
    have hO : IsOpen {r : ℝ | r < w ∨ 1 - w < r} :=
      (isOpen_Iio (a := w)).union (isOpen_Ioi (a := 1 - w))
    have hout : ∀ s ∉ Ioo δ (1 - δ), s < w ∨ 1 - w < s := fun s hs => by
      by_contra h
      push Not at h
      exact hs ⟨by linarith [h.1], by linarith [h.2]⟩
    have hps : ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q := by
      constructor <;> refine contDiff_iff_contDiffAt.2 fun s => ?_ <;>
        by_cases hs : s ∈ Ioo δ (1 - δ)
      · exact (hsmooth (Sum.inr j) s hs).1.congr_of_eventuallyEq
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => if_pos hr)
      · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hO.mem_nhds (hout s hs)) fun r hr => (hend r hr).1)
      · exact (hsmooth (Sum.inr j) s hs).2.1.congr_of_eventuallyEq
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => if_pos hr)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hO.mem_nhds (hout s hs)) fun r hr => (hend r hr).2)
    obtain ⟨φ, z, hφ, hl, hr, hpol⟩ := exists_arcAngle hps.1 hps.2 (δ := 2 * δ)
      (fun s => by
        by_cases hs : s ∈ Ioo δ (1 - δ)
        · simp only [hp, hq, if_pos hs]
          exact (hsmooth (Sum.inr j) s hs).2.2
        · exact Or.inl (by rw [(hend s (hout s hs)).1]; exact one_ne_zero))
      (fun s hs => by
        obtain ⟨h1, h2⟩ := hend s (Or.inl (by linarith))
        exact ⟨by rw [h1]; exact one_pos, h2⟩)
      fun s hs => by
        obtain ⟨h1, h2⟩ := hend s (Or.inr (by linarith))
        exact ⟨by rw [h1]; exact one_pos, h2⟩
    refine ⟨φ, z, hφ, hl, hr, fun s hs => ?_⟩
    obtain ⟨r, hr0, h1, h2⟩ := hpol s
    simp only [hp, hq, if_pos hs] at h1 h2
    exact ⟨r, hr0, h1, h2⟩
  choose φc zc hc1 hc2 hc3 using hloop
  choose φa za ha1 ha2 ha3 ha4 using harc
  refine ⟨Sum.elim φc φa, Sum.elim zc za, ⟨fun k => ?_, hc2, ha2, ha3⟩, fun k s hs => ?_⟩
  · cases k with
    | inl i => exact hc1 i
    | inr j => exact ha1 j
  · cases k with
    | inl i => exact hc3 i s
    | inr j => exact ha4 j s hs

/-- **Framings by turning bands.**  A germ with immersed shadows and vertical ends has the
framing of turning bands along normal fields of its shadows. -/
theorem IsTangleGerm.exists_turn_framingHomotopic (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (himm : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, shadowDeriv c a k s ≠ 0) (hδ : 0 < δ)
    (hδw : 4 * δ ≤ w)
    (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
      a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s))
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    (hper : ∀ i s u, Φs (Sum.inl i) (s + 1, u) = Φs (Sum.inl i) (s, u)) :
    ∃ (φ : Fin n ⊕ Fin m → ℝ → ℝ) (N : Fin n ⊕ Fin m → ℤ), IsTurn δ φ N ∧
      FramingHomotopic (𝓡∂ 2) X c (fun i => turnBands c a δ Φs φ (Sum.inl i)) a
        fun j => turnBands c a δ Φs φ (Sum.inr j) := by
  obtain ⟨φ, N, hφ, hpol⟩ := exists_isTurn_angle hg hδ hδw hvert hΦ hper
  have hB := isTangleGerm_turnBands hg hδ himm hΦ hper hφ
  -- in the middle the transversals are not opposite
  have key : ∀ k, ∀ s ∈ midDom (n := n) (m := m) δ k, ∀ α β : ℝ,
      bandVec (turnBands c a δ Φs φ k) s (0, 1) =
        α • bandVec (Sum.elim c a k) s (1, 0) + β • bandVec (Sum.elim c a k) s (0, 1) → 0 < β := by
    intro k s hs α β hαβ
    obtain ⟨-, hsm, -, hcore⟩ := hg.middle_data hδ (hΦ k) hs
    have hg' := hsm.mdifferentiableAt (n := ∞) (by simp)
    have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φs k) (s, 0) :=
      (hΦ k).contMDiff.mdifferentiable (by simp) _
    have hB1 := hg.bandVec_turnBands_snd hδ hΦ (φ := φ) hφ.contDiff hs
    have hT := turnCoord_eq hg' hΦd ((hΦ k).injective s hs) hcore
    set A := turnAlong (Sum.elim c a k) (Φs k) s
    set G := bandVec (Sum.elim c a k) s (1, 0) with hG
    rw [hB1, hT] at hαβ
    have hG1 : G.1 = shadowVec (Φs k) s (1, 0) := by
      have h1 : G.1 = shadowVec (fun q => (Sum.elim c a k q).1) s (1, 0) := by
        rw [hG, bandVec, show Sum.elim c a k =
          fun q => ((Sum.elim c a k q).1, (Sum.elim c a k q).2) from rfl,
          mfderiv_prodMk hg'.fst hg'.snd]
        rfl
      rw [h1, shadowVec_one hg'.fst, shadowVec_one hΦd]
      exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
        (Filter.EventuallyEq.mfderiv_eq hcore)
    obtain ⟨r, hr, hp, hq⟩ := hpol k s hs
    have e1 := congrArg Prod.fst hαβ
    have e2 := congrArg Prod.snd hαβ
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hG1]
      at e1 e2
    -- compare the coefficients
    set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φs k) (s, 0) with hL
    have hinj : Injective L := (hΦ k).injective s hs
    have e1' : L (0, sin (φ k s)) =
        L (α + β * A, β * turnSide (Sum.elim c a k) (Φs k) s) := by
      have h0 : ∀ x y : ℝ, L (x, y) = x • L (1, 0) + y • L (0, 1) := fun x y => by
        rw [← L.map_smul, ← L.map_smul, ← L.map_add]
        simp
      rw [h0 0, h0 (α + β * A), zero_smul, zero_add]
      refine e1.trans ?_
      show α • L (1, 0) + β • (A • L (1, 0) + turnSide _ _ s • L (0, 1)) = _
      module
    obtain ⟨h0, h1⟩ := Prod.mk.inj (hinj e1')
    have h2 : cos (φ k s) = β * turnUp (Sum.elim c a k) (Φs k) s := by
      linear_combination e2 - G.2 * h0
    rw [hq] at h1
    rw [hp] at h2
    have h3 : β * r = 1 := by
      linear_combination (1 - β * r) * sin_sq_add_cos_sq (φ k s) - sin (φ k s) * h1 -
        cos (φ k s) * h2
    by_contra hβ
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hβ) hr.le]
  refine ⟨φ, N, hφ, framingHomotopic_of_not_opposite hg hB ?_ (fun i s α β h => ?_)
    fun j s hs α β h => ?_⟩
  · intro k s hs
    cases k with
    | inl i =>
      show core c a (Sum.inl i) s = turnBands c a δ Φs φ (Sum.inl i) (s, 0)
      simp only [turnBands, turnBand_core (hΦ (Sum.inl i)).core]
      rfl
    | inr j =>
      show core c a (Sum.inr j) s = turnBands c a δ Φs φ (Sum.inr j) (s, 0)
      simp only [turnBands, turnBand_core (hΦ (Sum.inr j)).core]
      rfl
  · exact key (Sum.inl i) s (mem_univ s) α β h
  · by_cases hmid : s ∈ Ioo δ (1 - δ)
    · have hn : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith [hmid.1]) (by linarith [hmid.2])) Filter.univ_mem
      simp only [mfderivWithin_of_mem_nhds hn] at h
      exact key (Sum.inr j) s hmid α β h
    · have hmem : {x : ℝ × ℝ | x.1 ∉ Icc (2 * δ) (1 - 2 * δ)} ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
        refine (isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds fun h => hmid ⟨?_, ?_⟩
        · have h' : s ∈ Icc (2 * δ) (1 - 2 * δ) := h
          linarith [h'.1]
        · have h' : s ∈ Icc (2 * δ) (1 - 2 * δ) := h
          linarith [h'.2]
      have hev : turnBands c a δ Φs φ (Sum.inr j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (s, (0 : ℝ))]
          a j := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with x hx hx'
        have hout : x.1 ∉ Ioo (2 * δ) (1 - 2 * δ) := fun h => hx' (Ioo_subset_Icc_self h)
        obtain ⟨h1, h2⟩ := hφ.sin_cos (j := j) hout
        rw [show turnBands c a δ Φs φ (Sum.inr j) x = _ from
          turnBand_eq_vertical (hΦ _).core h1 h2 x.2]
        refine (hvert j x.1 hx.1 ?_ x.2).symm
        by_contra hcon
        push Not at hcon
        exact hx' ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin ⟨hs, mem_univ _⟩)] at h
      rw [eq_one_of_apply_eq_of_injective (V := EuclideanSpace ℝ (Fin 2) × ℝ)
        (L := modelDerivWithin ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (s, 0))
        (hg.injective_mfderivWithin j s hs) h]
      exact one_pos

end Skein.KRel
