/-
A bicollared torus separating the two ends of the product of the torus and the line projects to
the torus with degree one.
-/
import Canon.Lemmas.Manifold3.SeparatingTorus.Cover
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# A torus that separates the ends of the product of the torus and the line

Let a bicollared torus in `(S¹ × S¹) × ℝ` have two connected sides, each holding one of the ends.
In space, the universal cover, each side lifts to a connected set, so a loop running down through
one lift of the torus and up through another would cross a lift once, which is impossible in
space. Hence the torus has one lift, its projection to `S¹ × S¹` is onto on periods, hence
bijective, and so it is a homotopy equivalence, with a linear inverse.

## Main results

* `Manifold3.SeparatingTorus.exists_homotopy_inverse`
-/

noncomputable section

open Set Topology Filter
open scoped Real

namespace Manifold3.SeparatingTorus

/-- The height `τ` clamped to the unit interval. -/
private def ramp (τ : ℝ) : ℝ := max 0 (min τ 1)

/-- The push of the upper side of a collar off its first half. -/
private def push (τ : ℝ) : ℝ := max τ (1 + τ / 2)

/-- **A torus separating the ends projects with degree one.** Let `e` be a bicollar of a torus in
`(S¹ × S¹) × ℝ` with preconnected open sides `A` and `B`, containing the low and the high end.
Then the projection `g` of the torus to `S¹ × S¹` has a homotopy inverse `h` which takes the
second circle to a curve with coprime exponents. -/
theorem exists_homotopy_inverse {e : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ}
    (he : IsOpenEmbedding e) {A B : Set ((Circle × Circle) × ℝ)} (hAo : IsOpen A)
    (hBo : IsOpen B) (hA : IsPreconnected A) (hB : IsPreconnected B) (hdisj : Disjoint A B)
    (heA : ∀ y τ, 0 < τ → e (y, τ) ∈ A) (heB : ∀ y τ, τ < 0 → e (y, τ) ∈ B)
    (hA0 : ∀ y, e (y, 0) ∉ A) {R : ℝ} (hlow : ∀ p, p.2 < -R → p ∈ A)
    (hhigh : ∀ p, R < p.2 → p ∈ B) (g : C(Circle × Circle, Circle × Circle))
    (hg : ∀ y, g y = (e (y, 0)).1) :
    ∃ h : C(Circle × Circle, Circle × Circle),
      (∃ p q : ℤ, IsCoprime p q ∧ ∀ z : Circle, h (1, z) = (z ^ q, z ^ p)) ∧
      (h.comp g).Homotopic (ContinuousMap.id _) ∧ (g.comp h).Homotopic (ContinuousMap.id _) := by
  obtain ⟨E, hEc, hE⟩ := exists_lift
    (⟨fun v => e (cover v), he.continuous.comp isLocalHomeomorph_cover.continuous⟩ :
      C((ℝ × ℝ) × ℝ, (Circle × Circle) × ℝ))
  simp only [ContinuousMap.coe_mk] at hE
  -- the action on the periods
  have hact : ∀ n, ∃ m, ∀ v, E (v + shift n) = E v + shift m := fun n => by
    obtain ⟨m, hm⟩ := cover_eq_iff.1 ((hE (0 + shift n)).trans
      ((congrArg e (cover_add_shift 0 n)).trans (hE 0).symm))
    refine ⟨m, fun v => congrFun (eq_of_cover_comp_eq (f := fun v => E (v + shift n))
      (g := fun v => E v + shift m) (by fun_prop) (by fun_prop) (fun v => ?_) hm) v⟩
    rw [hE, cover_add_shift, cover_add_shift, hE]
  choose α hα using hact
  have hαadd : ∀ m n, α (m + n) = α m + α n := fun m n => shift_injective (by
    have h1 := hα (m + n) 0
    rw [map_add shift m n, ← add_assoc, hα n, hα m, add_assoc] at h1
    rw [map_add shift (α m) (α n)]
    exact (add_left_cancel h1).symm)
  let a : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ := (AddMonoidHom.mk' α hαadd).toIntLinearMap
  have hEloc : IsLocalHomeomorph E := by
    refine IsLocalHomeomorph.of_comp ?_ isLocalHomeomorph_cover hEc
    rw [show cover ∘ E = e ∘ cover from funext hE]
    exact he.isLocalHomeomorph.comp isLocalHomeomorph_cover
  have hpre : ∀ z, cover z ∈ range e → ∃ v m, z = E v + shift m := by
    rintro z ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := surjective_cover w
    obtain ⟨m, hm⟩ := cover_eq_iff.1 (hw.symm.trans (hE v).symm)
    exact ⟨v, m, hm⟩
  have hsheet : ∀ v v' m, E v + shift m = E v' → ∃ n, α n = m := fun v v' m h => by
    obtain ⟨n, hn⟩ := cover_eq_iff.1 (he.injective
      (((hE v').symm.trans (congrArg cover h.symm)).trans ((cover_add_shift _ _).trans (hE v))))
    refine ⟨n, shift_injective ?_⟩
    rw [hn, hα] at h
    exact (add_left_cancel h).symm
  -- the surjectivity on periods
  have hsurj : Function.Surjective α := by
    by_contra hns
    obtain ⟨m₀, hm₀⟩ := not_forall.1 hns
    push Not at hm₀
    let K : Set (((ℝ × ℝ)) × ℝ) := cover ⁻¹' (e '' (univ ×ˢ Icc (0 : ℝ) 1))
    have hKc : IsClosed K :=
      ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed.preimage
        isLocalHomeomorph_cover.continuous
    -- the height in the collar
    let τ : (Circle × Circle) × ℝ → ℝ := fun x => (Function.invFun e x).2
    have hτ : ∀ w, τ (e w) = w.2 := fun w =>
      congrArg Prod.snd (Function.leftInverse_invFun he.injective w)
    have hτc : ContinuousOn τ (range e) := by
      rintro _ ⟨w, rfl⟩
      refine (he.continuousAt_iff.1 ?_).continuousWithinAt
      rw [show τ ∘ e = Prod.snd from funext hτ]
      exact continuous_snd.continuousAt
    classical
    let f : (ℝ × ℝ) × ℝ → Circle := fun z =>
      if z ∈ range E then Circle.exp (2 * π * ramp (τ (cover z))) else 1
    have hf1 : ∀ z ∈ Kᶜ, f z = 1 := by
      intro z hz
      simp only [f]
      split_ifs with h
      · obtain ⟨v, rfl⟩ := h
        rw [hE, hτ]
        rcases lt_or_ge (cover v).2 0 with h0 | h0
        · simp [ramp, h0.le]
        · have h1 : 1 < (cover v).2 := by
            by_contra h1
            exact hz ⟨cover v, ⟨mem_univ _, h0, not_lt.1 h1⟩, (hE v).symm⟩
          simp [ramp, h1.le]
      · rfl
    have hfc : Continuous f := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hzK : z ∈ K
      · by_cases hzE : z ∈ range E
        · have hopen : range E ∈ 𝓝 z := hEloc.isOpenMap.isOpen_range.mem_nhds hzE
          have hz : cover z ∈ range e := image_subset_range _ _ hzK
          refine ContinuousAt.congr (f := fun z => Circle.exp (2 * π * ramp (τ (cover z)))) ?_
            (eventually_of_mem hopen fun w hw => (if_pos hw).symm)
          have hτz : ContinuousAt (fun z => τ (cover z)) z :=
            ((hτc.continuousAt (he.isOpen_range.mem_nhds hz)).comp'
              isLocalHomeomorph_cover.continuous.continuousAt :)
          have hr : Continuous fun t => Circle.exp (2 * π * ramp t) := by
            unfold ramp
            fun_prop
          exact hr.continuousAt.comp' hτz
        · obtain ⟨v, m, rfl⟩ := hpre z (image_subset_range _ _ hzK)
          have hopen : (fun w => w + shift m) '' range E ∈ 𝓝 (E v + shift m) :=
            ((Homeomorph.addRight (shift m)).isOpenMap _ hEloc.isOpenMap.isOpen_range).mem_nhds
              ⟨E v, ⟨v, rfl⟩, rfl⟩
          refine continuousAt_const.congr (f := fun _ => (1 : Circle))
            (eventually_of_mem hopen ?_)
          rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
          refine (if_neg ?_).symm
          rintro ⟨u', hu'⟩
          obtain ⟨n, rfl⟩ := hsheet u u' m hu'.symm
          exact hzE ⟨v + shift n, hα n v⟩
      · exact continuousAt_const.congr (f := fun _ => (1 : Circle))
          (eventually_of_mem (hKc.isOpen_compl.mem_nhds hzK) fun w hw => (hf1 w hw).symm)
    -- a lift of the map to the circle
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (⟨f, hfc⟩ : C((ℝ × ℝ) × ℝ, Circle)) 0 (Complex.arg (f 0)) (Circle.exp_arg _)
    have hFf : ∀ z, Circle.exp (F z) = f z := congrFun hF
    have hconst : ∀ Z : Set ((ℝ × ℝ) × ℝ), IsPreconnected Z → (∀ z ∈ Z, f z = 1) →
        ∀ z ∈ Z, ∀ z' ∈ Z, F z = F z' := fun Z hZ h1 z hz z' hz' => by
      have := isPreconnected_iff_preconnectedSpace.1 hZ
      exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun w : Z => F w)
        (g₂ := fun _ => F z') (by fun_prop) continuous_const
        (funext fun w => (hFf w).trans ((h1 w w.2).trans ((h1 z' hz').symm.trans (hFf z').symm)))
        ⟨z', hz'⟩ rfl) ⟨z, hz⟩
    -- the low side off the collar
    let A₁ : Set ((Circle × Circle) × ℝ) := A \ e '' (univ ×ˢ Icc (0 : ℝ) 1)
    have hA₁o : IsOpen A₁ :=
      hAo.sdiff ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
    have hpush : ∀ t, 2 ≤ t → push t = t := fun t ht => max_eq_left (by linarith)
    have hA₁ : IsPreconnected A₁ := by
      let ψ : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ := fun x =>
        if x ∈ e '' (univ ×ˢ Icc (0 : ℝ) 2) then
          e ((Function.invFun e x).1, push (Function.invFun e x).2) else x
      have hψe : ∀ y t, 0 ≤ t → ψ (e (y, t)) = e (y, push t) := fun y t ht => by
        by_cases h : t ≤ 2
        · simp only [ψ]
          rw [if_pos ⟨(y, t), ⟨mem_univ _, ht, h⟩, rfl⟩,
            Function.leftInverse_invFun he.injective]
        · simp only [ψ]
          rw [if_neg, hpush t (le_of_not_ge h)]
          rintro ⟨⟨y', t'⟩, ⟨-, ht'⟩, hy⟩
          rw [he.injective hy] at ht'
          exact h ht'.2
      have hψid : ∀ x ∈ A, x ∉ e '' (univ ×ˢ Ico (0 : ℝ) 2) → ψ x = x := fun x _ hx => by
        simp only [ψ]
        split_ifs with h
        · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := h
          have : t = 2 := le_antisymm ht.2 (not_lt.1 fun h2 => hx ⟨(y, t), ⟨mem_univ _, ht.1, h2⟩,
            rfl⟩)
          subst this
          rw [Function.leftInverse_invFun he.injective, hpush 2 le_rfl]
        · rfl
      have hψc : ContinuousOn ψ A := fun x hx => by
        by_cases h : x ∈ range e
        · obtain ⟨⟨y, t⟩, rfl⟩ := h
          have ht : 0 < t := by
            rcases lt_trichotomy t 0 with h | h | h
            · exact absurd hx (disjoint_right.1 hdisj (heB y t h))
            · exact absurd (h ▸ hx) (hA0 y)
            · exact h
          refine (he.continuousAt_iff.1 (ContinuousAt.congr
            (f := fun w => e (w.1, push w.2)) ?_ ?_)).continuousWithinAt
          · have : Continuous push := by unfold push; fun_prop
            exact (he.continuous.comp (by fun_prop)).continuousAt
          · exact eventually_of_mem ((isOpen_univ.prod isOpen_Ioi).mem_nhds
              (show (y, t) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, ht⟩))
              fun w hw => (hψe w.1 w.2 (le_of_lt hw.2)).symm
        · have hcl : IsClosed (e '' (univ ×ˢ Icc (0 : ℝ) 2)) :=
            ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
          exact (continuousAt_id.congr (eventually_of_mem
            (hcl.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h'))
            fun w hw => (if_neg hw).symm)).continuousWithinAt
      convert hA.image ψ hψc using 1
      refine Subset.antisymm (fun x hx => ?_) ?_
      · by_cases h : x ∈ e '' (univ ×ˢ Ico (0 : ℝ) 2)
        · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := h
          have h1 : 1 < t := not_le.1 fun h => hx.2 ⟨(y, t), ⟨mem_univ _, ht.1, h⟩, rfl⟩
          refine ⟨e (y, 2 * t - 2), heA y _ (by linarith), ?_⟩
          rw [hψe y _ (by linarith)]
          congr 2
          rw [push, max_eq_right (by linarith [ht.2])]
          ring
        · exact ⟨x, hx.1, hψid x hx.1 h⟩
      · rintro _ ⟨x, hx, rfl⟩
        by_cases h : x ∈ e '' (univ ×ˢ Ico (0 : ℝ) 2)
        · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := h
          have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hA0 y (h ▸ hx)
          rw [hψe y t ht.1]
          have h1 : 1 < push t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
          refine ⟨heA y _ (by linarith), ?_⟩
          rintro ⟨w, ⟨-, hw⟩, hwe⟩
          rw [he.injective hwe] at hw
          exact absurd hw.2 (not_le.2 h1)
        · rw [hψid x hx h]
          refine ⟨hx, ?_⟩
          rintro ⟨w, ⟨-, hw⟩, rfl⟩
          exact h ⟨w, ⟨mem_univ _, hw.1, by linarith [hw.2]⟩, rfl⟩
    obtain ⟨R₁, hR₁⟩ : ∃ R₁, ∀ p : (Circle × Circle) × ℝ, p.2 < -R₁ → p ∈ A₁ := by
      obtain ⟨c, hc⟩ := ((isCompact_univ.prod isCompact_Icc).image
        (continuous_snd.comp he.continuous) : IsCompact
          ((Prod.snd ∘ e) '' (univ ×ˢ Icc (0 : ℝ) 1))).bddBelow
      refine ⟨max R (-c), fun p hp => ⟨hlow p ?_, ?_⟩⟩
      · linarith [le_max_left R (-c)]
      · rintro ⟨w, hw, rfl⟩
        have := hc ⟨w, hw, rfl⟩
        simp only [Function.comp_apply] at this
        linarith [le_max_right R (-c)]
    have hhalf : ∀ I : Set ℝ, Convex ℝ I →
        IsPreconnected ((univ : Set (ℝ × ℝ)) ×ˢ I) := fun I hI =>
      isPreconnected_univ.prod hI.isPreconnected
    have hB' : IsPreconnected (cover ⁻¹' B) := isPreconnected_preimage_cover hBo hB
      (hhalf _ (convex_Ioi R)) ⟨((0, 0), R + 1), mem_univ _, lt_add_one R⟩
      (fun v hv => hhigh _ hv.2) fun v hv n => ⟨mem_univ _, by simpa [shift] using hv.2⟩
    have hA₁' : IsPreconnected (cover ⁻¹' A₁) := isPreconnected_preimage_cover hA₁o hA₁
      (hhalf _ (convex_Iio (-R₁))) ⟨((0, 0), -R₁ - 1), mem_univ _,
        show -R₁ - 1 < -R₁ by linarith⟩
      (fun v hv => hR₁ _ hv.2) fun v hv n => ⟨mem_univ _, by simpa [shift] using hv.2⟩
    have hfB : ∀ z ∈ cover ⁻¹' B, f z = 1 := fun z hz => hf1 z (by
      rintro ⟨⟨y, t⟩, ⟨-, ht⟩, hyt⟩
      rw [mem_preimage, ← hyt] at hz
      rcases ht.1.lt_or_eq with h | h
      · exact disjoint_left.1 hdisj (heA y t h) hz
      · subst h
        obtain ⟨t', ht', hmem⟩ : ∃ t' : ℝ, 0 < t' ∧ e (y, t') ∈ B := by
          have hc : Continuous fun t : ℝ => e (y, t) := he.continuous.comp (by fun_prop)
          obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 (hBo.preimage hc) 0 hz
          exact ⟨δ / 2, half_pos hδ, hδB (by simp [abs_of_pos hδ, hδ])⟩
        exact disjoint_left.1 hdisj (heA y t' ht') hmem)
    have hfA : ∀ z ∈ cover ⁻¹' A₁, f z = 1 := fun z hz => hf1 z hz.2
    -- two segments across the collar
    let p : ℝ → (ℝ × ℝ) × ℝ := fun t => E ((0, 0), t)
    have hp : ∀ m t, cover (p t + shift m) = e ((planeCover (0, 0)), t) := fun m t => by
      rw [cover_add_shift, hE]
      rfl
    have hlo : ∀ m, p (-1) + shift m ∈ cover ⁻¹' B := fun m => by
      rw [mem_preimage, hp]; exact heB _ _ (by norm_num)
    have hhi : ∀ m, p 2 + shift m ∈ cover ⁻¹' A₁ := fun m => by
      rw [mem_preimage, hp]
      refine ⟨heA _ _ (by norm_num), ?_⟩
      rintro ⟨w, ⟨-, hw⟩, hwe⟩
      rw [he.injective hwe] at hw
      norm_num at hw
    have hpc : ∀ m, Continuous fun t => F (p t + shift m) := fun m => by fun_prop
    have h0 : F (p 2 + shift 0) - F (p (-1) + shift 0) = 2 * π := by
      have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun t => F (p t + shift 0))
        (g₂ := fun t => F (p (-1) + shift 0) + 2 * π * ramp t) (hpc 0) (by unfold ramp; fun_prop)
        (funext fun t => ?_) (-1) (by simp [ramp])) 2
      · rw [this]
        simp [ramp]
      · simp only [Function.comp_apply, Circle.exp_add, hFf, hfB _ (hlo 0), one_mul]
        simp only [map_zero, add_zero, f]
        rw [if_pos (show p t ∈ range E from ⟨_, rfl⟩), hE, hτ]
        rfl
    have h1 : F (p 2 + shift m₀) - F (p (-1) + shift m₀) = 0 := by
      have := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun t => F (p t + shift m₀)) (g₂ := fun _ => F (p (-1) + shift m₀)) (hpc m₀)
        continuous_const (funext fun t => ?_) (-1) rfl) 2
      · rw [this, sub_self]
      · simp only [Function.comp_apply, hFf, hfB _ (hlo m₀)]
        refine if_neg ?_
        rintro ⟨u, hu⟩
        obtain ⟨n, hn⟩ := hsheet _ u m₀ hu.symm
        exact hm₀ n hn
    have e1 := hconst _ hB' hfB _ (hlo 0) _ (hlo m₀)
    have e2 := hconst _ hA₁' hfA _ (hhi 0) _ (hhi m₀)
    linarith [Real.pi_pos]
  -- the inverse on periods
  have hinj : Function.Injective a :=
    IsNoetherian.injective_of_surjective_endomorphism a hsurj
  let aE : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ := LinearEquiv.ofBijective a ⟨hinj, hsurj⟩
  let b := aE.symm
  have hab : ∀ m, α (b m) = m := fun m => aE.apply_symm_apply m
  have hba : ∀ n, b (α n) = n := fun n => aE.symm_apply_apply n
  have hbform : ∀ n : ℤ × ℤ, b n = n.1 • b (1, 0) + n.2 • b (0, 1) := fun n => by
    conv_lhs => rw [show n = n.1 • ((1 : ℤ), (0 : ℤ)) + n.2 • ((0 : ℤ), (1 : ℤ)) from
      Prod.ext (by simp) (by simp)]
    rw [map_add, map_smul, map_smul]
  set u := b (1, 0) with hu
  set w := b (0, 1) with hw
  -- coordinates of the first period vector under the projection
  have hcop : IsCoprime w.2 w.1 := by
    have h2 : a w = (0, 1) := hab (0, 1)
    have hform : a w = w.1 • a (1, 0) + w.2 • a (0, 1) := by
      conv_lhs => rw [show w = w.1 • ((1 : ℤ), (0 : ℤ)) + w.2 • ((0 : ℤ), (1 : ℤ)) from
        Prod.ext (by simp) (by simp)]
      rw [map_add, map_smul, map_smul]
    have h3 := congrArg Prod.snd (hform.symm.trans h2)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h3
    exact ⟨(a (0, 1)).2, (a (1, 0)).2, by linarith⟩
  let h : C(Circle × Circle, Circle × Circle) :=
    ⟨fun x => (x.1 ^ u.1 * x.2 ^ w.1, x.1 ^ u.2 * x.2 ^ w.2), by fun_prop⟩
  let L : ℝ × ℝ → ℝ × ℝ := fun v =>
    ((u.1 : ℝ) * v.1 + (w.1 : ℝ) * v.2, (u.2 : ℝ) * v.1 + (w.2 : ℝ) * v.2)
  have hL : ∀ v, planeCover (L v) = h (planeCover v) := fun v => by
    simp [planeCover, L, h, Circle.exp_add, Circle.exp_intCast_mul]
  have hLper : ∀ v n, L (v + period n) = L v + period (b n) := fun v n => by
    rw [hbform n]
    refine Prod.ext ?_ ?_ <;>
      simp [L, period, Prod.fst_add, Prod.snd_add] <;> ring
  let G : ℝ × ℝ → ℝ × ℝ := fun v => (E (v, 0)).1
  have hG : ∀ v, planeCover (G v) = g (planeCover v) := fun v => by
    rw [hg]
    exact congrArg Prod.fst (hE (v, 0))
  have hGper : ∀ v n, G (v + period n) = G v + period (α n) := fun v n => by
    have := congrArg Prod.fst (hα n (v, 0))
    simpa [G, shift] using this
  have hLc : Continuous L := by fun_prop
  have hGc : Continuous G := by fun_prop
  refine ⟨h, ⟨w.2, w.1, hcop, fun z => by simp [h]⟩, ?_, ?_⟩
  · exact homotopic_of_lift (F := L ∘ G) (F' := id) (hLc.comp hGc) continuous_id
      (fun v => by simp [hL, hG]) (fun v => rfl) id
      (fun v n => by simp [hGper, hLper, hba]) fun v n => rfl
  · exact homotopic_of_lift (F := G ∘ L) (F' := id) (hGc.comp hLc) continuous_id
      (fun v => by simp [hL, hG]) (fun v => rfl) id
      (fun v n => by simp [hGper, hLper, hab]) fun v n => rfl

end Manifold3.SeparatingTorus
