/-
Straight-line isotopies of tangles in terms of the components: the criteria of
`Canon.Lemmas.Tangle.DepthIsotopy` with all hypotheses at parameters of `[0, 1]`, and the change
of the depths of a tangle that keeps the order of depths over every point of the plane.
-/
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.Components

/-!
# Straight-line isotopies in terms of components

The arcs and the closed curves of a tangle `T` form one family `T.comp κ`, `κ : Fin a ⊕ Fin c`,
and the tangle is described by the parameters of `[0, 1]` alone.

* `TangleB.fixedEndIsotopic_of_comp_segment`: two tangles of one box that agree at the parameters
  `0` and `1` are fixed-end isotopic when all convex combinations of their components are
  immersed and have no double points.
* `TangleB.exists_setDepth`: the depths of a tangle may be changed on closed sets of parameters
  inside `(0, 1)` as long as the order of depths over every point of the plane is kept.
* `TangleB.fixedEndIsotopic_of_comp_windows`: two tangles that differ on parameter windows only,
  over one convex region of the plane and with the same depths, are fixed-end isotopic.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-- A combination, with weights of sum one, of the points of two tangles at a parameter where
they agree is the common point. -/
theorem combo_comp_of_eq {T T' : TangleB a c} {κ : Fin a ⊕ Fin c} {t : ℝ} (s : ℝ)
    (h : T'.comp κ t = T.comp κ t) : (1 - s) • T.comp κ t + s • T'.comp κ t = T.comp κ t := by
  rw [h, combo_self]

/-- The fractional part of a real number lies in the parameter interval `[0, 1]`. -/
theorem fract_mem_Icc (t : ℝ) : Int.fract t ∈ Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- A parameter of `[0, 1]` lies in the open interval or is one of the two ends. -/
theorem mem_Ioo_or_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ t = 0 ∨ t = 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact Or.inr (Or.inl h.symm)
  · rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨h, h'⟩

/-- **Straight-line isotopy in terms of components.** Two tangles in one box that agree at the
parameters `0` and `1` of every component are fixed-end isotopic as soon as the convex
combinations of their components have nonvanishing velocities on `[0, 1]` and no double points;
in the latter condition one of the two parameters may be taken in the open interval `(0, 1)`.

The conditions of `TangleB.fixedEndIsotopic_of_segment` on the closed curves at arbitrary real
parameters follow by periodicity, and those on pairs of end parameters from the injectivity of
the first tangle, the two tangles having the same points there. -/
theorem fixedEndIsotopic_of_comp_segment {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (h01 : ∀ κ, T'.comp κ 0 = T.comp κ 0 ∧ T'.comp κ 1 = T.comp κ 1)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - s) • deriv (T.comp κ) t + s • deriv (T'.comp κ) t ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ κ κ', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.comp κ t + s • T'.comp κ t = (1 - s) • T.comp κ' t' + s • T'.comp κ' t' →
        κ = κ' ∧ t = t') :
    T.FixedEndIsotopic T' := by
  -- at an end parameter the combination is the point of `T`
  have hend : ∀ (s : ℝ) (κ : Fin a ⊕ Fin c) (t : ℝ), t = 0 ∨ t = 1 →
      (1 - s) • T.comp κ t + s • T'.comp κ t = T.comp κ t := by
    rintro s κ t (rfl | rfl)
    · exact combo_comp_of_eq s (h01 κ).1
    · exact combo_comp_of_eq s (h01 κ).2
  -- the general statement on two parameters of `[0, 1]`: the combinations agree only at equal
  -- points of `T` or at equal parameters of one component
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ κ κ', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - s) • T.comp κ t + s • T'.comp κ t = (1 - s) • T.comp κ' t' + s • T'.comp κ' t' →
        (κ = κ' ∧ t = t') ∨ T.comp κ t = T.comp κ' t' := by
    intro s hs κ κ' t ht t' ht' e
    rcases mem_Ioo_or_eq_of_mem_Icc ht with h | h
    · exact Or.inl (hinj s hs κ κ' t h t' ht' e)
    · rcases mem_Ioo_or_eq_of_mem_Icc ht' with h' | h'
      · obtain ⟨e1, e2⟩ := hinj s hs κ' κ t' h' t ht e.symm
        exact Or.inl ⟨e1.symm, e2.symm⟩
      · rw [hend s κ t h, hend s κ' t' h'] at e
        exact Or.inr e
  refine fixedEndIsotopic_of_segment hw hh (fun i => (h01 (Sum.inl i)).1)
    (fun i => (h01 (Sum.inl i)).2) (fun s hs i t ht => hd s hs (Sum.inl i) t ht)
    (fun s hs j t => ?_) (fun s hs i i' t ht t' ht' e => ?_)
    (fun s hs j j' t ht t' ht' e => ?_) (fun s hs i j t ht t' e => ?_)
  · -- velocities of the closed curves, by periodicity
    have h := hd s hs (Sum.inr j) (Int.fract t) (fract_mem_Icc t)
    have e1 : deriv (T.comp (Sum.inr j)) (Int.fract t) = deriv (T.circle j) t :=
      T.deriv_circle_fract j t
    have e2 : deriv (T'.comp (Sum.inr j)) (Int.fract t) = deriv (T'.circle j) t :=
      T'.deriv_circle_fract j t
    rwa [e1, e2] at h
  · -- two arcs
    rcases hgen s hs (Sum.inl i) (Sum.inl i') t ht t' ht' e with ⟨e1, e2⟩ | h
    · exact ⟨Sum.inl_injective e1, e2⟩
    · exact T.arc_injective i i' t ht t' ht' h
  · -- two closed curves
    rcases hgen s hs (Sum.inr j) (Sum.inr j') t (Ico_subset_Icc_self ht) t'
      (Ico_subset_Icc_self ht') e with ⟨e1, e2⟩ | h
    · exact ⟨Sum.inr_injective e1, e2⟩
    · exact T.circle_injective j j' t ht t' ht' h
  · -- an arc and a closed curve
    have e' : (1 - s) • T.comp (Sum.inl i) t + s • T'.comp (Sum.inl i) t =
        (1 - s) • T.comp (Sum.inr j) (Int.fract t') + s • T'.comp (Sum.inr j) (Int.fract t') := by
      show _ = (1 - s) • T.circle j (Int.fract t') + s • T'.circle j (Int.fract t')
      rw [T.circle_fract, T'.circle_fract]
      exact e
    rcases hgen s hs (Sum.inl i) (Sum.inr j) t ht (Int.fract t') (fract_mem_Icc t') e' with
      ⟨e1, _⟩ | h
    · exact Sum.inl_ne_inr e1
    · exact T.arc_ne_circle i j t ht (Int.fract t') h

/-- The curve in space with a given depth function and with the other two coordinates zero. -/
def depthShift (δ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (0, δ t, 0)

/-- Adding a point with only a depth coordinate changes the depth alone. -/
theorem add_depthShift (p : ℝ × ℝ × ℝ) (δ : ℝ → ℝ) (t : ℝ) :
    p + depthShift δ t = (p.1, p.2.1 + δ t, p.2.2) :=
  Prod.ext (add_zero p.1) (Prod.ext rfl (add_zero p.2.2))

/-- The velocity of the depth curve of a differentiable function. -/
theorem hasDerivAt_depthShift {δ : ℝ → ℝ} {t : ℝ} (h : DifferentiableAt ℝ δ t) :
    HasDerivAt (depthShift δ) (0, deriv δ t, 0) t :=
  (hasDerivAt_const t (0 : ℝ)).prodMk (h.hasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)))

/-- The depth curve of a smooth function is smooth. -/
theorem contDiff_depthShift {δ : ℝ → ℝ} (h : ContDiff ℝ ∞ δ) : ContDiff ℝ ∞ (depthShift δ) :=
  contDiff_const.prodMk (h.prodMk contDiff_const)

/-- **Changing the depths.** Let `δ κ` be smooth functions that vanish off closed sets of
parameters `W κ` inside the open interval `(0, 1)`, for a tangle `T` whose projection to the
`(x, z)`-plane is immersed. If the depths `y + δ` stay in `(-1, 1)` and every two points of `T`
over one point of the plane are in the same order of depth before and after the change, then the
tangle with the depths `y + δ`, and the other coordinates those of `T`, exists and is fixed-end
isotopic to `T`. -/
theorem exists_setDepth (T : TangleB a c)
    (hv : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (T.comp κ) t) ≠ 0)
    (δ : Fin a ⊕ Fin c → ℝ → ℝ) (W : Fin a ⊕ Fin c → Set ℝ) (hW : ∀ κ, IsClosed (W κ))
    (hW01 : ∀ κ, W κ ⊆ Ioo (0 : ℝ) 1) (hδ : ∀ κ, ContDiff ℝ ∞ (δ κ))
    (hδ0 : ∀ κ t, t ∉ W κ → δ κ t = 0)
    (hbox : ∀ κ, ∀ t ∈ W κ, |(T.comp κ t).2.1 + δ κ t| < 1)
    (hord : ∀ κ κ', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.comp κ t) = proj (T.comp κ' t') →
      ((T.comp κ t).2.1 < (T.comp κ' t').2.1 ↔
        (T.comp κ t).2.1 + δ κ t < (T.comp κ' t').2.1 + δ κ' t')) :
    ∃ T₁ : TangleB a c, T.FixedEndIsotopic T₁ ∧ T₁.width = T.width ∧ T₁.height = T.height ∧
      ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1,
        T₁.comp κ t = ((T.comp κ t).1, (T.comp κ t).2.1 + δ κ t, (T.comp κ t).2.2) := by
  have hWIcc : ∀ κ, W κ ⊆ Icc (0 : ℝ) 1 := fun κ t ht => Ioo_subset_Icc_self (hW01 κ ht)
  have dδ : ∀ κ t, DifferentiableAt ℝ (δ κ) t := fun κ t =>
    ((hδ κ).differentiable (by simp)).differentiableAt
  have dT : ∀ κ t, DifferentiableAt ℝ (T.comp κ) t := fun κ t =>
    ((T.comp_contDiff κ).differentiable (by simp)).differentiableAt
  -- the velocity of the shifted curve has the plane projection of the velocity of `T`
  have hderiv : ∀ κ t, proj (deriv (T.comp κ) t + deriv (depthShift (δ κ)) t) =
      proj (deriv (T.comp κ) t) := by
    intro κ t
    rw [(hasDerivAt_depthShift (dδ κ t)).deriv]
    simp [proj]
  -- two points of `T` with the same shifted point are equal
  have hsame : ∀ κ κ', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      T.comp κ t + depthShift (δ κ) t = T.comp κ' t' + depthShift (δ κ') t' →
        T.comp κ t = T.comp κ' t' := by
    intro κ κ' t ht t' ht' e
    rw [add_depthShift, add_depthShift] at e
    obtain ⟨hx, hyz⟩ := Prod.mk.inj e
    obtain ⟨hy, hz⟩ := Prod.mk.inj hyz
    have hp : proj (T.comp κ t) = proj (T.comp κ' t') := Prod.ext hx hz
    refine eq_of_proj_eq_of_depth_eq hp (le_antisymm ?_ ?_)
    · by_contra h
      exact ((hord κ' κ t' ht' t ht hp.symm).1 (not_le.1 h)).ne hy.symm
    · by_contra h
      exact ((hord κ κ' t ht t' ht' hp).1 (not_le.1 h)).ne hy
  obtain ⟨T₁, hw₁, hh₁, hT₁⟩ := T.exists_modify (fun κ => depthShift (δ κ)) W hW hW01
    (fun κ => contDiff_depthShift (hδ κ))
    (fun κ t ht => by simp [depthShift, hδ0 κ t ht])
    (fun κ t ht e => hv κ t (hWIcc κ ht) (by rw [← hderiv κ t, e]; rfl))
    (fun κ t ht => by
      obtain ⟨h1, h2, -, -, h5, h6⟩ := T.comp_mem_openBox κ (hW01 κ ht)
      rw [add_depthShift]
      exact ⟨h1, h2, (abs_lt.1 (hbox κ t ht)).1, (abs_lt.1 (hbox κ t ht)).2, h5, h6⟩)
    (fun κ t ht κ' t' ht' e =>
      T.comp_injective (hW01 κ ht) ht' (hsame κ κ' t (hWIcc κ ht) t' ht' e))
  have hT₁' : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1,
      T₁.comp κ t = ((T.comp κ t).1, (T.comp κ t).2.1 + δ κ t, (T.comp κ t).2.2) := by
    intro κ t ht
    rw [hT₁ κ t ht, add_depthShift]
  have h01 : ∀ κ, (0 : ℝ) ∉ W κ ∧ (1 : ℝ) ∉ W κ := fun κ =>
    ⟨fun h => lt_irrefl _ (hW01 κ h).1, fun h => lt_irrefl _ (hW01 κ h).2⟩
  have hproj : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, proj (T₁.comp κ t) = proj (T.comp κ t) := by
    intro κ t ht
    rw [hT₁' κ t ht]
    rfl
  refine ⟨T₁, fixedEndIsotopic_of_comp_segment hw₁.symm hh₁.symm (fun κ => ⟨?_, ?_⟩)
    (fun s hs κ t ht e => ?_) (fun s hs κ κ' t ht t' ht' e => ?_), hw₁, hh₁, hT₁'⟩
  · rw [hT₁' κ 0 (left_mem_Icc.2 zero_le_one), hδ0 κ 0 (h01 κ).1, add_zero]
  · rw [hT₁' κ 1 (right_mem_Icc.2 zero_le_one), hδ0 κ 1 (h01 κ).2, add_zero]
  · -- velocities: the plane projection of the combination is that of the velocity of `T`
    have dT₁ : DifferentiableAt ℝ (T₁.comp κ) t :=
      ((T₁.comp_contDiff κ).differentiable (by simp)).differentiableAt
    have dS : DifferentiableAt ℝ (fun u => T.comp κ u + depthShift (δ κ) u) t :=
      (dT κ t).add (hasDerivAt_depthShift (dδ κ t)).differentiableAt
    have hd : deriv (T₁.comp κ) t = deriv (T.comp κ) t + deriv (depthShift (δ κ)) t := by
      rw [deriv_eq_of_eqOn_Icc ht dT₁ dS (fun u hu => hT₁ κ u hu)]
      exact deriv_add (dT κ t) (hasDerivAt_depthShift (dδ κ t)).differentiableAt
    have hp : proj (deriv (T₁.comp κ) t) = proj (deriv (T.comp κ) t) := by
      rw [hd, hderiv]
    refine hv κ t ht ?_
    rw [← proj_combo_of_eq (s := s) hp, e]
    rfl
  · -- double points: the order of depths is the same in `T` and in `T₁`
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    by_contra hne
    have hne1 : T.comp κ t ≠ T.comp κ' t' := fun h => hne (T.comp_injective ht ht' h)
    have hne2 : T₁.comp κ t ≠ T₁.comp κ' t' := fun h => hne (T₁.comp_injective ht ht' h)
    refine combo_ne_of_depth hs (hproj κ t ht1) (hproj κ' t' ht') hne1 hne2 (fun hp => ?_) e
    rw [hT₁' κ t ht1, hT₁' κ' t' ht']
    exact hord κ κ' t ht1 t' ht' hp

/-- **Tangles that differ on parameter windows, in terms of components.** Two tangles `T` and
`T'` in one box that agree outside closed sets of parameters `W κ` inside the open interval
`(0, 1)`, the windows, are fixed-end isotopic when on the windows both project into one convex
set `V` of the `(x, z)`-plane and have the same depth, with nonvanishing derivative for `T`, and
when the depth of a point of a window is attained at no other point of `T` over `V`. -/
theorem fixedEndIsotopic_of_comp_windows {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) {W : Fin a ⊕ Fin c → Set ℝ} (hW : ∀ κ, IsClosed (W κ))
    (hW01 : ∀ κ, W κ ⊆ Ioo (0 : ℝ) 1) {V : Set (ℝ × ℝ)} (hV : Convex ℝ V)
    (hoff : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ W κ → T'.comp κ t = T.comp κ t)
    (hon : ∀ κ, ∀ t ∈ W κ, proj (T.comp κ t) ∈ V ∧ proj (T'.comp κ t) ∈ V ∧
      (T'.comp κ t).2.1 = (T.comp κ t).2.1 ∧ (deriv (T.comp κ) t).2.1 ≠ 0)
    (hdepth : ∀ κ, ∀ t ∈ W κ, ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1, proj (T.comp κ' t') ∈ V →
      (T.comp κ t).2.1 = (T.comp κ' t').2.1 → κ = κ' ∧ t = t') :
    T.FixedEndIsotopic T' := by
  classical
  -- the depth functions of the two tangles agree on `[0, 1]`
  have hy : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, (T'.comp κ t).2.1 = (T.comp κ t).2.1 := by
    intro κ t ht
    by_cases h : t ∈ W κ
    · exact (hon κ t h).2.2.1
    · rw [hoff κ t ht h]
  -- off the windows the combinations are the points of `T`
  have hcomb : ∀ (s : ℝ) κ, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ W κ →
      (1 - s) • T.comp κ t + s • T'.comp κ t = T.comp κ t := fun s κ t ht h =>
    combo_comp_of_eq s (hoff κ t ht h)
  -- on the windows the combinations project into `V`
  have hVW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ κ, ∀ t ∈ W κ,
      proj ((1 - s) • T.comp κ t + s • T'.comp κ t) ∈ V := fun s hs κ t ht =>
    proj_combo_mem hV hs (hon κ t ht).1 (hon κ t ht).2.1
  -- the point of `T` at a parameter projects into `V` as soon as its combination does
  have hV' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1,
      proj ((1 - s) • T.comp κ t + s • T'.comp κ t) ∈ V → proj (T.comp κ t) ∈ V := by
    intro s hs κ t ht h
    by_cases hWt : t ∈ W κ
    · exact (hon κ t hWt).1
    · rwa [hcomb s κ t ht hWt] at h
  have h01 : ∀ κ, (0 : ℝ) ∉ W κ ∧ (1 : ℝ) ∉ W κ := fun κ =>
    ⟨fun h => lt_irrefl _ (hW01 κ h).1, fun h => lt_irrefl _ (hW01 κ h).2⟩
  refine fixedEndIsotopic_of_comp_segment hw hh
    (fun κ => ⟨hoff κ 0 (left_mem_Icc.2 zero_le_one) (h01 κ).1,
      hoff κ 1 (right_mem_Icc.2 zero_le_one) (h01 κ).2⟩)
    (fun s hs κ t ht e => ?_) (fun s hs κ κ' t ht t' ht' e => ?_)
  · -- velocities
    have dT := ((T.comp_contDiff κ).differentiable (by simp)).differentiableAt (x := t)
    have dT' := ((T'.comp_contDiff κ).differentiable (by simp)).differentiableAt (x := t)
    by_cases hWt : t ∈ W κ
    · have hd : (deriv (T'.comp κ) t).2.1 = (deriv (T.comp κ) t).2.1 := by
        have h1 : HasDerivAt (fun t => (T'.comp κ t).2.1) (deriv (T'.comp κ) t).2.1 t :=
          dT'.hasDerivAt.snd.fst
        have h2 : HasDerivAt (fun t => (T.comp κ t).2.1) (deriv (T.comp κ) t).2.1 t :=
          dT.hasDerivAt.snd.fst
        rw [← h1.deriv, ← h2.deriv]
        exact deriv_eq_of_eqOn_Icc ht h1.differentiableAt h2.differentiableAt
          (fun u hu => hy κ u hu)
      have h := depth_combo_of_eq (s := s) hd
      rw [e] at h
      exact (hon κ t hWt).2.2.2 h.symm
    · have hd : deriv (T'.comp κ) t = deriv (T.comp κ) t :=
        deriv_eq_of_eqOn_Icc_inter ht ((hW κ).isOpen_compl.mem_nhds hWt) dT' dT
          (fun u hu => hoff κ u hu.1 hu.2)
      rw [hd, combo_self] at e
      exact T.comp_deriv_ne_zero κ ht e
  · -- double points
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hyy : (T.comp κ t).2.1 = (T.comp κ' t').2.1 := by
      have h := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e
      simpa only [depth_combo_of_eq (hy κ t ht1), depth_combo_of_eq (hy κ' t' ht')] using h
    by_cases hWt : t ∈ W κ
    · exact hdepth κ t hWt κ' t' ht' (hV' s hs κ' t' ht' (e ▸ hVW s hs κ t hWt)) hyy
    · by_cases hWt' : t' ∈ W κ'
      · obtain ⟨h1, h2⟩ :=
          hdepth κ' t' hWt' κ t ht1 (hV' s hs κ t ht1 (e ▸ hVW s hs κ' t' hWt')) hyy.symm
        exact ⟨h1.symm, h2.symm⟩
      · rw [hcomb s κ t ht1 hWt, hcomb s κ' t' ht' hWt'] at e
        exact T.comp_injective ht ht' e

end TangleB
