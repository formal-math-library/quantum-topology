/-
The two crossings that appear when one strand of a tangle is pushed over another.
-/
import Canon.Lemmas.Tangle.BigonStrands
import Canon.Lemmas.Tangle.LocalChangeBasic
import Canon.Lemmas.Tangle.LocalChangeCrossings

/-!
# The two crossings of a tangle with one strand pushed over another

Let the tangle `T'` be the tangle `T` with the strand of one window pushed over the strand of
another (`TangleB.IsBigonChange`).  This file compares the crossings of the two tangles: a
parameter over a crossing of `T` lies outside the windows and is a parameter over a crossing of
`T'` (`TangleB.IsBigonChange.of_mem_crossings`), and `T'` has two more crossings, on the windows
(`TangleB.IsBigonChange.of_mem_crossings'`).  In a code of `T'` the two new crossings are joined
by two arcs that bound a face with two sides, the same strand being in front at both
(`TangleB.IsBigonChange.exists_bigon`).
-/

open Set

namespace TangleB

variable {k l a b : ℕ} {T T' : TangleB k l}

/-! ### Points of a tangle and their parameters -/

/-- The relation of giving the same point of a component is transitive. -/
theorem SameParam.trans {y : Fin k ⊕ Fin l} {s t u : ℝ} (h : SameParam y s t)
    (h' : SameParam y t u) : SameParam y s u := by
  rcases y with i | j
  · exact Eq.trans (a := s) (b := t) (c := u) h h'
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, s - t = z := h
    obtain ⟨z', hz'⟩ : ∃ z : ℤ, t - u = z := h'
    exact ⟨z + z', by push_cast; linarith⟩

namespace RawPD

variable {P : RawPD a b} {o : P.Orientation} {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

/-- The component and the parameter of a dart whose point is given by a parameter. -/
theorem IsMarking.comp_eq_of_markPoint_eq (hm : P.IsMarking o T comp par) {d : P.Dart}
    {y : Fin k ⊕ Fin l} {s : ℝ} (hs : s ∈ familyDomain y)
    (h : markPoint T comp par d = T.curve y s) : comp d = y ∧ SameParam y (par d) s := by
  obtain ⟨h1, h2⟩ := T.curve_eq_imp (hm.par_mem_familyDomain d) hs h
  exact ⟨h1, h1 ▸ h2⟩

/-- **The darts at a parameter over a crossing.**  At a parameter of a component whose point
lies over a crossing sit a dart along which the tangle runs out and a dart along which it runs
in; their directed velocities are the projected velocity at the parameter and its opposite. -/
theorem IsMarking.exists_dart_at (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection)
    {y : Fin k ⊕ Fin l} {s : ℝ} (hs : s ∈ familyDomain y)
    (hc : proj (T.curve y s) ∈ T.crossings) (β : Bool) :
    ∃ d : P.Crossing × ZMod 4, markPoint T comp par (Sum.inl d) = T.curve y s ∧
      o.out (Sum.inl d) = β ∧
      markDir o T comp par (Sum.inl d) =
        (if β = true then (1 : ℝ) else -1) • proj (deriv (T.curve y) s) := by
  obtain ⟨d, hd, hβ⟩ := hm.exists_markPoint_eq hT (T.curve_mem_carrier_of_mem_familyDomain hs) hc β
  refine ⟨d, hd, hβ, ?_⟩
  obtain ⟨h1, h2⟩ := hm.comp_eq_of_markPoint_eq hs hd
  rw [markDir_eq_smul, hβ, h1, T.deriv_curve_eq_of_sameParam h2]

end RawPD

/-! ### The two crossings of the bigon -/

namespace IsBigonChange

variable {x : Fin 2 → Fin k ⊕ Fin l} {lo hi σ τ : Fin 2 → ℝ}

/-- The parameters of the crossings on the first window are parameters of its component. -/
theorem sigma_mem (h : IsBigonChange T T' x lo hi σ τ) (i : Fin 2) : σ i ∈ familyDomain (x 0) :=
  h.base.Icc_subset_familyDomain 0 (Ioo_subset_Icc_self (h.mem₀ i))

/-- The parameters of the crossings on the second window are parameters of its component. -/
theorem tau_mem (h : IsBigonChange T T' x lo hi σ τ) (i : Fin 2) : τ i ∈ familyDomain (x 1) :=
  h.base.Icc_subset_familyDomain 1 (Ioo_subset_Icc_self (h.mem₁ i))

/-- At the two listed points the first window lies over a crossing of the second tangle. -/
theorem proj_sigma_mem_crossings (h : IsBigonChange T T' x lo hi σ τ) (i : Fin 2) :
    proj (T'.curve (x 0) (σ i)) ∈ T'.crossings :=
  ⟨_, T'.curve_mem_carrier_of_mem_familyDomain (h.sigma_mem i), _, T'.curve_mem_carrier_of_mem_familyDomain (h.tau_mem i),
    fun he => (h.front i).ne (by rw [he]), rfl, (h.proj_eq i).symm⟩

/-- At the two listed points the second window lies over a crossing of the second tangle. -/
theorem proj_tau_mem_crossings (h : IsBigonChange T T' x lo hi σ τ) (i : Fin 2) :
    proj (T'.curve (x 1) (τ i)) ∈ T'.crossings := by
  rw [← h.proj_eq i]
  exact h.proj_sigma_mem_crossings i

/-- In the second tangle the first window lies over a crossing only at the two listed
parameters. -/
theorem eq_sigma_of_mem_crossings (h : IsBigonChange T T' x lo hi σ τ) {s : ℝ}
    (hs : s ∈ Icc (lo 0) (hi 0)) (hc : proj (T'.curve (x 0) s) ∈ T'.crossings) :
    ∃ i, s = σ i := by
  obtain ⟨y, t, ht, hne, hpr⟩ := T'.exists_curve_ne_of_proj_mem_crossings hc
  rcases IsLocalChange.forall_not_inWindow_or_exists x lo hi y t with hw | ⟨j, t', ht', hj, hst⟩
  · exact absurd hpr.symm (h.base.separated' 0 s hs y t ht hw hne.symm)
  · have hcurve : T'.curve y t = T'.curve (x j) t' := by
      rw [hj]
      exact (T'.curve_eq_of_sameParam hst).symm
    rw [hcurve] at hne hpr
    have hj' : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj' with rfl | rfl
    · exact absurd (congrArg (T'.curve (x 0)) (h.injOn' 0 (Ioo_subset_Icc_self ht') hs hpr)) hne
    · obtain ⟨i, hi, -⟩ := h.unique s hs t' (Ioo_subset_Icc_self ht') hpr.symm
      exact ⟨i, hi⟩

/-- In the second tangle the second window lies over a crossing only at the two listed
parameters. -/
theorem eq_tau_of_mem_crossings (h : IsBigonChange T T' x lo hi σ τ) {t : ℝ}
    (ht : t ∈ Icc (lo 1) (hi 1)) (hc : proj (T'.curve (x 1) t) ∈ T'.crossings) :
    ∃ i, t = τ i := by
  obtain ⟨y, s, hs, hne, hpr⟩ := T'.exists_curve_ne_of_proj_mem_crossings hc
  rcases IsLocalChange.forall_not_inWindow_or_exists x lo hi y s with hw | ⟨j, s', hs', hj, hst⟩
  · exact absurd hpr.symm (h.base.separated' 1 t ht y s hs hw hne.symm)
  · have hcurve : T'.curve y s = T'.curve (x j) s' := by
      rw [hj]
      exact (T'.curve_eq_of_sameParam hst).symm
    rw [hcurve] at hne hpr
    have hj' : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj' with rfl | rfl
    · obtain ⟨i, -, hi⟩ := h.unique s' (Ioo_subset_Icc_self hs') t ht hpr
      exact ⟨i, hi⟩
    · exact absurd (congrArg (T'.curve (x 1)) (h.injOn' 1 (Ioo_subset_Icc_self hs') ht hpr)) hne

/-- The two windows of a local change in two windows. -/
theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- In the first tangle no parameter of a closed window lies over a crossing. -/
theorem notMem_crossings_of_mem_Icc (h : IsBigonChange T T' x lo hi σ τ) (j : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (lo j) (hi j)) : proj (T.curve (x j) s) ∉ T.crossings := by
  intro hc
  obtain ⟨y, t, ht, hne, hpr⟩ := T.exists_curve_ne_of_proj_mem_crossings hc
  rcases IsLocalChange.forall_not_inWindow_or_exists x lo hi y t with
    hw | ⟨j', t', ht', hj', hst⟩
  · exact absurd hpr.symm (h.base.separated j s hs y t ht hw hne.symm)
  · have hcurve : T.curve y t = T.curve (x j') t' := by
      rw [hj']
      exact (T.curve_eq_of_sameParam hst).symm
    rw [hcurve] at hne hpr
    have ht'' := Ioo_subset_Icc_self ht'
    rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases j' with rfl | rfl
    · exact hne (congrArg (T.curve (x 0)) (h.injOn 0 ht'' hs hpr))
    · exact h.disjoint s hs t' ht'' hpr.symm
    · exact h.disjoint t' ht'' s hs hpr
    · exact hne (congrArg (T.curve (x 1)) (h.injOn 1 ht'' hs hpr))

/-- A parameter over a crossing of the first tangle lies in no closed window, the two tangles
pass through the same point there, and this point lies over a crossing of the second tangle. -/
theorem of_mem_crossings (h : IsBigonChange T T' x lo hi σ τ) {y : Fin k ⊕ Fin l} {t : ℝ}
    (ht : t ∈ familyDomain y) (hc : proj (T.curve y t) ∈ T.crossings) :
    (∀ j, x j = y → ∀ s ∈ Icc (lo j) (hi j), ¬ SameParam y s t) ∧
      T'.curve y t = T.curve y t ∧ proj (T'.curve y t) ∈ T'.crossings := by
  have key : ∀ {y : Fin k ⊕ Fin l} {t : ℝ}, t ∈ familyDomain y →
      proj (T.curve y t) ∈ T.crossings →
      (∀ j, x j = y → ∀ s ∈ Icc (lo j) (hi j), ¬ SameParam y s t) ∧
        T'.curve y t = T.curve y t := by
    intro y t ht hc
    have h1 : ∀ j, x j = y → ∀ s ∈ Icc (lo j) (hi j), ¬ SameParam y s t := by
      intro j hj s hs hst
      apply h.notMem_crossings_of_mem_Icc j hs
      rw [hj, T.curve_eq_of_sameParam hst]
      exact hc
    exact ⟨h1, h.base.curve_eq y t ht fun j hj ⟨s, hs, hst⟩ =>
      h1 j hj s (Ioo_subset_Icc_self hs) hst⟩
  obtain ⟨h1, h2⟩ := key ht hc
  refine ⟨h1, h2, ?_⟩
  obtain ⟨y', t', ht', hne, hpr⟩ := T.exists_curve_ne_of_proj_mem_crossings hc
  obtain ⟨-, h2'⟩ := key ht' (hpr ▸ hc)
  exact ⟨_, T'.curve_mem_carrier_of_mem_familyDomain ht, _, T'.curve_mem_carrier_of_mem_familyDomain ht',
    by rw [h2, h2']; exact hne.symm, rfl, by rw [h2, h2']; exact hpr⟩

/-- A parameter over a crossing of the second tangle is a parameter over a crossing of the first
tangle, at which the two tangles pass through the same point, or it is one of the parameters of
the two new crossings. -/
theorem of_mem_crossings' (h : IsBigonChange T T' x lo hi σ τ) {y : Fin k ⊕ Fin l} {t : ℝ}
    (ht : t ∈ familyDomain y) (hc : proj (T'.curve y t) ∈ T'.crossings) :
    (proj (T.curve y t) ∈ T.crossings ∧ T'.curve y t = T.curve y t) ∨
      (y = x 0 ∧ ∃ i, SameParam y (σ i) t) ∨ (y = x 1 ∧ ∃ i, SameParam y (τ i) t) := by
  rcases IsLocalChange.forall_not_inWindow_or_exists x lo hi y t with
    hw | ⟨j, t', ht', hj, hst⟩
  · left
    have h2 := h.base.curve_eq y t ht hw
    refine ⟨?_, h2⟩
    obtain ⟨y', s, hs, hne, hpr⟩ := T'.exists_curve_ne_of_proj_mem_crossings hc
    rcases IsLocalChange.forall_not_inWindow_or_exists x lo hi y' s with
      hw' | ⟨j', s', hs', hj', hst'⟩
    · have h2' := h.base.curve_eq y' s hs hw'
      exact ⟨_, T.curve_mem_carrier_of_mem_familyDomain ht, _, T.curve_mem_carrier_of_mem_familyDomain hs,
        by rw [← h2, ← h2']; exact hne.symm, rfl, by rw [← h2, ← h2']; exact hpr⟩
    · have hcurve : T'.curve y' s = T'.curve (x j') s' := by
        rw [hj']
        exact (T'.curve_eq_of_sameParam hst').symm
      rw [hcurve] at hne hpr
      exact absurd hpr (h.base.separated' j' s' (Ioo_subset_Icc_self hs') y t ht hw hne)
  · have hcurve : T'.curve y t = T'.curve (x j) t' := by
      rw [hj]
      exact (T'.curve_eq_of_sameParam hst).symm
    rw [hcurve] at hc
    right
    rcases fin_two_cases j with rfl | rfl
    · obtain ⟨i, rfl⟩ := h.eq_sigma_of_mem_crossings (Ioo_subset_Icc_self ht') hc
      exact Or.inl ⟨hj.symm, i, hst⟩
    · obtain ⟨i, rfl⟩ := h.eq_tau_of_mem_crossings (Ioo_subset_Icc_self ht') hc
      exact Or.inr ⟨hj.symm, i, hst⟩

/-- The two new crossings do not lie over crossings of the first tangle. -/
theorem proj_sigma_notMem_crossings (h : IsBigonChange T T' x lo hi σ τ) (i : Fin 2) :
    proj (T'.curve (x 0) (σ i)) ∉ T.crossings := by
  rintro ⟨p, hp, q, hq, hpq, hpc, hqc⟩
  have hc : proj (T'.curve (x 0) (σ i)) ∈ T.crossings := ⟨p, hp, q, hq, hpq, hpc, hqc⟩
  have key : ∀ r ∈ T.carrier, proj r = proj (T'.curve (x 0) (σ i)) →
      r ∈ T'.carrier ∧ r ≠ T'.curve (x 0) (σ i) := by
    intro r hr hrc
    obtain ⟨y, t, ht, rfl⟩ := T.exists_curve_eq_of_mem_carrier hr
    obtain ⟨h1, h2, -⟩ := h.of_mem_crossings ht (hrc ▸ hc)
    refine ⟨h2 ▸ T'.curve_mem_carrier_of_mem_familyDomain ht, fun he => ?_⟩
    obtain ⟨hy, hst⟩ := T'.curve_eq_imp (h.sigma_mem i) ht (he.symm.trans h2.symm)
    exact h1 0 hy (σ i) (Ioo_subset_Icc_self (h.mem₀ i)) (hy ▸ hst)
  obtain ⟨hp', hpne⟩ := key p hp hpc
  obtain ⟨hq', hqne⟩ := key q hq hqc
  rcases h.base.generic'.2.2 _ (T'.curve_mem_carrier_of_mem_familyDomain (h.sigma_mem i)) p hp' q hq' hpc.symm
    (hpc.trans hqc.symm) with h1 | h1 | h1
  · exact hpne h1.symm
  · exact hpq h1
  · exact hqne h1.symm

open RawPD

variable {D' : RawPD a b} {o' : D'.Orientation} {comp' : D'.Dart → Fin k ⊕ Fin l}
  {par' : D'.Dart → ℝ}

/-- The two crossings of the second tangle on the windows lie over different points. -/
theorem proj_sigma_ne (h : IsBigonChange T T' x lo hi σ τ) :
    proj (T'.curve (x 0) (σ 0)) ≠ proj (T'.curve (x 0) (σ 1)) := fun he =>
  h.lt.ne (h.injOn' 0 (Ioo_subset_Icc_self (h.mem₀ 0)) (Ioo_subset_Icc_self (h.mem₀ 1)) he)

/-- The two crossings are met at different parameters of the second window. -/
theorem tau_ne (h : IsBigonChange T T' x lo hi σ τ) : τ 0 ≠ τ 1 := fun he =>
  h.proj_sigma_ne (by rw [h.proj_eq 0, h.proj_eq 1, he])

/-- **The bigon in a code of the second tangle.**  A code of the tangle with one strand pushed
over another has two ends `p`, `q` at different crossings such that the arc leaving at the end
after `p` ends at `q` and the arc leaving at the end after `q` ends at `p`; the end `p` lies on
the strand in front and `q` on the strand behind.  The four arcs that leave the bigon start at
the ends `e₀`, `x₀` at which the tangle runs into and out of the first window, and `e₁`, `x₁`
at which it runs into and out of the second window. -/
theorem exists_bigon (h : IsBigonChange T T' x lo hi σ τ)
    (hm' : D'.IsMarking o' T' comp' par') :
    ∃ (p q e₀ x₀ e₁ x₁ : D'.Crossing × ZMod 4) (f g : Fin 2),
      p.1 ≠ q.1 ∧ D'.edge (Sum.inl (D'.rot p)) = Sum.inl q ∧
      D'.edge (Sum.inl (D'.rot q)) = Sum.inl p ∧ D'.isOver p = true ∧ D'.isOver q = false ∧
      (∃ i, proj (markPoint T' comp' par' (Sum.inl p)) = proj (T'.curve (x 0) (σ i))) ∧
      (∃ i, proj (markPoint T' comp' par' (Sum.inl q)) = proj (T'.curve (x 0) (σ i))) ∧
      τ f < τ g ∧
      markPoint T' comp' par' (Sum.inl e₀) = T'.curve (x 0) (σ 0) ∧
      o'.out (Sum.inl e₀) = false ∧
      markPoint T' comp' par' (Sum.inl x₀) = T'.curve (x 0) (σ 1) ∧
      o'.out (Sum.inl x₀) = true ∧
      markPoint T' comp' par' (Sum.inl e₁) = T'.curve (x 1) (τ f) ∧
      o'.out (Sum.inl e₁) = false ∧
      markPoint T' comp' par' (Sum.inl x₁) = T'.curve (x 1) (τ g) ∧
      o'.out (Sum.inl x₁) = true ∧
      ((D'.opp p = e₀ ∧ D'.opp (D'.rot q) = x₀) ∨ (D'.opp p = x₀ ∧ D'.opp (D'.rot q) = e₀)) ∧
      ((D'.opp (D'.rot p) = e₁ ∧ D'.opp q = x₁) ∨ (D'.opp (D'.rot p) = x₁ ∧ D'.opp q = e₁)) := by
  have hg' := h.base.generic'
  -- the darts at the two crossings
  have key0 := fun (i : Fin 2) (β : Bool) =>
    hm'.exists_dart_at hg' (h.sigma_mem i) (h.proj_sigma_mem_crossings i) β
  have key1 := fun (i : Fin 2) (β : Bool) =>
    hm'.exists_dart_at hg' (h.tau_mem i) (h.proj_tau_mem_crossings i) β
  choose A hAp hAo hAd using key0
  choose B hBp hBo hBd using key1
  have hAB : ∀ i β β', markPoint T' comp' par' (Sum.inl (A i β)) ≠
      markPoint T' comp' par' (Sum.inl (B i β')) := fun i β β' he =>
    (h.front i).ne (by rw [← hAp i β, ← hBp i β', he])
  have hprAB : ∀ i β β', proj (markPoint T' comp' par' (Sum.inl (A i β))) =
      proj (markPoint T' comp' par' (Sum.inl (B i β'))) := fun i β β' => by
    rw [hAp, hBp, h.proj_eq]
  -- opposite ends
  have hoppA : ∀ i β, D'.opp (A i β) = A i (!β) := fun i β =>
    Sum.inl.inj (hm'.eq_of_markPoint_eq (by rw [hm'.markPoint_opp, hAp, hAp])
      (by rw [o'.out_opp, hAo, hAo]))
  have hoppB : ∀ i β, D'.opp (B i β) = B i (!β) := fun i β =>
    Sum.inl.inj (hm'.eq_of_markPoint_eq (by rw [hm'.markPoint_opp, hBp, hBp])
      (by rw [o'.out_opp, hBo, hBo]))
  -- the determinants of the directed velocities
  set d : Fin 2 → ℝ := fun i => det2 (proj (deriv (T'.curve (x 0)) (σ i)))
    (proj (deriv (T'.curve (x 1)) (τ i))) with hd
  have hdet : ∀ i β β', det2 (markDir o' T' comp' par' (Sum.inl (A i β)))
      (markDir o' T' comp' par' (Sum.inl (B i β'))) =
      (if β = true then (1 : ℝ) else -1) * (if β' = true then (1 : ℝ) else -1) * d i :=
    fun i β β' => by rw [hAd, hBd, det2_smul_smul]
  have hdet' : ∀ i β β', det2 (markDir o' T' comp' par' (Sum.inl (B i β')))
      (markDir o' T' comp' par' (Sum.inl (A i β))) =
      -((if β = true then (1 : ℝ) else -1) * (if β' = true then (1 : ℝ) else -1) * d i) :=
    fun i β β' => by rw [det2_antisymm, hdet]
  -- the next end after an end of the first window, and after an end of the second window
  have hrotA : ∀ i β β', 0 < (if β = true then (1 : ℝ) else -1) *
      (if β' = true then (1 : ℝ) else -1) * d i → D'.rot (A i β) = B i β' := fun i β β' hpos =>
    (hm'.eq_rot_of_det2_pos hg' (hprAB i β β') (hAB i β β') (by rw [hdet]; exact hpos)).symm
  have hrotB : ∀ i β β', (if β = true then (1 : ℝ) else -1) *
      (if β' = true then (1 : ℝ) else -1) * d i < 0 → D'.rot (B i β') = A i β := fun i β β' hneg =>
    (hm'.eq_rot_of_det2_pos hg' (hprAB i β β').symm (hAB i β β').symm
      (by rw [hdet']; linarith)).symm
  -- the arc of the first window between the two crossings
  have hcompA : ∀ i β, comp' (Sum.inl (A i β)) = x 0 ∧
      SameParam (x 0) (par' (Sum.inl (A i β))) (σ i) := fun i β =>
    hm'.comp_eq_of_markPoint_eq (h.sigma_mem i) (hAp i β)
  have hcompB : ∀ i β, comp' (Sum.inl (B i β)) = x 1 ∧
      SameParam (x 1) (par' (Sum.inl (B i β))) (τ i) := fun i β =>
    hm'.comp_eq_of_markPoint_eq (h.tau_mem i) (hBp i β)
  have hedgeA : D'.edge (Sum.inl (A 0 true)) = Sum.inl (A 1 false) := by
    refine hm'.edge_eq_of_next (hAo 0 true) (hAo 1 false)
      ((hcompA 1 false).1.trans (hcompA 0 true).1.symm) (sub_pos.2 h.lt) ?_ ?_
    · rw [(hcompA 0 true).1]
      refine (hcompA 1 false).2.trans ?_
      have := ((hcompA 0 true).2.add_right (σ 1 - σ 0)).symm
      rwa [add_sub_cancel] at this
    · intro θ hθ hc
      rw [(hcompA 0 true).1,
        T'.curve_eq_of_sameParam ((hcompA 0 true).2.add_right θ)] at hc
      obtain ⟨i, hi⟩ := h.eq_sigma_of_mem_crossings
        ⟨by linarith [(h.mem₀ 0).1, hθ.1], by linarith [(h.mem₀ 1).2, hθ.2]⟩ hc
      have hi' : i = 0 ∨ i = 1 := by
        rcases i with ⟨_ | _ | n, hn⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      rcases hi' with rfl | rfl
      · linarith [hθ.1]
      · linarith [hθ.2]
  have hedgeB : ∀ f g : Fin 2, τ f < τ g →
      D'.edge (Sum.inl (B f true)) = Sum.inl (B g false) := by
    intro f g hfg
    refine hm'.edge_eq_of_next (hBo f true) (hBo g false)
      ((hcompB g false).1.trans (hcompB f true).1.symm) (sub_pos.2 hfg) ?_ ?_
    · rw [(hcompB f true).1]
      refine (hcompB g false).2.trans ?_
      have := ((hcompB f true).2.add_right (τ g - τ f)).symm
      rwa [add_sub_cancel] at this
    · intro θ hθ hc
      rw [(hcompB f true).1,
        T'.curve_eq_of_sameParam ((hcompB f true).2.add_right θ)] at hc
      obtain ⟨i, hi⟩ := h.eq_tau_of_mem_crossings
        ⟨by linarith [(h.mem₁ f).1, hθ.1], by linarith [(h.mem₁ g).2, hθ.2]⟩ hc
      have hfg' : ∀ i : Fin 2, i = f ∨ i = g := by
        have hne : f ≠ g := fun he => hfg.ne (by rw [he])
        intro i
        omega
      rcases hfg' i with rfl | rfl
      · linarith [hθ.1]
      · linarith [hθ.2]
  have hd01 : d 0 * d 1 < 0 := h.det_mul_neg
  have hedgeA' : D'.edge (Sum.inl (A 1 false)) = Sum.inl (A 0 true) := by
    rw [← hedgeA, D'.edge_edge]
  have hedgeB' : ∀ f g : Fin 2, τ f < τ g →
      D'.edge (Sum.inl (B g false)) = Sum.inl (B f true) := fun f g hfg => by
    rw [← hedgeB f g hfg, D'.edge_edge]
  -- the statement, for the two ends `p`, `q` once the ends after them are known
  have fin : ∀ (i j : Fin 2) (β β' γ γ' : Bool), i ≠ j →
      D'.rot (A i β) = B i β' → D'.rot (B j γ') = A j γ →
      D'.edge (Sum.inl (B i β')) = Sum.inl (B j γ') →
      D'.edge (Sum.inl (A j γ)) = Sum.inl (A i β) →
      (A i β).1 ≠ (B j γ').1 ∧ D'.edge (Sum.inl (D'.rot (A i β))) = Sum.inl (B j γ') ∧
      D'.edge (Sum.inl (D'.rot (B j γ'))) = Sum.inl (A i β) ∧ D'.isOver (A i β) = true ∧
      D'.isOver (B j γ') = false ∧
      (∃ i', proj (markPoint T' comp' par' (Sum.inl (A i β))) = proj (T'.curve (x 0) (σ i'))) ∧
      (∃ i', proj (markPoint T' comp' par' (Sum.inl (B j γ'))) =
        proj (T'.curve (x 0) (σ i'))) ∧
      D'.opp (A i β) = A i (!β) ∧ D'.opp (D'.rot (B j γ')) = A j (!γ) ∧
      D'.opp (D'.rot (A i β)) = B i (!β') ∧ D'.opp (B j γ') = B j (!γ') := by
    intro i j β β' γ γ' hij hr hr' he he'
    refine ⟨fun hfst => ?_, by rw [hr, he], by rw [hr', he'], ?_, ?_, ⟨i, by rw [hAp]⟩,
      ⟨j, by rw [hBp, h.proj_eq]⟩, hoppA i β, by rw [hr', hoppA], by rw [hr, hoppB], hoppB j γ'⟩
    · have e1 := hm'.proj_markPoint_eq (A i β)
      have e2 := hm'.proj_markPoint_eq (B j γ')
      rw [hfst, ← e2, hAp, hBp, ← h.proj_eq] at e1
      have hσ := h.injOn' 0 (Ioo_subset_Icc_self (h.mem₀ i)) (Ioo_subset_Icc_self (h.mem₀ j)) e1
      have hlt := h.lt
      have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlt.ne hσ
      · exact hlt.ne hσ.symm
    · rw [hm'.isOver_iff_lt, hr, hAp, hBp]
      exact h.front i
    · rw [Bool.eq_false_iff]
      intro ht
      rw [hm'.isOver_iff_lt, hr', hAp, hBp] at ht
      exact absurd ht (not_lt.2 (h.front j).le)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases lt_or_gt_of_ne h.tau_ne with hτ | hτ
  · rcases lt_trichotomy (d 0) 0 with hd0 | hd0 | hd0
    · have hd1 : 0 < d 1 := by nlinarith
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
        fin 1 0 false false true true h01.symm (hrotA 1 false false (by simpa using hd1))
          (hrotB 0 true true (by simpa using hd0)) (hedgeB' 0 1 hτ) hedgeA
      exact ⟨A 1 false, B 0 true, A 0 false, A 1 true, B 0 false, B 1 true, 0, 1, c1, c2, c3, c4,
        c5, c6, c7, hτ, hAp 0 false, hAo 0 false, hAp 1 true, hAo 1 true, hBp 0 false,
        hBo 0 false, hBp 1 true, hBo 1 true, Or.inr ⟨c8, c9⟩, Or.inr ⟨c10, c11⟩⟩
    · rw [hd0, zero_mul] at hd01
      exact absurd hd01 (lt_irrefl 0)
    · have hd1 : d 1 < 0 := by nlinarith
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
        fin 0 1 true true false false h01 (hrotA 0 true true (by simpa using hd0))
          (hrotB 1 false false (by simpa using hd1)) (hedgeB 0 1 hτ) hedgeA'
      exact ⟨A 0 true, B 1 false, A 0 false, A 1 true, B 0 false, B 1 true, 0, 1, c1, c2, c3, c4,
        c5, c6, c7, hτ, hAp 0 false, hAo 0 false, hAp 1 true, hAo 1 true, hBp 0 false,
        hBo 0 false, hBp 1 true, hBo 1 true, Or.inl ⟨c8, c9⟩, Or.inl ⟨c10, c11⟩⟩
  · rcases lt_trichotomy (d 0) 0 with hd0 | hd0 | hd0
    · have hd1 : 0 < d 1 := by nlinarith
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
        fin 0 1 true false false true h01 (hrotA 0 true false (by simpa using hd0))
          (hrotB 1 false true (by simpa using hd1)) (hedgeB' 1 0 hτ) hedgeA'
      exact ⟨A 0 true, B 1 true, A 0 false, A 1 true, B 1 false, B 0 true, 1, 0, c1, c2, c3, c4,
        c5, c6, c7, hτ, hAp 0 false, hAo 0 false, hAp 1 true, hAo 1 true, hBp 1 false,
        hBo 1 false, hBp 0 true, hBo 0 true, Or.inl ⟨c8, c9⟩, Or.inr ⟨c10, c11⟩⟩
    · rw [hd0, zero_mul] at hd01
      exact absurd hd01 (lt_irrefl 0)
    · have hd1 : d 1 < 0 := by nlinarith
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
        fin 1 0 false true true false h01.symm (hrotA 1 false true (by simpa using hd1))
          (hrotB 0 true false (by simpa using hd0)) (hedgeB 1 0 hτ) hedgeA
      exact ⟨A 1 false, B 0 false, A 0 false, A 1 true, B 1 false, B 0 true, 1, 0, c1, c2, c3,
        c4, c5, c6, c7, hτ, hAp 0 false, hAo 0 false, hAp 1 true, hAo 1 true, hBp 1 false,
        hBo 1 false, hBp 0 true, hBo 0 true, Or.inr ⟨c8, c9⟩, Or.inl ⟨c10, c11⟩⟩

end IsBigonChange

end TangleB
