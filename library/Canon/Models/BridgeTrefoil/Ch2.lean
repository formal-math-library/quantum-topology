import Canon.Models.BridgeTrefoil.Statement

noncomputable section

open Function Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- A nonzero linear form on `ℝ³` is nonzero on some basis vector. -/
theorem exists_single_ne_zero (ℓ : ℝ³ →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ i : Fin 3, ℓ (EuclideanSpace.single i 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hℓ
  refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_
  simpa using h i

/-- The linear map of `ℝ³` that exchanges the coordinates `i` and `2` and then replaces the
third coordinate by `ℓ x`: `x ↦ (x ∘ swap i 2) + (ℓ x - x_i) e₂`. -/
def shearMap (ℓ : ℝ³ →ₗ[ℝ] ℝ) (i : Fin 3) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun x := WithLp.toLp 2 (fun j => x (Equiv.swap i 2 j)) +
    (ℓ x - x i) • EuclideanSpace.single 2 1
  map_add' x y := by
    ext j
    simp
    split_ifs <;> ring
  map_smul' s x := by
    ext j
    simp
    split_ifs <;> ring

/-- The third coordinate of the image of `x` is `ℓ x`. -/
theorem shearMap_apply_two (ℓ : ℝ³ →ₗ[ℝ] ℝ) (i : Fin 3) (x : ℝ³) : shearMap ℓ i x 2 = ℓ x := by
  simp [shearMap]

/-- If `ℓ e_i ≠ 0`, the map is injective. -/
theorem shearMap_injective (ℓ : ℝ³ →ₗ[ℝ] ℝ) (i : Fin 3)
    (hi : ℓ (EuclideanSpace.single i 1) ≠ 0) : Injective (shearMap ℓ i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hk : ∀ k : Fin 3, k ≠ i → x k = 0 := by
    intro k hk
    have := congrArg (· (Equiv.swap i 2 k)) hx
    simpa [shearMap, Equiv.swap_apply_eq_iff, hk] using this
  have h2 : ℓ x = 0 := by
    have := congrArg (· 2) hx
    simpa [shearMap] using this
  have hxi : x = x i • EuclideanSpace.single i 1 := by
    ext k
    by_cases hk' : k = i
    · subst hk'
      simp
    · simp [hk k hk', hk']
  have hm : x i * ℓ (EuclideanSpace.single i 1) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← hxi]
    exact h2
  have hxi0 : x i = 0 := (mul_eq_zero.1 hm).resolve_right hi
  ext k
  by_cases hk' : k = i
  · subst hk'
    simpa using hxi0
  · simpa using hk k hk'

/-- (2p) holds: some linear automorphism of `ℝ³` makes `ℓ` the third coordinate, and carries a
knot to a knot. -/
theorem holds_owed_2p_height_coordinate : owed_2p_height_coordinate := by
  intro f ℓ hf hℓ
  obtain ⟨i, hi⟩ := exists_single_ne_zero ℓ hℓ
  let A : ℝ³ ≃L[ℝ] ℝ³ :=
    (LinearEquiv.ofInjectiveEndo (shearMap ℓ i)
      (shearMap_injective ℓ i hi)).toContinuousLinearEquiv
  have hA : ∀ x, A x = shearMap ℓ i x := fun _ => rfl
  refine ⟨A, ⟨A.injective.comp hf.1, A.contDiff.comp hf.2.1, fun t => ?_⟩,
    fun x => by rw [hA]; exact shearMap_apply_two ℓ i x⟩
  have hg := ((hf.2.1.differentiable (by simp)) t).hasDerivAt
  have hd := (A : ℝ³ →L[ℝ] ℝ³).hasFDerivAt.comp_hasDerivAt t hg
  have e : deriv (fun t => A (f (Circle.exp t))) t =
      A (deriv (fun t => f (Circle.exp t)) t) := hd.deriv
  show deriv (fun t => A (f (Circle.exp t))) t ≠ 0
  rw [e]
  exact fun h0 => hf.2.2 t (A.map_eq_zero_iff.1 h0)

/-- Where `h` is continuous and injective on `[lo, hi]` and carries it into the interval between
its end values, the parameter at the height `c` is continuous in `c` there: the inverse of a
continuous bijection of a compact interval onto an interval. -/
theorem continuousOn_arcParam {h : ℝ → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hc : ContinuousOn h (Icc lo hi)) (hinj : InjOn h (Icc lo hi))
    (hmaps : MapsTo h (Icc lo hi) (uIcc (h lo) (h hi))) :
    ContinuousOn (arcParam h lo hi) (uIcc (h lo) (h hi)) := by
  let φ : Icc lo hi → uIcc (h lo) (h hi) := fun t => ⟨h t, hmaps t.2⟩
  have hφc : Continuous φ := hc.domRestrict.subtype_mk _
  have hbij : Bijective φ := by
    refine ⟨fun t u htu => Subtype.ext (hinj t.2 u.2 (congrArg Subtype.val htu)), ?_⟩
    rintro ⟨c, hc'⟩
    obtain ⟨hm, hv⟩ := arcParam_spec hlh hc hc'
    exact ⟨⟨_, hm⟩, Subtype.ext hv⟩
  let e := hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)
  have he : ∀ (c : ℝ) (hc' : c ∈ uIcc (h lo) (h hi)),
      arcParam h lo hi c = (e.symm ⟨c, hc'⟩ : ℝ) := by
    intro c hc'
    obtain ⟨hm, hv⟩ := arcParam_spec hlh hc hc'
    have : e ⟨arcParam h lo hi c, hm⟩ = ⟨c, hc'⟩ := Subtype.ext hv
    rw [← this, e.symm_apply_apply]
  rw [continuousOn_iff_continuous_domRestrict]
  have hr : (uIcc (h lo) (h hi)).domRestrict (arcParam h lo hi) =
      fun c => (e.symm c : ℝ) := funext fun c => he c c.2
  rw [hr]
  exact continuous_subtype_val.comp e.symm.continuous

/-- (2a, the inverse functions) holds: on one valley, the parameters along the falling and the
rising arc depend continuously on the height. -/
theorem holds_owed_2a_tau_continuous : owed_2a_tau_continuous := by
  rintro h t₀ m hc hp ⟨h1, h2, ha, hm⟩
  have hend : h (t₀ + 2 * π) = h t₀ := hp t₀
  have hlow : h m < h t₀ := ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  constructor
  · have e : uIcc (h t₀) (h m) = Icc (h m) (h t₀) := uIcc_of_ge hlow.le
    rw [← e]
    refine continuousOn_arcParam h1.le hc.continuousOn ha.injOn fun t ht => ?_
    rw [e]
    exact ⟨ha.antitoneOn ht ⟨h1.le, le_rfl⟩ ht.2, ha.antitoneOn ⟨le_rfl, h1.le⟩ ht ht.1⟩
  · have e : uIcc (h m) (h (t₀ + 2 * π)) = Icc (h m) (h t₀) := by
      rw [hend]
      exact uIcc_of_le hlow.le
    rw [← e]
    refine continuousOn_arcParam h2.le hc.continuousOn hm.injOn fun t ht => ?_
    rw [e, ← hend]
    exact ⟨hm.monotoneOn ⟨le_rfl, h2.le⟩ ht ht.1, hm.monotoneOn ht ⟨h2.le, le_rfl⟩ ht.2⟩

/-- The horizontal part of a point of `ℝ³` depends continuously on the point. -/
theorem continuous_horiz : Continuous horiz := by
  have e : horiz = fun x : ℝ³ => ((x 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [horiz]) (by simp [horiz])
  rw [e]
  fun_prop

/-- A point of `ℝ³` is the point with its horizontal part at its height; for a point of a knot,
the height is that of the knot. -/
theorem lift3_horiz_knot (f : Circle → ℝ³) (s : ℝ) :
    lift3 (horiz (f (Circle.exp s))) (knotHeight f s) = f (Circle.exp s) :=
  lift3_horiz _

/-- (2a, the arcs) holds: the falling and the rising arc of a knot with one valley form a pair
of arcs over the heights of the bottom and the top, and the image of the knot is their union. -/
theorem holds_owed_2a_arcs : owed_2a_arcs := by
  intro f t₀ m hf hv hτ₁ hτ₂
  obtain ⟨h1, h2, ha, hm⟩ := hv
  have hH : Continuous (knotHeight f) :=
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous.comp hf.2.1.continuous
  have hend : knotHeight f (t₀ + 2 * π) = knotHeight f t₀ := knotHeight_periodic f t₀
  have hlow : knotHeight f m < knotHeight f t₀ := ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  have spec1 : ∀ c ∈ Icc (knotHeight f m) (knotHeight f t₀),
      arcParam (knotHeight f) t₀ m c ∈ Icc t₀ m ∧
        knotHeight f (arcParam (knotHeight f) t₀ m c) = c := fun c hc =>
    arcParam_spec h1.le hH.continuousOn (by rwa [uIcc_of_ge hlow.le])
  have spec2 : ∀ c ∈ Icc (knotHeight f m) (knotHeight f t₀),
      arcParam (knotHeight f) m (t₀ + 2 * π) c ∈ Icc m (t₀ + 2 * π) ∧
        knotHeight f (arcParam (knotHeight f) m (t₀ + 2 * π) c) = c := fun c hc =>
    arcParam_spec h2.le hH.continuousOn (by rwa [hend, uIcc_of_le hlow.le])
  have hg : Continuous fun s : ℝ => horiz (f (Circle.exp s)) :=
    continuous_horiz.comp hf.2.1.continuous
  refine ⟨⟨hlow, hg.comp_continuousOn hτ₁, hg.comp_continuousOn hτ₂,
    by rw [arc₁_bottom ⟨h1, h2, ha, hm⟩, arc₂_bottom ⟨h1, h2, ha, hm⟩], ?_, ?_⟩, ?_⟩
  · have e1 : arcParam (knotHeight f) t₀ m (knotHeight f t₀) = t₀ :=
      arcParam_apply ha.injOn ⟨le_rfl, h1.le⟩
    have e2 : arcParam (knotHeight f) m (t₀ + 2 * π) (knotHeight f t₀) = t₀ + 2 * π := by
      rw [← hend]
      exact arcParam_apply hm.injOn ⟨h2.le, le_rfl⟩
    simp only [arc₁, arc₂, e1, e2, Circle.periodic_exp t₀]
  · intro c hc heq
    have hcI : c ∈ Icc (knotHeight f m) (knotHeight f t₀) := Ioo_subset_Icc_self hc
    obtain ⟨hs₁, hH₁⟩ := spec1 c hcI
    obtain ⟨hs₂, hH₂⟩ := spec2 c hcI
    set s₁ := arcParam (knotHeight f) t₀ m c
    set s₂ := arcParam (knotHeight f) m (t₀ + 2 * π) c
    have hP : f (Circle.exp s₁) = f (Circle.exp s₂) := by
      rw [← lift3_horiz_knot f s₁, ← lift3_horiz_knot f s₂, hH₁, hH₂]
      exact congrArg (lift3 · c) heq
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hf.1 hP)
    have hs₁t : t₀ < s₁ := lt_of_le_of_ne hs₁.1 (fun e => by
      rw [← e] at hH₁; rw [hH₁] at hc; exact lt_irrefl _ hc.2)
    have hs₂t : s₂ < t₀ + 2 * π := lt_of_le_of_ne hs₂.2 (fun e => by
      rw [e, hend] at hH₂; rw [← hH₂] at hc; exact lt_irrefl _ hc.2)
    have hs₁m : s₁ < m := lt_of_le_of_ne hs₁.2 (fun e => by
      rw [e] at hH₁; rw [← hH₁] at hc; exact lt_irrefl _ hc.1)
    have hπ : 0 < 2 * π := by positivity
    have hn1 : (n : ℝ) < 0 := by
      by_contra hh
      push Not at hh
      nlinarith [hs₂.1]
    have hn2 : (-1 : ℝ) < n := by
      by_contra hh
      push Not at hh
      nlinarith [hs₂.1]
    have a1 : n < (0 : ℤ) := by exact_mod_cast hn1
    have a2 : (-1 : ℤ) < n := by exact_mod_cast hn2
    omega
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨s', rfl⟩ := Circle.exp_surjective z
      obtain ⟨s, hs, hss⟩ := Circle.periodic_exp.exists_mem_Ico (by positivity) s' t₀
      rw [hss]
      rcases le_or_gt s m with hsm | hsm
      · have hsI : s ∈ Icc t₀ m := ⟨hs.1, hsm⟩
        refine Or.inl ⟨knotHeight f s, ⟨ha.antitoneOn hsI ⟨h1.le, le_rfl⟩ hsm,
          ha.antitoneOn ⟨le_rfl, h1.le⟩ hsI hs.1⟩, ?_⟩
        simp only [arc₁, arcParam_apply ha.injOn hsI]
        exact lift3_horiz_knot f s
      · have hsI : s ∈ Icc m (t₀ + 2 * π) := ⟨hsm.le, hs.2.le⟩
        refine Or.inr ⟨knotHeight f s, ⟨hm.monotoneOn ⟨le_rfl, h2.le⟩ hsI hsm.le, ?_⟩, ?_⟩
        · rw [← hend]
          exact hm.monotoneOn hsI ⟨h2.le, le_rfl⟩ hs.2.le
        · simp only [arc₂, arcParam_apply hm.injOn hsI]
          exact lift3_horiz_knot f s
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · refine ⟨Circle.exp (arcParam (knotHeight f) t₀ m c), ?_⟩
        have e := lift3_horiz_knot f (arcParam (knotHeight f) t₀ m c)
        rw [(spec1 c hc).2] at e
        exact e.symm
      · refine ⟨Circle.exp (arcParam (knotHeight f) m (t₀ + 2 * π) c), ?_⟩
        have e := lift3_horiz_knot f (arcParam (knotHeight f) m (t₀ + 2 * π) c)
        rw [(spec2 c hc).2] at e
        exact e.symm

/-- (2b) holds: for a pair of arcs the chord width is a lens width and the chord midpoint is
continuous. -/
theorem holds_owed_2b_chord : owed_2b_chord := by
  rintro p₁ p₂ a b ⟨hab, h1, h2, ha, hb, hne⟩
  refine ⟨⟨hab, (h2.sub h1).norm, by simp [chordWidth, ha], by simp [chordWidth, hb],
    fun c hc => norm_pos_iff.2 (sub_ne_zero.2 (hne c hc).symm)⟩, (h1.add h2).div_const 2⟩

end BridgeTrefoil
