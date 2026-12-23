import Canon.Other.Proofs.Lemmas.Analysis.FiniteLevelSets
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.EquivariantTransversality
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.WindingSum

/-!
# The fibre coordinate of a periodic map of a surface

For a periodic diffeomorphism `f` of order `m` an equivariant function with isolated zeros gives,
off the orbits of its zeros, the coordinate along the fibres of the mapping torus. About a zero it
is in a rotation disc a positive multiple of a power with winding number `w`, where `1 + r w` is a
multiple of the order `p` of the rotation, and the numbers `w / p` have sum zero over the orbits.

## Main definitions

* `Canon.RotationDiscs.FibreCoordinate R`: such a function with its discs.

## Main results

* `Canon.RotationDiscs.nonempty_fibreCoordinate`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

variable {S : ClosedOrientedManifold 2} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

/-- An equivariant function whose zeros are the orbits of the centres of given rotation discs, in
which it is a positive multiple of a winding power; the rotations of order above one come from the
discs of `R`, shrunk along the rays. -/
structure RotationDiscs.FibreCoordinate (R : RotationDiscs f) where
  /-- The number of orbits of zeros. -/
  count : ℕ
  /-- The discs about the zeros. -/
  disc : Fin count → ℂ → S.carrier
  /-- The orders of the rotations. -/
  p : Fin count → ℕ
  /-- The numbers of translates. -/
  k : Fin count → ℕ
  /-- The angles of the rotations, as multiples of `1 / p` of a turn. -/
  r : Fin count → ℤ
  /-- The winding numbers. -/
  w : Fin count → ℤ
  /-- The function. -/
  map : S.carrier → ℂ
  isEquivariantFunction : IsEquivariantFunction f map
  three_le_count : 3 ≤ count
  isRotationDisc : ∀ i, IsRotationDisc f (disc i) (p i) (k i) (r i)
  disjoint : Pairwise fun i l => ∀ j : ℕ,
    Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ j) '' range (disc i)) (range (disc l))
  dvd : ∀ i, (p i : ℤ) ∣ 1 + r i * w i
  sum_eq_zero : ∑ i, (w i : ℚ) / p i = 0
  map_disc : ∀ i z, ∃ c : ℝ, 0 < c ∧ map (disc i z) = c * windingPower (w i) z
  map_centre : ∀ i, map (disc i 0) = 0
  exists_eq : ∀ x, map x = 0 →
    ∃ i, ∃ l : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ l) (disc i 0) = x
  origin : ∀ i, p i = 1 ∨
    ∃ l ε, 0 < ε ∧ p i = R.p l ∧ disc i = R.disc l ∘ discSqueeze ε

/-- On a squeezed disc a winding power is a positive multiple of itself. -/
theorem exists_windingPower_discSqueeze (w : ℤ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∃ c : ℝ, 0 < c ∧ windingPower w (discSqueeze ε z) = c * windingPower w z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨1, one_pos, by rw [discSqueeze_zero, Complex.ofReal_one, one_mul]⟩
  · refine ⟨(squeezeRadius ε ‖z‖ / ‖z‖) ^ w.natAbs, pow_pos (div_pos
      (squeezeRadius_pos hε (norm_pos_iff.2 hz)) (norm_pos_iff.2 hz)) _, ?_⟩
    unfold windingPower
    split_ifs <;>
      simp only [discSqueeze, rescaleRadius, Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_pow, Complex.ofReal_pow]

/-- The rest of the order undoes a power of a permutation. -/
private theorem perm_pow_sub_mod_apply {α : Type*} {F : Equiv.Perm α} (hF : 0 < orderOf F)
    (b : ℕ) (y : α) : (F ^ (orderOf F - b % orderOf F)) ((F ^ b) y) = y := by
  rw [← Equiv.Perm.mul_apply, ← pow_add, orderOf_dvd_iff_pow_eq_one.1, Equiv.Perm.one_apply]
  refine ⟨b / orderOf F + 1, ?_⟩
  have := Nat.mod_add_div b (orderOf F)
  have := Nat.mod_lt b hF
  rw [mul_add, mul_one]
  omega

/-- The translates of two sets are disjoint when their orbits are. -/
theorem disjoint_perm_pow_image (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier))
    {A B : Set S.carrier}
    (h : ∀ j : ℕ, Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ j) '' A) B) (a b : ℕ) :
    Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ a) '' A)
      (((f.toEquiv : Equiv.Perm S.carrier) ^ b) '' B) := by
  set F : Equiv.Perm S.carrier := f.toEquiv
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  refine disjoint_left.1 (h ((orderOf F - b % orderOf F) + a)) ⟨x, hx, ?_⟩ hy
  rw [pow_add, Equiv.Perm.mul_apply, ← e, perm_pow_sub_mod_apply hm]

/-- A disc inside a free rotation disc is one. -/
theorem IsRotationDisc.of_range_subset {c d : ℂ → S.carrier}
    (hc : IsRotationDisc f c 1 (orderOf (f.toEquiv : Equiv.Perm S.carrier)) 0)
    (hd : IsPositiveDiscChart S d) (hsub : range d ⊆ range c) :
    IsRotationDisc f d 1 (orderOf (f.toEquiv : Equiv.Perm S.carrier)) 0 :=
  ⟨hd, hc.k_pos, hc.p_pos, hc.mul_eq, hc.isCoprime, fun z => by simp [pow_orderOf_eq_one],
    fun j hj hjk => (hc.disjoint j hj hjk).mono (image_mono hsub) hsub⟩

/-- About a regular zero an equivariant function is the coordinate or its conjugate in some disc
inside a given one. -/
private theorem exists_zeroDisc {G : S.carrier → ℂ} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ G)
    {c : ℂ → S.carrier} (hc : IsPositiveDiscChart S c) (h0 : G (c 0) = 0)
    (hreg : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ G (c 0)) :
    ∃ (φ : ℂ → S.carrier) (w : ℤ), w ≠ 0 ∧ IsPositiveDiscChart S φ ∧ φ 0 = c 0 ∧
      range φ ⊆ range c ∧ (∀ᶠ z in 𝓝 0, G (φ z) = windingPower w z) ∧
      ∀ z, ∃ t : ℝ, 0 < t ∧ G (φ z) = t * windingPower w z := by
  set g := G ∘ c
  have hg : ContDiff ℝ ∞ g := (hG.comp hc.contMDiff).contDiff
  have hgl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g 0 :=
    (hc.isLocalDiffeomorph 0).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) hreg
  obtain ⟨Φ, hΦ0, hΦ⟩ := hgl
  have hΦz : Φ 0 = 0 := (hΦ hΦ0).symm.trans h0
  have hd0 : (fderiv ℝ g 0).det ≠ 0 := by
    have hb : Function.Bijective (differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g 0) :=
      bijective_differential ⟨Φ, hΦ0, hΦ⟩ (by simp)
    unfold differential at hb
    rw [mfderiv_eq_fderiv] at hb
    exact (LinearEquiv.ofBijective (fderiv ℝ g 0).toLinearMap hb).isUnit_det'.ne_zero
  set h : ℂ → ℂ := Φ.invFun
  have hh0 : h 0 = 0 := (congrArg h hΦz).symm.trans (Φ.toPartialEquiv.left_inv hΦ0)
  have hht : ∀ y ∈ Φ.target, g (h y) = y := fun y hy =>
    (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
  have hhs : ∀ y ∈ Φ.target, ContDiffAt ℝ ∞ h y := fun y hy =>
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).contDiffAt
  have hmul : ∀ y ∈ Φ.target, (fderiv ℝ g (h y)).det * (fderiv ℝ h y).det = 1 := fun y hy => by
    have he : g ∘ h =ᶠ[𝓝 y] id := eventually_of_mem (Φ.open_target.mem_nhds hy) hht
    have h1 := congrArg ContinuousLinearMap.det (he.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_comp y (hg.differentiable (by simp) _) ((hhs y hy).differentiableAt (by simp)),
      fderiv_id] at h1
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h1
  have h0t : (0 : ℂ) ∈ Φ.target := hΦz ▸ Φ.map_source hΦ0
  -- the sign
  obtain ⟨w, hw1, hwpos⟩ : ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ 0 < w * (fderiv ℝ g 0).det := by
    rcases lt_or_gt_of_ne hd0 with hn | hp
    · exact ⟨-1, .inr rfl, by simpa using hn⟩
    · exact ⟨1, .inl rfl, by simpa using hp⟩
  have hnat : w.natAbs = 1 := by rcases hw1 with rfl | rfl <;> rfl
  have hev : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ Φ.target ∧ 0 < w * (fderiv ℝ g (h y)).det := by
    refine (Φ.open_target.eventually_mem h0t).and ?_
    have hc' : ContinuousAt (fun y => (w : ℝ) * (fderiv ℝ g (h y)).det) 0 :=
      continuousAt_const.mul (((ContinuousLinearMap.continuous_det.comp
        (hg.continuous_fderiv (by simp))).continuousAt).comp (hhs 0 h0t).continuousAt)
    exact hc'.eventually_const_lt (by simpa only [hh0] using hwpos)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set u : ℂ → ℂ := fun z => windingPower w (discSqueeze η z)
  have hu : ∀ z, u z ∈ ball (0 : ℂ) η := fun z => by
    rw [mem_ball_zero_iff, norm_windingPower, hnat, pow_one]
    exact norm_discSqueeze_lt hη z
  have hus : ContDiff ℝ ∞ u := (contDiff_windingPower w).comp (contDiff_discSqueeze hη)
  have hhu : ContDiff ℝ ∞ (h ∘ u) := contDiff_iff_contDiffAt.2 fun z =>
    (hhs _ (hball _ (hu z)).1).comp z hus.contDiffAt
  have hdet : ∀ z, 0 < (fderiv ℝ (h ∘ u) z).det := fun z => by
    obtain ⟨ht, hp⟩ := hball _ (hu z)
    have hdu : (fderiv ℝ u z).det = w * (fderiv ℝ (discSqueeze η) z).det := by
      rw [show u = windingPower w ∘ discSqueeze η from rfl, fderiv_comp z
        ((contDiff_windingPower w).differentiable (by simp) _)
        ((contDiff_discSqueeze hη).differentiable (by simp) _), ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact congrArg₂ (· * ·)
        (by simpa [hnat] using det_fderiv_windingPower w (discSqueeze η z)) rfl
    rw [fderiv_comp z ((hhs _ ht).differentiableAt (by simp)) (hus.differentiable (by simp) z),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    show 0 < (fderiv ℝ h (u z)).det * (fderiv ℝ u z).det
    rw [hdu]
    refine pos_of_mul_pos_right (a := (fderiv ℝ g (h (u z))).det ^ 2) ?_ (sq_nonneg _)
    calc (0 : ℝ) < (w * (fderiv ℝ g (h (u z))).det) * (fderiv ℝ (discSqueeze η) z).det :=
          mul_pos hp (det_fderiv_discSqueeze_pos hη z)
      _ = _ := by
          linear_combination (-((fderiv ℝ g (h (u z))).det * w *
            (fderiv ℝ (discSqueeze η) z).det)) * hmul _ ht
  have hinj : Function.Injective (h ∘ u) := fun a b e => by
    have := congrArg g e
    simp only [comp_apply, hht _ (hball _ (hu _)).1] at this
    refine injective_discSqueeze hη ?_
    rcases hw1 with rfl | rfl <;>
      simpa [u, windingPower, (starRingEnd ℂ).injective.eq_iff] using this
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h ∘ u) := fun z => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hhu.contMDiff.contMDiffOn
      (mem_univ z) ?_
    rw [mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero (fderiv ℝ (h ∘ u) z).toLinearMap (hdet z).ne').bijective
  have hval : ∀ z, G ((c ∘ h ∘ u) z) = u z := fun z => hht _ (hball _ (hu z)).1
  refine ⟨c ∘ h ∘ u, w, by rcases hw1 with rfl | rfl <;> decide,
    hc.comp (.of_continuous_injective_isOpenMap hhu.continuous hinj hloc.isOpenMap) hloc hdet,
    ?_, range_comp_subset_range _ _, ?_, fun z => ?_⟩
  · simp [u, discSqueeze_zero, (windingPower_eq_zero_iff
      (show w ≠ 0 by rcases hw1 with rfl | rfl <;> decide)).2 rfl, hh0]
  · filter_upwards [discSqueeze_eventuallyEq hη] with z hz
    rw [hval]
    exact congrArg (windingPower w) hz
  · rw [hval]
    exact exists_windingPower_discSqueeze w hη z

/-- The winding numbers at the zeros of an equivariant function, each over the order of its
rotation, have sum zero. -/
private theorem sum_div_eq_zero {ι : Type*} [Fintype ι]
    (hf : IsOrientationPreserving S.orientation S.orientation f)
    (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier))
    {G : S.carrier → ℂ} (hG : IsEquivariantFunction f G) {φ : ι → ℂ → S.carrier}
    {p k : ι → ℕ} {r w : ι → ℤ} (hrd : ∀ i, IsRotationDisc f (φ i) (p i) (k i) (r i))
    (hdisj : Pairwise fun i l => ∀ j : ℕ,
      Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ j) '' range (φ i)) (range (φ l)))
    (hw : ∀ i, w i ≠ 0) (hmodel : ∀ i, ∀ᶠ z in 𝓝 0, G (φ i z) = windingPower (w i) z)
    (hzero : ∀ x, G x = 0 →
      ∃ i, ∃ l : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ l) (φ i 0) = x) :
    ∑ i, (w i : ℚ) / p i = 0 := by
  classical
  set F : Equiv.Perm S.carrier := f.toEquiv
  -- a turn which makes up for the root of unity of a translate
  let α : (Σ i, Fin (k i)) → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * a.2 / (w a.1 * orderOf F))
  have hα : ∀ a, ‖α a‖ = 1 := fun a => by
    simp [α, Complex.norm_exp, Complex.div_re, Complex.mul_im, Complex.mul_re]
  have hαw : ∀ a, α a ^ w a.1 = orderRoot f ^ (a.2 : ℕ) := fun a => by
    have h1 : (w a.1 : ℂ) ≠ 0 := Int.cast_ne_zero.2 (hw _)
    have h2 : (orderOf F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    simp only [α, F, orderRoot, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    field_simp
  let Φ : (Σ i, Fin (k i)) → ℂ → S.carrier :=
    fun a => ⇑(F ^ (a.2 : ℕ)) ∘ φ a.1 ∘ fun z => α a * z
  have hΦ : ∀ a, IsPositiveDiscChart S (Φ a) := fun a => by
    have ha : α a ≠ 0 := norm_ne_zero_iff.1 ((hα a).trans_ne one_ne_zero)
    have hd : ∀ z, fderiv ℝ (fun z => α a * z) z = (ContinuousLinearMap.mul ℝ ℂ (α a)) :=
      fun z => (ContinuousLinearMap.mul ℝ ℂ (α a)).fderiv
    refine ((hrd a.1).isPositiveDiscChart.comp (Homeomorph.mulLeft₀ (α a) ha).isOpenEmbedding ?_
      fun z => ?_).perm_pow hf _
    · exact ({ toEquiv := (Homeomorph.mulLeft₀ (α a) ha).toEquiv
               contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
               contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff } :
          ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ).isLocalDiffeomorph
    · show 0 < (fderiv ℝ (fun z => α a * z) z).det
      rw [hd, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
      have := Complex.normSq_pos.2 ha
      rw [Complex.normSq_apply] at this
      linarith
  have hsum := sum_winding_eq_zero hG.contMDiff (φ := Φ) hΦ (w := fun a => w a.1) ?_ ?_ ?_
  · rw [Fintype.sum_sigma] at hsum
    have hQ : ∑ i, (w i : ℚ) * k i = 0 := by
      have := congrArg (Int.cast (R := ℚ)) hsum
      push_cast at this
      simpa [Finset.sum_const, mul_comm] using this
    have hk : ∀ i, (w i : ℚ) / p i = (w i : ℚ) * k i / orderOf F := fun i => by
      rw [← (hrd i).mul_eq]
      have : (k i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hrd i).k_pos.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hk i, ← Finset.sum_div, hQ, zero_div]
  · rintro ⟨i, j⟩ ⟨l, j'⟩ hne
    have hsub : ∀ a, range (Φ a) ⊆ ⇑(F ^ (a.2 : ℕ)) '' range (φ a.1) := fun a =>
      range_subset_iff.2 fun z => ⟨_, mem_range_self _, rfl⟩
    refine Disjoint.mono (hsub _) (hsub _) ?_
    rcases eq_or_ne i l with rfl | hil
    · have hjj : (j : ℕ) ≠ j' := fun e => hne (by rw [Fin.ext e])
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨_, ⟨z', rfl⟩, e⟩
      rcases hjj.lt_or_gt with hlt | hlt
      · refine disjoint_left.1 ((hrd i).disjoint _ (Nat.sub_pos_of_lt hlt) (by omega))
          ⟨φ i z', mem_range_self _, (F ^ (j : ℕ)).injective ?_⟩ (mem_range_self z)
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
        exact e
      · refine disjoint_left.1 ((hrd i).disjoint _ (Nat.sub_pos_of_lt hlt) (by omega))
          ⟨φ i z, mem_range_self _, (F ^ (j' : ℕ)).injective ?_⟩ (mem_range_self z')
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
        exact e.symm
    · exact disjoint_perm_pow_image hm (hdisj hil) _ _
  · intro x hx
    obtain ⟨i, l, rfl⟩ := hzero x hx
    refine ⟨⟨i, ⟨l % k i, Nat.mod_lt _ (hrd i).k_pos⟩⟩, ?_⟩
    show (F ^ (l % k i)) (φ i (α _ * 0)) = (F ^ l) (φ i 0)
    conv_rhs => rw [← Nat.mod_add_div l (k i), pow_add, Equiv.Perm.mul_apply,
      (hrd i).apply_mul_eq, mul_zero]
    rw [mul_zero]
  · intro a
    filter_upwards [((continuous_const_mul (α a)).tendsto' 0 0 (mul_zero _)).eventually
      (hmodel a.1)] with z hz
    show G ((F ^ (a.2 : ℕ)) (φ a.1 (α a * z))) = _
    rw [hG.pow_apply, hz, windingPower_mul (hα a), hαw, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ orderRoot_ne_zero, one_pow, one_mul]

/-- The rotation discs of an orientation-preserving map of finite order have a fibre coordinate. -/
theorem RotationDiscs.nonempty_fibreCoordinate [Nonempty S.carrier] (R : RotationDiscs f)
    (hf : IsOrientationPreserving S.orientation S.orientation f)
    (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier)) : Nonempty (FibreCoordinate R) := by
  classical
  set F : Equiv.Perm S.carrier := f.toEquiv
  set m := orderOf F
  -- a free point and small discs of three more orbits
  have hcfin : R.centres.Finite := by
    refine (finite_range fun a : Fin R.count × Fin m => (F ^ (a.2 : ℕ)) (R.disc a.1 0)).subset ?_
    intro x hx
    obtain ⟨i, j, rfl⟩ := RotationDiscs.mem_centres.1 hx
    exact ⟨(i, ⟨j % m, Nat.mod_lt _ hm⟩), by simp [m, F, pow_mod_orderOf]⟩
  obtain ⟨c₀, hc₀, -, -⟩ := exists_isPositiveDiscChart S (Classical.arbitrary S.carrier)
    (univ_mem (f := 𝓝 (Classical.arbitrary S.carrier)))
  obtain ⟨x₀, hx₀⟩ := ((infinite_range_of_injective hc₀.injective).sdiff hcfin).nonempty
  have hfree : ∀ {x}, x ∉ R.centres → ∀ j, 0 < j → j < m → (F ^ j) x ≠ x :=
    fun {x} hx j hj hjm he => hx (RotationDiscs.mem_centres.2 (R.exists_eq x j hj hjm he))
  obtain ⟨ε, hε, hεx⟩ : ∃ ε > 0, ∀ i, ∀ j : Fin m,
      x₀ ∉ ⇑(F ^ (j : ℕ)) '' (R.disc i '' closedBall 0 ε) := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ i, ∀ j : Fin m,
        x₀ ∉ ⇑(F ^ (j : ℕ)) '' (R.disc i '' closedBall 0 ε) := by
      refine eventually_mem_nhdsWithin.and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      by_cases hx : ∃ z, (F ^ (j : ℕ)) (R.disc i z) = x₀
      · obtain ⟨z, hz⟩ := hx
        have hz0 : z ≠ 0 := fun h0 => hx₀.2 (RotationDiscs.mem_centres.2 ⟨i, j, h0 ▸ hz⟩)
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (norm_pos_iff.2 hz0))] with ε hε
        rintro ⟨_, ⟨z', hz', rfl⟩, e⟩
        rw [(R.isRotationDisc i).isPositiveDiscChart.injective
          ((F ^ (j : ℕ)).injective (e.trans hz.symm))] at hz'
        exact absurd (mem_closedBall_zero_iff.1 hz') (not_le.2 hε)
      · exact Eventually.of_forall fun ε ⟨_, ⟨z', _, rfl⟩, e⟩ => hx ⟨z', e⟩
    obtain ⟨ε, hε⟩ := h.exists
    exact ⟨ε, hε⟩
  obtain ⟨c, hc, -, hcV⟩ := exists_isRotationDisc_of_free (x := x₀) hm (hfree hx₀.2)
    ((isClosed_iUnion_of_finite fun i : Fin R.count => isClosed_iUnion_of_finite fun j : Fin m =>
      (((isCompact_closedBall (0 : ℂ) ε).image
        (R.isRotationDisc i).isPositiveDiscChart.contMDiff.continuous).image
        (contMDiff_toEquiv_pow (f := f) (j : ℕ)).continuous).isClosed).isOpen_compl.mem_nhds
          (by simpa only [mem_compl_iff, mem_iUnion, not_exists] using hεx))
  let seedDisc : Fin R.count ⊕ Fin 3 → ℂ → S.carrier := Sum.elim
    (fun i => R.disc i ∘ discSqueeze ε) fun e => c ∘ fun z => (3 * (e : ℕ) : ℂ) + discSqueeze 1 z
  let seedP : Fin R.count ⊕ Fin 3 → ℕ := Sum.elim R.p fun _ => 1
  let seedK : Fin R.count ⊕ Fin 3 → ℕ := Sum.elim R.k fun _ => m
  let seedR : Fin R.count ⊕ Fin 3 → ℤ := Sum.elim R.r fun _ => 0
  have hseed : ∀ a, IsRotationDisc f (seedDisc a) (seedP a) (seedK a) (seedR a) := by
    rintro (i | e)
    · exact (R.isRotationDisc i).comp_discSqueeze hε
    · refine hc.of_range_subset (hc.isPositiveDiscChart.comp ((Homeomorph.addLeft
        ((3 * (e : ℕ) : ℂ))).isOpenEmbedding.comp (isOpenEmbedding_discSqueeze one_pos)) ?_
        fun z => ?_) (range_comp_subset_range _ c)
      · exact fun z => (isLocalDiffeomorph_discSqueeze one_pos z).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
          (g := fun v => (3 * (e : ℕ) : ℂ) + v)
          (({ toEquiv := Equiv.addLeft ((3 * (e : ℕ) : ℂ))
              contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
              contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
            ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ).isLocalDiffeomorph _)
      · show 0 < (fderiv ℝ (fun z => (3 * (e : ℕ) : ℂ) + discSqueeze 1 z) z).det
        rw [fderiv_const_add]
        exact det_fderiv_discSqueeze_pos one_pos z
  have hsep : ∀ i, ∀ j : ℕ, ∀ z,
      (F ^ j) (seedDisc (.inl i) z) ∉ range c := fun i j z hmem => hcV hmem <|
    mem_iUnion₂.2 ⟨i, ⟨j % m, Nat.mod_lt _ hm⟩, _,
      mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_discSqueeze_lt hε z).le),
      by simp [seedDisc, m, F, pow_mod_orderOf]⟩
  have hseedDisj : Pairwise fun a b => ∀ j : ℕ,
      Disjoint (⇑(F ^ j) '' range (seedDisc a)) (range (seedDisc b)) := by
    rintro (i | e) (l | e') hne j
    · exact (R.disjoint (fun h => hne (congrArg _ h)) j).mono
        (image_mono (range_comp_subset_range (discSqueeze ε) (R.disc i)))
        (range_comp_subset_range (discSqueeze ε) (R.disc l))
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨z', hz'⟩
      exact hsep i j z ⟨_, hz'⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨z', hz'⟩
      refine hsep l (m - j % m) z' ⟨(3 * (e : ℕ) : ℂ) + discSqueeze 1 z, ?_⟩
      rw [hz', perm_pow_sub_mod_apply hm]
      rfl
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨z', hz'⟩
      obtain ⟨l, hl⟩ := hc.dvd_of_apply_eq hz'.symm
      have he : (F ^ j) (seedDisc (.inr e) z) = seedDisc (.inr e) z := by
        rw [hl, pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
      have h := hc.isPositiveDiscChart.injective (hz'.trans he)
      have hn : ‖(3 * (e' : ℕ) : ℂ) - 3 * (e : ℕ)‖ < 2 := by
        rw [show (3 * (e' : ℕ) : ℂ) - 3 * (e : ℕ) = discSqueeze 1 z - discSqueeze 1 z' by
          linear_combination h]
        linarith [norm_sub_le (discSqueeze 1 z) (discSqueeze 1 z'),
          norm_discSqueeze_lt one_pos z, norm_discSqueeze_lt one_pos z']
      fin_cases e <;> fin_cases e' <;> first | exact hne rfl | norm_num at hn
  have hseedW : ∀ a, ∃ w : ℤ, w ≠ 0 ∧ (seedP a : ℤ) ∣ 1 + seedR a * w := by
    rintro (i | e)
    · obtain ⟨a, b, hab⟩ := (R.isRotationDisc i).isCoprime
      refine ⟨-a, neg_ne_zero.2 ?_, ⟨b, by simp [seedP, seedR]; linarith⟩⟩
      rintro rfl
      have : (R.p i : ℤ) ∣ 1 := ⟨b, by linarith⟩
      have := Int.le_of_dvd one_pos this
      have := R.two_le i
      omega
    · exact ⟨1, one_ne_zero, by simp [seedP]⟩
  choose sw hsw0 hswdvd using hseedW
  have hcen : ∀ {x}, x ∈ R.centres → ∃ a, ∃ l : ℕ, (F ^ l) (seedDisc a 0) = x := fun {x} hx => by
    obtain ⟨i, l, hl⟩ := RotationDiscs.mem_centres.1 hx
    exact ⟨.inl i, l, by simpa [seedDisc, discSqueeze_zero] using hl⟩
  obtain ⟨G, hG, hG1, hGreg⟩ := exists_regular_equivariantFunction hm hseed hseedDisj
    (fun x j hj hjm he => hcen (RotationDiscs.mem_centres.2 (R.exists_eq x j hj hjm he)))
    hswdvd hsw0
  -- the zeros are finitely many
  have hzfin : {x ∈ (univ : Set S.carrier) | G x = 0}.Finite := by
    refine finite_setOf_of_forall_eventually_not isCompact_univ fun x _ => ?_
    by_cases hx : G x = 0
    swap
    · exact eventually_nhdsWithin_of_eventually_nhds
        (hG.contMDiff.continuous.continuousAt.eventually_ne hx)
    by_cases hxs : ∀ a, ∀ l : ℕ, (F ^ l) (seedDisc a 0) ≠ x
    · obtain ⟨Φ, hxΦ, he⟩ := hGreg x hx hxs
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy hne h0
      exact hne (Φ.toPartialEquiv.injOn hy hxΦ
        ((he hy).symm.trans (h0.trans (hx.symm.trans (he hxΦ)))))
    · push Not at hxs
      obtain ⟨a, l, rfl⟩ := hxs
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [((isLocalDiffeomorph_toEquiv_pow (f := f) l).isOpenMap _
        ((hseed a).isPositiveDiscChart.isOpenEmbedding.isOpenMap _
          (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2)))).mem_nhds
          ⟨_, ⟨0, mem_ball_self one_half_pos, rfl⟩, rfl⟩]
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hne h0
      rw [hG.pow_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero orderRoot_ne_zero)),
        hG1 a z (ball_subset_closedBall hz), windingPower_eq_zero_iff (hsw0 a)] at h0
      exact hne (by rw [h0]; rfl)
  set Z : Set S.carrier := {x | G x = 0 ∧ ∀ a, ∀ l : ℕ, (F ^ l) (seedDisc a 0) ≠ x}
  have hZfin : Z.Finite := hzfin.subset fun x hx => ⟨mem_univ _, hx.1⟩
  -- one zero in each orbit
  have horbit : ∀ {x y}, F.SameCycle x y → ∃ l : ℕ, (F ^ l) x = y := fun {x y} ⟨i, hi⟩ => by
    refine ⟨(i % (m : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), zpow_mod_orderOf, hi]
  let rep : S.carrier → S.carrier := fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid F) x).out
  have hrep : ∀ x, F.SameCycle (rep x) x := fun x =>
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid F) x
  have hZinv : ∀ {x} (j : ℕ), x ∈ Z → (F ^ j) x ∈ Z := fun {x} j hx => ⟨by
      rw [hG.pow_apply, hx.1, mul_zero], fun a l e => hx.2 a (m - j % m + l) (by
      rw [pow_add, Equiv.Perm.mul_apply, e, perm_pow_sub_mod_apply hm])⟩
  set T : Finset S.carrier := hZfin.toFinset.image rep
  have hT : ∀ x ∈ T, x ∈ Z := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l, hl⟩ := horbit (hrep y).symm
    exact hl ▸ hZinv l (hZfin.mem_toFinset.1 hy)
  have hTuniq : ∀ x ∈ T, ∀ y ∈ T, ∀ j : ℕ, (F ^ j) x = y → x = y := fun x hx y hy j e => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    have h : F.SameCycle a b :=
      (hrep a).symm.trans (Equiv.Perm.SameCycle.trans ⟨(j : ℤ), by simpa using e⟩ (hrep b))
    exact congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid F) h)
  obtain ⟨U, hU, hUdisj⟩ := hZfin.t2_separation
  have hTdisc : ∀ x : T, ∃ (φ : ℂ → S.carrier) (w : ℤ), w ≠ 0 ∧ IsRotationDisc f φ 1 m 0 ∧
      φ 0 = x ∧ (∀ j : ℕ, ⇑(F ^ j) '' range φ ⊆ U ((F ^ j) x)) ∧
      (∀ a, ∀ j : ℕ, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), (F ^ j) (seedDisc a z) ∉ range φ) ∧
      (∀ᶠ z in 𝓝 0, G (φ z) = windingPower w z) ∧
      ∀ z, ∃ t : ℝ, 0 < t ∧ G (φ z) = t * windingPower w z := by
    rintro ⟨x, hx⟩
    have hxZ := hT x hx
    set O₁ : Set S.carrier := ⋂ j : Fin m, ⇑(F ^ (j : ℕ)) ⁻¹' U ((F ^ (j : ℕ)) x)
    set O₂ : Set S.carrier :=
      (⋃ (a) (j : Fin m), ⇑(F ^ (j : ℕ)) '' (seedDisc a '' closedBall 0 (1 / 2)))ᶜ
    have hO₁ : O₁ ∈ 𝓝 x := iInter_mem.2 fun j =>
      (contMDiff_toEquiv_pow (f := f) (j : ℕ)).continuous.continuousAt.preimage_mem_nhds
        ((hU _).2.mem_nhds (hU _).1)
    have hO₂ : O₂ ∈ 𝓝 x := by
      refine (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun j : Fin m =>
        (((isCompact_closedBall (0 : ℂ) (1 / 2)).image
          (hseed a).isPositiveDiscChart.contMDiff.continuous).image
          (contMDiff_toEquiv_pow (f := f) (j : ℕ)).continuous).isClosed).isOpen_compl.mem_nhds
            fun h => ?_
      obtain ⟨a, j, _, ⟨z, hz, rfl⟩, hzx⟩ := mem_iUnion₂.1 h
      have h0 := hxZ.1
      rw [← hzx, hG.pow_apply, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (inv_ne_zero orderRoot_ne_zero)), hG1 a z hz,
        windingPower_eq_zero_iff (hsw0 a)] at h0
      exact hxZ.2 a j (h0 ▸ hzx)
    obtain ⟨d, hd, hd0, hdO⟩ := exists_isRotationDisc_of_free hm (x := x) (fun j hj hjm he => by
      obtain ⟨a, l, hl⟩ := hcen (RotationDiscs.mem_centres.2 (R.exists_eq x j hj hjm he))
      exact hxZ.2 a l hl) (inter_mem hO₁ hO₂)
    obtain ⟨φ, w, hw, hφ, hφ0, hφd, hgerm, hall⟩ := exists_zeroDisc hG.contMDiff
      hd.isPositiveDiscChart (hd0 ▸ hxZ.1) (hd0 ▸ hGreg x hxZ.1 hxZ.2)
    refine ⟨φ, w, hw, hd.of_range_subset hφ hφd, hφ0.trans hd0, fun j => ?_,
      fun a j z hz hmem => ?_,
      hgerm, hall⟩
    · rintro _ ⟨y, hy, rfl⟩
      have := mem_iInter.1 (hdO (hφd hy)).1 ⟨j % m, Nat.mod_lt _ hm⟩
      simpa [m, F, pow_mod_orderOf] using this
    · exact (hdO (hφd hmem)).2 (mem_iUnion₂.2 ⟨a, ⟨j % m, Nat.mod_lt _ hm⟩, _,
        mem_image_of_mem _ hz, by simp [m, F, pow_mod_orderOf]⟩)
  choose tdisc tw htw0 htrd ht0 htU htseed htgerm htall using hTdisc
  -- all discs
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) one_half_pos
  let ι := (Fin R.count ⊕ Fin 3) ⊕ T
  let disc : ι → ℂ → S.carrier := Sum.elim (fun a => seedDisc a ∘ discSqueeze δ) tdisc
  let p : ι → ℕ := Sum.elim seedP fun _ => 1
  let k : ι → ℕ := Sum.elim seedK fun _ => m
  let r : ι → ℤ := Sum.elim seedR fun _ => 0
  let w : ι → ℤ := Sum.elim sw tw
  have hrd : ∀ a, IsRotationDisc f (disc a) (p a) (k a) (r a) := by
    rintro (a | x)
    exacts [(hseed a).comp_discSqueeze hδ, htrd x]
  have hsmall : ∀ z, discSqueeze δ z ∈ closedBall (0 : ℂ) (1 / 2) := fun z =>
    mem_closedBall_zero_iff.2 ((norm_discSqueeze_lt hδ z).le.trans (min_le_right _ _))
  have hval : ∀ a z, G (seedDisc a (discSqueeze δ z)) = windingPower (sw a) (discSqueeze δ z) :=
    fun a z => hG1 a _ (hsmall z)
  have hdisj : Pairwise fun a b => ∀ j : ℕ,
      Disjoint (⇑(F ^ j) '' range (disc a)) (range (disc b)) := by
    rintro (a | x) (b | y) hne j
    · exact (hseedDisj (fun h => hne (congrArg _ h)) j).mono
        (image_mono (range_comp_subset_range (discSqueeze δ) (seedDisc a)))
        (range_comp_subset_range (discSqueeze δ) (seedDisc b))
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ hm'
      exact htseed y a j _ (hsmall z) hm'
    · refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨z', hz'⟩
      refine htseed x b (m - j % m) _ (hsmall z') ⟨z, ?_⟩
      show tdisc x z = (F ^ (m - j % m)) ((seedDisc b ∘ discSqueeze δ) z')
      rw [show (seedDisc b ∘ discSqueeze δ) z' = (F ^ j) (tdisc x z) from hz',
        perm_pow_sub_mod_apply hm]
    · have hne' : (F ^ j) (x : S.carrier) ≠ (y : S.carrier) := fun e =>
        hne (congrArg _ (Subtype.ext (hTuniq x x.2 y y.2 j e)))
      refine Disjoint.mono (htU x j) ?_ (hUdisj (hZinv j (hT x x.2)) (hT y y.2) hne')
      have h := htU y 0
      simp only [pow_zero, Equiv.Perm.coe_one, image_id, id_eq] at h
      exact h
  have hexists : ∀ x, G x = 0 → ∃ a, ∃ l : ℕ, (F ^ l) (disc a 0) = x := fun x hx => by
    by_cases hxs : ∃ a, ∃ l : ℕ, (F ^ l) (seedDisc a 0) = x
    · obtain ⟨a, l, hl⟩ := hxs
      exact ⟨.inl a, l, by simpa [disc, discSqueeze_zero] using hl⟩
    · push Not at hxs
      have hxT : rep x ∈ T :=
        Finset.mem_image.2 ⟨x, hZfin.mem_toFinset.2 ⟨hx, hxs⟩, rfl⟩
      obtain ⟨l, hl⟩ := horbit (hrep x)
      exact ⟨.inr ⟨rep x, hxT⟩, l, by simp [disc, ht0, hl]⟩
  have hw : ∀ a, w a ≠ 0 := by rintro (a | x); exacts [hsw0 a, htw0 x]
  have hgerm : ∀ a, ∀ᶠ z in 𝓝 0, G (disc a z) = windingPower (w a) z := by
    rintro (a | x)
    · filter_upwards [discSqueeze_eventuallyEq hδ] with z hz
      exact (hval a z).trans (congrArg (windingPower (sw a)) hz)
    · exact htgerm x
  have hsum := sum_div_eq_zero hf hm hG hrd hdisj hw hgerm hexists
  let e := Fintype.equivFin ι
  refine ⟨{ count := Fintype.card ι, disc := fun i => disc (e.symm i), p := fun i => p (e.symm i)
            k := fun i => k (e.symm i), r := fun i => r (e.symm i), w := fun i => w (e.symm i)
            map := G, isEquivariantFunction := hG, three_le_count := by simp [ι]; omega
            isRotationDisc := fun i => hrd _
            disjoint := hdisj.comp_of_injective e.symm.injective
            dvd := fun i => ?_
            sum_eq_zero := (e.symm.sum_comp fun a => (w a : ℚ) / p a).trans hsum
            map_disc := fun i z => ?_
            map_centre := fun i => ?_
            exists_eq := fun x hx => ?_
            origin := fun i => ?_ }⟩
  · rcases e.symm i with a | x
    exacts [hswdvd a, one_dvd _]
  · rcases e.symm i with a | x
    · obtain ⟨t, ht, he⟩ := exists_windingPower_discSqueeze (sw a) hδ z
      exact ⟨t, ht, (hval a z).trans he⟩
    · exact htall x z
  · rw [(hgerm _).self_of_nhds, (windingPower_eq_zero_iff (hw _)).2 rfl]
  · obtain ⟨a, l, hl⟩ := hexists x hx
    exact ⟨e a, l, by simpa using hl⟩
  · rcases e.symm i with (l | e') | x
    · refine .inr ⟨l, δ, hδ, rfl, funext fun z => ?_⟩
      exact congrArg (R.disc l) (discSqueeze_eq_self hε
        ((norm_discSqueeze_lt hδ z).le.trans (min_le_left _ _)))
    all_goals exact .inl rfl

end Canon

end
