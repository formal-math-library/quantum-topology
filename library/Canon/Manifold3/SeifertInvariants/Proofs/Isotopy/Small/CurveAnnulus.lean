/-
The cabling annulus of an exceptional fibre of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.OrbitLoop
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.PantsArcs
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RegularExterior
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly

/-!
# The cabling annulus

Over an arc of the pants that starts near the end `i`, runs round another end and comes back, the
circles of the blocks form an annulus off the `i`-th core with rims in a given tube of the core.
The rims are central and not trivial in the complement of the core, and the arc across is not
homotopic there into the tube: a cocycle of permutations that fixes a point on the segments next
to the end moves it on the arc.

## Main results

* `Manifold3.SeifertIsotopy.exists_isCablingAnnulus`: the annulus.
-/

open Set Metric Function Topology FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The cycle of the numbers below `n`. -/
def cycleBelow (n : ℕ) : Equiv.Perm ℕ where
  toFun x := if x < n then (x + 1) % n else x
  invFun x := if x < n then (x + (n - 1)) % n else x
  left_inv x := by
    dsimp only
    by_cases hx : x < n
    · rw [if_pos hx, if_pos (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
        show x + 1 + (n - 1) = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rw [if_neg hx, if_neg hx]
  right_inv x := by
    dsimp only
    by_cases hx : x < n
    · rw [if_pos hx, if_pos (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
        show x + (n - 1) + 1 = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rw [if_neg hx, if_neg hx]

/-- It moves each number below `n` one step. -/
theorem cycleBelow_apply (n x : ℕ) : cycleBelow n x = if x < n then (x + 1) % n else x :=
  rfl

/-- Its order divides `n`. -/
theorem cycleBelow_zpow_self {n : ℕ} {k : ℤ} (hk : k = n) : cycleBelow n ^ k = 1 := by
  have h : ∀ (j x : ℕ), (cycleBelow n ^ j) x = if x < n then (x + j) % n else x := by
    intro j
    induction j with
    | zero =>
      intro x
      split_ifs with hx
      · simp [Nat.mod_eq_of_lt hx]
      · simp
    | succ j ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, cycleBelow_apply]
      by_cases hx : x < n
      · simp only [hx, if_true, Nat.mod_lt _ (show 0 < n by omega), Nat.mod_add_mod]
        rfl
      · simp [hx]
  subst hk
  ext x
  rw [zpow_natCast, h]
  split_ifs with hx
  · simp [Nat.mod_eq_of_lt hx]
  · simp

/-- Permutations on the segments for the end `i`: the two next to `i` fix `0`, the third moves it,
and round every other end they are killed by its multiplicity. -/
theorem exists_segmentPerms {β : Fin 3 → ℤ} (hβ2 : ∀ i, 2 ≤ β i) (i : Fin 3) :
    ∃ c : Fin 3 → Equiv.Perm ℕ, (∀ m ≠ i, c m 0 = 0) ∧ c i 0 ≠ 0 ∧
      ∀ l ≠ i, (c (SeifertBlocks.leftSegment l) * (c (SeifertBlocks.rightSegment l))⁻¹) ^ β l = 1 := by
  let g := cycleBelow (β (i + 1)).toNat
  let k := cycleBelow (β (i + 2)).toNat
  have hcast : ∀ j, β j = ((β j).toNat : ℤ) := fun j =>
    (Int.toNat_of_nonneg (by linarith [hβ2 j])).symm
  have hg : g ^ β (i + 1) = 1 := cycleBelow_zpow_self (hcast _)
  have hk : k ^ β (i + 2) = 1 := cycleBelow_zpow_self (hcast _)
  have hmove : ∀ j, cycleBelow (β j).toNat 0 = 1 := fun j => by
    have h2 := hβ2 j
    rw [cycleBelow_apply, if_pos (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]
  have hfix : (k⁻¹ * g) 0 = 0 := by
    rw [Equiv.Perm.mul_apply, show g 0 = 1 from hmove _, Equiv.Perm.inv_eq_iff_eq]
    exact (hmove _).symm
  refine ⟨fun m => if m = i then g else if m = i + 1 then k⁻¹ * g else 1, fun m hm => ?_, ?_,
    fun l hl => ?_⟩
  · simp only [if_neg hm]
    split_ifs
    exacts [hfix, rfl]
  · simp only [if_true]
    rw [show g 0 = 1 from hmove _]
    exact one_ne_zero
  · fin_cases i <;> fin_cases l <;>
      first
        | exact absurd rfl hl
        | (simp [SeifertBlocks.leftSegment, SeifertBlocks.rightSegment, g, k, ← mul_assoc]
            at hg hk ⊢; simp [hg, hk])

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A point over a ring in the coordinates of its solid torus. -/
theorem pants_ring (i : Fin 3) (u χ φ : ℝ) :
    B.pants (φ, SeifertBlocks.ring i u χ) = B.openTorus i
      (Complex.exp ((u : ℂ) + (((b i : ℝ) * φ - (a i : ℝ) * χ : ℝ) : ℂ) * Complex.I),
        Circle.exp ((α i : ℝ) * χ - (β i : ℝ) * φ)) := by
  have hd : (α i : ℝ) * b i - (β i : ℝ) * a i = 1 := by exact_mod_cast B.det i
  rw [B.openTorus_exp, B.torus_exp]
  congr 2
  · linear_combination -φ * hd
  · congr 1
    linear_combination -χ * hd

/-- The arc tube thickened along the fibres. -/
def circleBand (B : SeifertBlocks o α β a b) (Φ : ℝ × ℝ → ℂ) (p : ℂ × ℝ) : M :=
  B.pants (-Complex.arg p.1, Φ (‖p.1‖, p.2))

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
/-- The thickened band is an open embedding off the hole. -/
theorem isOpenEmbedding_circleBand {Φ : ℝ × ℝ → ℂ} (hc : Continuous Φ) (hi : Injective Φ)
    (hd : ∀ p, Φ p ∈ SeifertBlocks.domain) :
    IsOpenEmbedding fun p : {p : ℂ × ℝ | p.1 ≠ 0} => circleBand B Φ p := by
  have hU : IsOpen {p : ℂ × ℝ | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hcont : Continuous fun p : {p : ℂ × ℝ | p.1 ≠ 0} => circleBand B Φ p := by
    refine (continuousOn_iff_continuous_domRestrict (f := circleBand B Φ)).1
      (fun p₀ hp₀ => ContinuousAt.continuousWithinAt ?_)
    let f : ℂ × ℝ → ℝ × ℂ := fun p =>
      (-(Complex.arg (p.1 / p₀.1) + Complex.arg p₀.1), Φ (‖p.1‖, p.2))
    have hf : ContinuousAt f p₀ := by
      refine ContinuousAt.prodMk (ContinuousAt.neg (ContinuousAt.add ?_ continuousAt_const)) ?_
      · refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
        simp [div_self (show p₀.1 ≠ 0 from hp₀)]
      · exact (hc.comp (by fun_prop)).continuousAt
    refine ContinuousAt.congr (ContinuousAt.comp (g := B.pants)
      (B.continuousAt_pants (x := f p₀) (hd _)) hf) ?_
    filter_upwards [hU.mem_nhds hp₀] with p hp
    refine (B.pants_eq_iff _ _ _ _ (hd _) (hd _)).2 ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (show (Complex.arg p.1 : Real.Angle) =
          ((Complex.arg (p.1 / p₀.1) + Complex.arg p₀.1 : ℝ) : Real.Angle) by
        rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle (div_ne_zero hp hp₀) hp₀,
          div_mul_cancel₀ _ (show p₀.1 ≠ 0 from hp₀)])
    exact ⟨m, by linarith⟩
  have hinj : Injective fun p : {p : ℂ × ℝ | p.1 ≠ 0} => circleBand B Φ p := by
    rintro ⟨⟨w, s⟩, hw⟩ ⟨⟨w', s'⟩, hw'⟩ h
    obtain ⟨hz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ (hd _) (hd _)).1 h
    obtain ⟨hn, hs⟩ := Prod.ext_iff.1 (hi hz)
    simp only at hn hs hk
    refine Subtype.ext (Prod.ext ?_ hs)
    show w = w'
    rw [← Complex.norm_mul_exp_arg_mul_I w, ← Complex.norm_mul_exp_arg_mul_I w', hn]
    congr 1
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by
      rw [show w.arg = w'.arg + (-k : ℤ) * (2 * π) by push_cast; linarith]
      push_cast
      ring⟩
  exact .of_continuous_injective_isOpenMap hcont hinj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3))
      (by simp [Complex.finrank_real_complex]) continuous_id injective_id
      (fun p => by
        have : Nonempty {p : ℂ × ℝ | p.1 ≠ 0} := ⟨p⟩
        exact ⟨IsOpenEmbedding.toOpenPartialHomeomorph _ hU.isOpenEmbedding_subtypeVal, trivial⟩)
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hcont hinj)

/-- **The cabling annulus.** Round every exceptional fibre, with rims in any small tube, there is
an annulus with inner rim a regular fibre, homotopic in the tube to the core run `β i` times. -/
theorem exists_isCablingAnnulus (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i) (i : Fin 3) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ z : ℂ, ∃ hz : z ∈ SeifertBlocks.domain, ∃ A : ℂ × ℝ → M,
      IsCablingAnnulus (coreSet B i) (B.openTorus i '' {c | ‖c.1‖ < r}) A ∧
        (fun w : ℂ => A (w, 0)) '' sphere 0 1 = (B.regularTube hβ hz).core ∧
        ∃ γ τ : C(Circle, ↥(B.openTorus i '' {c | ‖c.1‖ < r})),
          (∀ ζ, (γ ζ : M) = A ((ζ : ℂ), 0)) ∧
            (∀ ζ, (τ ζ : M) = B.openTorus i (0, ζ ^ β i)) ∧ γ.Homotopic τ := by
  refine ⟨1, one_pos, fun r ⟨hr, _⟩ => ?_⟩
  set u : ℝ := Real.log (r / 2) with hu
  have hexp : Real.exp u < r := by
    rw [hu, Real.exp_log (half_pos hr)]
    linarith
  obtain ⟨Φ, hΦc, hΦi, hΦd, hΦs, ⟨χ₁, hχ₁⟩, ⟨χ₂, hχ₂⟩, hsign⟩ :=
    SeifertBlocks.exists_pantsArc i u
  set U := B.openTorus i '' {c | ‖c.1‖ < r} with hU
  have hmem : ∀ φ χ, B.pants (φ, SeifertBlocks.ring i u χ) ∈ U := fun φ χ => by
    refine ⟨_, ?_, (pants_ring i u χ φ).symm⟩
    show ‖Complex.exp _‖ < r
    simpa [Complex.norm_exp] using hexp
  have hA : ∀ w : ℂ, circleBand B Φ (w, 0) = B.pants (-Complex.arg w, Φ (‖w‖, 0)) := fun _ => rfl
  have hper : ∀ (θ : ℝ) (z : ℂ), z ∈ SeifertBlocks.domain →
      B.pants (-Complex.arg ((Circle.exp θ : Circle) : ℂ), z) = B.pants (-θ, z) := fun θ z hz => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    exact (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, -m, by rw [Int.cast_neg]; linarith⟩
  have hz₁ : ∀ ζ : Circle, circleBand B Φ ((ζ : ℂ), 0) = B.pants (-Complex.arg (ζ : ℂ), Φ (1, 0)) :=
    fun ζ => by rw [hA, Circle.norm_coe]
  have hcont₁ : Continuous fun ζ : Circle => circleBand B Φ ((ζ : ℂ), 0) :=
    (isOpenEmbedding_circleBand hΦc hΦi hΦd).continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) fun ζ =>
        Circle.coe_ne_zero ζ)
  refine ⟨Φ (1, 0), hΦd _, circleBand B Φ,
    ⟨isOpenEmbedding_circleBand hΦc hΦi hΦd, fun p _ => ?_, ?_, fun γ hγ => ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    exact B.torus_zero_ne i t _ _ (hΦd _) ht
  · rintro z (hz | hz) <;> rw [mem_sphere_zero_iff_norm] at hz <;> rw [hA, hz]
    · rw [hχ₁]
      exact hmem _ _
    · rw [hχ₂]
      exact hmem _ _
  · -- a regular fibre does not contract
    intro h
    refine SeifertFibration.not_nullhomotopic_coreLoop_regular hI hB hsmall
      (B.regularTube hβ (hΦd (1, 0))) (B.regularTube_α hβ _) ?_
    let γM : C(Circle, M) := ⟨fun ζ => γ ζ, continuous_subtype_val.comp γ.continuous⟩
    refine SeifertFibration.nullhomotopic_of_range_subset (γ := γM) ?_ ?_ ?_
    · intro ζ ζ' he
      have he' : circleBand B Φ ((ζ : ℂ), 0) = circleBand B Φ ((ζ' : ℂ), 0) := by
        rw [← hγ, ← hγ]
        exact he
      have h1 := (isOpenEmbedding_circleBand hΦc hΦi hΦd).injective
        (a₁ := ⟨((ζ : ℂ), 0), Circle.coe_ne_zero ζ⟩) (a₂ := ⟨((ζ' : ℂ), 0), Circle.coe_ne_zero ζ'⟩)
        he'
      exact Subtype.ext (congrArg (fun p : {p : ℂ × ℝ | p.1 ≠ 0} => p.1.1) h1)
    · rw [SeifertFibration.range_coreLoop, SeifertBlocks.core_regularTube]
      rintro _ ⟨φ, rfl⟩
      refine ⟨Circle.exp (-φ), ?_⟩
      show (γ _ : M) = _
      rw [hγ, hz₁, hper _ _ (hΦd _), neg_neg]
    · exact ((representsLoop_circleClass γ).eq_one_iff_nullhomotopic.1 h).comp_right
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(coreSet B i)ᶜ, M))
  · refine B.circleClass_mem_center γ fun θ => ?_
    rw [hγ, hγ, hz₁, hz₁, hper _ _ (hΦd _), Circle.coe_one, Complex.arg_one,
      B.circleAction_pants _ _ (hΦd _), neg_zero, zero_add]
  · -- the arc moves a number that the tube fixes
    intro x y p q hp hq hpq
    obtain ⟨c, hfix, hmove, hc⟩ := exists_segmentPerms hβ2 i
    obtain ⟨Ψ, hΨ, hΨc⟩ := B.exists_segmentCocycle c i hc
    have heq : Ψ _ _ (p.map continuous_subtype_val) = Ψ _ _ (q.map continuous_subtype_val) :=
      hΨ.2 _ _ (fun t => (p t).2) (fun t => (q t).2)
        (Path.Homotopic.of_forall_eq (p' := p) (q' := q) (fun t => rfl) (fun t => rfl) hpq)
    have hp0 : ∀ s : unitInterval, (p s : M) = B.pants (0, Φ (1 + (s : ℝ), 0)) := fun s => by
      have h1 : (0 : ℝ) ≤ 1 + (s : ℝ) := by linarith [s.2.1]
      rw [hp, hA, Complex.arg_ofReal_of_nonneg h1, Complex.norm_real, Real.norm_of_nonneg h1,
        neg_zero]
    have hval := hΨc i (p.map continuous_subtype_val) fun t =>
      ⟨(0, Φ (1 + (t : ℝ), 0)), ⟨trivial, hΦs _⟩, (hp0 t).symm⟩
    have hstab : Ψ _ _ (q.map continuous_subtype_val) ∈ MulAction.stabilizer (Equiv.Perm ℕ) 0 := by
      refine B.mem_subgroup_of_segmentCocycle c hΨ hΨc _ _ fun t => ?_
      obtain ⟨⟨w, v⟩, -, he⟩ := hq t
      obtain ⟨τ, rfl⟩ := Circle.exp_surjective v
      rw [B.openTorus_exp] at he
      have hw : w ≠ 0 := by
        rintro rfl
        exact (q t).2 ⟨τ, he⟩
      obtain ⟨s, θ, rfl⟩ : ∃ s θ : ℝ, w = Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I) :=
        ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
      obtain ⟨m, hm, hmem'⟩ :=
        SeifertBlocks.ring_mem_slitDomain i s ((β i : ℝ) * θ + (b i : ℝ) * τ)
      refine ⟨m, hfix m hm,
        ((α i : ℝ) * θ + (a i : ℝ) * τ, SeifertBlocks.ring i s ((β i : ℝ) * θ + (b i : ℝ) * τ)),
        ⟨trivial, hmem'⟩, ?_⟩
      rw [← B.torus_exp]
      exact he
    rw [← heq, hval, MulAction.mem_stabilizer_iff] at hstab
    have hx : (x : M) = B.pants (0, Φ (1, 0)) := by
      simpa using (congrArg Subtype.val p.source).symm.trans (hp0 0)
    have hy : (y : M) = B.pants (0, Φ (2, 0)) := by
      have := (congrArg Subtype.val p.target).symm.trans (hp0 1)
      rwa [Icc.coe_one, one_add_one_eq_two] at this
    rw [hx, hy, B.baseCoord_pants _ (hΦd _), B.baseCoord_pants _ (hΦd _)] at hstab
    refine hmove ?_
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [SeifertBlocks.sideValue, if_neg (not_le.2 h1), if_pos h2.le, if_pos h1.le,
        if_neg (not_le.2 h2), one_mul, mul_one, inv_one, Equiv.Perm.smul_def] at hstab
    · exact (Equiv.Perm.inv_eq_iff_eq.1 hstab).symm
    · exact hstab
  · rw [SeifertBlocks.core_regularTube]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨-Complex.arg w, ?_⟩
      show _ = circleBand B Φ (w, 0)
      rw [hA, mem_sphere_zero_iff_norm.1 hw]
    · rintro _ ⟨φ, rfl⟩
      refine ⟨(Circle.exp (-φ) : Circle), (Circle.exp (-φ)).2, ?_⟩
      show circleBand B Φ _ = B.pants (φ, _)
      rw [hz₁, hper _ _ (hΦd _), neg_neg]
  · -- the rim slides onto the core
    let R : ℂ := Complex.exp ((u : ℂ) + ((-((a i : ℝ) * χ₁) : ℝ) : ℂ) * Complex.I)
    let H : unitInterval × Circle → ℂ × Circle := fun x =>
      (((1 - (x.1 : ℝ) : ℝ) : ℂ) * (R * ((x.2 ^ (-b i) : Circle) : ℂ)),
        Circle.exp ((1 - (x.1 : ℝ)) * ((α i : ℝ) * χ₁)) * x.2 ^ β i)
    have hH0 : ∀ ζ : Circle, B.openTorus i (H (0, ζ)) = circleBand B Φ ((ζ : ℂ), 0) := fun ζ => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      rw [hz₁, hper _ _ (hΦd _), hχ₁, pants_ring]
      simp only [H, R, Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul,
        ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, Circle.coe_exp, ← Complex.exp_add]
      refine congrArg (B.openTorus i) (Prod.ext (congrArg Complex.exp ?_) (congrArg Circle.exp ?_))
      · push_cast
        ring
      · ring
    have hHU : ∀ x, B.openTorus i (H x) ∈ U := fun x => by
      refine ⟨_, ?_, rfl⟩
      show ‖_ * (R * _)‖ < r
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 x.1.2.2)]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (Real.exp_pos _).le ?_) (by simpa using hexp)
      linarith [x.1.2.1]
    have hγU : ∀ ζ : Circle, circleBand B Φ ((ζ : ℂ), 0) ∈ U := fun ζ => by
      rw [← hH0]
      exact hHU _
    have hτU : ∀ ζ : Circle, B.openTorus i (0, ζ ^ β i) ∈ U := fun ζ => ⟨_, by simpa using hr, rfl⟩
    let γ : C(Circle, ↥U) := ⟨fun ζ => ⟨_, hγU ζ⟩, hcont₁.subtype_mk hγU⟩
    let τ : C(Circle, ↥U) := ⟨fun ζ => ⟨_, hτU ζ⟩,
      Continuous.subtype_mk ((B.isOpenEmbedding_openTorus i).continuous.comp
        (continuous_const.prodMk (continuous_zpow (G := Circle) (β i)))) hτU⟩
    have hHc : Continuous H := by
      have hlin : Continuous fun x : unitInterval × Circle => 1 - (x.1 : ℝ) := by fun_prop
      have hb : Continuous fun x : unitInterval × Circle => x.2 ^ (-b i) :=
        (continuous_zpow (G := Circle) (-b i)).comp continuous_snd
      have hβ' : Continuous fun x : unitInterval × Circle => x.2 ^ β i :=
        (continuous_zpow (G := Circle) (β i)).comp continuous_snd
      exact ((Complex.continuous_ofReal.comp hlin).mul
        (continuous_const.mul (continuous_subtype_val.comp hb))).prodMk
          ((Circle.exp.continuous.comp (hlin.mul continuous_const)).mul hβ')
    refine ⟨γ, τ, fun ζ => rfl, fun ζ => rfl, ⟨⟨⟨fun x => ⟨_, hHU x⟩, Continuous.subtype_mk
      ((B.isOpenEmbedding_openTorus i).continuous.comp hHc) _⟩,
      fun ζ => Subtype.ext (hH0 ζ), fun ζ => Subtype.ext ?_⟩⟩⟩
    show B.openTorus i (H (1, ζ)) = B.openTorus i (0, ζ ^ β i)
    simp [H]

end Manifold3.SeifertIsotopy

end
