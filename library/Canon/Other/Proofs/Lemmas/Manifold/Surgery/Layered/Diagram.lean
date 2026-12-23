import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Diagram.SwitchPattern
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Diagram.TangentHole

/-!
# A link on the double of a disc with holes

The projection of a link in general position can be lifted to the double of a round disc with
holes. On each component small holes touch the projection at chosen switches, where the lift
passes from one sheet to the other. With enough switches the lift is over at the over crossings
and under at the under crossings, so the linear change of heights keeps the link embedded, and
each hole may lie on either side of the projection.

## Main definitions

* `Link.DoubledPosition`: the disc, the switches and the heights.

## Main results

* `Link.IsGeneric.exists_doubledPosition`.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff ComplexConjugate

namespace Canon

open HoledDisc (planar spacePoint)

namespace Link

/-- Heights over the projection of `L`, in the order of its crossings, putting it on the double of
a disc with one hole at each switch, `2 * p i` switches on component `i`, the hole of switch `j` on
the right of the projection when `side i j` holds. -/
structure DoubledPosition (L : Link) (p : Fin L.numComponents → ℕ)
    (side : ∀ i, Fin (2 * p i) → Bool) where
  /-- The number of holes. -/
  numHoles : ℕ
  /-- The disc with holes. -/
  domain : HoledDisc numHoles
  /-- The heights. -/
  height : Fin L.numComponents → ℝ → ℝ
  contDiff_height : ∀ i, ContDiff ℝ ∞ (height i)
  periodic_height : ∀ i, Periodic (height i) 1
  height_lt : ∀ i k s t, L.shadow i s = L.shadow k t → L.curve i s 2 < L.curve k t 2 →
    height i s < height k t
  mem_surface : ∀ i t, domain.height (spacePoint (planar (L.curve i t)) (height i t)) = 0
  /-- The switches. -/
  switch : ∀ i, Fin (2 * p i) → ℝ
  strictMono_switch : ∀ i, StrictMono (switch i)
  switch_lt_add_one : ∀ i j k, switch i j < switch i k + 1
  height_eq_zero_iff : ∀ i t, height i t = 0 ↔ ∃ j, ∃ m : ℤ, t = switch i j + m
  height_sign : ∀ i t (j j' : Fin (2 * p i)), (j' : ℕ) = j + 1 → switch i j < t →
    t < switch i j' → 0 < (-1 : ℝ) ^ (j : ℕ) * height i t
  height_neg : ∀ i t (j j' : Fin (2 * p i)), (j : ℕ) + 1 = 2 * p i → (j' : ℕ) = 0 →
    switch i j < t → t < switch i j' + 1 → height i t < 0
  deriv_height_ne_zero : ∀ i j, deriv (height i) (switch i j) ≠ 0
  /-- The hole at a switch. -/
  hole : (Σ i, Fin (2 * p i)) ≃ Fin numHoles
  norm_sub_centre : ∀ i j, ‖planar (L.curve i (switch i j)) - domain.centre (hole ⟨i, j⟩)‖ =
    domain.holeRadius (hole ⟨i, j⟩)
  side_sign : ∀ i j, 0 < (if side i j then (1 : ℝ) else -1) *
    fderiv ℝ domain.potential (planar (L.curve i (switch i j)))
      (Complex.I * deriv (fun t => planar (L.curve i t)) (switch i j))

/-- The complex shadow is the shadow. -/
theorem planar_curve (L : Link) (i : Fin L.numComponents) (t : ℝ) :
    planar (L.curve i t) = Complex.equivRealProdCLM.symm (L.shadow i t) :=
  Complex.ext (by simp [shadow]) (by simp [shadow])

/-- The parameters of the branches that are lower at their crossing. -/
def lowerParams (L : Link) (i : Fin L.numComponents) : Set ℝ :=
  {t | t ∈ Ico (0 : ℝ) 1 ∧ ∃ q : Fin L.numComponents × ℝ, q.2 ∈ Ico (0 : ℝ) 1 ∧
    L.shadow i t = L.shadow q.1 q.2 ∧ L.curve i t 2 < L.curve q.1 q.2 2}

/-- The parameters of the branches that are upper at their crossing. -/
def upperParams (L : Link) (i : Fin L.numComponents) : Set ℝ :=
  {t | t ∈ Ico (0 : ℝ) 1 ∧ ∃ q : Fin L.numComponents × ℝ, q.2 ∈ Ico (0 : ℝ) 1 ∧
    L.shadow i t = L.shadow q.1 q.2 ∧ L.curve q.1 q.2 2 < L.curve i t 2}

variable {L : Link}

/-- Branches at different heights make a double point. -/
theorem isDoublePoint_of_shadow_eq {p q : Fin L.numComponents × ℝ} (hq : q.2 ∈ Ico (0 : ℝ) 1)
    (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hz : L.curve p.1 p.2 2 ≠ L.curve q.1 q.2 2) :
    L.IsDoublePoint p :=
  ⟨q, hq, fun ⟨e, k, hk⟩ => hz (by rw [hk, ← e, L.curve_add_int]), h.symm⟩

namespace IsGeneric

variable (hL : L.IsGeneric)
include hL

/-- There are finitely many lower branches. -/
theorem finite_lowerParams (i : Fin L.numComponents) : (L.lowerParams i).Finite :=
  (hL.finite_doublePoints.image Prod.snd).subset fun t ⟨ht, _, hq, h, hz⟩ =>
    ⟨(i, t), ⟨ht, isDoublePoint_of_shadow_eq (p := (i, t)) hq h hz.ne⟩, rfl⟩

/-- There are finitely many upper branches. -/
theorem finite_upperParams (i : Fin L.numComponents) : (L.upperParams i).Finite :=
  (hL.finite_doublePoints.image Prod.snd).subset fun t ⟨ht, _, hq, h, hz⟩ =>
    ⟨(i, t), ⟨ht, isDoublePoint_of_shadow_eq (p := (i, t)) hq h hz.ne'⟩, rfl⟩

/-- No branch is both lower and upper. -/
theorem disjoint_lowerParams (i : Fin L.numComponents) :
    Disjoint (L.lowerParams i) (L.upperParams i) :=
  disjoint_left.2 fun t ⟨ht, q, hq, h, hlt⟩ ⟨_, q', hq', h', hlt'⟩ => by
    rcases hL.double (i, t) q q' ht hq hq' h h' with e | e | e
    · subst e; exact lt_irrefl _ hlt
    · subst e; exact lt_irrefl _ hlt'
    · subst e; exact lt_asymm hlt hlt'

omit hL in
/-- A branch through a double point is lower or upper. -/
theorem mem_params_of_isDoublePoint {i : Fin L.numComponents} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : L.IsDoublePoint (i, t)) : t ∈ L.lowerParams i ∪ L.upperParams i := by
  obtain ⟨q, hq, hne, he⟩ := h
  rcases lt_trichotomy (L.curve i t 2) (L.curve q.1 q.2 2) with hz | hz | hz
  · exact .inl ⟨ht, q, hq, he.symm, hz⟩
  · refine absurd ?_ hne
    have e : L.curve q.1 q.2 = L.curve i t := by
      simp only [shadow, Prod.mk.injEq] at he
      ext a; fin_cases a
      exacts [he.1, he.2, hz.symm]
    obtain ⟨h₁, k, hk⟩ := L.eq_imp _ _ _ _ e
    exact ⟨h₁, k, hk⟩
  · exact .inr ⟨ht, q, hq, he.symm, hz⟩

/-- A link in general position has heights, in the order of its crossings, that put it on the
double of a disc with holes, with any sufficient number of switches on each component and either
side for each hole. -/
theorem exists_doubledPosition :
    ∃ P : Fin L.numComponents → ℕ, (∀ i, 1 ≤ P i) ∧ ∀ p : Fin L.numComponents → ℕ,
      (∀ i, P i ≤ p i) → ∀ side : ∀ i, Fin (2 * p i) → Bool,
        Nonempty (L.DoubledPosition p side) := by
  refine ⟨fun i => (L.lowerParams i).ncard + 1, fun i => Nat.le_add_left 1 _,
    fun p hp side => ?_⟩
  have hp0 : ∀ i, 0 < p i := fun i => (Nat.succ_pos _).trans_le (hp i)
  choose S hSneg hSpos using fun i => exists_switchPattern (hL.finite_lowerParams i)
    (hL.finite_upperParams i) (hL.disjoint_lowerParams i) (fun _ h => h.1) (fun _ h => h.1)
    (Nat.lt_of_succ_le (hp i))
  set c : Fin L.numComponents → ℝ → ℂ := fun i t => planar (L.curve i t)
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i => planar.contDiff.comp (L.smooth i)
  have hper : ∀ i, Periodic (c i) 1 := fun i t => congrArg planar (L.periodic i t)
  have hc' : ∀ i t, deriv (c i) t ≠ 0 := fun i t h0 => hL.immersed i t <| by
    have h := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt
    exact Complex.equivRealProdCLM.symm.map_eq_zero_iff.1 (h.deriv.symm.trans
      ((congrArg (deriv · t) (funext fun s => (L.planar_curve i s).symm)).trans h0))
  have hshadow : ∀ i k s t, c i s = c k t ↔ L.shadow i s = L.shadow k t := fun i k s t => by
    simp [c, planar_curve]
  have hfrac : ∀ t : ℝ, t = Int.fract t + ⌊t⌋ := fun t => (Int.fract_add_floor t).symm
  -- the switches are simple points
  have hsimple : ∀ i t, (S i).IsSwitch t → ¬L.IsDoublePoint (i, t) := fun i t ht hd => by
    rw [hfrac t, (S i).isSwitch_add_int] at ht
    rw [hfrac t, L.isDoublePoint_iff_of_eq_add_int] at hd
    rcases mem_params_of_isDoublePoint ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ hd with h | h
    · exact (hSneg i _ h).not_isSwitch _ ht
    · exact (hSpos i _ h).2 ht
  let T := Σ i, Fin (2 * p i)
  let at' : T → ℝ := fun q => (S q.1).switch q.2
  let pt : T → ℂ := fun q => c q.1 (at' q)
  let w : T → ℂ := fun q => Complex.I * deriv (c q.1) (at' q)
  have hw : ∀ q, w q ≠ 0 := fun q => mul_ne_zero Complex.I_ne_zero (hc' _ _)
  have hinj : ∀ (q : T) k t, c k t = pt q → k = q.1 ∧ ∃ m : ℤ, t = at' q + m := fun q k t h => by
    by_contra hne
    refine hsimple q.1 (at' q) ((S q.1).isSwitch_switch _)
      ⟨(k, Int.fract t), ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, fun ⟨e, m, hm⟩ => hne ?_, ?_⟩
    · refine ⟨e, -m + ⌊t⌋, ?_⟩
      push_cast
      linarith [hfrac t]
    · show L.shadow k (Int.fract t) = L.shadow q.1 (at' q)
      rw [← L.shadow_add_int k (Int.fract t) ⌊t⌋, ← hfrac]
      exact (hshadow _ _ _ _).1 h
  have hswitch : ∀ i j k, (S i).switch (j : Fin (2 * p i)) < (S i).switch (k : Fin (2 * p i)) + 1 :=
    fun i j k => by
      have h₁ := (S i).strictMono_switch j.2
      have h₂ := (S i).strictMono_switch.monotone (Nat.zero_le (k : ℕ))
      linarith [(S i).switch_two_mul_self]
  have hpt : Injective pt := fun q q' h => by
    obtain ⟨i, j⟩ := q
    obtain ⟨i', j'⟩ := q'
    obtain ⟨e, m, hm⟩ := hinj ⟨i', j'⟩ i _ h
    obtain rfl : i = i' := e
    have h₁ := hswitch i j j'
    have h₂ := hswitch i j' j
    simp only [at'] at hm
    have hm₁ : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hm₂ : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at hm₁ hm₂
    rw [show m = 0 by omega, Int.cast_zero, add_zero] at hm
    exact congrArg (Sigma.mk i) (Fin.ext ((S i).strictMono_switch.injective hm))
  have hcfract : ∀ i t, c i (Int.fract t) = c i t := fun i t => by
    have h := (hper i).sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at h
  obtain ⟨u, hu, hsep⟩ := exists_norm_eq_one_forall_im_ne_zero
    (finite_range fun x : T × T => pt x.1 - pt x.2)
  have hgap : ∀ q q', q ≠ q' → 0 < |((pt q - pt q') * conj u).im| := fun q q' h =>
    abs_pos.2 (hsep _ ⟨(q, q'), rfl⟩ (sub_ne_zero.2 (hpt.ne h)))
  choose ρ₀ hρ₀ hψ using fun q : T =>
    exists_radius_tangentHole (hc q.1) (hper q.1) (s := at' q) (hc' _ _) fun t ht =>
      (hinj q q.1 t ht).2
  -- one size for all holes
  have hsmall : ∀ a b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * a < b := fun a b hb =>
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually_lt_const hb).filter_mono
      nhdsWithin_le_nhds
  have hfar : ∀ (q : T) k, k ≠ q.1 → ∃ η > (0 : ℝ), ∀ t, η ≤ ‖c k t - pt q‖ := fun q k hk => by
    obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      ((hc k).continuous.sub continuous_const).norm.continuousOn
      (f := fun t => ‖c k t - pt q‖)
    refine ⟨‖c k t₀ - pt q‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => hk (hinj q k t₀ h).1),
      fun t => ?_⟩
    rw [← hcfract k t]
    exact hmin ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  choose η hη0 hη using hfar
  obtain ⟨ε, ⟨⟨⟨hε1, hεψ⟩, hεfar⟩, hεsep⟩, hε0⟩ :=
    (((((eventually_all (p := fun (q : T) ε => ε * ‖w q‖ < 1 / 2)).2 fun q =>
        hsmall _ _ (by norm_num)).and
      ((eventually_all (p := fun (q : T) ε => ε * 1 < ρ₀ q)).2 fun q => hsmall _ _ (hρ₀ q))).and
      ((eventually_all (p := fun (q : T) ε => ∀ k (h : k ≠ q.1), ε * (2 * ‖w q‖) < η q k h)).2
        fun q => eventually_all.2 fun k => eventually_all.2 fun h => hsmall _ _ (hη0 q k h))).and
      ((eventually_all (p := fun (q : T) ε => ∀ q', q ≠ q' →
          ε * (2 * (‖w q‖ + ‖w q'‖)) < |((pt q - pt q') * conj u).im|)).2
        fun q => eventually_all.2 fun q' => eventually_imp_distrib_left.2 fun h =>
          hsmall _ _ (hgap q q' h))).and self_mem_nhdsWithin |>.exists
  have hε0 : 0 < ε := hε0
  let ρ : T → ℝ := fun q => if side q.1 q.2 then -ε else ε
  have hρ : ∀ q, |ρ q| = ε := fun q => by
    simp only [ρ]; split_ifs <;> simp [abs_of_pos hε0]
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  have hbound : ∀ i, ∃ B, ∀ t, ‖c i t‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) (hc i).continuous.continuousOn
    refine ⟨B, fun t => ?_⟩
    rw [← hcfract i t]
    exact hB _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  choose B hB using hbound
  set R := ∑ i, |B i| + 2 with hR
  have hcR : ∀ i t, ‖c i t‖ + 2 ≤ R := fun i t => by
    have := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hB i t, le_abs_self (B i)]
  have hnorm : ∀ q, ‖ρ q • w q‖ = ε * ‖w q‖ := fun q => by
    rw [norm_smul, Real.norm_eq_abs, hρ]
  let D : HoledDisc (Fintype.card T) :=
    { radius := R
      centre := fun k => pt (e.symm k) + ρ (e.symm k) • w (e.symm k)
      holeRadius := fun k => ‖ρ (e.symm k) • w (e.symm k)‖
      dir := u
      radius_pos := by
        have := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (B i)
        linarith
      norm_dir := hu
      holeRadius_pos := fun k => by
        rw [hnorm]; exact mul_pos hε0 (norm_pos_iff.2 (hw _))
      norm_centre_add_lt := fun k => by
        have h := norm_add_le (pt (e.symm k)) (ρ (e.symm k) • w (e.symm k))
        rw [hnorm] at h ⊢
        linarith [hε1 (e.symm k), hcR (e.symm k).1 (at' (e.symm k))]
      spread := fun k l hkl => by
        set q := e.symm k
        set q' := e.symm l
        have h := hεsep q q' (e.symm.injective.ne hkl)
        have h₁ := Complex.abs_im_le_norm ((ρ q • w q - ρ q' • w q') * conj u)
        rw [norm_mul, RCLike.norm_conj, hu, mul_one] at h₁
        have h₂ := norm_sub_le (ρ q • w q) (ρ q' • w q')
        rw [show (pt q + ρ q • w q - (pt q' + ρ q' • w q')) * conj u =
          (pt q - pt q') * conj u + (ρ q • w q - ρ q' • w q') * conj u by ring, Complex.add_im]
        have h₃ := abs_add_le
          (((pt q - pt q') * conj u).im + ((ρ q • w q - ρ q' • w q') * conj u).im)
          (-((ρ q • w q - ρ q' • w q') * conj u).im)
        rw [add_neg_cancel_right, abs_neg] at h₃
        rw [hnorm, hnorm] at *
        linarith }
  have hfac : ∀ q i t, D.factor (some (e q)) (c i t) =
      ‖c i t - (pt q + ρ q • w q)‖ ^ 2 - ‖ρ q • w q‖ ^ 2 := fun q i t => by
    simp [D, HoledDisc.factor]
  have hfac0 : ∀ q i t, 0 ≤ D.factor (some (e q)) (c i t) ∧
      (D.factor (some (e q)) (c i t) = 0 → i = q.1 ∧ ∃ m : ℤ, t = at' q + m) := fun q i t => by
    by_cases hi : i = q.1
    · subst hi
      obtain ⟨ψ, -, hpos, heq⟩ :=
        hψ q (ρ q) (by simpa [hρ] using hεψ q) (round (t - at' q))
      have hk : 0 < ψ t := hpos t (by
        have := abs_sub_round (t - at' q)
        rwa [sub_sub] at this)
      rw [hfac, show pt q + ρ q • w q = c q.1 (at' q) + ρ q • (Complex.I * deriv (c q.1) (at' q))
        from rfl, heq]
      refine ⟨by positivity, fun h => ⟨rfl, round (t - at' q), ?_⟩⟩
      rcases mul_eq_zero.1 h with h | h
      · linarith [sq_eq_zero_iff.1 h]
      · exact absurd h hk.ne'
    · have h₁ := hη q i hi t
      have h₂ := norm_sub_norm_le (c i t - pt q) (ρ q • w q)
      rw [sub_sub] at h₂
      rw [hfac, hnorm] at *
      have h₃ := mul_pos hε0 (norm_pos_iff.2 (hw q))
      have h₄ : ε * ‖w q‖ < ‖c i t - (pt q + ρ q • w q)‖ := by linarith [hεfar q i hi]
      have h₅ := pow_lt_pow_left₀ h₄ h₃.le two_ne_zero
      exact ⟨by linarith, fun h => by linarith⟩
  have hout : ∀ i t, 0 < D.factor none (c i t) := fun i t => by
    have h := hcR i t
    simp only [HoledDisc.factor, D]
    nlinarith [norm_nonneg (c i t)]
  -- the potential along the projection
  have hΦ0 : ∀ i t, 0 ≤ D.potential (c i t) := fun i t =>
    D.potential_nonneg_iff_factor.2 fun o => by
      rcases o with _ | k
      · exact (hout i t).le
      · simpa using (hfac0 (e.symm k) i t).1
  have hloc : ∀ i b, (S i).IsSwitch b → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ 0 < ψ b ∧
      (fun t => D.potential (c i t)) =ᶠ[𝓝 b] fun t => (t - b) ^ 2 * ψ t := fun i b hb => by
    classical
    obtain ⟨j, m, rfl⟩ := ((S i).isSwitch_iff (hp0 i) b).1 hb
    obtain ⟨ψ, hψs, hpos, heq⟩ := hψ ⟨i, j⟩ (ρ ⟨i, j⟩) (by simpa [hρ] using hεψ ⟨i, j⟩) m
    set o := some (e ⟨i, j⟩)
    refine ⟨fun t => ψ t * ∏ o' ∈ Finset.univ.erase o, D.factor o' (c i t),
      hψs.mul (contDiff_prod fun o' _ => (D.contDiff_factor o').comp (hc i)),
      mul_pos (hpos _ (by simp [at'])) (D.prod_erase_pos ?_), .of_forall fun t => ?_⟩
    · rw [hfac, show pt ⟨i, j⟩ + ρ ⟨i, j⟩ • w ⟨i, j⟩ =
        c i (at' ⟨i, j⟩) + ρ ⟨i, j⟩ • (Complex.I * deriv (c i) (at' ⟨i, j⟩)) from rfl, heq]
      simp [at']
    · show D.potential (c i t) = (t - _) ^ 2 * (ψ t * _)
      rw [← mul_assoc, show (t - ((S i).switch j + m)) ^ 2 * ψ t = D.factor o (c i t) from
        ((hfac _ _ _).trans (heq t)).symm]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ o)).symm
  have hzero : ∀ i t, D.potential (c i t) = 0 ↔ (S i).IsSwitch t := fun i t => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨o, -, ho⟩ := Finset.prod_eq_zero_iff.1 h
      rcases o with _ | k
      · exact absurd ho (hout i t).ne'
      · obtain ⟨hi, m, hm⟩ := (hfac0 (e.symm k) i t).2 (by simpa using ho)
        rw [hm, (S i).isSwitch_add_int, hi]
        exact (S _).isSwitch_switch _
    · obtain ⟨ψ, -, -, h⟩ := hloc i t h
      simpa using h.eq_of_nhds
  have hpos : ∀ i t, ¬(S i).IsSwitch t → 0 < D.potential (c i t) := fun i t h =>
    (hΦ0 i t).lt_of_ne fun e => h ((hzero i t).1 e.symm)
  let z : Fin L.numComponents → ℝ → ℝ := fun i => (S i).signedRoot fun t => D.potential (c i t)
  have hz : ∀ i, ContDiff ℝ ∞ (z i) := fun i =>
    (S i).contDiff_signedRoot (D.contDiff_potential.comp (hc i)) (hpos i) (hloc i)
  have hzp : ∀ i, Periodic (z i) 1 := fun i =>
    (S i).periodic_signedRoot fun t => congrArg D.potential (hper i t)
  have hord : ∀ x y : Fin L.numComponents × ℝ, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow x.1 x.2 = L.shadow y.1 y.2 → L.curve x.1 x.2 2 < L.curve y.1 y.2 2 →
        z x.1 x.2 < z y.1 y.2 := fun x y hx hy h hlt => by
    have hxN := hSneg x.1 x.2 ⟨hx, y, hy, h, hlt⟩
    obtain ⟨hyn, hys⟩ := hSpos y.1 y.2 ⟨hy, x, hx, h.symm, hlt⟩
    exact ((S _).signedRoot_neg (f := fun t => D.potential (c _ t)) hxN
      (hpos _ _ (hxN.not_isSwitch _))).trans ((S _).signedRoot_pos hyn (hpos _ _ hys))
  have hns : ∀ (i : Fin L.numComponents) (j : ℕ) t, (S i).switch j < t →
      t < (S i).switch (j + 1) → j < 2 * p i → ¬(S i).IsSwitch t := fun i j t h₀ h₁ hj hs => by
    obtain ⟨k, m, rfl⟩ := ((S i).isSwitch_iff (hp0 i) t).1 hs
    have a := (S i).strictMono_switch.monotone (Nat.zero_le j)
    have b := (S i).strictMono_switch.monotone (show j + 1 ≤ 2 * p i from hj)
    have a' := (S i).strictMono_switch.monotone (Nat.zero_le (k : ℕ))
    have b' := (S i).strictMono_switch k.2
    have e := (S i).switch_two_mul_self
    have hm₁ : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hm₂ : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at hm₁ hm₂
    rw [show m = 0 by omega, Int.cast_zero, add_zero] at h₀ h₁
    have c₁ := (S i).strictMono_switch.lt_iff_lt.1 h₀
    have c₂ := (S i).strictMono_switch.lt_iff_lt.1 h₁
    omega
  refine ⟨{
    numHoles := Fintype.card T
    domain := D
    height := z
    contDiff_height := hz
    periodic_height := hzp
    height_lt := fun i k s t h hlt => ?_
    mem_surface := fun i t => ?_
    switch := fun i j => (S i).switch j
    strictMono_switch := fun i j k h => (S i).strictMono_switch h
    switch_lt_add_one := hswitch
    height_eq_zero_iff := fun i t => ?_
    height_sign := fun i t j j' hj h₀ h₁ => ?_
    height_neg := fun i t j j' hj hj' h₀ h₁ => ?_
    deriv_height_ne_zero := fun i j =>
      (S i).deriv_signedRoot_ne_zero (hloc i) ((S i).isSwitch_switch j)
    hole := e
    norm_sub_centre := fun i j => by simp [D, pt, at', c]
    side_sign := fun i j => ?_ }⟩
  · have hfr : ∀ i t, z i (Int.fract t) = z i t := fun i t => by
      have h := (hzp i).sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h
    rw [← hfr i s, ← hfr k t]
    rw [hfrac s, hfrac t, L.shadow_add_int, L.shadow_add_int] at h
    rw [hfrac s, hfrac t, L.curve_add_int, L.curve_add_int] at hlt
    exact hord (i, Int.fract s) (k, Int.fract t) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h hlt
  · rw [D.height_spacePoint, (S i).signedRoot_sq (hΦ0 i)]
    ring
  · rw [(S i).signedRoot_eq_zero_iff (hΦ0 i), hzero, (S i).isSwitch_iff (hp0 i)]
  · rw [hj] at h₁
    have h := hpos i t (hns i j t h₀ h₁ j.2)
    rcases Nat.even_or_odd (j : ℕ) with he | he
    · rw [he.neg_one_pow, one_mul]
      exact (S i).signedRoot_pos ((S i).not_isNegative_of_even he h₀ h₁) h
    · rw [he.neg_one_pow, neg_one_mul, neg_pos]
      exact (S i).signedRoot_neg ((S i).isNegative_of_odd he h₀ h₁) h
  · rw [hj', ← (S i).switch_two_mul_self, ← hj] at h₁
    exact (S i).signedRoot_neg
      ((S i).isNegative_of_odd ⟨p i - 1, by have := hp0 i; omega⟩ h₀ h₁)
      (hpos i t (hns i j t h₀ h₁ j.2))
  · classical
    set q : T := ⟨i, j⟩
    have h0 : D.factor (some (e q)) (c i (at' q)) = 0 := by
      rw [hfac]; simp [pt, q]
    obtain ⟨a, ha, hd⟩ := D.fderiv_potential_of_factor_eq_zero h0
    show 0 < _ * fderiv ℝ D.potential (c i (at' q)) (w q)
    rw [hd, smul_apply, D.fderiv_factor_some, smul_eq_mul]
    rw [show c i (at' q) - D.centre (e q) = (-ρ q) • w q by simp [D, pt, q],
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hwq : 0 < ‖w q‖ ^ 2 := by
      have := norm_pos_iff.2 (hw q)
      positivity
    have := mul_pos (mul_pos ha hε0) hwq
    simp only [ρ, q]
    split_ifs <;> linarith

end IsGeneric

end Link

end Canon
