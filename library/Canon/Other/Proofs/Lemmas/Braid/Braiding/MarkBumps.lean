import Canon.Other.Proofs.Lemmas.Braid.Braiding.MarkWindows
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Bumps

/-!
# Raising the lower strands at marked crossings

For crossings of a link in general position, marked by the parameters of their two visits, there
are bumps on the components, one about each lower visit, with which the lower strand can be
raised above the upper one at any set of marks without disturbing the other double points.

## Main definitions

* `Canon.Braiding.IsMarking`: marks at crossings at which both strands turn anticlockwise.
* `Canon.Braiding.MarkBumps`: windows about the marks and bumps in them.
* `Canon.Braiding.MarkBumps.heights`: the heights with some lower strands raised.

## Main results

* `Canon.Braiding.IsMarking.exists_markBumps`
* `Canon.Braiding.MarkBumps.separatesDoublePoints_heights`
-/

noncomputable section

open scoped Topology ContDiff
open Set Filter Function

namespace Canon.Braiding

variable {L : Link} {ι : Type*}

/-- The parameters `a p` and `b p` mark crossings of `L`, the first on the upper and the second on
the lower strand, different marks at different crossings; both strands cross transversally and
turn anticlockwise about the origin there. -/
structure IsMarking (L : Link) (a b : ι → Fin L.numComponents × ℝ) : Prop where
  shadow_eq : ∀ p, L.shadow (a p).1 (a p).2 = L.shadow (b p).1 (b p).2
  turn_upper : ∀ p, 0 < L.turn (a p).1 (a p).2
  turn_lower : ∀ p, 0 < L.turn (b p).1 (b p).2
  lower_lt : ∀ p, L.curve (b p).1 (b p).2 2 < L.curve (a p).1 (a p).2 2
  cross_ne : ∀ p, Link.planeCross (deriv (L.shadow (a p).1) (a p).2)
    (deriv (L.shadow (b p).1) (b p).2) ≠ 0
  injective : ∀ p q, L.shadow (a p).1 (a p).2 = L.shadow (a q).1 (a q).2 → p = q

variable (L) in
/-- The points of the plane over which two different parameters lie. -/
def doubleShadow : Set (ℝ × ℝ) :=
  (fun x => L.shadow x.1 x.2) '' {x | x.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint x}

/-- Windows of radius `radius` about marked parameters, in which the angular momentum is above
`bound` and the heights are close to those at the marks, and a periodic bump in the window about
each lower visit; outside the windows the shadow keeps `gap` away from the marked crossings. -/
structure MarkBumps (L : Link) (a b : ι → Fin L.numComponents × ℝ) where
  /-- The lower bound of the angular momentum in the windows. -/
  bound : ℝ
  /-- The radius of the windows. -/
  radius : ℝ
  /-- The distance kept from the marked crossings outside the windows. -/
  gap : ℝ
  /-- The bumps. -/
  bump : ι → Fin L.numComponents → ℝ → ℝ
  bound_pos : 0 < bound
  radius_pos : 0 < radius
  gap_pos : 0 < gap
  bound_lt : ∀ p, bound < L.turn (a p).1 (a p).2 ∧ bound < L.turn (b p).1 (b p).2
  mem_upper : ∀ p, ∀ y ∈ paramWindow (a p) radius, bound < L.turn y.1 y.2 ∧
    |L.curve y.1 y.2 2 - L.curve (a p).1 (a p).2 2| <
      (L.curve (a p).1 (a p).2 2 - L.curve (b p).1 (b p).2 2) / 4
  mem_lower : ∀ p, ∀ y ∈ paramWindow (b p) radius, bound < L.turn y.1 y.2 ∧
    |L.curve y.1 y.2 2 - L.curve (b p).1 (b p).2 2| <
      (L.curve (a p).1 (a p).2 2 - L.curve (b p).1 (b p).2 2) / 4
  upper_ne_lower : ∀ p q, ∀ y ∈ paramWindow (a p) radius, y ∉ paramWindow (b q) radius
  upper_unique : ∀ p q, ∀ y ∈ paramWindow (a p) radius, y ∈ paramWindow (a q) radius → p = q
  near_mark : ∀ p (y : Fin L.numComponents × ℝ),
    ‖L.shadow y.1 y.2 - L.shadow (a p).1 (a p).2‖ < gap →
      y ∈ paramWindow (a p) radius ∨ y ∈ paramWindow (b p) radius
  contDiff_bump : ∀ p i, ContDiff ℝ ∞ (bump p i)
  periodic_bump : ∀ p i, Periodic (bump p i) 1
  bump_lower : ∀ p, bump p (b p).1 (b p).2 = 1
  bump_mem : ∀ p i t, bump p i t ∈ Icc (0 : ℝ) 1
  support_bump : ∀ p i t, bump p i t ≠ 0 → (i, t) ∈ paramWindow (b p) radius ∧
    ‖L.shadow i t - L.shadow (a p).1 (a p).2‖ < gap / 4 ∧
    L.shadow i t ∉ doubleShadow L \ {L.shadow (a p).1 (a p).2}
  bump_unique : ∀ p q i t, bump p i t ≠ 0 → bump q i t ≠ 0 → p = q

variable {a b : ι → Fin L.numComponents × ℝ}

namespace IsMarking

variable (hm : IsMarking L a b)
include hm

/-- The two visits of a marked crossing are different parameters. -/
theorem reduceParam_ne (p : ι) : reduceParam (a p) ≠ reduceParam (b p) := fun e =>
  (hm.lower_lt p).ne' (apply_eq_of_reduceParam
    (g := fun i t => L.curve i t 2) (fun i t => by simp [L.periodic i t]) e)

/-- A parameter over a marked crossing is one of its two visits. -/
theorem reduceParam_eq_or (hL : L.IsGeneric) {p : ι} {x : Fin L.numComponents × ℝ}
    (h : L.shadow x.1 x.2 = L.shadow (a p).1 (a p).2) :
    reduceParam x = reduceParam (a p) ∨ reduceParam x = reduceParam (b p) := by
  have hshr : ∀ x : Fin L.numComponents × ℝ,
      L.shadow (reduceParam x).1 (reduceParam x).2 = L.shadow x.1 x.2 := fun x =>
    apply_eq_of_reduceParam L.shadow_periodic (reduceParam_of_mem (reduceParam_mem x))
  rcases hL.double (reduceParam (a p)) (reduceParam (b p)) (reduceParam x) (reduceParam_mem _)
    (reduceParam_mem _) (reduceParam_mem _) (by rw [hshr, hshr]; exact hm.shadow_eq p)
    (by rw [hshr, hshr]; exact h.symm) with e | e | e
  · exact absurd e (hm.reduceParam_ne p)
  · exact Or.inl e.symm
  · exact Or.inr e.symm

omit hm in
/-- The shadow of a double point is in the set of these points. -/
theorem mem_doubleShadow {x y : Fin L.numComponents × ℝ}
    (h : L.shadow x.1 x.2 = L.shadow y.1 y.2) (hne : reduceParam x ≠ reduceParam y) :
    L.shadow x.1 x.2 ∈ doubleShadow L := by
  have hshr : ∀ x : Fin L.numComponents × ℝ,
      L.shadow (reduceParam x).1 (reduceParam x).2 = L.shadow x.1 x.2 := fun x =>
    apply_eq_of_reduceParam L.shadow_periodic (reduceParam_of_mem (reduceParam_mem x))
  refine ⟨reduceParam x, ⟨reduceParam_mem x, reduceParam y, reduceParam_mem y, ?_, ?_⟩, hshr x⟩
  · rintro ⟨hi, k, hk⟩
    refine hne ?_
    rw [← reduceParam_of_mem (reduceParam_mem x), ← reduceParam_of_mem (reduceParam_mem y),
      reduceParam_eq_iff]
    exact ⟨hi.symm, k, by linarith⟩
  · rw [hshr, hshr, h]

/-- Marks have windows and bumps, as small as wanted. -/
theorem exists_markBumps [Finite ι] (hL : L.IsGeneric) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {r : ι → ℝ}
    (hr : ∀ p, 0 < r p) :
    ∃ W : MarkBumps L a b, W.bound < τ₀ ∧ ∀ p, W.radius ≤ r p := by
  classical
  set P : ι → ℝ × ℝ := fun p => L.shadow (a p).1 (a p).2 with hPdef
  obtain ⟨τ, ⟨hτ, hττ₀⟩, hτab⟩ : ∃ τ, (0 < τ ∧ τ < τ₀) ∧
      ∀ p, 2 * τ ≤ L.turn (a p).1 (a p).2 ∧ 2 * τ ≤ L.turn (b p).1 (b p).2 := by
    refine (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hτ₀))).and (eventually_all.2 fun p => ?_)).exists
    exact eventually_of_mem
      (Ioc_mem_nhdsGT (lt_min (half_pos (hm.turn_upper p)) (half_pos (hm.turn_lower p))))
      fun x hx => ⟨by linarith [hx.2.trans (min_le_left _ _)],
        by linarith [hx.2.trans (min_le_right _ _)]⟩
  obtain ⟨η, hη, hηP⟩ : ∃ η > 0, ∀ p q, p ≠ q → 3 * η ≤ ‖P p - P q‖ := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun p => eventually_all.2 fun q => ?_)).exists
    rcases eq_or_ne p q with rfl | hne
    · exact Eventually.of_forall fun _ h => absurd rfl h
    · exact eventually_of_mem (Ioc_mem_nhdsGT (div_pos
        (norm_pos_iff.2 (sub_ne_zero.2 fun e => hne (hm.injective p q e)))
        (by norm_num : (0 : ℝ) < 3))) fun x hx _ => by linarith [hx.2]
  set D : ι → ℝ := fun p => L.curve (a p).1 (a p).2 2 - L.curve (b p).1 (b p).2 2 with hDdef
  have hD : ∀ p, 0 < D p := fun p => sub_pos.2 (hm.lower_lt p)
  obtain ⟨δ, hδ, hwnd⟩ := exists_window_radius L (Sum.elim a b) (Sum.elim b a)
    (r := Sum.elim r r) (τ := fun _ => τ) (η := fun _ => η)
    (D := fun x => Sum.elim D D x / 4)
        (Sum.rec hm.reduceParam_ne fun p => (hm.reduceParam_ne p).symm)
    (fun x => by cases x <;> exact hr _) (fun _ => hτ) (fun _ => hη)
    (fun x => by cases x <;> exact div_pos (hD _) four_pos)
  have hwA : ∀ p, ∀ y ∈ paramWindow (a p) δ, τ < L.turn y.1 y.2 ∧
      ‖L.shadow y.1 y.2 - P p‖ < η ∧
      |L.curve y.1 y.2 2 - L.curve (a p).1 (a p).2 2| < D p / 4 := fun p y hy => by
    obtain ⟨h₁, h₂, h₃⟩ := (hwnd (Sum.inl p)).2.2 y hy
    simp only [Sum.elim_inl] at h₁ h₂ h₃
    exact ⟨by linarith [(hτab p).1, (abs_lt.1 h₁).1], h₂, h₃⟩
  have hwB : ∀ p, ∀ y ∈ paramWindow (b p) δ, τ < L.turn y.1 y.2 ∧
      ‖L.shadow y.1 y.2 - P p‖ < η ∧
      |L.curve y.1 y.2 2 - L.curve (b p).1 (b p).2 2| < D p / 4 := fun p y hy => by
    obtain ⟨h₁, h₂, h₃⟩ := (hwnd (Sum.inr p)).2.2 y hy
    simp only [Sum.elim_inr, ← hm.shadow_eq p] at h₁ h₂ h₃
    exact ⟨by linarith [(hτab p).2, (abs_lt.1 h₁).1], h₂, h₃⟩
  have hsame : ∀ p q (z : ℝ × ℝ), ‖z - P p‖ < η → ‖z - P q‖ < η → p = q := fun p q z h₁ h₂ => by
    by_contra hne
    rw [norm_sub_rev] at h₁
    linarith [norm_sub_le_norm_sub_add_norm_sub (P p) z (P q), hηP p q hne]
  obtain ⟨c, hc, hoff⟩ : ∃ c > 0, ∀ p (y : Fin L.numComponents × ℝ),
      ‖L.shadow y.1 y.2 - P p‖ < c → y ∈ paramWindow (a p) δ ∨ y ∈ paramWindow (b p) δ := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun p => ?_)).exists
    have hi : ∀ i, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1 \
        (Prod.mk i ⁻¹' paramWindow (a p) δ ∪ Prod.mk i ⁻¹' paramWindow (b p) δ),
        c ≤ ‖L.shadow i t - P p‖ := fun i =>
      eventually_le_of_pos (isCompact_Icc.diff ((isOpen_preimage_paramWindow i _ _).union
        (isOpen_preimage_paramWindow i _ _)))
        (((L.contDiff_shadow_infty i).continuous.sub continuous_const).norm.continuousOn)
        fun t ht => norm_pos_iff.2 (sub_ne_zero.2 fun e => ht.2 (by
          exact (hm.reduceParam_eq_or hL (x := (i, t)) e).imp (mem_paramWindow_of_reduceParam hδ)
            (mem_paramWindow_of_reduceParam hδ)))
    filter_upwards [eventually_all.2 hi] with c hc y hy
    by_contra hne
    refine (hc y.1 (Int.fract y.2) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      fun h => hne ?_⟩).not_gt ?_
    · rw [show y = (y.1, Int.fract y.2 + (⌊y.2⌋ : ℤ)) by rw [Int.fract_add_floor]]
      exact h.imp (fun h => add_int_mem_paramWindow h _) fun h => add_int_mem_paramWindow h _
    · rwa [show L.shadow y.1 (Int.fract y.2) = L.shadow y.1 y.2 from
        apply_eq_of_reduceParam L.shadow_periodic (reduceParam_of_mem (reduceParam_mem y))]
  set N : ι → Set ℝ := fun p => {t | ((b p).1, t) ∈ paramWindow (b p) δ ∧
    ‖L.shadow (b p).1 t - P p‖ < c / 4 ∧ L.shadow (b p).1 t ∉ doubleShadow L \ {P p}} with hN
  have hbump : ∀ p, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ β (b p).2 = 1 ∧
      (∀ r, β r ∈ Icc 0 1) ∧ ∀ r, β r ≠ 0 → r ∈ N p := fun p => by
    have hcs := (L.contDiff_shadow_infty (b p).1).continuous
    refine exists_periodic_bump_subset ?_ (fun t k ht => ?_) ?_
    · exact (isOpen_preimage_paramWindow _ _ _).inter
        ((isOpen_lt ((hcs.sub continuous_const).norm) continuous_const).inter
          (((hL.finite_doublePoints.image _).subset sdiff_subset).isClosed.isOpen_compl.preimage
            hcs))
    · simp only [hN, mem_ofPred_eq, L.shadow_add_int] at ht ⊢
      exact ⟨add_int_mem_paramWindow ht.1 k, ht.2⟩
    · refine ⟨mem_paramWindow_self hδ, ?_, ?_⟩
      · rw [hPdef]; simp [← hm.shadow_eq p, hc]
      · rintro ⟨-, h⟩; exact h (hm.shadow_eq p).symm
  choose β hβs hβp hβ1 hβ01 hβN using hbump
  have hN' : ∀ p i t, (if i = (b p).1 then β p t else 0) ≠ 0 → i = (b p).1 ∧ t ∈ N p :=
    fun p i t h => by
    by_cases hi : i = (b p).1
    · exact ⟨hi, hβN p t (by simpa [hi] using h)⟩
    · simp [hi] at h
  refine ⟨⟨τ, δ, c, fun p i t => if i = (b p).1 then β p t else 0, hτ, hδ, hc,
    fun p => ⟨by linarith [(hτab p).1], by linarith [(hτab p).2]⟩,
    fun p y hy => ⟨(hwA p y hy).1, (hwA p y hy).2.2⟩,
    fun p y hy => ⟨(hwB p y hy).1, (hwB p y hy).2.2⟩,
    fun p q y hy hy' => ?_,
    fun p q y hy hy' => hsame p q _ (hwA p y hy).2.1 (hwA q y hy').2.1,
    hoff, fun p i => ?_, fun p i t => by simp [hβp p t], fun p => by simp [hβ1],
    fun p i t => ?_, fun p i t h => ?_, fun p q i t hp hq => ?_⟩, hττ₀,
    fun p => (hwnd (Sum.inl p)).1⟩
  · obtain rfl := hsame p q _ (hwA p y hy).2.1 (hwB q y hy').2.1
    exact disjoint_left.1 (hwnd (Sum.inl p)).2.1 hy hy'
  · by_cases hi : i = (b p).1
    · simpa [hi] using hβs p
    · simpa [hi] using contDiff_const
  · by_cases hi : i = (b p).1 <;> simp [hi, (hβ01 p t).1, (hβ01 p t).2]
  · obtain ⟨hi, ht⟩ := hN' p i t h
    subst hi
    exact ht
  · obtain ⟨hi, hpt⟩ := hN' p i t hp
    obtain ⟨hj, hqt⟩ := hN' q i t hq
    refine hsame p q (L.shadow i t) ?_ ?_
    · exact (hwB p (i, t) (by rw [hi]; exact hpt.1)).2.1
    · exact (hwB q (i, t) (by rw [hj]; exact hqt.1)).2.1

end IsMarking

namespace MarkBumps

variable (W : MarkBumps L a b)

/-- The height of the crossing marked by `p`, upper above lower. -/
def height (_ : MarkBumps L a b) (p : ι) : ℝ :=
  L.curve (a p).1 (a p).2 2 - L.curve (b p).1 (b p).2 2

/-- What is added to the heights to raise the lower strands at the marks in `U`. -/
def lift (U : Finset ι) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  ∑ p ∈ U, 2 * W.height p * W.bump p i t

/-- The heights with the lower strands at the marks in `U` raised. -/
def heights (U : Finset ι) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  L.curve i t 2 + W.lift U i t

/-- The lift is smooth. -/
theorem contDiff_lift (U : Finset ι) (i : Fin L.numComponents) : ContDiff ℝ ∞ (W.lift U i) :=
  ContDiff.sum fun p _ => contDiff_const.mul (W.contDiff_bump p i)

/-- The lift is periodic. -/
theorem periodic_lift (U : Finset ι) (i : Fin L.numComponents) : Periodic (W.lift U i) 1 :=
  fun t => by simp [lift, W.periodic_bump _ i t]

/-- The new heights are smooth. -/
theorem contDiff_heights (U : Finset ι) (i : Fin L.numComponents) :
    ContDiff ℝ ∞ (W.heights U i) :=
  (contDiff_curve_two L i).add (W.contDiff_lift U i)

/-- The new heights are periodic. -/
theorem periodic_heights (U : Finset ι) (i : Fin L.numComponents) : Periodic (W.heights U i) 1 :=
  fun t => by simp [heights, L.periodic i t, W.periodic_lift U i t]

variable {W}

/-- The lift vanishes where the bumps do. -/
theorem lift_eq_zero {U : Finset ι} {i : Fin L.numComponents} {t : ℝ}
    (h : ∀ p ∈ U, W.bump p i t = 0) : W.lift U i t = 0 :=
  Finset.sum_eq_zero fun p hp => by rw [h p hp, mul_zero]

/-- Where a bump is not zero the lift is that bump's. -/
theorem lift_eq {U : Finset ι} {p : ι} {i : Fin L.numComponents} {t : ℝ} (hp : p ∈ U)
    (h : W.bump p i t ≠ 0) : W.lift U i t = 2 * W.height p * W.bump p i t :=
  Finset.sum_eq_single_of_mem p hp fun q _ hq => by
    by_contra h0
    exact hq (W.bump_unique q p i t (right_ne_zero_of_mul h0) h)

/-- In the windows about the upper visits nothing is lifted. -/
theorem lift_of_mem_upper (U : Finset ι) {p : ι} {y : Fin L.numComponents × ℝ}
    (hy : y ∈ paramWindow (a p) W.radius) : W.lift U y.1 y.2 = 0 :=
  lift_eq_zero fun q _ => by_contra fun h =>
    W.upper_ne_lower p q y hy (W.support_bump q _ _ h).1

variable (hm : IsMarking L a b)
include hm

/-- The marked crossings have positive height. -/
theorem height_pos (W : MarkBumps L a b) (p : ι) : 0 < W.height p := sub_pos.2 (hm.lower_lt p)

/-- The lift is not negative. -/
theorem lift_nonneg (U : Finset ι) (i : Fin L.numComponents) (t : ℝ) : 0 ≤ W.lift U i t :=
  Finset.sum_nonneg fun p _ =>
    mul_nonneg (by linarith [height_pos hm W p]) (W.bump_mem p i t).1

omit hm in
/-- The upper visits keep their heights. -/
theorem heights_upper (U : Finset ι) (p : ι) :
    W.heights U (a p).1 (a p).2 = L.curve (a p).1 (a p).2 2 := by
  simp [heights, lift_of_mem_upper U (mem_paramWindow_self W.radius_pos)]

omit hm in
/-- The lower visits of the marks in `U` are raised by twice their heights. -/
theorem heights_lower [DecidableEq ι] (U : Finset ι) (p : ι) :
    W.heights U (b p).1 (b p).2 =
      L.curve (b p).1 (b p).2 2 + if p ∈ U then 2 * W.height p else 0 := by
  have h1 : W.bump p (b p).1 (b p).2 ≠ 0 := by rw [W.bump_lower]; exact one_ne_zero
  rw [heights]
  congr 1
  split_ifs with hp
  · rw [lift_eq hp h1, W.bump_lower, mul_one]
  · exact lift_eq_zero fun q hq => by_contra fun h => hp (W.bump_unique q p _ _ h h1 ▸ hq)

omit hm in
/-- Other double points keep their heights. -/
theorem lift_of_unmarked (U : Finset ι) {x y : Fin L.numComponents × ℝ}
    (h : L.shadow x.1 x.2 = L.shadow y.1 y.2) (hne : reduceParam x ≠ reduceParam y)
    (hnm : ∀ p, L.shadow x.1 x.2 ≠ L.shadow (a p).1 (a p).2) : W.lift U x.1 x.2 = 0 :=
  lift_eq_zero fun p _ => by_contra fun h0 =>
    (W.support_bump p _ _ h0).2.2 ⟨IsMarking.mem_doubleShadow h hne, hnm p⟩

/-- The raised heights separate the double points. -/
theorem separatesDoublePoints_heights (hL : L.IsGeneric) (U : Finset ι) :
    L.SeparatesDoublePoints (W.heights U) := by
  classical
  intro x y hx hy hsh he
  by_contra hne
  have hne' : reduceParam x ≠ reduceParam y := by
    rwa [reduceParam_of_mem hx, reduceParam_of_mem hy]
  by_cases hmk : ∃ p, L.shadow x.1 x.2 = L.shadow (a p).1 (a p).2
  · obtain ⟨p, hp⟩ := hmk
    have hval : ∀ {x y : Fin L.numComponents × ℝ}, reduceParam x = reduceParam y →
        W.heights U x.1 x.2 = W.heights U y.1 y.2 := fun e =>
      apply_eq_of_reduceParam (W.periodic_heights U) e
    have hfne : W.heights U (a p).1 (a p).2 ≠ W.heights U (b p).1 (b p).2 := by
      rw [heights_upper, heights_lower]
      split_ifs <;> intro h <;> simp only [height] at h <;> linarith [hm.lower_lt p]
    rcases hm.reduceParam_eq_or hL hp with e | e <;>
      rcases hm.reduceParam_eq_or hL (p := p) (hsh ▸ hp) with e' | e'
    · exact hne' (e.trans e'.symm)
    · exact hfne (by rw [← hval e, ← hval e', he])
    · exact hfne (by rw [← hval e, ← hval e', he])
    · exact hne' (e.trans e'.symm)
  · push Not at hmk
    simp only [heights, lift_of_unmarked U hsh hne' hmk,
      lift_of_unmarked U hsh.symm hne'.symm (fun p => hsh ▸ hmk p), add_zero] at he
    refine L.height_ne hsh ?_ he
    rintro ⟨hi, k, hk⟩
    exact hne' (reduceParam_eq_iff.2 ⟨hi, -k, by push_cast; linarith⟩)

/-- Over parameters of small angular momentum nothing is lifted. -/
theorem lift_of_turn_lt (hL : L.IsGeneric) (U : Finset ι) {x y : Fin L.numComponents × ℝ}
    (hy : L.turn y.1 y.2 < W.bound) (h : L.shadow x.1 x.2 = L.shadow y.1 y.2) :
    W.lift U x.1 x.2 = 0 ∧ W.lift U y.1 y.2 = 0 := by
  refine ⟨lift_eq_zero fun q _ => by_contra fun h0 => ?_, lift_eq_zero fun q _ =>
    by_contra fun h0 => hy.not_gt (W.mem_lower q _ (W.support_bump q _ _ h0).1).1⟩
  obtain ⟨hs, -, hX⟩ := W.support_bump q _ _ h0
  by_cases hcong : reduceParam x = reduceParam y
  · have := apply_eq_of_reduceParam L.turn_periodic hcong
    linarith [(W.mem_lower q _ hs).1]
  · have hP : L.shadow x.1 x.2 = L.shadow (a q).1 (a q).2 :=
      not_not.1 fun e => hX ⟨IsMarking.mem_doubleShadow h hcong, e⟩
    rcases hm.reduceParam_eq_or hL (h.symm.trans hP) with e | e
    · have := apply_eq_of_reduceParam L.turn_periodic e
      linarith [(W.bound_lt q).1]
    · have := apply_eq_of_reduceParam L.turn_periodic e
      linarith [(W.bound_lt q).2]

end MarkBumps

end Canon.Braiding

end
