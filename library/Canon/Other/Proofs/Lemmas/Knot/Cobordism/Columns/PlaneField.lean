import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Sheets
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The velocity of the picture outside a column

Where the picture of a column is in general position at all its times, in particular outside the
open disc, it changes by an isotopy of the plane. Its velocity is
a smooth field of the plane that depends on the time, is tangent to the rim and moves every
sheet of the surface into itself: a height velocity over it makes it a field of space-time tangent
to the surface.

## Main results

* `LinkCobordism.exists_planeField`;
* `LinkCobordism.exists_heightField`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon

/-- The plane vector whose scalar products with `u` and `v` are `α` and `β`. -/
def planeSolve (u v : ℝ × ℝ) (α β : ℝ) : ℝ × ℝ :=
  ((α * v.2 - β * u.2) / Link.planeCross u v, (β * u.1 - α * v.1) / Link.planeCross u v)

lemma planeSolve_spec {u v : ℝ × ℝ} (h : Link.planeCross u v ≠ 0) (α β : ℝ) :
    u.1 * (planeSolve u v α β).1 + u.2 * (planeSolve u v α β).2 = α ∧
      v.1 * (planeSolve u v α β).1 + v.2 * (planeSolve u v α β).2 = β := by
  simp only [planeSolve, mul_div_assoc', ← add_div, div_eq_iff h]
  constructor <;> simp only [Link.planeCross] <;> ring

lemma contDiffOn_planeSolve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {u v : E → ℝ × ℝ} {α β : E → ℝ} (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s)
    (hα : ContDiffOn ℝ ∞ α s) (hβ : ContDiffOn ℝ ∞ β s)
    (h : ∀ y ∈ s, Link.planeCross (u y) (v y) ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => planeSolve (u y) (v y) (α y) (β y)) s := by
  have hd : ContDiffOn ℝ ∞ (fun y => Link.planeCross (u y) (v y)) s :=
    (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)
  exact (((hα.mul hv.snd).sub (hβ.mul hu.snd)).div hd h).prodMk
    (((hβ.mul hu.fst).sub (hα.mul hv.fst)).div hd h)

/-- The velocity in space-time over a velocity in the plane and one of the height, at unit speed
in time. -/
def liftVelocity (X : ℝ × ℝ) (z : ℝ) : SpaceTime := (!₂[X.1, X.2, z], 1)

lemma shadowTime_liftVelocity (X : ℝ × ℝ) (z : ℝ) : shadowTime (liftVelocity X z) = (X, 1) := by
  simp [shadowTime_apply, liftVelocity, shadowPoint]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A tangent plane has a horizontal vector. -/
lemma exists_horizontal {p : SpaceTime} (hp : p ∈ T.carrier) :
    ∃ w ∈ tangentSpan T.carrier p, w ≠ 0 ∧ w.2 = 0 := by
  obtain ⟨c₁, c₂, hli, hspan, -⟩ := T.exists_curves hp
  have h₁ : c₁ ∈ tangentSpan T.carrier p := hspan ▸ Submodule.subset_span (by simp)
  have h₂ : c₂ ∈ tangentSpan T.carrier p := hspan ▸ Submodule.subset_span (by simp)
  by_cases h : c₁.2 = 0
  · exact ⟨c₁, h₁, hli.ne_zero 0, h⟩
  · refine ⟨c₁.2 • c₂ + (-c₂.2) • c₁,
      add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁), fun h0 => h ?_, ?_⟩
    · exact (LinearIndependent.pair_iff.1 hli _ _ ((add_comm _ _).trans h0)).2
    · simp [mul_comm]

/-- At a sheet the shadow of a horizontal tangent vector is normal to the plane part of the
conormal. -/
lemma SheetData.exists_shadow_horizontal {p : SpaceTime} (S : T.SheetData p) (hp : p ∈ T.carrier)
    (hv : T.HasNoVerticalTangent p) :
    ∃ w ∈ tangentSpan T.carrier p, w ≠ 0 ∧ w.2 = 0 ∧ shadowPoint w ≠ 0 ∧
      (S.normal (shadowTime p)).1.1 * (shadowPoint w).1 +
        (S.normal (shadowTime p)).1.2 * (shadowPoint w).2 = 0 := by
  obtain ⟨w, hw, hne, hw2⟩ := exists_horizontal hp
  refine ⟨w, hw, hne, hw2, fun h => hne (hv w hw hw2 h), ?_⟩
  have h := S.dot_tangent p S.mem_source hp w hw
  simpa [dot3, shadowTime_apply, hw2] using h

/-- Two vectors normal to one non-zero vector are parallel, and so are two normal to parallel
ones. -/
private lemma planeCross_eq_zero {n m s t : ℝ × ℝ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hnm : Link.planeCross n m = 0) (hs : n.1 * s.1 + n.2 * s.2 = 0)
    (ht : m.1 * t.1 + m.2 * t.2 = 0) : Link.planeCross s t = 0 := by
  simp only [Link.planeCross] at hnm ⊢
  have ht' : n.1 * t.1 + n.2 * t.2 = 0 := by
    by_cases h : m.1 = 0
    · have h2 : m.2 ≠ 0 := fun h2 => hm (Prod.ext h h2)
      refine (mul_right_inj' h2).1 ?_
      linear_combination n.2 * ht + t.1 * hnm
    · refine (mul_right_inj' h).1 ?_
      linear_combination n.1 * ht + (-t.2) * hnm
  by_cases h : n.1 = 0
  · have h2 : n.2 ≠ 0 := fun h2 => hn (Prod.ext h h2)
    refine (mul_right_inj' h2).1 ?_
    linear_combination s.1 * ht' - t.1 * hs
  · refine (mul_right_inj' h).1 ?_
    linear_combination t.2 * hs - s.2 * ht'

variable (T) in
/-- `X` is a velocity of the picture at the point `x` of the plane and the time: every sheet over
`x` has a tangent vector over it, it is tangent to the rim, and nothing moves outside the large
disc. -/
def IsPlaneVelocity (c : ℝ × ℝ) (r : ℝ) (c₀ : ℝ × ℝ) (ρ : ℝ) (x : (ℝ × ℝ) × ℝ) (X : ℝ × ℝ) : Prop :=
  (∀ p ∈ T.carrier, shadowTime p = x → ∃ z, liftVelocity X z ∈ tangentSpan T.carrier p) ∧
    ((x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 →
      (x.1.1 - c.1) * X.1 + (x.1.2 - c.2) * X.2 = 0) ∧
    (x.1 ∉ openRoundDisc c₀ ρ → X = 0)

variable {c c₀ : ℝ × ℝ} {r ρ a b : ℝ} {x₀ : (ℝ × ℝ) × ℝ} {U₀ : Set (ℝ × ℝ)}

/-- The points over a point of the plane and the time are covered by sheets about any of them. -/
private lemma exists_nhds_fibre {S : Set SpaceTime} (hS : IsOpen S)
    (hfib : ∀ p ∈ T.carrier, shadowTime p = x₀ → p ∈ S) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ p ∈ T.carrier, shadowTime p ∈ U → p ∈ S := by
  refine ⟨(shadowTime '' (T.carrier \ S))ᶜ, ?_, ?_, fun p hp hpU => by_contra fun h =>
    hpU ⟨p, ⟨hp, h⟩, rfl⟩⟩
  · exact ((T.isCompact.diff hS).image shadowTime.continuous).isClosed.isOpen_compl
  · rintro ⟨p, ⟨hp, hnot⟩, hpx⟩
    exact hnot (hfib p hp hpx)

/-- A velocity near a point exists when it exists on the sheets at it and matches the rim and the
large disc. -/
private lemma exists_local_of_solve {U : Set ((ℝ × ℝ) × ℝ)} {u v : (ℝ × ℝ) × ℝ → ℝ × ℝ}
    {α β : (ℝ × ℝ) × ℝ → ℝ} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (hα : ContDiffOn ℝ ∞ α U)
    (hβ : ContDiffOn ℝ ∞ β U) (h₀ : Link.planeCross (u x₀) (v x₀) ≠ 0)
    (hsol : ∀ y ∈ U, ∀ X : ℝ × ℝ, (u y).1 * X.1 + (u y).2 * X.2 = α y →
      (v y).1 * X.1 + (v y).2 * X.2 = β y → T.IsPlaneVelocity c r c₀ ρ y X) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ X : (ℝ × ℝ) × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ X U ∧
      ∀ y ∈ U, T.IsPlaneVelocity c r c₀ ρ y (X y) := by
  have hd : ContDiffOn ℝ ∞ (fun y => Link.planeCross (u y) (v y)) U :=
    (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)
  have hU' : IsOpen (U ∩ (fun y => Link.planeCross (u y) (v y)) ⁻¹' {0}ᶜ) :=
    hd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  refine ⟨_, hU', ⟨hx₀, h₀⟩, fun y => planeSolve (u y) (v y) (α y) (β y),
    contDiffOn_planeSolve (hu.mono inter_subset_left) (hv.mono inter_subset_left)
      (hα.mono inter_subset_left) (hβ.mono inter_subset_left) fun y hy => hy.2, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := planeSolve_spec hy.2 (α y) (β y)
  exact hsol y hy.1 _ h1 h2

/-- Near each point over which the picture of a column is in general position it has a velocity. -/
theorem exists_local_velocity
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hrimI : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc c₀ ρ)
    (hsub : roundDisc c r ⊆ openRoundDisc c₀ ρ) (hgen₀ : T.IsGenericOver x₀.2 U₀) (hx₀ : x₀.1 ∈ U₀)
    (ht : x₀.2 ∈ Icc a b) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ X : (ℝ × ℝ) × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ X U ∧
      ∀ y ∈ U, T.IsPlaneVelocity c r c₀ ρ y (X y) := by
  obtain ⟨hgen, hcross, htriple⟩ := hgen₀
  set F := {p ∈ T.carrier | shadowTime p = x₀}
  have hF : ∀ p ∈ F, p ∈ T.carrier ∧ p.2 = x₀.2 ∧ shadowPoint p = x₀.1 := fun p hp =>
    ⟨hp.1, congrArg Prod.snd hp.2, congrArg Prod.fst hp.2⟩
  have hX : ∀ p ∈ F, p ∈ {p ∈ T.carrier | p.2 = x₀.2 ∧ shadowPoint p ∈ U₀} :=
    fun p hp => ⟨hp.1, (hF p hp).2.1, by rw [(hF p hp).2.2]; exact hx₀⟩
  have hdisc : ∀ q : (ℝ × ℝ) × ℝ, (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2 = r ^ 2 →
      q.1 ∈ openRoundDisc c₀ ρ := fun q hq => hsub (le_of_eq hq)
  set rim := {q : (ℝ × ℝ) × ℝ | (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2 = r ^ 2}
  have hrim : IsClosed rim := isClosed_eq
    (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2) (by fun_prop)
    continuous_const
  have hopen : IsOpen {q : (ℝ × ℝ) × ℝ | q.1 ∈ openRoundDisc c₀ ρ} :=
    isOpen_lt (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 - c₀.1) ^ 2 + (q.1.2 - c₀.2) ^ 2) (by fun_prop)
      continuous_const
  rcases F.eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · -- nothing lies over the point
    obtain ⟨U, hU, hxU, hfib⟩ := exists_nhds_fibre (T := T) (x₀ := x₀) isOpen_empty
      fun p hp hpx => (hemp.subset ⟨hp, hpx⟩).elim
    exact ⟨U, hU, hxU, fun _ => 0, contDiffOn_const, fun y hy =>
      ⟨fun q hq hqy => (hfib q hq (hqy ▸ hy)).elim, fun _ => by simp, fun _ => rfl⟩⟩
  obtain ⟨hp_reg, hp_vert⟩ := hgen p (hX p hp)
  obtain ⟨S⟩ := exists_sheetData hp.1 hp_reg hp_vert
  obtain ⟨w, hw, hwne, hw2, -, hnw⟩ := S.exists_shadow_horizontal hp.1 hp_vert
  have hbigx : x₀.1 ∈ openRoundDisc c₀ ρ := (hF p hp).2.2 ▸ hbig p hp.1 ((hF p hp).2.1 ▸ ht)
  have hmemS : x₀ ∈ S.base := hp.2 ▸ S.mem_base
  have hrimp : x₀ ∈ rim → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 := fun h => by
    have h' : (x₀.1.1 - c.1) ^ 2 + (x₀.1.2 - c.2) ^ 2 = r ^ 2 := h
    rwa [← (hF p hp).2.2] at h'
  -- the condition on one sheet
  have hlift : ∀ {p : SpaceTime} (S : T.SheetData p) (q : SpaceTime), q ∈ S.source → q ∈ T.carrier →
      ∀ X : ℝ × ℝ, (S.normal (shadowTime q)).1.1 * X.1 + (S.normal (shadowTime q)).1.2 * X.2 =
        -(S.normal (shadowTime q)).2 → ∃ z, liftVelocity X z ∈ tangentSpan T.carrier q :=
    fun S q hqS hq X h => ⟨S.lift q X,
      S.lift_mem q hqS hq X (by simp [dot3, -shadowTime_apply]; linarith)⟩
  by_cases hq' : ∃ q ∈ F, q ≠ p
  · -- two sheets cross
    obtain ⟨q, hq, hqp⟩ := hq'
    obtain ⟨hq_reg, hq_vert⟩ := hgen q (hX q hq)
    obtain ⟨S'⟩ := exists_sheetData hq.1 hq_reg hq_vert
    obtain ⟨w', hw', hwne', hw2', -, hnw'⟩ := S'.exists_shadow_horizontal hq.1 hq_vert
    have hsame : shadowPoint p = shadowPoint q := (hF p hp).2.2.trans (hF q hq).2.2.symm
    have hoff : x₀ ∉ rim := fun h => hqp
      (hrimI p hp.1 q hq.1 ((hF p hp).2.1 ▸ ht)
        (hrimp h) ((hF p hp).2.1.trans (hF q hq).2.1.symm)
        hsame).symm
    obtain ⟨U, hU, hxU, hfib⟩ := exists_nhds_fibre (T := T) (x₀ := x₀)
      (S.isOpen_source.union S'.isOpen_source) fun z hz hzx => by
        rcases htriple p (hX p hp) q (hX q hq) z (hX z ⟨hz, hzx⟩) hsame
          ((hF p hp).2.2.trans (congrArg Prod.fst hzx).symm) with h | h | h
        exacts [absurd h hqp.symm, .inl (h ▸ S.mem_source), .inr (h ▸ S'.mem_source)]
    have hmemS' : x₀ ∈ S'.base := hq.2 ▸ S'.mem_base
    refine exists_local_of_solve (u := fun y => (S.normal y).1) (v := fun y => (S'.normal y).1)
      (α := fun y => -(S.normal y).2) (β := fun y => -(S'.normal y).2)
      (((((hU.inter S.isOpen_base).inter S'.isOpen_base).inter hrim.isOpen_compl).inter hopen))
      ⟨⟨⟨⟨hxU, hmemS⟩, hmemS'⟩, hoff⟩, hbigx⟩
      (S.contDiffOn_normal.fst.mono fun y hy => hy.1.1.1.2)
      (S'.contDiffOn_normal.fst.mono fun y hy => hy.1.1.2)
      (S.contDiffOn_normal.snd.neg.mono fun y hy => hy.1.1.1.2)
      (S'.contDiffOn_normal.snd.neg.mono fun y hy => hy.1.1.2) (fun h => ?_) ?_
    · have hn : (S.normal (shadowTime p)).1 ≠ 0 := S.normal_ne
      have hn' : (S'.normal (shadowTime q)).1 ≠ 0 := S'.normal_ne
      have h' : Link.planeCross (S.normal (shadowTime p)).1 (S'.normal (shadowTime q)).1 = 0 := by
        rwa [hp.2, hq.2]
      rcases hcross p (hX p hp) q (hX q hq) hsame hqp.symm w hw w' hw' hw2 hw2'
        (planeCross_eq_zero hn hn' h' hnw hnw') with h | h
      exacts [hwne h, hwne' h]
    · rintro y ⟨⟨⟨⟨hyU, -⟩, -⟩, hyrim⟩, hybig⟩ X h1 h2
      refine ⟨fun z hz hzy => ?_, fun h => absurd h hyrim, fun h => absurd hybig h⟩
      subst hzy
      rcases hfib z hz hyU with h | h
      exacts [hlift S z h hz X h1, hlift S' z h hz X h2]
  push Not at hq'
  obtain ⟨U, hU, hxU, hfib⟩ := exists_nhds_fibre (T := T) (x₀ := x₀) S.isOpen_source
    fun z hz hzx => hq' z ⟨hz, hzx⟩ ▸ S.mem_source
  by_cases hx : x₀ ∈ rim
  · -- one sheet crosses the rim
    refine exists_local_of_solve (u := fun y => (S.normal y).1)
      (v := fun y => (y.1.1 - c.1, y.1.2 - c.2)) (α := fun y => -(S.normal y).2) (β := fun _ => 0)
      ((hU.inter S.isOpen_base).inter hopen) ⟨⟨hxU, hmemS⟩, hbigx⟩
      (S.contDiffOn_normal.fst.mono fun y hy => hy.1.2) (by fun_prop)
      (S.contDiffOn_normal.snd.neg.mono fun y hy => hy.1.2) contDiffOn_const (fun h => ?_) ?_
    · refine hwne (hrimT p hp.1 ((hF p hp).2.1 ▸ ht)
        (hrimp hx) w hw hw2 ?_)
      have hn : (S.normal x₀).1 ≠ 0 := hp.2 ▸ S.normal_ne
      rw [hp.2] at hnw
      have hpx : x₀.1 = (p.1 0, p.1 1) := (hF p hp).2.2.symm
      simp only [Link.planeCross, shadowPoint, hpx] at h hnw ⊢
      by_cases h1 : (S.normal x₀).1.1 = 0
      · have h2 : (S.normal x₀).1.2 ≠ 0 := fun h2 => hn (Prod.ext h1 h2)
        refine (mul_right_inj' h2).1 ?_
        linear_combination (p.1 1 - c.2) * hnw - w.1 0 * h
      · refine (mul_right_inj' h1).1 ?_
        linear_combination (p.1 0 - c.1) * hnw + w.1 1 * h
    · rintro y ⟨⟨hyU, -⟩, hybig⟩ X h1 h2
      refine ⟨fun z hz hzy => ?_, fun _ => by simpa using h2, fun h => absurd hybig h⟩
      subst hzy
      exact hlift S z (hfib z hz hyU) hz X h1
  · -- one sheet away from the rim
    refine exists_local_of_solve (u := fun y => (S.normal y).1)
      (v := fun y => (-(S.normal y).1.2, (S.normal y).1.1)) (α := fun y => -(S.normal y).2)
      (β := fun _ => 0) (((hU.inter S.isOpen_base).inter hrim.isOpen_compl).inter hopen)
      ⟨⟨⟨hxU, hmemS⟩, hx⟩, hbigx⟩
      (S.contDiffOn_normal.fst.mono fun y hy => hy.1.1.2)
      ((S.contDiffOn_normal.fst.snd.neg.prodMk S.contDiffOn_normal.fst.fst).mono
        fun y hy => hy.1.1.2)
      (S.contDiffOn_normal.snd.neg.mono fun y hy => hy.1.1.2) contDiffOn_const (fun h => ?_) ?_
    · have hn : (S.normal x₀).1 ≠ 0 := hp.2 ▸ S.normal_ne
      simp only [Link.planeCross] at h
      refine hn (Prod.ext ?_ ?_) <;>
        simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith [mul_self_nonneg (S.normal x₀).1.1,
          mul_self_nonneg (S.normal x₀).1.2]
    · rintro y ⟨⟨⟨hyU, -⟩, hyrim⟩, hybig⟩ X h1 -
      refine ⟨fun z hz hzy => ?_, fun h => absurd h hyrim, fun h => absurd hybig h⟩
      subst hzy
      exact hlift S z (hfib z hz hyU) hz X h1

/-- While a circle is crossed transversally, at no two points over one, the picture over a closed
set where it is in general position has a velocity: a smooth field of compact support on the plane
and the time, tangent to the circle at all times and zero outside the large disc, over which all
sheets near that part have tangent vectors. -/
theorem exists_planeField
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hrimI : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc c₀ ρ)
    (hsub : roundDisc c r ⊆ openRoundDisc c₀ ρ) (hU₀ : IsClosed U₀)
    (hgen₀ : ∀ τ ∈ Icc a b, T.IsGenericOver τ U₀) :
    ∃ (X : (ℝ × ℝ) × ℝ → ℝ × ℝ) (O : Set ((ℝ × ℝ) × ℝ)), ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      IsOpen O ∧ U₀ ×ˢ Icc a b ⊆ O ∧
      (∀ x, (x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 →
        (x.1.1 - c.1) * (X x).1 + (x.1.2 - c.2) * (X x).2 = 0) ∧
      (∀ x, x.1 ∉ openRoundDisc c₀ ρ → X x = 0) ∧
      ∀ p ∈ T.carrier, shadowTime p ∈ O →
        ∃ z, liftVelocity (X (shadowTime p)) z ∈ tangentSpan T.carrier p := by
  classical
  let Z : Set ((ℝ × ℝ) × ℝ) := U₀ ×ˢ Icc a b
  have hZ : IsClosed Z := hU₀.prod isClosed_Icc
  let strip : Set ((ℝ × ℝ) × ℝ) := Prod.snd ⁻¹' Ioo (a - 1) (b + 1)
  let G : Set ((ℝ × ℝ) × ℝ) := {x | x ∈ strip ∧ ∃ U, IsOpen U ∧ x ∈ U ∧
    ∃ X : (ℝ × ℝ) × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ X U ∧
      ∀ y ∈ U, T.IsPlaneVelocity c r c₀ ρ y (X y)}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun x ⟨hs, U, hU, hxU, X, hX⟩ =>
    mem_of_superset (((isOpen_Ioo.preimage continuous_snd).inter hU).mem_nhds ⟨hs, hxU⟩)
      fun y hy => ⟨hy.1, U, hU, hy.2, X, hX⟩
  have hZG : Z ⊆ G := fun x hx => ⟨⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩,
    exists_local_velocity hrimT hrimI hbig hsub (hgen₀ _ hx.2) hx.1 hx.2⟩
  obtain ⟨O, hO, hZO, hOG⟩ := normal_exists_closure_subset hZ hG hZG
  let P : (ℝ × ℝ) × ℝ → Set (ℝ × ℝ) := fun x => {X |
    (x ∈ closure O → ∀ p ∈ T.carrier, shadowTime p = x →
      ∃ z, liftVelocity X z ∈ tangentSpan T.carrier p) ∧
    ((x.1.1 - c.1) ^ 2 + (x.1.2 - c.2) ^ 2 = r ^ 2 →
      (x.1.1 - c.1) * X.1 + (x.1.2 - c.2) * X.2 = 0) ∧
    ((x.1 ∉ openRoundDisc c₀ ρ ∨ x.2 ∉ Icc (a - 1) (b + 1)) → X = 0)}
  have hP : ∀ x, Convex ℝ (P x) := fun x X hX Y hY α β hα hβ hab => by
    refine ⟨fun hx p hp hpx => ?_, fun h => ?_, fun h => by simp [hX.2.2 h, hY.2.2 h]⟩
    · obtain ⟨z, hz⟩ := hX.1 hx p hp hpx
      obtain ⟨z', hz'⟩ := hY.1 hx p hp hpx
      refine ⟨α * z + β * z', ?_⟩
      convert add_mem (Submodule.smul_mem _ α hz) (Submodule.smul_mem _ β hz') using 1
      refine Prod.ext ?_ (by simp [liftVelocity, hab])
      ext j
      fin_cases j <;> simp [liftVelocity]
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination α * hX.2.1 h + β * hY.2.1 h
  have hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ X : (ℝ × ℝ) × ℝ → ℝ × ℝ,
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ X U ∧ ∀ y ∈ U, X y ∈ P y := by
    intro x
    by_cases hx : x ∈ G
    · obtain ⟨hs, U, hU, hxU, X, hXs, hX⟩ := hx
      refine ⟨strip ∩ U, ((isOpen_Ioo.preimage continuous_snd).inter hU).mem_nhds ⟨hs, hxU⟩, X,
        contMDiffOn_iff_contDiffOn.2 (hXs.mono inter_subset_right), fun y hy =>
          ⟨fun _ => (hX y hy.2).1, (hX y hy.2).2.1, fun h => (hX y hy.2).2.2 ?_⟩⟩
      exact h.resolve_right fun h' => h' (Ioo_subset_Icc_self hy.1)
    · exact ⟨(closure O)ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hOG h),
        fun _ => 0, contMDiffOn_const,
        fun y hy => ⟨fun h => absurd h hy, fun _ => by simp, fun _ => rfl⟩⟩
  obtain ⟨X, hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, (ℝ × ℝ) × ℝ) hP hloc
  refine ⟨X, O, X.contMDiff.contDiff, HasCompactSupport.intro
      (K := Icc (c₀.1 - |ρ|, c₀.2 - |ρ|) (c₀.1 + |ρ|, c₀.2 + |ρ|) ×ˢ Icc (a - 1) (b + 1))
      (isCompact_Icc.prod isCompact_Icc) fun x hx => (hX x).2.2 ?_,
    hO, hZO, fun x => (hX x).2.1, fun x hx => (hX x).2.2 (.inl hx),
    fun p hp hpO => (hX _).1 (subset_closure hpO) p hp rfl⟩
  by_contra h
  push Not at h
  refine hx ⟨?_, h.2⟩
  have hlt : (x.1.1 - c₀.1) ^ 2 + (x.1.2 - c₀.2) ^ 2 < ρ ^ 2 := h.1
  have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := x.1.1 - c₀.1) (b := |ρ|)
    (by rw [sq_abs]; nlinarith) (abs_nonneg ρ))
  have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := x.1.2 - c₀.2) (b := |ρ|)
    (by rw [sq_abs]; nlinarith) (abs_nonneg ρ))
  exact ⟨⟨by linarith [h1.1], by linarith [h2.1]⟩, ⟨by linarith [h1.2], by linarith [h2.2]⟩⟩

variable (T) in
/-- Over a velocity of the picture a smooth velocity of the height of compact support makes a
field tangent to the surface near a closed set over which the surface is regular and immersed. -/
theorem exists_heightField {X : (ℝ × ℝ) × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    {Z O : Set ((ℝ × ℝ) × ℝ)} (hZ : IsClosed Z) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hreg : ∀ p ∈ T.carrier, shadowTime p ∈ Z → ¬ T.IsCriticalPoint p ∧ T.HasNoVerticalTangent p)
    (htan : ∀ p ∈ T.carrier, shadowTime p ∈ O →
      ∃ z, liftVelocity (X (shadowTime p)) z ∈ tangentSpan T.carrier p) :
    ∃ (w : SpaceTime → ℝ) (W : Set SpaceTime), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsOpen W ∧
      shadowTime ⁻¹' Z ⊆ W ∧ ∀ p ∈ T.carrier, p ∈ W →
        liftVelocity (X (shadowTime p)) (w p) ∈ tangentSpan T.carrier p := by
  classical
  let P₀ : SpaceTime → ℝ → Prop := fun p z =>
    p ∈ T.carrier → liftVelocity (X (shadowTime p)) z ∈ tangentSpan T.carrier p
  let G : Set SpaceTime := {p | ∃ U, IsOpen U ∧ p ∈ U ∧
    ∃ w : SpaceTime → ℝ, ContDiffOn ℝ ∞ w U ∧ ∀ q ∈ U, P₀ q (w q)}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun p ⟨U, hU, hpU, h⟩ =>
    mem_of_superset (hU.mem_nhds hpU) fun q hq => ⟨U, hU, hq, h⟩
  have hZG : shadowTime ⁻¹' Z ⊆ G := fun p hp => by
    by_cases hpT : p ∈ T.carrier
    · obtain ⟨hcrit, hvert⟩ := hreg p hpT hp
      obtain ⟨S⟩ := exists_sheetData hpT hcrit hvert
      refine ⟨S.source ∩ shadowTime ⁻¹' O,
        S.isOpen_source.inter (hO.preimage shadowTime.continuous), ⟨S.mem_source, hZO hp⟩,
        fun q => S.lift q (X (shadowTime q)), ?_, fun q hq hqT => ?_⟩
      · exact S.contDiffOn_lift.comp
          (contDiff_id.prodMk (hX.comp shadowTime.contDiff)).contDiffOn fun q hq => ⟨hq.1, trivial⟩
      · obtain ⟨z, hz⟩ := htan q hqT hq.2
        refine S.lift_mem q hq.1 hqT _ ?_
        simpa only [shadowTime_liftVelocity] using S.dot_tangent q hq.1 hqT _ hz
    · exact ⟨T.carrierᶜ, T.isCompact.isClosed.isOpen_compl, hpT, fun _ => 0, contDiffOn_const,
        fun q hq h => absurd h hq⟩
  obtain ⟨W, hW, hZW, hWG⟩ :=
    normal_exists_closure_subset (hZ.preimage shadowTime.continuous) hG hZG
  obtain ⟨R, hR⟩ := T.isCompact.isBounded.subset_closedBall (0 : SpaceTime)
  let P : SpaceTime → Set ℝ := fun p =>
    {z | (p ∈ closure W → P₀ p z) ∧ (p ∉ Metric.closedBall (0 : SpaceTime) (R + 1) → z = 0)}
  have hP : ∀ p, Convex ℝ (P p) := fun p z hz z' hz' α β _ _ hab => by
    refine ⟨fun hp hpT => ?_, fun h => by simp [hz.2 h, hz'.2 h]⟩
    convert add_mem (Submodule.smul_mem _ α (hz.1 hp hpT))
      (Submodule.smul_mem _ β (hz'.1 hp hpT)) using 1
    refine Prod.ext ?_ (by simp [liftVelocity, hab])
    ext j
    fin_cases j <;> simp [liftVelocity, ← add_mul, hab]
  have hloc : ∀ p, ∃ U ∈ 𝓝 p, ∃ w : SpaceTime → ℝ,
      ContMDiffOn 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ℝ) ∞ w U ∧ ∀ q ∈ U, w q ∈ P q := by
    intro p
    by_cases hp : p ∈ closure W ∧ p ∈ T.carrier
    · obtain ⟨U, hU, hpU, w, hws, hw⟩ := hWG hp.1
      refine ⟨U ∩ Metric.ball (0 : SpaceTime) (R + 1), (hU.inter Metric.isOpen_ball).mem_nhds
        ⟨hpU, Metric.closedBall_subset_ball (lt_add_one R) (hR hp.2)⟩, w,
        contMDiffOn_iff_contDiffOn.2 (hws.mono inter_subset_left), fun q hq =>
          ⟨fun _ => hw q hq.1, fun h => absurd (Metric.ball_subset_closedBall hq.2) h⟩⟩
    · exact ⟨(closure W ∩ T.carrier)ᶜ,
        (isClosed_closure.inter T.isCompact.isClosed).isOpen_compl.mem_nhds hp, fun _ => 0,
        contMDiffOn_const, fun q hq => ⟨fun h hT => absurd ⟨h, hT⟩ hq, fun _ => rfl⟩⟩
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, SpaceTime) hP hloc
  exact ⟨w, W, w.contMDiff.contDiff,
    HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun p hp => (hw p).2 hp,
    hW, hZW, fun p hp hpW => (hw p).1 (subset_closure hpW) hp⟩

end LinkCobordism

end Canon
