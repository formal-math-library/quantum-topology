import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Arc

/-!
# The twist about the boundary of the torus on the generators of a marking

Two maps of the surface of a marked splitting differ by the twist `φ` about the circle of radius
two when they agree off the band between the radii `3 / 2` and `5 / 2` and the first at a point of
the band is the second at the turned point. For an adapted outer marking they agree on the first
two generators and differ on the others by conjugation by a power of their commutator.

## Main definitions

* `Canon.CassonHeegaard.IsTwistPair`

## Main results

* `Canon.CassonHeegaard.IsTwistPair.mapOfEq_generator`
-/

noncomputable section

open Set Topology Real
open scoped Manifold ContDiff unitInterval commutatorElement

namespace Canon.CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The maps `f`, `f'` of the surface differ by `k` turns clockwise along `φ` about the boundary of
the torus: `f` at a point of the band is `f'` at the turned point, elsewhere they agree. -/
structure IsTwistPair {U V : Set M} {Y : Type*} (e : (Circle × Circle) × ℝ → M) (φ : ℝ → ℝ)
    (k : ℤ) (f f' : ↥(U ∩ V) → Y) : Prop where
  /-- The profile is continuous. -/
  continuous : Continuous φ
  /-- No turn beyond the band. -/
  eq_zero : ∀ R, 5 / 2 ≤ R → φ R = 0
  /-- A full turn within the band. -/
  eq_one : ∀ R ≤ 3 / 2, φ R = 1
  /-- The maps agree off the band. -/
  eq_off : ∀ x : ↥(U ∩ V), (x : M) ∉ e '' (ringPoint '' (Ioo (3 / 2) (5 / 2) ×ˢ univ)) → f x = f' x
  /-- In the band the first is the second at the turned point. -/
  eq_band : ∀ x x' : ↥(U ∩ V), ∀ R ∈ Icc (3 / 2 : ℝ) (5 / 2), ∀ θ : ℝ,
    (x : M) = e (ringPoint (R, θ)) → (x' : M) = e (ringPoint (R, θ - k * (2 * π) * φ R)) →
    f x = f' x'

theorem mem_thickDomain_ringPoint {R θ : ℝ} (h1 : 1 < R) (hR : R ≤ squareRadius θ) :
    ringPoint (R, θ) ∈ thickDomain :=
  ringPoint_notMem_puncture h1 hR

theorem band_le_squareRadius {R : ℝ} (hR : R ≤ 5 / 2) (θ : ℝ) : R ≤ squareRadius θ :=
  hR.trans (((by norm_num : (5 / 2 : ℝ) ≤ 3).trans pi_gt_three.le).trans (pi_le_squareRadius θ))

/-- The band lies in the far torus. -/
theorem ringPoint_mem_farTorus {R : ℝ} (h0 : 3 / 2 < R) (h1 : R < 5 / 2) (θ : ℝ) :
    ringPoint (R, θ) ∈ farTorus := by
  refine ⟨rfl, fun v hv he => ?_⟩
  have hb : ∀ x y : ℝ, |x| ≤ 3 / 2 → |y| ≤ 1 → |x - R * y| < 2 * π := fun x y hx hy => by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
    nlinarith [pi_gt_three, abs_nonneg y]
  simp only [ringPoint, Prod.mk.injEq] at he
  have hv1 : |v.1| ≤ 3 / 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have hv2 : |v.2| ≤ 3 / 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have e1 := eq_of_circle_exp_eq he.1 (hb _ _ hv1 (abs_cos_le_one θ))
  have e2 := eq_of_circle_exp_eq he.2 (hb _ _ hv2 (abs_sin_le_one θ))
  rw [e1, e2, show (R * cos θ) ^ 2 + (R * sin θ) ^ 2 = R ^ 2 by
    linear_combination R ^ 2 * cos_sq_add_sin_sq θ] at hv
  nlinarith

theorem exp_pi_ne_exp_mul {R c : ℝ} (h0 : 0 ≤ R) (hR : R < π) (hc : |c| ≤ 1) :
    Circle.exp π ≠ Circle.exp (R * c) := fun h => by
  have hb : |R * c| < π := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right h0 hc).trans_lt hR
  have := eq_of_circle_exp_eq h (by linarith [abs_sub π (R * c), abs_of_pos pi_pos])
  linarith [le_abs_self (R * c)]

/-- Paths with images given point by point have classes given by the induced map. -/
theorem mapOfEq_fromPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {y : Y} (h : f x = y) {γ : Path x x} {δ : Path y y} (hδ : ∀ t, δ t = f (γ t)) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply, show δ = γ.map f.continuous from Path.ext (funext hδ)]
  simp [Path.Homotopic.Quotient.mk_map]

variable {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {e : (Circle × Circle) × ℝ → M}
  {g : ℕ} {U V : Set M}

/-- The torus at height `0` in the surface. -/
theorem SplitsAlong.exists_slice (he : IsThickSurface o K e) (hs : SplitsAlong U V e) :
    ∃ f : C(HandleTorus, ↥(U ∩ V)), ∀ q, (f q : M) = e (q, 0) := by
  refine ⟨⟨fun q => ⟨e (q, 0), (hs.mem_left _ q.2).2 le_rfl, (hs.mem_right _ q.2).2 le_rfl⟩,
    Continuous.subtype_mk ?_ _⟩, fun _ => rfl⟩
  exact he.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun q => q.2

variable {m : HeegaardMarking o g U V} {Y : Type*} [TopologicalSpace Y]
  {f f' : C(↥(U ∩ V), Y)} {φ : ℝ → ℝ} {k : ℤ}

/-- On the points of the torus outside the band the two maps agree. -/
theorem IsTwistPair.eq_of_ringPoint_ne (h : IsTwistPair e φ k f f') (he : IsThickSurface o K e)
    {x : ↥(U ∩ V)} {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) (hx : (x : M) = e p)
    (hne : ∀ R ∈ Ioo (3 / 2 : ℝ) (5 / 2), ∀ θ, ringPoint (R, θ) ≠ p) : f x = f' x := by
  refine h.eq_off x ?_
  rintro ⟨_, ⟨⟨R, θ⟩, ⟨hR, -⟩, rfl⟩, h'⟩
  exact hne R hR θ (he.injOn (mem_thickDomain_ringPoint (by linarith [hR.1])
    (band_le_squareRadius hR.2.le θ)) hp (h'.trans hx))

/-- The first at a point of the diagonal is the second at the turned point. -/
theorem IsTwistPair.eq_arc (h : IsTwistPair e φ k f f') (he : IsThickSurface o K e)
    {x x' : ↥(U ∩ V)} {t : I} (hx : (x : M) = e (diagonalArc t))
    (hx' : (x' : M) = e (ringPoint (arcRadius t, π / 4 - k * (2 * π) * φ (arcRadius t)))) :
    f x = f' x' := by
  rw [diagonalArc_eq] at hx
  by_cases hR : arcRadius t ∈ Icc (3 / 2 : ℝ) (5 / 2)
  · exact h.eq_band x x' _ hR _ hx hx'
  have hxx : x' = x := by
    refine Subtype.ext (hx'.trans (Eq.trans (congrArg e ?_) hx.symm))
    rcases not_and_or.1 hR with h' | h'
    · rw [h.eq_one _ (le_of_not_ge h'), mul_one,
        show π / 4 - (k : ℝ) * (2 * π) = π / 4 + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        ringPoint_add_int_mul]
    · simp [h.eq_zero _ (le_of_not_ge h')]
  rw [hxx]
  refine h.eq_of_ringPoint_ne he (mem_thickDomain_ringPoint (one_lt_arcRadius t)
    (arcRadius_le_squareRadius t)) hx fun R hR' θ e' => hR ?_
  rw [radius_eq_of_ringPoint_eq (zero_le_one.trans (one_lt_arcRadius t).le)
    (arcRadius_le_squareRadius t) (by linarith [hR'.1]) (by linarith [hR'.2, pi_gt_three]) e'.symm]
  exact ⟨hR'.1.le, hR'.2.le⟩

/-- The generators of the first handle are not moved, the others are conjugated by a power of
the commutator of the first two. -/
theorem IsTwistPair.mapOfEq_generator (h : IsTwistPair e φ k f f') (hk : k = 1 ∨ k = -1)
    (he : IsThickSurface o K e) (hs : SplitsAlong U V e) (hA : IsAdapted m e)
    (hO : IsOuterMarking m e) {y : Y} (hy : f m.base = y) (hy' : f' m.base = y) {i₀ : Fin g}
    (hi₀ : (i₀ : ℕ) = 0) (j : Fin g × Fin 2) :
    FundamentalGroup.mapOfEq f hy (![m.a j.1, m.b j.1] j.2) =
      FundamentalGroup.mapOfEq f' hy' (if (j.1 : ℕ) = 0 then ![m.a j.1, m.b j.1] j.2 else
        ⁅m.a i₀, m.b i₀⁆ ^ (-k) * ![m.a j.1, m.b j.1] j.2 * ⁅m.a i₀, m.b i₀⁆ ^ k) := by
  obtain ⟨F, hF⟩ := hs.exists_slice he
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hA i₀ hi₀
  have hb : F torusCorner = m.base := Subtype.ext ((hF _).trans (by
    simpa [torusCorner] using (hpt 0).symm))
  have hpF : ∀ t, p t = F (handleA t) := fun t => Subtype.ext ((hpt t).trans (hF (handleA t)).symm)
  have hqF : ∀ t, q t = F (handleB t) := fun t => Subtype.ext ((hqt t).trans (hF (handleB t)).symm)
  -- loops that avoid the band
  have hkeep : ∀ γ : Path m.base m.base, (∀ t, f (γ t) = f' (γ t)) →
      FundamentalGroup.mapOfEq f hy (FundamentalGroup.fromPath (.mk γ)) =
        FundamentalGroup.mapOfEq f' hy' (FundamentalGroup.fromPath (.mk γ)) := fun γ hγ => by
    rw [mapOfEq_fromPath f hy (δ := (γ.map f.continuous).cast hy.symm hy.symm) fun _ => rfl,
      mapOfEq_fromPath f' hy' (δ := (γ.map f.continuous).cast hy.symm hy.symm) hγ]
  by_cases hj : (j.1 : ℕ) = 0
  · rw [if_pos hj, show j.1 = i₀ from Fin.ext (hj.trans hi₀.symm)]
    have hpi : ∀ {R : ℝ}, R ∈ Ioo (3 / 2 : ℝ) (5 / 2) → 0 ≤ R ∧ R < π := fun hR =>
      ⟨by linarith [hR.1], by linarith [hR.2, pi_gt_three]⟩
    match j.2 with
    | 0 =>
      rw [Matrix.cons_val_zero, ← hp]
      exact hkeep p fun t => h.eq_of_ringPoint_ne he (handleA t).2 (hpt t) fun R hR θ e' =>
        exp_pi_ne_exp_mul (hpi hR).1 (hpi hR).2 (abs_sin_le_one θ)
          (congrArg (fun z => z.1.2) e').symm
    | 1 =>
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, ← hq]
      exact hkeep q fun t => h.eq_of_ringPoint_ne he (handleB t).2 (hqt t) fun R hR θ e' =>
        exp_pi_ne_exp_mul (hpi hR).1 (hpi hR).2 (abs_cos_le_one θ)
          (congrArg (fun z => z.1.1) e').symm
  obtain ⟨x, w, c, hw, hc, hg⟩ := hO j.1 hj j.2
  have hpush : FundamentalGroup.mapOfEq F hb (FundamentalGroup.fromPath (.mk (turnLoop k))) =
      ⁅m.a i₀, m.b i₀⁆ ^ k := by
    rw [turnLoop_class hk, map_zpow, map_commutatorElement, mapOfEq_fromPath F hb hpF,
      mapOfEq_fromPath F hb hqF, hp, hq]
  have hx : x = F innerPoint := Subtype.ext ((congrArg Subtype.val w.target).symm.trans
    ((hw 1).trans ((congrArg e ((diagonalArc_eq 1).trans (radialArc_apply 1).symm)).trans
      ((hF _).symm.trans (congrArg (fun z => (F z : M)) radialArc.target)))))
  set T : Path m.base m.base := ((turnLoop k).map F.continuous).cast hb.symm hb.symm
  rw [mapOfEq_fromPath F hb (δ := T) fun _ => rfl] at hpush
  set v : Path m.base x := ((turnedArc k h.continuous h.eq_zero h.eq_one).map F.continuous).cast
    hb.symm hx
  have hv : Path.Homotopic.Quotient.mk v = Path.Homotopic.Quotient.mk (T.trans w) := by
    have h1 := congrArg (fun z => (Path.Homotopic.Quotient.map z F).cast hb.symm hx)
      (mk_turnedArc h.continuous h.eq_zero h.eq_one (k := k))
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast] at h1
    refine h1.trans (congrArg _ (Path.ext (funext fun t => ?_)))
    exact (trans_apply_congr (f := F) (P := turnLoop k) (Q := radialArc) (fun _ => rfl)
      (fun s => Subtype.ext ((hw s).trans ((congrArg e ((diagonalArc_eq s).trans
        (radialArc_apply s).symm)).trans (hF _).symm))) t).symm
  have hwv : ∀ t, f (w t) = f' (v t) := fun t => h.eq_arc he (hw t)
    ((hF _).trans (congrArg e (turnedArc_apply h.continuous h.eq_zero h.eq_one t)))
  have hcc : ∀ t, f (c t) = f' (c t) := fun t => h.eq_off _ fun h' => hc t <| by
    obtain ⟨_, ⟨⟨R, θ⟩, ⟨hR, -⟩, rfl⟩, h''⟩ := h'
    exact ⟨_, ringPoint_mem_farTorus hR.1 hR.2 θ, h''⟩
  have hgen : FundamentalGroup.fromPath (.mk ((v.trans c).trans v.symm)) =
      ⁅m.a i₀, m.b i₀⁆ ^ (-k) * ![m.a j.1, m.b j.1] j.2 * ⁅m.a i₀, m.b i₀⁆ ^ k := by
    rw [← hg, zpow_neg, ← hpush]
    change _ = (Path.Homotopic.Quotient.mk T).trans
      ((Path.Homotopic.Quotient.mk ((w.trans c).trans w.symm)).trans
        (Path.Homotopic.Quotient.mk T).symm)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hv]
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
    simp [Path.Homotopic.Quotient.trans_assoc]
  rw [if_neg hj, ← hgen, ← hg, mapOfEq_fromPath f hy
    (δ := (((w.trans c).trans w.symm).map f.continuous).cast hy.symm hy.symm) fun _ => rfl]
  refine (mapOfEq_fromPath f' hy' fun t => ?_).symm
  have h1 : ∀ s, f ((w.trans c) s) = f' ((v.trans c) s) := fun s => by
    simp only [Path.trans_apply]
    split_ifs
    exacts [hwv _, hcc _]
  show f (((w.trans c).trans w.symm) t) = f' (((v.trans c).trans v.symm) t)
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs <;> first | exact hwv _ | exact hcc _

end Canon.CassonHeegaard

end
