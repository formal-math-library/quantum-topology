import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Patch

/-!
# A framing which is level at the crossings

The field turning once along a band is deformed, keeping it off the core, to one which near each
crossing with a second band is horizontal and points along that band in the sense of its sign.

## Main definitions

* `SignedBand.Crossings.along`: the direction of the crossed band in the coordinates of the other;
* `SignedBand.Crossings.levelTurn`: the deformation.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace LayerCollar

variable (c : LayerCollar F) {a b : SignedBand F}

private theorem mfderiv_collar_congr {p q : F × ℝ} (x : EuclideanSpace ℝ (Fin 2) × ℝ) (h : p = q) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun p x = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun q x := by
  subst h; rfl

/-- Where two bands meet, equal vectors in their thickenings have equal parts on the surface and
across it. -/
theorem parts_eq_of_fderiv_eq {p q : ℝ × ℝ} {z y z' y' : ℝ} {v w : (ℝ × ℝ) × ℝ}
    (hpq : a.band p = b.band q) (hz : z + y = z' + y')
    (h : fderiv ℝ (c.thickBand a z) (p, y) v = fderiv ℝ (c.thickBand b z') (q, y') w) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a.band p v.1 = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band q w.1 ∧
      v.2 = w.2 := by
  rw [c.fderiv_thickBand_apply, c.fderiv_thickBand_apply,
    c.mfderiv_collar_congr _ (show (b.band q, z' + y') = (a.band p, z + y) by rw [hpq, hz])] at h
  exact Prod.ext_iff.1 ((bijective_differential (c.isLocalDiffeomorph _) (by simp)).1 h)

/-- Vectors with equal parts on the surface and across it are equal in the thickenings. -/
theorem fderiv_eq_of_parts_eq {p q : ℝ × ℝ} {z y z' y' : ℝ} {v w : (ℝ × ℝ) × ℝ}
    (hpq : a.band p = b.band q) (hz : z + y = z' + y')
    (h : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a.band p v.1 = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band q w.1)
    (h2 : v.2 = w.2) :
    fderiv ℝ (c.thickBand a z) (p, y) v = fderiv ℝ (c.thickBand b z') (q, y') w := by
  rw [c.fderiv_thickBand_apply, c.fderiv_thickBand_apply]
  refine (c.mfderiv_collar_congr _
    (show (a.band p, z + y) = (b.band q, z' + y') by rw [hpq, hz])).trans ?_
  exact congrArg₂ (fun x y => mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c.toFun (b.band q, z' + _)
    (x, y)) h h2

theorem isInvertible_fderiv_thickBand (b : SignedBand F) (z : ℝ) (p : (ℝ × ℝ) × ℝ) :
    (fderiv ℝ (c.thickBand b z) p).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (fderiv ℝ (c.thickBand b z) p).toLinearMap
    ⟨c.injective_fderiv_thickBand b z p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).1 (c.injective_fderiv_thickBand b z p)⟩).toContinuousLinearEquiv, rfl⟩

end LayerCollar

namespace SignedBand.Crossings

variable {a b : SignedBand F} (C : Crossings a b) (c : LayerCollar F)

/-- Along a crossing the core of `a` runs up the fibre. -/
theorem fderiv_time (z : ℝ) (l : Fin C.num) (n : ℤ) (p : ℝ) :
    deriv (C.time l) p • fderiv ℝ (c.thickBand a z) ((C.time l p + n, 0), 0) ((1, 0), 0) =
      fderiv ℝ (c.thickBand b z) ((C.place l, p), 0) ((0, 1), 0) := by
  have hA := (c.hasDerivAt_thickBand a z (C.time l p + n)).scomp p
    ((((C.contDiff_time l).differentiable (by simp) p).hasDerivAt).add_const (n : ℝ))
  have hl : HasDerivAt (fun x : ℝ => ((C.place l, x), (0 : ℝ))) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) p :=
    ((hasDerivAt_const p (C.place l)).prodMk (hasDerivAt_id p)).prodMk (hasDerivAt_const p (0 : ℝ))
  have hB := ((c.contDiff_thickBand b z).differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt p hl
  refine hA.unique (hB.congr_of_eventuallyEq (.of_forall fun x => ?_))
  simp only [comp_apply, LayerCollar.thickBand, C.band_time_add]

/-- In the coordinates of `a`, the direction along `b` in the sense of its sign at a crossing. -/
def along (l : Fin C.num) (p : ℝ) : (ℝ × ℝ) × ℝ :=
  (fderiv ℝ (c.thickBand a 0) ((C.time l p, 0), 0)).inverse
    (fderiv ℝ (c.thickBand b 0) ((C.place l, p), 0) ((((b.sign : ℤ) : ℝ), 0), 0))

theorem fderiv_along₀ (l : Fin C.num) (p : ℝ) :
    fderiv ℝ (c.thickBand a 0) ((C.time l p, 0), 0) (C.along c l p) =
      fderiv ℝ (c.thickBand b 0) ((C.place l, p), 0) ((((b.sign : ℤ) : ℝ), 0), 0) :=
  (c.isInvertible_fderiv_thickBand a 0 _).self_apply_inverse _

theorem differential_along (l : Fin C.num) (p : ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a.band (C.time l p, 0) (C.along c l p).1 =
        differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (C.place l, p) (((b.sign : ℤ) : ℝ), 0) ∧
      (C.along c l p).2 = 0 :=
  c.parts_eq_of_fderiv_eq (v := C.along c l p) (w := ((((b.sign : ℤ) : ℝ), 0), 0))
    (C.band_time l p) rfl (C.fderiv_along₀ c l p)

theorem contDiff_along (l : Fin C.num) : ContDiff ℝ ∞ (C.along c l) := by
  refine contDiff_iff_contDiffAt.2 fun p => ContDiffAt.clm_apply ?_ ?_
  · exact ((c.isInvertible_fderiv_thickBand a 0 _).contDiffAt_map_inverse).comp p
      (((c.contDiff_thickBand a 0).fderiv_right le_rfl).comp
        (((C.contDiff_time l).prodMk contDiff_const).prodMk contDiff_const)).contDiffAt
  · exact ((((c.contDiff_thickBand b 0).fderiv_right le_rfl).comp
      ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).clm_apply
        contDiff_const).contDiffAt

theorem along_side_ne_zero (l : Fin C.num) (p : ℝ) : (C.along c l p).1.2 ≠ 0 := by
  intro h
  have e : C.along c l p = (C.along c l p).1.1 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) := by
    ext <;> simp [h, (C.differential_along c l p).2]
  have hv : deriv (C.time l) p • fderiv ℝ (c.thickBand a 0) ((C.time l p, 0), 0) ((1, 0), 0) =
      fderiv ℝ (c.thickBand b 0) ((C.place l, p), 0) ((0, 1), 0) := by
    simpa using C.fderiv_time c 0 l 0 p
  have hq := congrArg (deriv (C.time l) p • ·) (C.fderiv_along₀ c l p)
  rw [e, map_smul, smul_comm, hv, ← map_smul, ← map_smul] at hq
  have := congrArg (fun x => x.1.1) (c.injective_fderiv_thickBand b 0 _ hq)
  simp [C.deriv_time_ne_zero l p] at this

/-- The bump which is one up to height `2` and zero from height `3` on. -/
def bump (p : ℝ) : ℝ := smoothTransition (3 - p) * smoothTransition (3 + p)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem bump_of_le {p : ℝ} (h : |p| ≤ 2) : bump p = 1 := by
  rw [bump, smoothTransition.one_of_one_le (by linarith [(abs_le.1 h).2]),
    smoothTransition.one_of_one_le (by linarith [(abs_le.1 h).1]), one_mul]

theorem bump_of_ge {p : ℝ} (h : 3 ≤ |p|) : bump p = 0 := by
  rcases le_abs.1 h with h | h
  · rw [bump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [bump, smoothTransition.zero_of_nonpos (x := 3 + p) (by linarith), mul_zero]

theorem bump_mem (p : ℝ) : bump p ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- The half turn which makes the side part of the direction along `b` positive. -/
def phaseShift (l : Fin C.num) : ℝ := if 0 < (C.along c l 0).1.2 then 0 else 1 / 2

theorem cos_phaseShift_mul_pos (l : Fin C.num) (p : ℝ) :
    0 < cos (2 * π * C.phaseShift c l) * (C.along c l p).1.2 := by
  set f : ℝ → ℝ := fun p => (C.along c l p).1.2
  have hc : Continuous f := by
    have := (C.contDiff_along c l).continuous
    fun_prop
  have h0 : ∀ p, (0 < f p ↔ 0 < f 0) := fun p => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra h'
    · obtain ⟨x, hx⟩ := intermediate_value_univ 0 p hc
        (show (0 : ℝ) ∈ Icc (f 0) (f p) from ⟨not_lt.1 h', h.le⟩)
      exact C.along_side_ne_zero c l x hx
    · obtain ⟨x, hx⟩ := intermediate_value_univ p 0 hc
        (show (0 : ℝ) ∈ Icc (f p) (f 0) from ⟨not_lt.1 h', h.le⟩)
      exact C.along_side_ne_zero c l x hx
  rw [phaseShift]
  split_ifs with h
  · simpa using (h0 p).2 h
  · rw [show 2 * π * (1 / 2) = π by ring, cos_pi, neg_one_mul, neg_pos]
    exact lt_of_le_of_ne (not_lt.1 fun hp => h ((h0 p).1 hp)) (C.along_side_ne_zero c l p)

theorem sin_phaseShift (l : Fin C.num) : sin (2 * π * C.phaseShift c l) = 0 := by
  rw [phaseShift]
  split_ifs
  · simp
  · rw [show 2 * π * (1 / 2) = π by ring, sin_pi]

/-- The part along the core. -/
def forthPart : ℝ → ℝ := C.patch 3 (fun l p => bump p * (C.along c l p).1.1) fun _ => 0

/-- The change of the angle. -/
def anglePart : ℝ → ℝ :=
  C.patch 3 (fun l p => bump p * (C.phaseShift c l - C.time l p)) fun _ => 0

/-- The length of the part across the core. -/
def sizePart : ℝ → ℝ :=
  C.patch 3 (fun l p => bump p * (cos (2 * π * C.phaseShift c l) * (C.along c l p).1.2) +
    (1 - bump p)) fun _ => 1

/-- From the field turning once, at `u = 0`, to one along `b` near each crossing, at `u = 1`. -/
def levelTurn (u t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((smoothTransition u * C.forthPart c t,
    (1 - smoothTransition u + smoothTransition u * C.sizePart c t) *
      cos (2 * π * (t + smoothTransition u * C.anglePart c t))),
    -((a.sign : ℤ) : ℝ) * ((1 - smoothTransition u + smoothTransition u * C.sizePart c t) *
      sin (2 * π * (t + smoothTransition u * C.anglePart c t))))

variable [T2Space F]

theorem contDiff_patch_const {f : Fin C.num → ℝ → ℝ} {r : ℝ} (hf : ∀ l, ContDiff ℝ ∞ (f l))
    (hfr : ∀ l p, 3 < |p| → f l p = r) : ContDiff ℝ ∞ (C.patch 3 f fun _ => r) :=
  (C.contDiff_patch (E := ℝ) (f := fun _ => f) (g := fun _ _ => r)
    (fun l => (hf l).comp contDiff_snd) contDiff_const
    fun _ l p _ h _ => hfr l p h).comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)

theorem contDiff_levelTurn : ContDiff ℝ ∞ (uncurry (C.levelTurn c)) := by
  have ha : ∀ l, ContDiff ℝ ∞ fun p => (C.along c l p).1 := fun l =>
    contDiff_fst.comp (C.contDiff_along c l)
  have hA : ContDiff ℝ ∞ (C.forthPart c) := C.contDiff_patch_const
    (fun l => contDiff_bump.mul (contDiff_fst.comp (ha l))) fun l p h => by simp [bump_of_ge h.le]
  have hP : ContDiff ℝ ∞ (C.anglePart c) := C.contDiff_patch_const
    (fun l => contDiff_bump.mul (contDiff_const.sub (C.contDiff_time l)))
    fun l p h => by simp [bump_of_ge h.le]
  have hR : ContDiff ℝ ∞ (C.sizePart c) := C.contDiff_patch_const
    (fun l => (contDiff_bump.mul (contDiff_const.mul (contDiff_snd.comp (ha l)))).add
      (contDiff_const.sub contDiff_bump)) fun l p h => by simp [bump_of_ge h.le]
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      2 * π * (q.2 + smoothTransition q.1 * C.anglePart c q.2) :=
    contDiff_const.mul (contDiff_snd.add (hs.mul (hP.comp contDiff_snd)))
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      1 - smoothTransition q.1 + smoothTransition q.1 * C.sizePart c q.2 :=
    (contDiff_const.sub hs).add (hs.mul (hR.comp contDiff_snd))
  exact ((hs.mul (hA.comp contDiff_snd)).prodMk (hρ.mul hφ.cos)).prodMk
    (contDiff_const.mul (hρ.mul hφ.sin))

omit [T2Space F] in
theorem periodic_levelTurn (u : ℝ) : Periodic (C.levelTurn c u) 1 := fun t => by
  simp only [levelTurn, forthPart, anglePart, sizePart]
  rw [C.periodic_patch (fun _ => rfl) t, C.periodic_patch (fun _ => rfl) t,
    C.periodic_patch (fun _ => rfl) t]
  simp only [add_right_comm t 1, mul_add _ _ (1 : ℝ), mul_one, cos_add_two_pi, sin_add_two_pi]

omit [T2Space F] in
theorem sizePart_pos (t : ℝ) : 0 < C.sizePart c t := by
  rw [sizePart]
  rcases C.near_or_out 3 t with ⟨l, p, n, rfl, hp⟩ | h
  · rw [C.patch_time l n hp]
    obtain ⟨h0, h1⟩ := bump_mem p
    have := C.cos_phaseShift_mul_pos c l p
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith
  · rw [C.patch_eq_right fun l n p => C.lt_abs_of_out h l n p]
    exact one_pos

omit [T2Space F] in
theorem levelTurn_zero : C.levelTurn c 0 = LayerCollar.turn a.sign := by
  funext t
  simp [levelTurn, LayerCollar.turn, smoothTransition.zero]

omit [T2Space F] in
/-- The field never points along the core. -/
theorem levelTurn_ne (u t : ℝ) : (C.levelTurn c u t).1.2 ≠ 0 ∨ (C.levelTurn c u t).2 ≠ 0 := by
  set ρ := 1 - smoothTransition u + smoothTransition u * C.sizePart c t with hρd
  have hρ : 0 < ρ := by
    rw [hρd]
    rcases (smoothTransition.nonneg u).eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith [C.sizePart_pos c t, smoothTransition.le_one u]
  by_contra h
  simp only [levelTurn, ← hρd, not_or, not_not, mul_eq_zero, neg_eq_zero, Int.cast_eq_zero,
    Units.ne_zero, false_or, hρ.ne'] at h
  have e := sin_sq_add_cos_sq (2 * π * (t + smoothTransition u * C.anglePart c t))
  rw [h.1, h.2] at e
  norm_num at e

omit [T2Space F] in
theorem levelTurn_one {l : Fin C.num} {n : ℤ} {p : ℝ} (hp : |p| ≤ 2) :
    C.levelTurn c 1 (C.time l p + n) = C.along c l p := by
  have h3 : |p| ≤ 3 := by linarith
  have hc : cos (2 * π * C.phaseShift c l) * cos (2 * π * C.phaseShift c l) = 1 := by
    have := sin_sq_add_cos_sq (2 * π * C.phaseShift c l)
    rw [C.sin_phaseShift] at this
    linarith [sq (cos (2 * π * C.phaseShift c l))]
  simp only [levelTurn, forthPart, anglePart, sizePart, smoothTransition.one, C.patch_time l n h3,
    bump_of_le hp, one_mul, sub_self, zero_add, add_zero]
  rw [show 2 * π * (C.time l p + n + (C.phaseShift c l - C.time l p)) =
    2 * π * C.phaseShift c l + n * (2 * π) by ring, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
    C.sin_phaseShift]
  ext
  · rfl
  · simp only [mul_right_comm _ ((C.along c l p).1.2), hc, one_mul]
  · simp [(C.differential_along c l p).2]

omit [T2Space F] in
/-- Near a crossing the level field is the direction along `b`, at every level. -/
theorem fderiv_levelTurn_one {l : Fin C.num} {n : ℤ} {p : ℝ} (hp : |p| ≤ 2) {z z' y' : ℝ}
    (hz : z = z' + y') :
    fderiv ℝ (c.thickBand a z) ((C.time l p + n, 0), 0) (C.levelTurn c 1 (C.time l p + n)) =
      fderiv ℝ (c.thickBand b z') ((C.place l, p), y') ((((b.sign : ℤ) : ℝ), 0), 0) := by
  obtain ⟨h1, h2⟩ := C.differential_along c l p
  rw [C.levelTurn_one c hp]
  have hk := c.fderiv_thickBand_add_int a z ((C.time l p, 0), 0) n
  simp only [Prod.mk_add_mk, add_zero] at hk
  rw [hk]
  exact c.fderiv_eq_of_parts_eq (C.band_time l p) (by rw [add_zero, hz]) h1 h2

end SignedBand.Crossings

end Canon
