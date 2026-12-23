/-
Models of the two-strand moves: two strands crossing twice in the plane, and two strands from a
boundary point of the half-plane crossing once.
-/
import Canon.Lemmas.Skein.PlaneCrossing
import Canon.Lemmas.Skein.SmoothTransitionHalf
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Models of two moves

* Two arcs of the plane between the marked points `±3 ± i`, either straight or bent so that they
  cross twice, the first on top.
* Two arcs of the half-plane from the origin to `(3, ±3)`, either straight or bent so that they
  cross once, the one which ends at `(3, -3)` on top.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.MoveModels

open HomotopicMulticurves CrossingModel

noncomputable section

/-- The bump. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (2 - t * t)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))

/-- The bump vanishes where `t * t ≥ 2`. -/
theorem bump_eq_zero {t : ℝ} (h : 2 ≤ t * t) : bump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The factor by which a strand is bent: `1 - 2 β` when it is crossed, and `1` otherwise. -/
def bend (crossed : Bool) (t : ℝ) : ℝ := if crossed then 1 - 2 * bump t else 1

/-- The factor is smooth. -/
theorem contDiff_bend (crossed : Bool) : ContDiff ℝ ∞ (bend crossed) := by
  cases crossed
  · exact contDiff_const
  · exact contDiff_const.sub (contDiff_const.mul contDiff_bump)

/-- Far out the factor is `1`. -/
theorem bend_eq_one (crossed : Bool) {t : ℝ} (h : 2 ≤ t * t) : bend crossed t = 1 := by
  cases crossed <;> simp [bend, bump_eq_zero h]

/-- Where the factor vanishes it changes sign with slope `8 t`. -/
theorem deriv_bend {crossed : Bool} {t : ℝ} (h : bend crossed t = 0) :
    t * t = 3 / 2 ∧ deriv (bend crossed) t = 8 * t := by
  cases crossed
  · simp [bend] at h
  · simp [bend] at h
    have ht : t * t = 3 / 2 := sq_of_bump_eq_half (show bump t = 1 / 2 by linarith)
    refine ⟨ht, ?_⟩
    have hd := ((hasDerivAt_bump ht).const_mul 2).const_sub 1
    exact hd.deriv.trans (by ring)

section Pair

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {c d : MarkedCurve I S M}

open Classical in
/-- The link on two curves with at most one strand of each at a point, `c` on top. -/
def pairLink (htr : IsTransverseMulticurve ({c, d} : Multiset (MarkedCurve I S M)))
    (hinj : ∀ p, InjOn (fun a : ({c, d} : Multiset (MarkedCurve I S M)) × ℝ => a.1.1)
      (multicurveStrands {c, d} p)) : MulticurveLink I M where
  curves := {c, d}
  transverse := htr
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧
    (b.1.1 = c → a.1.1 = c)
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := by
    by_cases h : a.1.1 = c
    · exact Or.inl ⟨⟨p, ha, hb⟩, fun _ => h⟩
    · exact Or.inr ⟨⟨p, hb, ha⟩, fun e => absurd e h⟩
  over_trans a b x := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hx⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hx⟩, h₁ ∘ h₂⟩
  over_antisymm p _ a ha b hb h h' := by
    refine hinj p ha hb ?_
    rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;>
      rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
    · exact e.trans e'.symm
    · exact e.trans (h'.2 e).symm
    · exact (h.2 e').trans e'.symm
    · exact e.trans e'.symm

end Pair

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- The marked points `±3 ± i`. -/
def planeMarked : Set ℂ := {z | |z.re| = 3 ∧ |z.im| = 1}

/-- The height `±1` of a strand. -/
def side (first : Bool) : ℝ := if first then 1 else -1

/-- A strand, straight or bent. -/
def planePath (crossed first : Bool) (u : ℝ) : ℂ := ⟨u, side first * bend crossed u⟩

/-- The strands are smooth. -/
theorem contDiff_planePath (crossed first : Bool) : ContDiff ℝ ∞ (planePath crossed first) :=
  contDiff_mk contDiff_id (contDiff_const.mul (contDiff_bend crossed))

/-- The velocity of a strand. -/
theorem deriv_planePath (crossed first : Bool) (u : ℝ) :
    deriv (planePath crossed first) u = ⟨1, side first * deriv (bend crossed) u⟩ := by
  have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have h2 := ((((contDiff_bend crossed).differentiable (by simp) u).hasDerivAt).const_mul
    (side first)).ofReal_comp.mul_const Complex.I
  have h := (h1.add h2).deriv
  rw [show planePath crossed first = fun v : ℝ => (v : ℂ) +
    ((side first * bend crossed v : ℝ) : ℂ) * Complex.I by
      funext v; simp [planePath, Complex.ext_iff]]
  refine h.trans ?_
  simp [Complex.ext_iff]

/-- A strand as an arc. -/
def planeArc (crossed first : Bool) : MarkedCurve 𝓘(ℝ, ℂ) ℂ planeMarked :=
  PlaneMarkedCurve.arc planeMarked (fun t => planePath crossed first (param t))
    ((contDiff_planePath crossed first).comp contDiff_param)
    (fun t _ => by
      rw [deriv_comp_param (contDiff_planePath crossed first), deriv_planePath]
      exact smul_ne_zero (by norm_num) fun h => one_ne_zero (congrArg Complex.re h))
    (by
      show _ ∧ _
      rw [planePath, bend_eq_one crossed (by norm_num [param])]
      cases first <;> norm_num [param, side])
    (by
      show _ ∧ _
      rw [planePath, bend_eq_one crossed (by norm_num [param])]
      cases first <;> norm_num [param, side])
    (fun t ht h => by
      rcases (abs_eq (by norm_num)).1 h.1 with h1 | h1 <;> simp [planePath, param] at h1 <;>
        linarith [ht.1, ht.2])

/-- The points of a strand. -/
theorem planeArc_apply (crossed first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (planeArc crossed first).toFun t = planePath crossed first (param t) :=
  PlaneMarkedCurve.comp_projIcc_of_mem (fun t => planePath crossed first (param t)) ht

/-- The two strands are different. -/
theorem planeArc_ne (crossed : Bool) : planeArc crossed true ≠ planeArc crossed false := fun e => by
  have h := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ planeMarked => (c.toFun 0).im) e
  simp only [planeArc_apply _ _ (left_mem_Icc.2 zero_le_one)] at h
  simp [planePath, side, bend_eq_one crossed (show 2 ≤ param 0 * param 0 by norm_num [param])] at h
  linarith

/-- A strand does not meet itself. -/
theorem injOn_planeArc (crossed first : Bool) :
    InjOn (planeArc crossed first).toFun (Icc 0 1) := by
  intro t ht u hu h
  rw [planeArc_apply _ _ ht, planeArc_apply _ _ hu] at h
  have := congrArg Complex.re h
  simp [planePath, param] at this
  exact this

/-- The two strands form a transverse multicurve. -/
theorem transverse_plane (crossed : Bool) : IsTransverseMulticurve
    ({planeArc crossed true, planeArc crossed false} :
      Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ planeMarked)) := by
  refine CrossArcs.isTransverseMulticurve_pair rfl rfl (planeArc_ne crossed) (injOn_planeArc _ _)
    (injOn_planeArc _ _) fun t ht u hu he => ?_
  rw [planeArc_apply _ _ ht, planeArc_apply _ _ hu] at he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [planePath] at hre him
  rw [← hre] at him
  have h0 : bend crossed (param t) = 0 := by
    simp [side] at him
    linarith
  obtain ⟨-, hd⟩ := deriv_bend h0
  refine ⟨fun hm => ?_, ?_⟩
  · rw [planeArc_apply _ _ ht] at hm
    simpa [planePath, h0] using hm.2
  · have hne : param t ≠ 0 := fun h => by
      have := (deriv_bend h0).1
      rw [h] at this
      norm_num at this
    rw [outward_of_path rfl (fun _ => planeArc_apply _ _) (contDiff_planePath _ _) ht,
      outward_of_path rfl (fun _ => planeArc_apply _ _) (contDiff_planePath _ _) hu,
      Submodule.span_singleton_smul_eq (by split_ifs <;> simp),
      Submodule.span_singleton_smul_eq (by split_ifs <;> simp), deriv_planePath, deriv_planePath,
      ← hre, hd]
    intro h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self (⟨1, side true * (8 * param t)⟩ : ℂ))
    simp [Complex.ext_iff, side] at hr
    obtain ⟨rfl, hr⟩ := hr
    exact hne (by linarith)

/-- The link of the two strands, the first on top. -/
def planeLink (crossed : Bool) : MulticurveLink 𝓘(ℝ, ℂ) planeMarked :=
  pairLink (transverse_plane crossed) fun p => CrossArcs.injOn_strands_pair rfl rfl
    (planeArc_ne crossed) (injOn_planeArc _ _) (injOn_planeArc _ _) p

end Plane

section HalfPlane

/-- The model vector space of the half-plane is a plane. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The marked points: the origin and `(3, ±3)`. -/
def halfMarked : Set (EuclideanHalfSpace 2) :=
  {x | x.val = 0 ∨ x.val = !₂[3, -3] ∨ x.val = !₂[3, 3]}

/-- A strand from the origin as a path of the plane, straight or bent. -/
def halfPath (crossed first : Bool) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[s, -(side first * (s * bend crossed s))]

/-- The velocity of a strand from the origin. -/
def halfVel (crossed first : Bool) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, -(side first * (bend crossed s + s * deriv (bend crossed) s))]

/-- The velocity is the derivative. -/
theorem hasDerivAt_halfPath (crossed first : Bool) (s : ℝ) :
    HasDerivAt (halfPath crossed first) (halfVel crossed first s) s := by
  have hb := ((contDiff_bend crossed).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun s => -(side first * (s * bend crossed s)))
      (-(side first * (bend crossed s + s * deriv (bend crossed) s))) s := by
    exact (((hasDerivAt_id' s).mul hb).const_mul (side first)).neg.congr_deriv (by ring)
  have h : HasDerivAt (fun s => ![s, -(side first * (s * bend crossed s))])
      ![1, -(side first * (bend crossed s + s * deriv (bend crossed) s))] s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id' s
    · exact h1
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s h

/-- The strands are smooth. -/
theorem contDiff_halfPath (crossed first : Bool) : ContDiff ℝ ∞ (halfPath crossed first) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_id
  · exact (contDiff_const.mul (contDiff_id.mul (contDiff_bend crossed))).neg

/-- The parameter `3 t`, held between `0` and `3`. -/
def halfParam (t : ℝ) : ℝ := 3 * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)

/-- A strand as a map into the half-plane. -/
def halfMap (crossed first : Bool) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨halfPath crossed first (halfParam t), by
    simpa [halfPath, halfParam] using (projIcc (0 : ℝ) 1 zero_le_one t).2.1⟩

/-- The points of that map. -/
theorem halfMap_val (crossed first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (halfMap crossed first t).val = halfPath crossed first (3 * t) := by
  simp [halfMap, halfParam, projIcc_of_mem zero_le_one ht]

/-- The map is smooth. -/
theorem contMDiffOn_halfMap (crossed first : Bool) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (halfMap crossed first) (Icc 0 1) := by
  have h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun t : ℝ => halfPath crossed first (3 * t)) (Icc 0 1) :=
    ((contDiff_halfPath crossed first).comp
      (contDiff_const.mul contDiff_id)).contMDiff.contMDiffOn
  refine (((𝓡∂ 2).contMDiffOn_symm).comp h fun t ht => ?_).congr fun t ht => ?_
  · exact ⟨halfMap crossed first t, halfMap_val crossed first ht⟩
  · show halfMap crossed first t = (𝓡∂ 2).symm (halfPath crossed first (3 * t))
    rw [← halfMap_val crossed first ht]
    exact ((𝓡∂ 2).left_inv (halfMap crossed first t)).symm

/-- The velocity of that map. -/
theorem mfderivWithin_halfMap (crossed first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (halfMap crossed first) (Icc 0 1) t (1 : ℝ) =
      (3 : ℝ) • halfVel crossed first (3 * t) := by
  have hd : HasDerivAt (fun t => halfPath crossed first (3 * t))
      ((3 : ℝ) • halfVel crossed first (3 * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    exact (hasDerivAt_halfPath crossed first (3 * t)).scomp t h1
  have h' : HasFDerivWithinAt (fun u => (halfMap crossed first u).val)
      (ContinuousLinearMap.toSpanSingleton ℝ ((3 : ℝ) • halfVel crossed first (3 * t)))
      (Icc 0 1) t :=
    hd.hasFDerivAt.hasFDerivWithinAt.congr (fun u hu => halfMap_val crossed first hu)
      (halfMap_val crossed first ht)
  have hm : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (halfMap crossed first) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ ((3 : ℝ) • halfVel crossed first (3 * t))) := by
    refine ⟨(contMDiffOn_halfMap crossed first).continuousOn t ht, ?_⟩
    exact h'.mono fun u hu => hu.1
  rw [hm.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  exact one_smul ℝ _

/-- A strand as an arc. -/
def halfArc (crossed first : Bool) : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked :=
  ⟨(false, halfMap crossed first), by
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
    · simp [halfMap, halfParam, projIcc_val]
    · rw [PlaneMarkedCurve.domain_false]; exact contMDiffOn_halfMap crossed first
    · intro t ht h
      rw [PlaneMarkedCurve.domain_false] at ht h
      have h0 : (3 : ℝ) • halfVel crossed first (3 * t) = 0 :=
        (mfderivWithin_halfMap crossed first ht).symm.trans (by rw [h]; rfl)
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      simp [halfVel] at this
    · exact Or.inl (by ext i; fin_cases i <;> simp [halfMap, halfParam, halfPath])
    · have h9 : bend crossed 3 = 1 := bend_eq_one crossed (by norm_num)
      cases first
      · exact Or.inr (Or.inr (by simp [halfMap, halfParam, halfPath, h9, side]))
      · exact Or.inr (Or.inl (by simp [halfMap, halfParam, halfPath, h9, side]))
    · rintro t (h | ht) hm
      · exact Bool.false_ne_true h
      · have key : ∀ w : EuclideanSpace ℝ (Fin 2),
            (halfMap crossed first t).val = w → w 0 = 3 * t := fun w h => by
          rw [← h, halfMap_val crossed first (Ioo_subset_Icc_self ht)]; simp [halfPath]
        rcases hm with h | h | h <;> have := key _ h <;> simp at this <;>
          linarith [ht.1, ht.2]⟩

/-- The points of a strand. -/
theorem halfArc_apply (crossed first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((halfArc crossed first).toFun t).val = halfPath crossed first (3 * t) :=
  halfMap_val crossed first ht

/-- The vector along which a strand leaves. -/
theorem outward_halfArc (crossed first : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (halfArc crossed first).outward t =
      (if t = 1 then (-3 : ℝ) else 3) • halfVel crossed first (3 * t) := by
  have key : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (halfArc crossed first).toFun
      (MarkedCurve.domain (halfArc crossed first).loop) t (1 : ℝ) =
      (3 : ℝ) • halfVel crossed first (3 * t) := by
    rw [show (halfArc crossed first).loop = false from rfl, PlaneMarkedCurve.domain_false]
    exact mfderivWithin_halfMap crossed first ht
  by_cases h1 : t = 1
  · rw [if_pos h1, neg_smul]
    exact (if_pos h1).trans (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => -v) key)
  · rw [if_neg h1]
    exact (if_neg h1).trans key

/-- The two strands are different. -/
theorem halfArc_ne (crossed : Bool) : halfArc crossed true ≠ halfArc crossed false := fun e => by
  have h := congrArg (fun c : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked =>
    (c.toFun 1).val 1) e
  simp only [halfArc_apply _ _ (right_mem_Icc.2 zero_le_one)] at h
  norm_num [halfPath, side, bend_eq_one crossed (show 2 ≤ (3 : ℝ) * 3 by norm_num)] at h

/-- A strand does not meet itself. -/
theorem injOn_halfArc (crossed first : Bool) :
    InjOn (halfArc crossed first).toFun (Icc 0 1) := by
  intro t ht u hu h
  have h' := congrArg Subtype.val h
  rw [halfArc_apply _ _ ht, halfArc_apply _ _ hu] at h'
  simpa [halfPath] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'

open Classical in
/-- The two strands form a transverse multicurve. -/
theorem transverse_half (crossed : Bool) : IsTransverseMulticurve
    ({halfArc crossed true, halfArc crossed false} :
      Multiset (MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked)) := by
  intro p
  have hinj := CrossArcs.injOn_strands_pair rfl rfl (halfArc_ne crossed) (injOn_halfArc _ _)
    (injOn_halfArc _ _) p
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => le_trans (encard_le_encard_of_injOn
    (t := ({halfArc crossed true, halfArc crossed false} : Set _))
    (fun s _ => CrossArcs.eq_or_eq_of_pair s.1) hinj) (le_of_eq (encard_pair (halfArc_ne crossed)))⟩
  have hspan : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x 0 = 1 → y 0 = 1 → x 1 ≠ y 1 →
      ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 →
        Submodule.span ℝ {a • x} ≠ Submodule.span ℝ {b • y} ∧
          (0 < a → 0 < b → ¬SameRay ℝ (a • x) (b • y)) := by
    intro x y hx hy hxy a b ha hb
    refine ⟨fun h => ?_, fun ha' hb' h => ?_⟩
    · rw [Submodule.span_singleton_smul_eq ha.isUnit,
        Submodule.span_singleton_smul_eq hb.isUnit] at h
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self x)
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hr
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hr
      simp [hx, hy] at h0 h1
      subst h0
      exact hxy (by linarith)
    · have hx0 : a • x ≠ 0 := fun e => ha (by simpa [hx] using congrArg (· 0) e)
      have hy0 : b • y ≠ 0 := fun e => hb (by simpa [hy] using congrArg (· 0) e)
      obtain ⟨r, hr, e⟩ := h.exists_pos_left hx0 hy0
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
      simp [hx, hy] at h0 h1
      subst h0
      exact hxy (mul_left_cancel₀ (mul_ne_zero hr.ne' ha) (by linarith))
  have key : ∀ {x y : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked} {t u : ℝ},
      x = halfArc crossed true → y = halfArc crossed false → t ∈ MarkedCurve.params x.loop →
      u ∈ MarkedCurve.params y.loop → x.toFun t = p → y.toFun u = p →
      (p ∈ halfMarked → ¬SameRay ℝ (x.outward t) (y.outward u)) ∧
      (p ∉ halfMarked → Submodule.span ℝ {x.outward t} ≠ Submodule.span ℝ {y.outward u}) := by
    intro x y t u hx hy ht hu htp hup
    subst hx hy
    have he := congrArg Subtype.val (htp.trans hup.symm)
    rw [halfArc_apply _ _ ht, halfArc_apply _ _ hu] at he
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
    simp [halfPath, side] at h0 h1
    subst h0
    have hzero : t = 0 ∨ bend crossed (3 * t) = 0 := by
      rcases eq_or_ne t 0 with h | h
      · exact Or.inl h
      · refine Or.inr ((mul_eq_zero.1 (?_ : (3 * t) * bend crossed (3 * t) = 0)).resolve_left
          (mul_ne_zero three_ne_zero h))
        linarith
    have ht1 : t ≠ 1 := by
      rintro rfl
      rcases hzero with h | h
      · exact one_ne_zero h
      · rw [bend_eq_one crossed (by norm_num)] at h
        exact one_ne_zero h
    rw [outward_halfArc _ _ ht, outward_halfArc _ _ hu, if_neg ht1]
    have hne1 : halfVel crossed true (3 * t) 1 ≠ halfVel crossed false (3 * t) 1 := by
      simp only [halfVel, side]
      intro h
      simp at h
      rcases hzero with h' | h'
      · subst h'
        cases crossed
        · norm_num [bend] at h
        · simp [bend, bump, Real.smoothTransition.one_of_one_le] at h
          norm_num at h
      · obtain ⟨hsq, hd⟩ := deriv_bend h'
        rw [h', hd] at h
        nlinarith
    obtain ⟨h2, h3⟩ := hspan (x := halfVel crossed true (3 * t))
      (y := halfVel crossed false (3 * t)) (by simp [halfVel]) (by simp [halfVel]) hne1
      (a := 3) (b := 3) (by norm_num) (by norm_num)
    exact ⟨fun _ => h3 (by norm_num) (by norm_num), fun _ => h2⟩
  have hdiff : s.1.1 ≠ s'.1.1 := fun h => hne (hinj hs hs' h)
  rcases CrossArcs.eq_or_eq_of_pair s.1 with e | e <;>
    rcases CrossArcs.eq_or_eq_of_pair s'.1 with e' | e'
  · exact absurd (e.trans e'.symm) hdiff
  · exact key e e' hs.1 hs'.1 hs.2 hs'.2
  · obtain ⟨h1, h2⟩ := key e' e hs'.1 hs.1 hs'.2 hs.2
    exact ⟨fun hp h => h1 hp h.symm, fun hp => (h2 hp).symm⟩
  · exact absurd (e.trans e'.symm) hdiff

/-- The link of the two strands from the origin, the one ending at `(3, -3)` on top. -/
def halfLink (crossed : Bool) : MulticurveLink (𝓡∂ 2) halfMarked :=
  pairLink (transverse_half crossed) fun p => CrossArcs.injOn_strands_pair rfl rfl
    (halfArc_ne crossed) (injOn_halfArc _ _) (injOn_halfArc _ _) p

end HalfPlane

end

end Skein.MoveModels
