/-
Tests for Reeb vectors, flows, closed orbits and orbit sets.
-/
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold3.NegativeTube
import Canon.Lemmas.Manifold3.OrbitSetClass
import Canon.Lemmas.Manifold3.ReebFlow
import Canon.Lemmas.Manifold3.ReebOpen
import Canon.Lemmas.Manifold3.ReebReturn
import Canon.Lemmas.Manifold3.ReebScale
import Canon.Lemmas.Manifold3.SaddleTube
import Canon.Lemmas.Manifold3.StableTorus
import Canon.Lemmas.Manifold3.TwistTube
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Manifold.Period
import Canon.Manifold3.ReebOrbit
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Tests for Reeb dynamics

* A positive contact form has exactly one Reeb vector at each point and at most one Reeb flow, which
  follows every trajectory; on a closed manifold it has one.
* Whether a closed orbit is hyperbolic is read off that flow at any point of the orbit, and depends
  only on a neighbourhood of the orbit: in the thin tube `|x| < 1` the axis of a saddle form is
  hyperbolic, though the Reeb trajectories leave the tube, so that there is no Reeb flow and the
  form is not nondegenerate there.
* On the solid tube the saddle form `(1 + s x y) dz + (x dy - y dx) / 2` has the Reeb vector
  `(s x, -s y, 1)` and a linear flow.
* For `s ≠ 0` the axis is the only closed orbit, it is hyperbolic and the form is nondegenerate.  So
  the orbit sets are the multiples of the axis; taken once it is admissible, taken twice it is not.
* For `s = 0` the form is degenerate and no orbit is hyperbolic.  The orbit sets are the finite sets
  of vertical circles with multiplicities, and every multiplicity of the axis is admissible.
* For the twist form with `c = 1` the axis is elliptic: nondegenerate in every cover and not
  hyperbolic, so every multiplicity is admissible.  For `c = π` it is nondegenerate at its period
  and degenerate at twice that period, so the form is degenerate.
* For the half-twisted saddle form the axis is negative hyperbolic: once round it the flow
  stretches and reverses a transverse vector, with the multiplier `-exp 1`.
* The class of the axis taken `k` times winds `k` times round the circle, in the positive sense.
* Every orbit set has a class, which is the sum of the classes of its parts and stays the same when
  the form is multiplied by a positive number.  Two vertical circles taken twice and three times
  wind five times round the circle.
* The orbits may also be the closed integral curves of a stable Hamiltonian structure `(α, η)`; they
  are then Reeb orbits of `α`, with the same class.  On a Hausdorff manifold the class is unique.  On
  the three-torus `dx ∧ dy` is closed and not exact, and with `dz` its orbits are the vertical
  circles.
-/

namespace Manifold3

namespace ReebOrbitSanity

open scoped Manifold ContDiff Topology
open Set SaddleTube RadialForm

/-- Every contact form has exactly one Reeb vector at each point. -/
theorem existsUnique_reebVector {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) (x : M) :
    ∃! v : EuclideanSpace ℝ (Fin 3), IsReebVector α x v :=
  Reeb.existsUnique_isReebVector hα x

/-- A contact form on a Hausdorff manifold has at most one Reeb flow. -/
theorem reebFlow_unique {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) {φ ψ : ℝ → M → M} (hφ : IsReebFlow α φ) (hψ : IsReebFlow α ψ) :
    φ = ψ :=
  Reeb.flow_unique hα hφ hψ

/-- On a closed manifold a contact form has a Reeb flow. -/
theorem exists_isReebFlow {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) : ∃ φ, IsReebFlow α φ :=
  Reeb.exists_isReebFlow hα

/-- The Reeb flow follows every closed orbit. -/
theorem reebFlow_orbit {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) (s t : ℝ) : φ s (γ t) = γ (s + t) :=
  Reeb.flow_trajectory hα hφ hγ.2.1 s t

/-- Whether a closed orbit is hyperbolic does not depend on a choice: it is read off the return map
of the Reeb flow at the starting point of any parametrisation. -/
theorem isHyperbolicOrbit_range_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) :
    IsHyperbolicOrbit α (range γ) ↔ ∃ (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧
      r ≠ -1 ∧ α (γ 0) (fun _ => v) = 0 ∧ flowDifferential φ T (γ 0) v = r • v :=
  Reeb.isHyperbolicOrbit_range_iff hα hφ hγ

/-- On a closed manifold the Reeb vector field has a global flow, and a closed orbit is hyperbolic
exactly when the return map of this flow has a real eigenvalue other than `1` and `-1` on the plane
of the form. -/
theorem exists_isHyperbolicOrbit_iff {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) :
    ∃ φ, IsReebFlow α φ ∧ ∀ (γ : ℝ → M) (T : ℝ), IsReebOrbit α γ T →
      (IsHyperbolicOrbit α (range γ) ↔ ∃ (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧
        r ≠ -1 ∧ α (γ 0) (fun _ => v) = 0 ∧ flowDifferential φ T (γ 0) v = r • v) :=
  (exists_isReebFlow hα).imp fun _ hφ => ⟨hφ, fun _ _ => isHyperbolicOrbit_range_iff hα hφ⟩

/-- The Reeb vector of the saddle form. -/
theorem isReebVector_reebVector (s : ℝ) (q : SolidTube) :
    IsReebVector (saddleForm s) q (reebVector s q) :=
  reebVector_spec s q

/-- The linear flow is a Reeb flow of the saddle form. -/
theorem isReebFlow_flow (s : ℝ) : IsReebFlow (saddleForm s) (flow s) := by
  refine ⟨contMDiff_flow s, fun q => ?_, fun q =>
    ⟨fun t => (hasMFDerivAt_flow s q t).mdifferentiableAt, fun t => ?_⟩⟩
  · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [flow]
  · rw [(hasMFDerivAt_flow s q t).mfderiv]
    have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (reebVector s (flow s t q))) (1 : ℝ) =
        reebVector s (flow s t q) := one_smul ℝ _
    exact e.symm ▸ isReebVector_reebVector s (flow s t q)

/-- The linearised flow is diagonal. -/
theorem flowDifferential_flow (s t : ℝ) (q : SolidTube) (v : Space3) :
    flowDifferential (flow s) t q v =
      !₂[Real.exp (s * t) * v 0, Real.exp (-(s * t)) * v 1, v 2] :=
  mfderiv_flow s t q v

/-- The Reeb vector of the saddle form, with its sign and its normalisation. -/
theorem isReebVector_saddle_iff (s : ℝ) (q : SolidTube) (v : Space3) :
    IsReebVector (saddleForm s) q v ↔ v = reebVector s q :=
  ⟨fun h => (Reeb.existsUnique_isReebVector (isContactForm_saddleForm s) q).unique h
      (isReebVector_reebVector s q),
    fun h => h ▸ isReebVector_reebVector s q⟩

/-- The linear flow is the only Reeb flow of the saddle form. -/
theorem isReebFlow_saddle_iff (s : ℝ) (φ : ℝ → SolidTube → SolidTube) :
    IsReebFlow (saddleForm s) φ ↔ φ = flow s :=
  ⟨fun h => Reeb.flow_unique (isContactForm_saddleForm s) h (isReebFlow_flow s),
    fun h => h ▸ isReebFlow_flow s⟩

/-- Example: the axis, traversed once in time one. -/
theorem isReebOrbit_axis (s : ℝ) : IsReebOrbit (saddleForm s) axis 1 :=
  ⟨one_pos, axis_eq_flow s ▸ (isReebFlow_flow s).2.2 _, axis_periodic, axis_injOn⟩

/-- Non-example: the axis traversed twice is no embedded orbit. -/
theorem not_isReebOrbit_axis_two (s : ℝ) : ¬ IsReebOrbit (saddleForm s) axis 2 := fun h =>
  zero_ne_one (h.2.2.2 (by norm_num : (0 : ℝ) ∈ Ico (0 : ℝ) 2)
    (by norm_num : (1 : ℝ) ∈ Ico (0 : ℝ) 2)
    (Prod.ext rfl (AddCircle.coe_period (1 : ℝ)).symm))

/-- For `s ≠ 0` every embedded orbit is the axis, of period one, from some height. -/
theorem eq_axis_of_isReebOrbit {s : ℝ} (hs : s ≠ 0) {γ : ℝ → SolidTube} {T : ℝ}
    (h : IsReebOrbit (saddleForm s) γ T) : T = 1 ∧ ∃ c : ℝ, γ = fun t => axis (c + t) := by
  obtain ⟨hT, hγ, hper, hinj⟩ := h
  have hflow : γ = fun t => flow s t (γ 0) :=
    Reeb.trajectory_eq (isContactForm_saddleForm s) (isReebFlow_flow s) hγ
      ((isReebFlow_flow s).2.2 (γ 0)) (t₀ := 0) ((isReebFlow_flow s).2.1 (γ 0)).symm
  have hback : flow s T (γ 0) = γ 0 := by
    conv_rhs => rw [← hper 0, zero_add]
    exact (congrFun hflow T).symm
  obtain ⟨h0, n, rfl⟩ := eq_axis_of_flow_eq s hs hT.ne' hback
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (γ 0).2
  have hγc : γ = fun t => axis (c + t) := by
    rw [hflow]
    funext t
    refine Prod.ext ?_ ?_
    · show (Real.exp (s * t) * (γ 0).1.1, Real.exp (-(s * t)) * (γ 0).1.2) = ((0 : ℝ), (0 : ℝ))
      rw [h0]; simp
    · show (γ 0).2 + (t : UnitAddCircle) = ((c + t : ℝ) : UnitAddCircle)
      rw [← hc]; rfl
  refine ⟨?_, c, hγc⟩
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast hT
  rcases hn.eq_or_lt with h1 | h1
  · simp [← h1]
  · exfalso
    refine zero_ne_one (hinj (show (0 : ℝ) ∈ Ico (0 : ℝ) n from ⟨le_rfl, hT⟩)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) n from ⟨zero_le_one, by exact_mod_cast h1⟩) ?_)
    rw [hγc]
    exact Prod.ext rfl (by simp [axis])

/-- For `s ≠ 0` the axis is the only closed orbit. -/
theorem reebOrbits_saddle {s : ℝ} (hs : s ≠ 0) :
    reebOrbits (saddleForm s) = {range axis} := by
  ext C
  constructor
  · rintro ⟨γ, T, h, rfl⟩
    obtain ⟨-, c, rfl⟩ := eq_axis_of_isReebOrbit hs h
    exact (Equiv.addLeft c).surjective.range_comp axis
  · rintro rfl
    exact ⟨axis, 1, isReebOrbit_axis s, rfl⟩

/-- For `s ≠ 0` the orbit sets are the multiples of the axis. -/
theorem isOrbitSet_saddle_iff {s : ℝ} (hs : s ≠ 0) (m : Set SolidTube →₀ ℕ) :
    IsOrbitSet (saddleForm s) m ↔ ∃ k, m = Finsupp.single (range axis) k := by
  rw [← Finsupp.support_subset_singleton', Finset.subset_singleton_iff', IsOrbitSet,
    reebOrbits_saddle hs]
  exact Iff.rfl

/-- For `s = 0` the closed orbits are the vertical circles. -/
theorem reebOrbits_flat : reebOrbits (saddleForm 0) = {C | ∃ p : ℝ × ℝ, C = {p} ×ˢ univ} := by
  have hφ := isReebFlow_flow 0
  have hflow : ∀ t (q : SolidTube), flow 0 t q = (q.1, q.2 + (t : UnitAddCircle)) := fun t q => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [flow]
  have hrange : ∀ q : SolidTube, range (fun t => flow 0 t q) = {q.1} ×ˢ univ := fun q => by
    ext r
    refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ?_⟩
    · have h := ht.symm.trans (hflow t q)
      exact h ▸ ⟨rfl, mem_univ _⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (r.2 - q.2)
    exact ⟨t, (hflow t q).trans (Prod.ext h.1.symm (eq_add_of_sub_eq' ht.symm).symm)⟩
  ext C
  constructor
  · rintro ⟨γ, T, hγ, rfl⟩
    refine ⟨(γ 0).1, (congrArg range (funext fun t => ?_)).trans (hrange (γ 0))⟩
    rw [reebFlow_orbit (isContactForm_saddleForm 0) hφ hγ, add_zero]
  · rintro ⟨p, rfl⟩
    have hline : ∀ t : ℝ, flow 0 t (p, 0) = (p, (t : UnitAddCircle)) := fun t =>
      (hflow t (p, 0)).trans (Prod.ext rfl (zero_add _))
    refine ⟨fun t => flow 0 t (p, 0), 1, ⟨one_pos, hφ.2.2 _, fun t => ?_, fun a ha b hb h => ?_⟩,
      hrange (p, 0)⟩
    · have h1 : ((t + 1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by simp
      exact (hline (t + 1)).trans ((congrArg (Prod.mk p) h1).trans (hline t).symm)
    · have h1 : (a : UnitAddCircle) = (b : UnitAddCircle) :=
        congrArg Prod.snd ((hline a).symm.trans (Eq.trans h (hline b)))
      exact axis_injOn ha hb (Prod.ext rfl h1)

/-- For `s = 0` an orbit set is a finite set of vertical circles with multiplicities. -/
theorem isOrbitSet_flat_iff (m : Set SolidTube →₀ ℕ) :
    IsOrbitSet (saddleForm 0) m ↔ ∀ C ∈ m.support, ∃ p : ℝ × ℝ, C = {p} ×ˢ univ := by
  rw [IsOrbitSet, reebOrbits_flat]
  exact Iff.rfl

/-- Example: an orbit set of two orbits, taken twice and three times. -/
theorem isOrbitSet_two_circles : IsOrbitSet (saddleForm 0)
    (Finsupp.single ({(0, 0)} ×ˢ univ) 2 + Finsupp.single ({(1, 0)} ×ˢ univ) 3) := by
  classical
  refine (isOrbitSet_flat_iff _).2 fun C hC => ?_
  rcases Finset.mem_union.1 (Finsupp.support_add hC) with h | h
  · exact ⟨_, Finset.mem_singleton.1 (Finsupp.support_single_subset h)⟩
  · exact ⟨_, Finset.mem_singleton.1 (Finsupp.support_single_subset h)⟩

/-- Example: for `s ≠ 0` the form is nondegenerate. -/
theorem isNondegenerateReeb_saddle {s : ℝ} (hs : s ≠ 0) :
    IsNondegenerateReeb (saddleForm s) := by
  refine ⟨flow s, isReebFlow_flow s, fun q T hT hq v hv hfix => ?_⟩
  obtain ⟨h0, -⟩ := eq_axis_of_flow_eq s hs hT hq
  rw [flowDifferential_flow] at hfix
  rw [saddleForm_apply, h0] at hv
  have hne : ∀ c : ℝ, c ≠ 0 → Real.exp c ≠ 1 := fun c hc he => hc ((Real.exp_eq_one_iff c).1 he)
  have e0 : Real.exp (s * T) * v 0 = v 0 := congrArg (fun w : Space3 => w 0) hfix
  have e1 : Real.exp (-(s * T)) * v 1 = v 1 := congrArg (fun w : Space3 => w 1) hfix
  ext i
  fin_cases i
  · by_contra hx
    exact hne _ (mul_ne_zero hs hT) ((mul_eq_right₀ hx).1 e0)
  · by_contra hx
    exact hne _ (neg_ne_zero.2 (mul_ne_zero hs hT)) ((mul_eq_right₀ hx).1 e1)
  · simpa using hv

/-- Non-example: for `s = 0` the form is degenerate. -/
theorem not_isNondegenerateReeb_flat : ¬ IsNondegenerateReeb (saddleForm 0) := by
  rintro ⟨φ, hφ, h⟩
  obtain rfl := (isReebFlow_saddle_iff 0 φ).1 hφ
  have := h ((0, 0), 0) 1 one_ne_zero (Prod.ext (Prod.ext (by simp [flow]) (by simp [flow]))
    (by simp [flow])) (EuclideanSpace.single 0 1)
    ((saddleForm_apply 0 _ _).trans (by simp))
    ((flowDifferential_flow 0 _ _ _).trans (by ext i; fin_cases i <;> simp))
  simpa using congrArg (fun w : Space3 => w 0) this

/-- For `s ≠ 0` the axis is hyperbolic. -/
theorem isHyperbolicOrbit_axis {s : ℝ} (hs : s ≠ 0) :
    IsHyperbolicOrbit (saddleForm s) (range axis) := by
  refine (isHyperbolicOrbit_range_iff (isContactForm_saddleForm s) (isReebFlow_flow s)
    (isReebOrbit_axis s)).2 ⟨EuclideanSpace.single 0 1, Real.exp s, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => by simpa using congrArg (fun w : Space3 => w 0) h
  · exact fun h => hs ((Real.exp_eq_one_iff s).1 h)
  · exact (by linarith [Real.exp_pos s] : Real.exp s ≠ -1)
  · exact (saddleForm_apply s _ _).trans (by simp [axis])
  · exact (flowDifferential_flow s _ _ _).trans (by ext i; fin_cases i <;> simp)

/-- For `s ≠ 0` no other set is a hyperbolic orbit, not even one that contains the axis. -/
theorem isHyperbolicOrbit_saddle_iff {s : ℝ} (hs : s ≠ 0) (C : Set SolidTube) :
    IsHyperbolicOrbit (saddleForm s) C ↔ C = range axis := by
  refine ⟨fun ⟨γ, T, _, hγ, hC, _⟩ => ?_, fun h => h ▸ isHyperbolicOrbit_axis hs⟩
  exact (reebOrbits_saddle hs).subset ⟨γ, T, hγ, hC⟩

/-- A closed orbit in an open subset is hyperbolic there exactly when it is in the manifold. -/
theorem isHyperbolicOrbit_opens_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    {U : TopologicalSpace.Opens M} {C : Set U} :
    IsHyperbolicOrbit (Reeb.formOn α U) C ↔ IsHyperbolicOrbit α (Subtype.val '' C) :=
  Reeb.isHyperbolicOrbit_opens_iff hα

/-- The thin tube, where the first transverse coordinate is less than one. -/
def thinTube : TopologicalSpace.Opens SolidTube :=
  ⟨{q | |q.1.1| < 1}, isOpen_lt (continuous_fst.fst.abs) continuous_const⟩

/-- Example: in the thin tube the axis is hyperbolic, though there is no Reeb flow. -/
theorem isHyperbolicOrbit_thinTube :
    (¬ ∃ φ, IsReebFlow (Reeb.formOn (saddleForm 1) thinTube) φ) ∧
      IsHyperbolicOrbit (Reeb.formOn (saddleForm 1) thinTube) (Subtype.val ⁻¹' range axis) := by
  have hα := isContactForm_saddleForm 1
  constructor
  · rintro ⟨φ, hφ⟩
    let p : thinTube := ⟨((1 / 2, 0), 0), by show |(1 / 2 : ℝ)| < 1; norm_num [abs_of_pos]⟩
    have h := Reeb.flow_trajectory hα (isReebFlow_flow 1)
      ((Reeb.isReebTrajectory_opens_iff hα.1).1 (hφ.2.2 p)) 1 0
    have h1 : |((φ (1 + 0) p : thinTube) : SolidTube).1.1| < 1 := (φ (1 + 0) p).2
    rw [← h, hφ.2.1] at h1
    have h2 : |Real.exp (1 * 1) * (1 / 2)| < 1 := h1
    rw [abs_of_pos (by positivity), one_mul] at h2
    linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  · refine (isHyperbolicOrbit_opens_iff hα.1).2 ?_
    rw [image_preimage_eq_of_subset]
    · exact isHyperbolicOrbit_axis one_ne_zero
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨axis t, by show |(0 : ℝ)| < 1; norm_num⟩, rfl⟩

/-- Non-example: in the thin tube, which the Reeb trajectories leave, the form is not nondegenerate,
though the axis is hyperbolic. -/
theorem not_isNondegenerateReeb_thinTube :
    ¬ IsNondegenerateReeb (Reeb.formOn (saddleForm 1) thinTube) := fun ⟨φ, hφ, _⟩ =>
  isHyperbolicOrbit_thinTube.1 ⟨φ, hφ⟩

/-- Non-example: a form without a Reeb vector at some point is not nondegenerate. -/
theorem not_isNondegenerateReeb_of_forall_not {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (x : M)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), ¬ IsReebVector α x v) : ¬ IsNondegenerateReeb α := by
  rintro ⟨φ, hφ, -⟩
  have key : ∀ y, y = x → ∀ v : EuclideanSpace ℝ (Fin 3), ¬ IsReebVector α y v := by
    rintro _ rfl
    exact h
  exact key _ (hφ.2.1 x) _ ((hφ.2.2 x).2 0)

/-- Non-example: for `s = 0` no orbit is hyperbolic. -/
theorem not_isHyperbolicOrbit_flat (C : Set SolidTube) :
    ¬ IsHyperbolicOrbit (saddleForm 0) C := by
  intro hC
  obtain ⟨γ, T, -, hγ, rfl, -⟩ := id hC
  obtain ⟨v, r, hv, hr1, -, -, h⟩ := (isHyperbolicOrbit_range_iff (isContactForm_saddleForm 0)
    (isReebFlow_flow 0) hγ).1 hC
  have h' : v = r • v := by
    refine Eq.trans ?_ h
    rw [flowDifferential_flow]
    ext i
    fin_cases i <;> simp
  refine hv ((smul_eq_zero.1 (show (r - 1) • v = 0 by rw [sub_smul, one_smul, ← h', sub_self]))
    |>.resolve_left (sub_ne_zero.2 hr1))

/-- The flow of the half-twisted saddle form is its Reeb flow. -/
theorem isReebFlow_negative : IsReebFlow NegativeTube.negativeForm NegativeTube.flow := by
  refine ⟨NegativeTube.contMDiff_flow, NegativeTube.flow_zero, fun q => ?_⟩
  obtain ⟨p, rfl⟩ := SolidTube.proj_surjective q
  refine ⟨fun t => (NegativeTube.hasMFDerivAt_flow p t).mdifferentiableAt, fun t => ?_⟩
  rw [(NegativeTube.hasMFDerivAt_flow p t).mfderiv]
  have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (NegativeTube.reebVector
      (NegativeTube.upstairsFlow t p))) (1 : ℝ) =
        NegativeTube.reebVector (NegativeTube.upstairsFlow t p) := one_smul ℝ _
  refine e.symm ▸ ?_
  show IsReebVector NegativeTube.negativeForm (NegativeTube.flow t (SolidTube.proj p)) _
  rw [NegativeTube.flow_proj]
  exact NegativeTube.reebVector_spec _

/-- Example: the axis of the half-twisted saddle form is hyperbolic, with negative multipliers. -/
theorem isHyperbolicOrbit_axis_negative :
    IsHyperbolicOrbit NegativeTube.negativeForm (range axis) := by
  have e : axis = fun t => NegativeTube.flow t (SolidTube.proj 0) :=
    funext fun t => (NegativeTube.flow_axis t).symm
  refine (isHyperbolicOrbit_range_iff NegativeTube.isContactForm_negativeForm isReebFlow_negative
    ⟨one_pos, e ▸ isReebFlow_negative.2.2 _, axis_periodic, axis_injOn⟩).2
    ⟨EuclideanSpace.single 0 1, -Real.exp 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => by simpa using congrArg (fun w : Space3 => w 0) h
  · linarith [Real.exp_pos 1]
  · exact fun h => one_ne_zero ((Real.exp_eq_one_iff _).1 (neg_inj.1 h))
  · rw [show axis 0 = SolidTube.proj 0 from rfl]
    refine (NegativeTube.negativeForm_apply 0 _).trans ?_
    simp
  · rw [show axis 0 = SolidTube.proj 0 from rfl]
    exact NegativeTube.mfderiv_flow_axis

/-- The turning flow is a Reeb flow of the twist form. -/
theorem isReebFlow_twist (c : ℝ) :
    IsReebFlow (TwistTube.twistForm c) (TwistTube.flow c) := by
  refine ⟨TwistTube.contMDiff_flow c, fun q => ?_, fun q =>
    ⟨fun t => (TwistTube.hasMFDerivAt_flow c q t).mdifferentiableAt, fun t => ?_⟩⟩
  · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [TwistTube.flow]
  · rw [(TwistTube.hasMFDerivAt_flow c q t).mfderiv]
    have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (TwistTube.reebVector c (TwistTube.flow c t q))) (1 : ℝ) =
        TwistTube.reebVector c (TwistTube.flow c t q) := one_smul ℝ _
    exact e.symm ▸ TwistTube.reebVector_spec c (TwistTube.flow c t q)

/-- The axis, traversed once in time one, is a closed orbit of a twist form too. -/
theorem isReebOrbit_axis_twist (c : ℝ) : IsReebOrbit (TwistTube.twistForm c) axis 1 := by
  refine ⟨one_pos, ?_, axis_periodic, axis_injOn⟩
  rw [show axis = fun t => TwistTube.flow c t ((0, 0), 0) by
    funext t
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [axis, TwistTube.flow]]
  exact (isReebFlow_twist c).2.2 _

/-- The Reeb flow of a twist form is the turning flow. -/
theorem isReebFlow_twist_iff (c : ℝ) (φ : ℝ → SolidTube → SolidTube) :
    IsReebFlow (TwistTube.twistForm c) φ ↔ φ = TwistTube.flow c :=
  ⟨fun h => Reeb.flow_unique (TwistTube.isContactForm_twistForm c) h (isReebFlow_twist c),
    fun h => h ▸ isReebFlow_twist c⟩

/-- A turn of the plane that is not the identity fixes no point but the centre. -/
theorem eq_zero_of_turn {θ a b : ℝ} (hθ : Real.cos θ ≠ 1)
    (h0 : Real.cos θ * a + Real.sin θ * b = a) (h1 : -Real.sin θ * a + Real.cos θ * b = b) :
    a = 0 ∧ b = 0 := by
  have h : (2 - 2 * Real.cos θ) * (a * a + b * b) = 0 := by
    linear_combination (-2 * a) * h0 - 2 * b * h1
  have hs : a * a + b * b = 0 := by
    refine (mul_eq_zero.1 h).resolve_left fun e => hθ ?_
    linarith
  exact ⟨mul_self_eq_zero.1 (by nlinarith), mul_self_eq_zero.1 (by nlinarith)⟩

/-- No non-zero whole number has cosine one. -/
theorem cos_intCast_ne_one {n : ℤ} (hn : n ≠ 0) : Real.cos n ≠ 1 := fun h => by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
  by_cases hk0 : k = 0
  · exact hn (by exact_mod_cast (show (n : ℝ) = 0 by simpa [hk0] using hk.symm))
  · refine irrational_pi ⟨(n : ℚ) / (2 * k), ?_⟩
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    push_cast
    field_simp
    linarith

/-- Example: for `c = 1` the form is nondegenerate, its axis being an elliptic orbit. -/
theorem isNondegenerateReeb_twist_one : IsNondegenerateReeb (TwistTube.twistForm 1) := by
  refine ⟨TwistTube.flow 1, isReebFlow_twist 1, fun q T hT hq v hv hfix => ?_⟩
  have h2 : q.2 + (T : UnitAddCircle) = q.2 := congrArg (fun r : SolidTube => r.2) hq
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (add_eq_left.1 h2)
  obtain rfl : T = n := by simpa using hn.symm
  have hc : Real.cos (1 * (n : ℝ)) ≠ 1 := by
    rw [one_mul]
    exact cos_intCast_ne_one fun e => hT (by simp [e])
  obtain ⟨hx, hy⟩ := eq_zero_of_turn hc (congrArg (fun r : SolidTube => r.1.1) hq)
    (congrArg (fun r : SolidTube => r.1.2) hq)
  have e := (TwistTube.mfderiv_flow 1 (n : ℝ) q v).symm.trans hfix
  obtain ⟨ha, hb⟩ := eq_zero_of_turn hc (congrArg (fun w : Space3 => w 0) e)
    (congrArg (fun w : Space3 => w 1) e)
  rw [TwistTube.twistForm_apply, hx, hy] at hv
  ext i
  fin_cases i
  · exact ha
  · exact hb
  · simpa using hv

/-- Non-example: the elliptic axis is not hyperbolic, though it is nondegenerate. -/
theorem not_isHyperbolicOrbit_elliptic :
    ¬ IsHyperbolicOrbit (TwistTube.twistForm 1) (range axis) := by
  intro hC
  obtain ⟨v, r, hv, -, -, hker, h⟩ := (isHyperbolicOrbit_range_iff
    (TwistTube.isContactForm_twistForm 1) (isReebFlow_twist 1) (isReebOrbit_axis_twist 1)).1 hC
  have e := (TwistTube.mfderiv_flow 1 1 (axis 0) v).symm.trans h
  have e0 : Real.cos 1 * v 0 + Real.sin 1 * v 1 = r * v 0 := by
    simpa using congrArg (fun w : Space3 => w 0) e
  have e1 : -Real.sin 1 * v 0 + Real.cos 1 * v 1 = r * v 1 := by
    simpa using congrArg (fun w : Space3 => w 1) e
  have hs : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'
  have hv01 : v 0 * v 0 + v 1 * v 1 = 0 := by
    refine (mul_eq_zero.1 (show Real.sin 1 * (v 0 * v 0 + v 1 * v 1) = 0 from ?_)).resolve_left hs
    linear_combination v 1 * e0 - v 0 * e1
  rw [TwistTube.twistForm_apply] at hker
  refine hv ?_
  ext i
  fin_cases i
  · exact (mul_self_add_mul_self_eq_zero.1 hv01).1
  · exact (mul_self_add_mul_self_eq_zero.1 hv01).2
  · simpa [axis] using hker

/-- For `c = π` the axis is nondegenerate at its period: the return map is minus one. -/
theorem eq_zero_of_halfTurn_fixed (v : Space3)
    (hv : TwistTube.twistForm Real.pi (axis 0) (fun _ => v) = 0)
    (h : flowDifferential (TwistTube.flow Real.pi) 1 (axis 0) v = v) : v = 0 := by
  have e := (TwistTube.mfderiv_flow Real.pi 1 (axis 0) v).symm.trans h
  obtain ⟨ha, hb⟩ := eq_zero_of_turn (θ := Real.pi * 1) (by rw [mul_one, Real.cos_pi]; norm_num)
    (congrArg (fun w : Space3 => w 0) e) (congrArg (fun w : Space3 => w 1) e)
  rw [TwistTube.twistForm_apply] at hv
  ext i
  fin_cases i
  · exact ha
  · exact hb
  · simpa [axis] using hv

/-- Non-example: for `c = π` the return map of the axis is minus one, which is a real multiple of
the identity but not hyperbolic. -/
theorem not_isHyperbolicOrbit_halfTurn :
    ¬ IsHyperbolicOrbit (TwistTube.twistForm Real.pi) (range axis) := by
  intro hC
  obtain ⟨v, r, hv, -, hr, hker, h⟩ := (isHyperbolicOrbit_range_iff
    (TwistTube.isContactForm_twistForm Real.pi) (isReebFlow_twist Real.pi)
    (isReebOrbit_axis_twist Real.pi)).1 hC
  have e := (TwistTube.mfderiv_flow Real.pi 1 (axis 0) v).symm.trans h
  have e0 : -v 0 = r * v 0 := by simpa using congrArg (fun w : Space3 => w 0) e
  have e1 : -v 1 = r * v 1 := by simpa using congrArg (fun w : Space3 => w 1) e
  have hr' : r + 1 ≠ 0 := fun h' => hr (by linarith)
  rw [TwistTube.twistForm_apply] at hker
  refine hv ?_
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 (show (r + 1) * v 0 = 0 by linarith)).resolve_left hr'
  · exact (mul_eq_zero.1 (show (r + 1) * v 1 = 0 by linarith)).resolve_left hr'
  · simpa [axis] using hker

/-- Non-example: for `c = π` the double cover of the axis is degenerate, so the form is, though
the axis itself has no fixed vector at its period. -/
theorem not_isNondegenerateReeb_halfTurn :
    ¬ IsNondegenerateReeb (TwistTube.twistForm Real.pi) := by
  rintro ⟨φ, hφ, h⟩
  obtain rfl := (isReebFlow_twist_iff _ φ).1 hφ
  have hc : Real.cos (Real.pi * 2) = 1 := by rw [mul_comm]; exact Real.cos_two_pi
  have hs : Real.sin (Real.pi * 2) = 0 := by rw [mul_comm]; exact Real.sin_two_pi
  have := h (axis 0) 2 two_ne_zero
    (Prod.ext (Prod.ext (by simp [axis, TwistTube.flow]) (by simp [axis, TwistTube.flow]))
      (by
        show ((0 : ℝ) : UnitAddCircle) + ((2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
        rw [add_eq_left]
        exact (AddCircle.coe_eq_zero_iff _).2 ⟨2, by simp⟩))
    (EuclideanSpace.single 0 1)
    ((TwistTube.twistForm_apply _ _ _).trans (by simp [axis]))
    ((TwistTube.mfderiv_flow _ _ _ _).trans (by
      ext i
      fin_cases i <;> simp [hc, hs]))
  simpa using congrArg (fun w : Space3 => w 0) this

open Classical in
/-- For `s ≠ 0` the axis may be taken once and not twice. -/
theorem isAdmissibleOrbitSet_axis_iff {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    IsAdmissibleOrbitSet (saddleForm s) (Finsupp.single (range axis) k) ↔ k ≤ 1 := by
  constructor
  · exact fun h => by simpa using h.2 _ (isHyperbolicOrbit_axis hs)
  · intro hk
    refine ⟨fun C hC => ?_, fun C _ => ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hC)]
      exact ⟨axis, 1, isReebOrbit_axis s, rfl⟩
    · rw [Finsupp.single_apply]; split_ifs <;> omega

/-- So the admissible orbit sets are the empty one and the axis taken once. -/
theorem isAdmissibleOrbitSet_saddle_iff {s : ℝ} (hs : s ≠ 0) (m : Set SolidTube →₀ ℕ) :
    IsAdmissibleOrbitSet (saddleForm s) m ↔ ∃ k ≤ 1, m = Finsupp.single (range axis) k := by
  refine ⟨fun h => ?_, fun ⟨k, hk, h⟩ => h ▸ (isAdmissibleOrbitSet_axis_iff hs k).2 hk⟩
  obtain ⟨k, rfl⟩ := (isOrbitSet_saddle_iff hs m).1 h.1
  exact ⟨k, (isAdmissibleOrbitSet_axis_iff hs k).1 h, rfl⟩

/-- For `s = 0` the axis may be taken with any multiplicity. -/
theorem isAdmissibleOrbitSet_axis_flat (k : ℕ) :
    IsAdmissibleOrbitSet (saddleForm 0) (Finsupp.single (range axis) k) :=
  ⟨fun C hC => by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hC)]
    exact ⟨axis, 1, isReebOrbit_axis 0, rfl⟩,
    fun C hC => absurd hC (not_isHyperbolicOrbit_flat C)⟩

/-- An elliptic orbit of a nondegenerate form may be taken with any multiplicity. -/
theorem isAdmissibleOrbitSet_elliptic (k : ℕ) :
    IsAdmissibleOrbitSet (TwistTube.twistForm 1) (Finsupp.single (range axis) k) := by
  classical
  refine ⟨fun C hC => ?_, fun C hC => ?_⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hC)]
    exact ⟨axis, 1, isReebOrbit_axis_twist 1, rfl⟩
  · rw [Finsupp.single_eq_of_ne (a := range axis) fun h => not_isHyperbolicOrbit_elliptic (h ▸ hC)]
    exact zero_le_one

/-- The empty orbit set is admissible, and a point is no orbit. -/
theorem isOrbitSet_examples {s : ℝ} (hs : s ≠ 0) :
    IsAdmissibleOrbitSet (saddleForm s) 0 ∧
      ¬ IsOrbitSet (saddleForm s) (Finsupp.single {((1, 1), 0)} 1) := by
  refine ⟨⟨fun C hC => by simp at hC, fun C _ => by simp⟩, fun h => ?_⟩
  have hmem := h {((1, 1), 0)} (by simp)
  rw [reebOrbits_saddle hs] at hmem
  have hmem' : ((1, 1), (0 : UnitAddCircle)) ∈ range axis := by
    rw [← Set.mem_singleton_iff.1 hmem]
    exact rfl
  obtain ⟨t, ht⟩ := hmem'
  exact zero_ne_one (congrArg (fun r : SolidTube => r.1.1) ht)

/-- The height as a map to the unit circle. -/
noncomputable def height : C(SolidTube, Circle) :=
  (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ : C(UnitAddCircle, Circle)).comp
    ⟨fun q : SolidTube => q.2, continuous_snd⟩

/-- Whatever class `w` the height has as a map to the circle, the axis taken `k` times has the
value `k` on it: the orbit is traversed along the Reeb vector, not against it. -/
theorem hasOrbitSetClass_axis_winding {s : ℝ} (hs : s ≠ 0)
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q => (height q : ℂ)) w) (k : ℕ) {Γ}
    (h : HasOrbitSetClass (saddleForm s) (Finsupp.single (range axis) k) Γ) : w Γ = k := by
  obtain ⟨f, hf, hsum⟩ := h
  by_cases hk : k = 0
  · subst hk
    rw [← hsum, Finsupp.single_zero, Finsupp.sum_zero_index, map_zero]
    rfl
  have hC := hf (range axis) (by simp [Finsupp.support_single, hk])
  obtain ⟨γ, T, σ, hγ, -, hσ, hh⟩ := hC
  obtain ⟨rfl, c, rfl⟩ := eq_axis_of_isReebOrbit hs hγ
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun x => c + (x : Fin 2 → ℝ) 1, continuous_const.add
      ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hloop : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) := by
    rw [hσ, hσ]
    exact Prod.ext rfl (by simp [axis])
  have h1 := hw.2.2 σ θ hloop fun x => by
    show ((AddCircle.toCircle (σ x).2 : Circle) : ℂ) = _
    rw [hσ]
    show ((AddCircle.toCircle ((c + 1 * (x : Fin 2 → ℝ) 1 : ℝ) : UnitAddCircle) : Circle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    simp [θ]
  rw [hh] at h1
  have h2 : w (f (range axis)) = 1 := by
    have : ((w (f (range axis)) : ℤ) : ℝ) = 1 := h1.trans (by simp [θ])
    exact_mod_cast this
  rw [← hsum, Finsupp.sum_single_index (h := fun C n => n • f C) (zero_nsmul _), map_nsmul, h2]
  simp

/-- The class of the axis taken `k` times winds `k` times round the circle: it is zero only for
`k = 0`, and two multiplicities have two classes. -/
theorem hasOrbitSetClass_axis {s : ℝ} (hs : s ≠ 0) :
    ∃ w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ,
      ∀ (k : ℕ) Γ, HasOrbitSetClass (saddleForm s) (Finsupp.single (range axis) k) Γ →
        w Γ = k := by
  obtain ⟨e, he⟩ := AlgebraicTopology.exists_addEquiv_isWindingHom_circle
  exact ⟨_, fun k _ h => hasOrbitSetClass_axis_winding hs (he.comp_continuousMap height) k h⟩

/-- The least period and the homology class of a closed orbit do not depend on the
parametrisation: an orbit set has at most one class. -/
theorem hasOrbitSetClass_unique {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {m : Set M →₀ ℕ}
    {Γ Γ' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (h : HasOrbitSetClass α m Γ) (h' : HasOrbitSetClass α m Γ') : Γ = Γ' := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := h'
  refine Finsupp.sum_congr fun C hC => congrArg (m C • ·) ?_
  obtain ⟨γ, T, σ, hγ, hr, hσ, hh⟩ := hf C hC
  obtain ⟨δ, S, τ, hδ, hr', hτ, hk⟩ := hg C hC
  obtain ⟨c, hc⟩ : δ 0 ∈ range γ := hr.symm ▸ hr' ▸ mem_range_self 0
  have hc' : δ = fun t => γ (t + c) := by
    refine Reeb.trajectory_eq hα hφ hδ.2.1 ?_ (t₀ := 0) (by simpa using hc.symm)
    have := hφ.2.2 (γ c)
    rw [show (fun t => φ t (γ c)) = fun t => γ (t + c) from ?_] at this
    · exact this
    · have e : (fun t => φ (t - c) (γ c)) = γ := by
        refine Reeb.trajectory_eq hα hφ ?_ hγ.2.1 (t₀ := c) (by simp [hφ.2.1])
        refine ⟨fun t => MDifferentiableAt.comp (g := fun r => φ r (γ c))
          (f := fun r : ℝ => r - c) t (this.1 (t - c))
          ((differentiableAt_id.sub_const c).mdifferentiableAt), fun t => ?_⟩
        · have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r - c) t
              (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id t).sub_const c).hasMFDerivAt
          rw [show (fun r => φ (r - c) (γ c)) = (fun r => φ r (γ c)) ∘ fun r : ℝ => r - c from rfl,
            (HasMFDerivAt.comp (g := fun r => φ r (γ c)) (f := fun r : ℝ => r - c) t
              (this.1 (t - c)).hasMFDerivAt hd).mfderiv]
          exact this.2 (t - c)
      funext t
      simpa using congrFun e (t + c)
  have hTS : S = T := by
    have h1 : ∀ {γ : ℝ → M} {T S : ℝ}, IsReebOrbit α γ T → 0 < S → Function.Periodic γ S →
        T ≤ S := fun {γ T S} hγ hS hp => by
      by_contra hlt
      exact hS.ne (hγ.2.2.2 ⟨le_rfl, hγ.1⟩ ⟨hS.le, not_le.1 hlt⟩
        (by rw [← hp 0, zero_add]))
    refine le_antisymm (h1 hδ hγ.1 ?_) (h1 hγ hδ.1 ?_)
    · rw [hc']; intro t; show γ (t + T + c) = γ (t + c)
      rw [add_right_comm]; exact hγ.2.2.1 _
    · intro t
      have e := hδ.2.2.1 (t - c)
      rw [hc'] at e
      simpa [sub_add_eq_add_sub, add_sub_cancel_right] using e
  subst hTS
  have hcont : Continuous γ := hγ.2.1.1.continuous
  let L : C(AddCircle S, M) :=
    ⟨hγ.2.2.1.lift, continuous_quot_lift _ hcont⟩
  let R : C(AddCircle S, AddCircle S) := ⟨fun z => z + (c : AddCircle S), by fun_prop⟩
  let ι : C(stdSimplex ℝ (Fin 2), AddCircle S) :=
    ⟨fun x => ((S * (x : Fin 2 → ℝ) 1 : ℝ) : AddCircle S), (AddCircle.continuous_mk' _).comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  have hR : R.Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p => p.2 + (((1 - (p.1 : ℝ)) * c : ℝ) : AddCircle S)
       continuous_toFun := continuous_snd.add ((AddCircle.continuous_mk' _).comp
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           continuous_const))
       map_zero_left := fun z => by simp [R]
       map_one_left := fun z => by simp }⟩
  have e1 : σ = L.comp ι := ContinuousMap.ext fun x => (hσ x).trans rfl
  have e2 : τ = (L.comp R).comp ι := ContinuousMap.ext fun x => by
    rw [hτ, hc']; rfl
  have hι : AlgebraicTopology.IsCycle ℤ (AlgebraicTopology.singularChainComplexB ℤ (AddCircle S)) 1
      (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 ι) :=
    AlgebraicTopology.isCycle_ofSimplex_one ℤ _ (by
      show ((S * _ : ℝ) : AddCircle S) = ((S * _ : ℝ) : AddCircle S)
      simp)
  rw [← hh, ← hk, e1, e2]
  exact (AlgebraicTopology.cycleClass_ofSimplex_comp_eq_of_homotopic ℤ
    (((ContinuousMap.Homotopic.refl L).comp hR).trans (by rw [ContinuousMap.comp_id])) 1 ι hι).symm

/-- The classes exist. -/
theorem exists_hasOrbitSetClass_axis (s : ℝ) (k : ℕ) :
    ∃ Γ, HasOrbitSetClass (saddleForm s) (Finsupp.single (range axis) k) Γ := by
  refine ⟨_, fun _ => AlgebraicTopology.cycleClass ℤ
    (AlgebraicTopology.singularChainComplexB ℤ SolidTube) 1
    (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1
      ⟨fun x => axis (1 * (x : Fin 2 → ℝ) 1), ?_⟩), fun C hC => ?_, rfl⟩
  · exact Continuous.prodMk continuous_const ((AddCircle.continuous_mk' _).comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hC)]
    exact ⟨axis, 1, _, isReebOrbit_axis s, rfl, fun x => rfl, rfl⟩

/-- Every orbit set has a class. -/
theorem exists_hasOrbitSetClass {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {m : Set M →₀ ℕ} (hm : IsOrbitSet α m) :
    ∃ Γ, HasOrbitSetClass α m Γ :=
  Manifold3.exists_hasOrbitSetClass hm

/-- The whole tube, which is no closed orbit but contains one, has no class. -/
theorem not_hasOrbitSetClass_univ {s : ℝ} (hs : s ≠ 0) (Γ) :
    ¬ HasOrbitSetClass (saddleForm s) (Finsupp.single univ 1 : Set SolidTube →₀ ℕ) Γ := by
  rintro ⟨f, hf, -⟩
  obtain ⟨γ, T, -, hγ, hC, -⟩ := hf univ (by simp)
  have h : univ ∈ reebOrbits (saddleForm s) := ⟨γ, T, hγ, hC⟩
  rw [reebOrbits_saddle hs] at h
  obtain ⟨t, ht⟩ := (mem_singleton_iff.1 h).subset (mem_univ ((1, 1), 0))
  exact zero_ne_one (congrArg (fun r : SolidTube => r.1.1) ht)

/-- A vertical circle off the axis is closed and the form is one on it, but for `s ≠ 0` it is no
Reeb orbit, so it has no class. -/
theorem not_hasOrbitSetClass_circle {s : ℝ} (hs : s ≠ 0) (Γ) :
    ¬ HasOrbitSetClass (saddleForm s) (Finsupp.single ({(1, 0)} ×ˢ univ) 1 : Set SolidTube →₀ ℕ)
      Γ := by
  rintro ⟨f, hf, -⟩
  obtain ⟨γ, T, -, hγ, hC, -⟩ := hf _ ((Finsupp.mem_support_single _ _ _).2 ⟨rfl, one_ne_zero⟩)
  have h : ({(1, 0)} ×ˢ univ : Set SolidTube) ∈ reebOrbits (saddleForm s) := ⟨γ, T, hγ, hC⟩
  rw [reebOrbits_saddle hs] at h
  obtain ⟨t, ht⟩ := (mem_singleton_iff.1 h).subset (show ((1, 0), 0) ∈ _ from ⟨rfl, trivial⟩)
  exact zero_ne_one (congrArg (fun r : SolidTube => r.1.1) ht)

/-- The class of two orbit sets without a common orbit is the sum of their classes. -/
theorem hasOrbitSetClass_add {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {m m' : Set M →₀ ℕ} {Γ Γ'}
    (h : HasOrbitSetClass α m Γ) (h' : HasOrbitSetClass α m' Γ')
    (hd : Disjoint m.support m'.support) : HasOrbitSetClass α (m + m') (Γ + Γ') :=
  h.add h' hd

/-- The class of an orbit set does not depend on the scale of the form, which changes only the time
in which the orbits are run through. -/
theorem hasOrbitSetClass_smul {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) {m : Set M →₀ ℕ}
    {Γ} : HasOrbitSetClass (fun x => c • α x) m Γ ↔ HasOrbitSetClass α m Γ :=
  hasOrbitSetClass_smul_iff hc

/-- Natural multiplicities, as an orbit set has, may be taken as integers. -/
theorem hasOrbitSetClass_natCast {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {m : Set M →₀ ℕ} {Γ} :
    HasOrbitSetClass α (m.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) Γ ↔ HasOrbitSetClass α m Γ :=
  hasOrbitSetClass_natCast_iff

/-- The class of closed orbits of a saddle form with integral multiplicities winds round the circle
as many times as the orbits have multiplicities in all; with a negative total it winds backwards. -/
theorem hasOrbitSetClass_winding_int (s : ℝ)
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q => (height q : ℂ)) w) {m : Set SolidTube →₀ ℤ} {Γ}
    (h : HasOrbitSetClass (saddleForm s) m Γ) : w Γ = m.sum fun _ k => k :=
  winding_of_hasOrbitSetClass s hw h

/-- The class of an orbit set of a saddle form winds round the circle as many times as the orbits
have multiplicities in all. -/
theorem hasOrbitSetClass_winding (s : ℝ)
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q => (height q : ℂ)) w) {m : Set SolidTube →₀ ℕ} {Γ}
    (h : HasOrbitSetClass (saddleForm s) m Γ) : w Γ = m.sum fun _ k => (k : ℤ) :=
  (hasOrbitSetClass_winding_int s hw (hasOrbitSetClass_natCast.2 h)).trans
    (Finsupp.sum_mapRange_index fun _ => rfl)

/-- A multiple of a saddle form, whose orbits have another period, gives the same winding number. -/
theorem hasOrbitSetClass_smul_winding (s : ℝ) {c : ℝ} (hc : 0 < c)
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q => (height q : ℂ)) w) {m : Set SolidTube →₀ ℕ} {Γ}
    (h : HasOrbitSetClass (fun q => c • saddleForm s q) m Γ) : w Γ = m.sum fun _ k => (k : ℤ) :=
  hasOrbitSetClass_winding s hw ((hasOrbitSetClass_smul hc).1 h)

/-- **Example.** Two vertical circles, taken twice and three times, have a class, and it winds five
times round the circle. -/
theorem exists_hasOrbitSetClass_two_circles
    {w : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of SolidTube)) →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q => (height q : ℂ)) w) :
    ∃ Γ, HasOrbitSetClass (saddleForm 0) (Finsupp.single ({(0, 0)} ×ˢ univ) 2 +
      Finsupp.single ({(1, 0)} ×ˢ univ) 3 : Set SolidTube →₀ ℕ) Γ ∧ w Γ = 5 := by
  classical
  obtain ⟨Γ, h⟩ := exists_hasOrbitSetClass isOrbitSet_two_circles
  refine ⟨Γ, h, (hasOrbitSetClass_winding 0 hw h).trans ?_⟩
  refine (Finsupp.sum_add_index' (fun _ => Nat.cast_zero) fun _ => Nat.cast_add).trans ?_
  exact congrArg₂ (· + ·) (Finsupp.sum_single_index Nat.cast_zero)
    (Finsupp.sum_single_index Nat.cast_zero)

/-! ### Stable Hamiltonian structures -/

/-- For `η = dα` the closed orbits of the pair `(α, η)` are the closed Reeb orbits of `α`. -/
theorem isKernelOrbit_extDeriv_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {γ : ℝ → M} {T : ℝ} :
    IsKernelOrbit α (Manifold.extDeriv (𝓡 3) α) γ T ↔ IsReebOrbit α γ T :=
  Iff.rfl

/-- **The class is unique** on a Hausdorff manifold: it depends neither on the parametrisations of
the orbits nor on the two-form. -/
theorem hasOrbitSetClass_eq {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {η η' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} {m : Set M →₀ ℤ} {Γ Γ'}
    (h : HasOrbitSetClass α m Γ η) (h' : HasOrbitSetClass α m Γ' η') : Γ = Γ' :=
  h.unique h'

/-- In a stable Hamiltonian structure `(α, η)`, where `dα` is at each point a multiple of `η`, the
closed integral curves are Reeb orbits of `α`, with the same class. -/
theorem hasOrbitSetClass_of_stable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x, ∃ c : ℝ, Manifold.extDeriv (𝓡 3) α x = c • η x) {m : Set M →₀ ℤ} {Γ}
    (h : HasOrbitSetClass α m Γ η) : HasOrbitSetClass α m Γ := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f, fun C hC => ?_, hs⟩
  obtain ⟨γ, T, σ, ⟨hT, ⟨hd, hv⟩, hp⟩, h⟩ := hf C hC
  refine ⟨γ, T, σ, ⟨hT, ⟨hd, fun t => ⟨(hv t).1, fun w => ?_⟩⟩, hp⟩, h⟩
  obtain ⟨c, hc⟩ := hη (γ t)
  rw [hc]
  exact (congrArg (c • ·) ((hv t).2 w)).trans (smul_zero c)

open StableTorus Manifold EmbeddedContact.TorusForm in
/-- **Example.** On the three-torus `dz` and `dx ∧ dy` are closed, `dx ∧ dy` is not exact, and the
closed integral curves of this stable Hamiltonian structure are the vertical circles. -/
theorem isKernelOrbit_torus :
    Manifold.extDeriv (𝓡 3) heightForm = 0 ∧ Manifold.extDeriv (𝓡 3) areaForm = 0 ∧
      (∀ β, IsSmoothForm (𝓡 3) β → Manifold.extDeriv (𝓡 3) β ≠ areaForm) ∧
      ∀ (γ : ℝ → T3) (T : ℝ), IsKernelOrbit heightForm areaForm γ T ↔
        T = 1 ∧ ∃ p, γ = fun t => FlatTorus.proj (p + t • up) :=
  ⟨extDeriv_const _, extDeriv_const _, fun _ => extDeriv_ne_areaForm, fun _ _ => isKernelOrbit_iff⟩

open StableTorus Manifold EmbeddedContact.TorusForm in
/-- Vertical circles of the torus with integral multiplicities have a class, and it turns in the
third direction as many times as the circles have multiplicities in all. -/
theorem exists_hasOrbitSetClass_torus {w : TorusH1 →+ ℤ}
    (hw : AlgebraicTopology.IsWindingHom (fun q : T3 => (EmbeddedContact.TorusForm.height q : ℂ)) w)
    {m : Set T3 →₀ ℤ}
    (hm : ∀ C ∈ m.support, ∃ p, C = range fun t : ℝ => FlatTorus.proj (p + t • up)) :
    ∃ Γ, HasOrbitSetClass heightForm m Γ areaForm ∧ w Γ = m.sum fun _ k => k := by
  obtain ⟨Γ, h⟩ := Manifold3.exists_hasOrbitSetClass (α := heightForm) (η := areaForm) (m := m)
    fun C hC => (hm C hC).elim fun p hp => ⟨_, 1, isKernelOrbit_iff.2 ⟨rfl, p, rfl⟩, hp.symm⟩
  exact ⟨Γ, h, StableTorus.winding_of_hasOrbitSetClass hw h⟩

open StableTorus in
/-- A slanted closed line of the torus, on which `dz` is one, has a class as a Reeb orbit of the
closed form `dz`, but none for the pair `dz`, `dx ∧ dy`, whose vector field is vertical. -/
theorem hasOrbitSetClass_slantedLine :
    (∃ Γ, HasOrbitSetClass heightForm (Finsupp.single (range slantedLine) (1 : ℤ)) Γ) ∧
      ∀ Γ, ¬ HasOrbitSetClass heightForm (Finsupp.single (range slantedLine) (1 : ℤ)) Γ
        areaForm := by
  refine ⟨Manifold3.exists_hasOrbitSetClass fun C hC => ⟨_, 1, isReebOrbit_slantedLine, ?_⟩, ?_⟩
  · exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hC)).symm
  · rintro Γ ⟨f, hf, -⟩
    obtain ⟨γ, T, -, hγ, hC, -⟩ := hf _ ((Finsupp.mem_support_single _ _ _).2 ⟨rfl, one_ne_zero⟩)
    exact range_ne_range_slantedLine hγ hC

end ReebOrbitSanity

end Manifold3
