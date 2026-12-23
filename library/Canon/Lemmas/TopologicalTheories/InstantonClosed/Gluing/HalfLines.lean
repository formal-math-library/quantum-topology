/-
The ends of a moduli space of solutions of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ReducibleSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndsSeparate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Breaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The system of half-lines at the broken solutions

Broken solutions with the same classes at all times are equal, as the representatives of
irreducible classes have the stabiliser `±1` and solutions agree when they do at one time.  So
half-lines with the classes of their pieces are disjoint far out and leave the compact sets, and
with the pieces of every broken limit among the counted ones they contain, far out, every sequence
near a broken solution with a moving trajectory.

* `FarTopology.InstantonClosed.solution_eq_of_point_eq`,
  `FarTopology.InstantonClosed.trajectory_orbit_eq_of_point_eq`: pieces from their classes.
* `FarTopology.InstantonClosed.exists_mem_brokenBefore`,
  `FarTopology.InstantonClosed.exists_mem_brokenAfter`: pieces of index one and zero are counted.
* `FarTopology.InstantonClosed.exists_halfLines`: the ends of the moduli space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (d : OrientationData P π) (d' : OrientationData P' π')

/-- The times of a point of the moduli space are connections. -/
theorem isConnection_pathForm_of_mem {a : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} (F : C(ℝ × M, Fin 3 → ℍ[ℝ]))
    (hF : F ∈ moduliSpace H d d' a c) (t : ℝ) : IsConnection (pathForm F t) := by
  obtain ⟨B, g, -, hB, hFB⟩ := hF
  rw [show pathForm F t = B t from funext fun i => funext fun x => hFB t x i]
  exact hB.1.1 t

omit [MeasurableSpace M] [BorelSpace M] in
/-- A point of the gauge space depends on the form alone. -/
theorem point_congr [CompactSpace M] {f : OrientedFrame o} {A B : Form M} (hA : IsConnection A)
    (hB : IsConnection B) (h : A = B) :
    GaugeSpace.point (e := f) A hA = GaugeSpace.point B hB := by
  subst h
  rfl

/-- Representatives which are gauge equivalent are of one class. -/
theorem eq_of_gaugeTransform_rep_eq {a b : IrreducibleCriticalClass P π} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (h : gaugeTransform e g (d.rep a) = d.rep b) : a = b := by
  obtain ⟨A, hA, rfl⟩ := (d.representative a).2
  obtain ⟨B, hB, rfl⟩ := (d.representative b).2
  refine Subtype.ext (Quot.sound ⟨g, hg, ?_⟩)
  rw [OrientationData.rep, ← hA, OrientationData.rep, ← hB] at h
  exact h.symm

/-- A gauge transformation that fixes a representative is a sign, so it fixes everything. -/
theorem gaugeTransform_eq_self_of_rep {a : IrreducibleCriticalClass P π} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (h : gaugeTransform e g (d.rep a) = d.rep a) (f : OrientedFrame o)
    (X : Form M) : gaugeTransform f g X = X := by
  funext i x
  rcases isIrreducible_rep d a g hg h with rfl | rfl <;>
    simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const,
      show (1 : M → ℍ[ℝ]) = fun _ => 1 from rfl, show (-fun _ : M => (1 : ℍ[ℝ])) = fun _ => -1 from
        rfl, inv_neg]

variable [CompactSpace M] [T2Space M]

/-- **Solutions from representatives with the same classes before the time zero are equal**, and
start in one class. -/
theorem solution_eq_of_point_eq {b b' : IrreducibleCriticalClass P π} {β β' : Form M}
    (hβ : IsConnection β) {A A' : ℝ → Form M} (hA : H.IsFlowLine (d.rep b) β A)
    (hA' : H.IsFlowLine (d.rep b') β' A')
    (h : GaugeSpace.point (e := e) (A 0) (hA.1 0) = GaugeSpace.point (A' 0) (hA'.1 0)) :
    b = b' ∧ A = A' := by
  obtain ⟨g, hg, hg0⟩ := exists_gauge_of_point_eq (hA.1 0) (hA'.1 0) h
  have h₁ := homotopy_isFlowLine_gaugeTransform H hg (isConnection_rep d b) hβ hA
  have heq : (fun t => gaugeTransform (H.frame t) g (A t)) = A' :=
    eq_of_homotopy_flow_of_eq H h₁.2.1 h₁.1
      (fun t => funext fun a => funext fun x => h₁.2.2.1 t a x) hA'.2.1 hA'.1
      (fun t => funext fun a => funext fun x => hA'.2.2.1 t a x) (c := 0)
      (by rw [H.frame_left 0 le_rfl]; exact hg0)
  rw [heq] at h₁
  have hend := (homotopy_ends_eq H h₁ hA').1
  obtain rfl := eq_of_gaugeTransform_rep_eq d hg hend
  exact ⟨rfl, by rw [← heq]; simp only [gaugeTransform_eq_self_of_rep d hg hend]⟩

/-- **Trajectories from one representative with translated classes have one orbit.** -/
theorem trajectory_orbit_eq_of_point_eq {a : IrreducibleCriticalClass P π} {β β' : Form M}
    (hβ : IsConnection β) (hβ' : IsConnection β') {A A' : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π (d.rep a) β A)
    (hA' : InstantonFloer.Closed.IsFlowLine P π (d.rep a) β' A') {c : ℝ}
    (h : GaugeSpace.point (e := e) (A 0) (hA.1 0) = GaugeSpace.point (A' c) (hA'.1 c)) :
    translationOrbit A = translationOrbit A' := by
  obtain ⟨g, hg, hg0⟩ := exists_gauge_of_point_eq (hA.1 0) (hA'.1 c) h
  have h₁ := isFlowLine_gaugeTransform hg (isConnection_rep d a) hβ hA
  have h₂ := isFlowLine_translate hA' (isConnection_rep d a) hβ' c
  have heq : (fun t => gaugeTransform e g (A t)) = fun t => A' (t + c) :=
    eq_of_isFlowLine_of_eq h₁ h₂ (c := 0) (by simpa using hg0)
  rw [heq] at h₁
  have hend := (ends_eq_of_isFlowLine h₁ h₂).1
  have hA'' : A = fun t => A' (t + c) := by
    rw [← heq]
    simp only [gaugeTransform_eq_self_of_rep d hg hend]
  refine Set.ext fun B => ⟨fun ⟨k, hk⟩ => ⟨k + c, ?_⟩, fun ⟨k, hk⟩ => ⟨k - c, ?_⟩⟩
  · rw [hk, hA'']
    simp [add_assoc]
  · rw [hk, hA'']
    simp [add_assoc]

omit [T2Space M] in
/-- The classes of a solution tend at `-∞` to that of its start. -/
theorem tendsto_point_atBot {α β : Form M} (hα : IsConnection α) {A : ℝ → Form M}
    (hA : H.IsFlowLine α β A) :
    Tendsto (fun t => GaugeSpace.point (e := e) (A t) (hA.1 t)) atBot
      (𝓝 (GaugeSpace.point α hα)) :=
  tendsto_point_of_isExpSmall hA.1 hα (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hA.2.2.2.1

omit [T2Space M] in
/-- Distinct classes have distinct points. -/
theorem point_rep_ne {a b : IrreducibleCriticalClass P π} (h : a ≠ b) :
    GaugeSpace.point (e := e) (d.rep a) (isConnection_rep d a) ≠
      GaugeSpace.point (d.rep b) (isConnection_rep d b) := fun heq => by
  obtain ⟨g, hg, hge⟩ := exists_gauge_of_point_eq _ _ heq
  exact h (eq_of_gaugeTransform_rep_eq d hg hge)

omit [T2Space M] in
/-- The classes of a solution tend at `+∞` to that of the representative of its end. -/
theorem tendsto_point_atTop {α : Form M} {b : Form M} (hb : IsConnection b) {k : M → ℍ[ℝ]}
    (hk : k ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : H.IsFlowLine α (gaugeTransform e' k b) A) :
    Tendsto (fun t => GaugeSpace.point (e := e') (A t) (hA.1 t)) atTop
      (𝓝 (GaugeSpace.point b hb)) := by
  rw [← GaugeSpace.point_gaugeTransform hb hk]
  exact tendsto_point_of_isExpSmall hA.1 _ (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
    (isExpSmall_frame e' hA.2.1 (isConnection_gaugeTransform e' hk hb) hA.2.2.2.2)

omit [T2Space M] in
/-- The classes of a trajectory tend at `-∞` to that of its start. -/
theorem tendsto_point_flowLine_atBot {α β : Form M} {A : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π α β A) (hα : IsConnection α) :
    Tendsto (fun t => GaugeSpace.point (e := e) (A t) (hA.1 t)) atBot
      (𝓝 (GaugeSpace.point α hα)) :=
  tendsto_point_of_isExpSmall hA.1 hα (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hA.2.2.2.1

omit [T2Space M] in
/-- The classes of a trajectory read backwards tend at `-∞` to that of its end. -/
theorem tendsto_point_flowLine_neg {α β : Form M} (hβ : IsConnection β) {k : M → ℍ[ℝ]}
    (hk : k ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π α (gaugeTransform e k β) A) :
    Tendsto (fun t => GaugeSpace.point (e := e) (A (-t)) (hA.1 (-t))) atBot
      (𝓝 (GaugeSpace.point β hβ)) := by
  rw [← GaugeSpace.point_gaugeTransform hβ hk]
  exact (tendsto_point_of_isExpSmall hA.1 _ (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
    hA.2.2.2.2).comp tendsto_neg_atBot_atTop

omit [T2Space M] in
/-- A trajectory to another class has another class than its start at some time. -/
theorem exists_point_ne {a b : IrreducibleCriticalClass P π} (hab : a ≠ b)
    {A : ℝ → Form M} {k : M → ℍ[ℝ]} (hA : (A, k) ∈ indexOneTrajectories d a b) :
    ∃ t, GaugeSpace.point (e := e) (A t) (hA.2.1.1 t) ≠
      GaugeSpace.point (d.rep a) (isConnection_rep d a) := by
  by_contra hcon
  push Not at hcon
  have h := (tendsto_point_flowLine_neg (isConnection_rep d b) hA.1 hA.2.1).congr fun t => hcon (-t)
  exact point_rep_ne d hab (tendsto_nhds_unique h tendsto_const_nhds).symm

omit [T2Space M] in
/-- A trajectory from another class has another class than its end at some time, also read
backwards. -/
theorem exists_point_neg_ne {b c : IrreducibleCriticalClass P π} (hbc : b ≠ c)
    {A : ℝ → Form M} {k : M → ℍ[ℝ]} (hA : (A, k) ∈ indexOneTrajectories d b c) :
    ∃ t, GaugeSpace.point (e := e) (A (-t)) (hA.2.1.1 (-t)) ≠
      GaugeSpace.point (d.rep c) (isConnection_rep d c) := by
  by_contra hcon
  push Not at hcon
  have h := (tendsto_point_flowLine_atBot hA.2.1 (isConnection_rep d b)).congr fun t =>
    (point_congr _ _ (by rw [neg_neg])).trans (hcon (-t))
  exact point_rep_ne d hbc (tendsto_nhds_unique h tendsto_const_nhds)

omit [CompactSpace M] [T2Space M] in
/-- Representatives with gauge equivalent transforms are of one class. -/
theorem eq_of_gauge_reps_eq {a b : IrreducibleCriticalClass P π} {g h : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (heq : gaugeTransform e g (d.rep a) = gaugeTransform e h (d.rep b)) : a = b := by
  refine eq_of_gaugeTransform_rep_eq d (mul_mem_gaugeGroup hg (star_mem_gaugeGroup hh)) ?_
  rw [gaugeTransform_mul e hg (star_mem_gaugeGroup hh), heq,
    gaugeTransform_star_gaugeTransform hh]

/-- **A trajectory of index one and a solution of index zero through one connection are a broken
solution before.** -/
theorem exists_mem_brokenBefore {a b : IrreducibleCriticalClass P π}
    {c : IrreducibleCriticalClass P' π'} {h k : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M)
    {L L' : ℝ → Form M} (hL : (L, h) ∈ indexOneTrajectories d a b) (hk : k ∈ gaugeGroup M)
    (hL' : H.IsFlowLine (gaugeTransform e h (d.rep b)) (gaugeTransform e' k (d'.rep c)) L')
    (hker : ∀ v ∈ sections e, H.linearizedOperator L' v = 0 → v = 0) :
    ∃ p : brokenBefore H d d' a c, p.1.1 = b ∧ p.1.2.1 = translationOrbit L ∧
      (fun t => gaugeTransform (H.frame t) h (p.1.2.2 t)) = L' := by
  have hs := star_mem_gaugeGroup hh
  have hA := homotopy_isFlowLine_gaugeTransform H hs
    (isConnection_gaugeTransform e hh (isConnection_rep d b))
    (isConnection_gaugeTransform e' hk (isConnection_rep d' c)) hL'
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e' hk hs] at hA
  set A : ℝ → Form M := fun t => gaugeTransform (H.frame t) (fun x => star (h x)) (L' t)
  have h₁ : translationOrbit L ∈ trajectoryOrbits d a b :=
    mem_trajectoryOrbits_iff.2 ⟨(L, h), hL, rfl⟩
  have h₂ : A ∈ Prod.fst '' H.indexZeroSolutions d d' b c :=
    ⟨(A, fun x => k x * star (h x)),
      ⟨mul_mem_gaugeGroup hk hs, hA, kernel_gaugeTransform_eq_zero H hs hL'.1 hker⟩, rfl⟩
  refine ⟨⟨(b, translationOrbit L, A), h₁, h₂⟩, rfl, rfl, funext fun t => ?_⟩
  simpa using gaugeTransform_star_gaugeTransform (e := H.frame t) hs (L' t)

/-- **A solution of index zero and a trajectory of index one through one connection are a broken
solution after.** -/
theorem exists_mem_brokenAfter {a : IrreducibleCriticalClass P π}
    {b c : IrreducibleCriticalClass P' π'} {h k : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M)
    {L L' : ℝ → Form M}
    (hL : H.IsFlowLine (d.rep a) (gaugeTransform e' h (d'.rep b)) L)
    (hker : ∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) (hk : k ∈ gaugeGroup M)
    (hL' : InstantonFloer.Closed.IsFlowLine P' π' (gaugeTransform e' h (d'.rep b))
      (gaugeTransform e' k (d'.rep c)) L')
    (hone : ∀ L₀ : ℝ → Form M, (fun t => gaugeTransform e' h (L₀ t)) = L' →
      HasIndexOne P' π' L₀) :
    ∃ (p : brokenAfter H d d' a c) (L₀ : ℝ → Form M) (k₀ : M → ℍ[ℝ]), p.1.1 = b ∧ p.1.2.1 = L ∧
      (L₀, k₀) ∈ indexOneTrajectories d' p.1.1 c ∧ translationOrbit L₀ = p.1.2.2 ∧
      (fun t => gaugeTransform e' h (L₀ t)) = L' := by
  have hs := star_mem_gaugeGroup hh
  have hA := isFlowLine_gaugeTransform hs
    (isConnection_gaugeTransform e' hh (isConnection_rep d' b))
    (isConnection_gaugeTransform e' hk (isConnection_rep d' c)) hL'
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e' hk hs] at hA
  have hback : (fun t => gaugeTransform e' h (gaugeTransform e' (fun x => star (h x)) (L' t))) =
      L' := funext fun t => by simpa using gaugeTransform_star_gaugeTransform (e := e') hs (L' t)
  set A : ℝ → Form M := fun t => gaugeTransform e' (fun x => star (h x)) (L' t)
  set k₀ : M → ℍ[ℝ] := fun x => k x * star (h x)
  have hmem : (A, k₀) ∈ indexOneTrajectories d' b c :=
    ⟨mul_mem_gaugeGroup hk hs, hA, hone A hback⟩
  have h₁ : L ∈ Prod.fst '' H.indexZeroSolutions d d' a b := ⟨(L, h), ⟨hh, hL, hker⟩, rfl⟩
  have h₂ : translationOrbit A ∈ trajectoryOrbits d' b c :=
    mem_trajectoryOrbits_iff.2 ⟨(A, k₀), hmem, rfl⟩
  exact ⟨⟨(b, L, translationOrbit A), h₁, h₂⟩, A, k₀, rfl, rfl, hmem, rfl, hback⟩

/-- **The ends of the moduli space.**  For each broken solution let there be a half-line of
solutions, continuous and injective, which far out has at each time before zero the classes of the
solution and in its moving times those of the trajectory, reads `σ`, and contains what comes near
the broken solution; let trajectories join distinct classes and the pieces of broken limits with
a moving trajectory be counted.  Then the half-lines are a system of ends: they leave the compact
sets, are disjoint far out, and every sequence near such a broken limit goes out along them. -/
theorem exists_halfLines {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}
    (hfin : (brokenBefore H d d' a c).Finite) (hfin' : (brokenAfter H d d' a c).Finite)
    (hab : ∀ b, (trajectoryOrbits d a b).Nonempty → a ≠ b)
    (hbc : ∀ b, (trajectoryOrbits d' b c).Nonempty → b ≠ c)
    (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ)
    (σ : brokenBefore H d d' a c → ℤ) (σ' : brokenAfter H d d' a c → ℤ)
    (hbefore : ∀ p : brokenBefore H d d' a c, ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ)
      (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d a p.1.1 ∧
      translationOrbit A = p.1.2.1 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.2 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.2 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A t) (hA t)) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
        translationOrbit L = p.1.2.1 → Tendsto S atTop atTop →
        (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
              L (fun t => gaugeTransform (H.frame t) k (p.1.2.2 t)) (S n / 2) (s + S n / 2)) t i)
              x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ p = 1 ∧ 0 < g (E T) (E T') ∨ σ p = -1 ∧ g (E T) (E T') < 0)
    (hafter : ∀ p : brokenAfter H d d' a c, ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ)
      (A : ℝ → Form M) (h : M → ℍ[ℝ]), (A, h) ∈ indexOneTrajectories d' p.1.1 c ∧
      translationOrbit A = p.1.2.2 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t, 1 ≤ t → Tendsto (fun T =>
          GaugeSpace.point (e := e')
            (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A (-t)) (hA (-t))) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k k' : M → ℍ[ℝ]), (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 →
        (L, k') ∈ indexOneTrajectories d' p.1.1 c → translationOrbit L = p.1.2.2 →
        Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s =>
              preglue (gaugeTransform e' k (d'.rep p.1.1))
              p.1.2.1 (fun t => gaugeTransform e' k (L t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ' p = 1 ∧ 0 < g (E T) (E T') ∨ σ' p = -1 ∧ g (E T) (E T') < 0)
    (hsplit : ∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (L L' : ℝ → Form M), ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M, Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) →
      InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
      H.IsFlowLine η (gaugeTransform e' k (d'.rep c)) L' →
      (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e h (d.rep b) ∧ HasIndexOne P π L ∧
        ∀ v ∈ sections e, H.linearizedOperator L' v = 0 → v = 0)
    (hsplit' : ∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (L L' : ℝ → Form M), ∀ η ∈ criticalSet P' π', ∀ k ∈ gaugeGroup M, Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e' k (d'.rep c)) →
      H.IsFlowLine (d.rep a) η L →
      InstantonFloer.Closed.IsFlowLine P' π' η (gaugeTransform e' k (d'.rep c)) L' →
      (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j]
          (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∃ b, ∃ h ∈ gaugeGroup M, η = gaugeTransform e' h (d'.rep b) ∧
        (∀ v ∈ sections e, H.linearizedOperator L v = 0 → v = 0) ∧
        ∀ L₀ : ℝ → Form M, (fun t => gaugeTransform e' h (L₀ t)) = L' → HasIndexOne P' π' L₀) :
    ∃ (E : brokenBefore H d d' a c ⊕ brokenAfter H d d' a c → ℝ → moduliSpace H d d' a c) (T₀ : ℝ),
      (∀ i, ContinuousOn (E i) (Ici T₀)) ∧ (∀ i, InjOn (E i) (Ici T₀)) ∧
      (∀ i, ∀ K, IsCompact K → ∀ᶠ T in atTop, E i T ∉ K) ∧
      (Pairwise fun i j => ∃ T, Disjoint (E i '' Ici T) (E j '' Ici T)) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ η ∈ criticalSet P π, ∀ k ∈ gaugeGroup M, Tendsto S atTop atTop →
        (∃ t, L t ≠ d.rep a) →
        InstantonFloer.Closed.IsFlowLine P π (d.rep a) η L →
        H.IsFlowLine η (gaugeTransform e' k (d'.rep c)) L' →
        (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j]
              (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u n ∈ ⋃ i, E i '' Ioi T) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L L' : ℝ → Form M),
        ∀ η ∈ criticalSet P' π', ∀ k ∈ gaugeGroup M, Tendsto S atTop atTop →
        (∃ t, L' t ≠ gaugeTransform e' k (d'.rep c)) →
        H.IsFlowLine (d.rep a) η L →
        InstantonFloer.Closed.IsFlowLine P' π' η (gaugeTransform e' k (d'.rep c)) L' →
        (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j]
              (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u n ∈ ⋃ i, E i '' Ioi T) ∧
      (∀ p, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T, σ p = 1 ∧ 0 < g (E (.inl p) T) (E (.inl p) T') ∨
        σ p = -1 ∧ g (E (.inl p) T) (E (.inl p) T') < 0) ∧
      ∀ p, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T, σ' p = 1 ∧ 0 < g (E (.inr p) T) (E (.inr p) T') ∨
        σ' p = -1 ∧ g (E (.inr p) T) (E (.inr p) T') < 0 := by
  have := hfin.to_subtype
  have := hfin'.to_subtype
  choose E₁ R₁ A₁ h₁ hA₁ hO₁ hc₁ hi₁ hfix₁ hmov₁ hsur₁ hsgn₁ using hbefore
  choose E₂ R₂ A₂ h₂ hA₂ hO₂ hc₂ hi₂ hfix₂ hlate₂ hmov₂ hsur₂ hsgn₂ using hafter
  obtain ⟨T₀, hT₀⟩ := Finite.exists_le (Sum.elim R₁ R₂)
  have hA₁' : ∀ p t, IsConnection (A₁ p t) := fun p => (hA₁ p).2.1.1
  have hA₂' : ∀ p t, IsConnection (A₂ p t) := fun p => (hA₂ p).2.1.1
  have hsol₁ : ∀ p : brokenBefore H d d' a c,
      ∃ k, (p.1.2.2, k) ∈ H.indexZeroSolutions d d' p.1.1 c := fun p => by
    obtain ⟨-, ⟨⟨A', k⟩, hk, he⟩⟩ := p.2
    exact ⟨k, by simpa [← he] using hk⟩
  have hsol₂ : ∀ p : brokenAfter H d d' a c,
      ∃ k, (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 := fun p => by
    obtain ⟨⟨⟨A', k⟩, hk, he⟩, -⟩ := p.2
    exact ⟨k, by simpa [← he] using hk⟩
  choose k₁ hk₁ using hsol₁
  choose k₂ hk₂ using hsol₂
  have hp₁ : ∀ (p : brokenBefore H d d' a c) t, IsConnection (p.1.2.2 t) := fun p => (hk₁ p).2.1.1
  have hp₂ : ∀ (p : brokenAfter H d d' a c) t, IsConnection (p.1.2.1 t) := fun p => (hk₂ p).2.1.1
  have hne₁ : ∀ p : brokenBefore H d d' a c, a ≠ p.1.1 := fun p => hab _ ⟨_, p.2.1⟩
  have hne₂ : ∀ p : brokenAfter H d d' a c, p.1.1 ≠ c := fun p => hbc _ ⟨_, p.2.2⟩
  have hX := fun F hF t => isConnection_pathForm_of_mem H d d' (a := a) (c := c) F hF t
  refine ⟨Sum.elim E₁ E₂, T₀, ?_, ?_, ?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩
  · rintro (p | p)
    · exact (hc₁ p).mono (Ici_subset_Ici.2 (hT₀ (.inl p)))
    · exact (hc₂ p).mono (Ici_subset_Ici.2 (hT₀ (.inr p)))
  · rintro (p | p)
    · exact (hi₁ p).mono (Ici_subset_Ici.2 (hT₀ (.inl p)))
    · exact (hi₂ p).mono (Ici_subset_Ici.2 (hT₀ (.inr p)))
  · rintro (p | p) K hK
    · refine eventually_notMem_of_end_ne hX (l := atBot) (Iic_mem_atBot 0) (fun F => ?_) _
        (p := fun t => GaugeSpace.point (e := e) (p.1.2.2 t) (hp₁ p t)) (hfix₁ p (hp₁ p))
        (tendsto_point_atBot H (isConnection_rep d _) (hk₁ p).2.1)
        (point_rep_ne d (hne₁ p)) hK
      obtain ⟨B, k, -, hB, hFB⟩ := F.2
      exact (tendsto_point_atBot H (isConnection_rep d a) hB.1).congr fun t =>
        point_congr _ _ (funext fun i => funext fun x => (hFB t x i).symm)
    · refine eventually_notMem_of_end_ne hX (f := e') (l := atTop) (Ici_mem_atTop 1)
        (q := GaugeSpace.point (d'.rep c) (isConnection_rep d' c)) (fun F => ?_) _
        (p := fun t => GaugeSpace.point (e := e') (p.1.2.1 t) (hp₂ p t)) (hlate₂ p (hp₂ p))
        (tendsto_point_atTop H (isConnection_rep d' _) (hk₂ p).1 (hk₂ p).2.1)
        (point_rep_ne d' (hne₂ p).symm) hK
      obtain ⟨B, k, hk, hB, hFB⟩ := F.2
      exact (tendsto_point_atTop H (isConnection_rep d' c) hk hB.1).congr fun t =>
        point_congr _ _ (funext fun i => funext fun x => (hFB t x i).symm)
  · have hd : ∀ i j (Ei Ej : ℝ → moduliSpace H d d' a c), Sum.elim E₁ E₂ i = Ei →
        Sum.elim E₁ E₂ j = Ej → ∀ (bi bj : IrreducibleCriticalClass P π) (βi βj : Form M)
        (Ai Aj : ℝ → Form M) (hi : H.IsFlowLine (d.rep bi) βi Ai)
        (hj : H.IsFlowLine (d.rep bj) βj Aj), IsConnection βi →
        Tendsto (fun T => GaugeSpace.point (e := e) (pathForm (Ei T).1 0) (hX _ (Ei T).2 0)) atTop
          (𝓝 (GaugeSpace.point (Ai 0) (hi.1 0))) →
        Tendsto (fun T => GaugeSpace.point (e := e) (pathForm (Ej T).1 0) (hX _ (Ej T).2 0)) atTop
          (𝓝 (GaugeSpace.point (Aj 0) (hj.1 0))) →
        (∃ T, Disjoint (Sum.elim E₁ E₂ i '' Ici T) (Sum.elim E₁ E₂ j '' Ici T)) ∨
          bi = bj ∧ Ai = Aj := by
      rintro i j Ei Ej rfl rfl bi bj βi βj Ai Aj hi hj hβ hEi hEj
      by_cases hpt : GaugeSpace.point (e := e) (Ai 0) (hi.1 0) = GaugeSpace.point (Aj 0) (hj.1 0)
      · exact .inr (solution_eq_of_point_eq H d hβ hi hj hpt)
      · exact .inl (exists_disjoint_of_ne hX _ _ hEi hEj hpt)
    have hc' := fun k (hk : k ∈ gaugeGroup M) =>
      isConnection_gaugeTransform e' hk (isConnection_rep d' c)
    rintro (p | p) (q | q) hne
    · rcases hd (.inl p) (.inl q) _ _ rfl rfl _ _ _ _ _ _ (hk₁ p).2.1 (hk₁ q).2.1
          (hc' _ (hk₁ p).1) (hfix₁ p (hp₁ p) 0 le_rfl) (hfix₁ q (hp₁ q) 0 le_rfl) with
        h | ⟨hb, hs⟩
      · exact h
      refine exists_disjoint_of_not_translate hX _ _ (fun T => -(2 * T)) (fun T => -(2 * T)) 1
        (q := GaugeSpace.point (d.rep a) (isConnection_rep d a))
        (p := fun t => GaugeSpace.point (e := e) (A₁ p t) (hA₁' p t))
        (p' := fun t => GaugeSpace.point (e := e) (A₁ q t) (hA₁' q t))
        (GaugeSpace.continuous_point (hA₁' q) fun i => ((hA₁ q).2.1.2.1 i).continuous)
        (tendsto_point_flowLine_atBot (hA₁ p).2.1 (isConnection_rep d a))
        (tendsto_point_flowLine_atBot (hA₁ q).2.1 (isConnection_rep d a))
        (exists_point_ne d (hne₁ p) (hA₁ p)) (exists_point_ne d (hne₁ q) (hA₁ q))
        (hmov₁ p (hA₁' p)) (hmov₁ q (hA₁' q)) ?_
      rintro ⟨r, hr⟩
      have hO := trajectory_orbit_eq_of_point_eq d
        (isConnection_gaugeTransform e (hA₁ p).1 (isConnection_rep d _))
        (isConnection_gaugeTransform e (hA₁ q).1 (isConnection_rep d _))
        (hA₁ p).2.1 (hA₁ q).2.1 (c := 0 + r) (hr 0)
      rw [hO₁, hO₁] at hO
      exact hne (congrArg Sum.inl (Subtype.ext (Prod.ext hb (Prod.ext hO hs))))
    · rcases hd (.inl p) (.inr q) _ _ rfl rfl _ _ _ _ _ _ (hk₁ p).2.1 (hk₂ q).2.1
          (hc' _ (hk₁ p).1) (hfix₁ p (hp₁ p) 0 le_rfl) (hfix₂ q (hp₂ q) 0 le_rfl) with
        h | ⟨hb, -⟩
      · exact h
      · exact absurd hb.symm (hne₁ p)
    · rcases hd (.inr p) (.inl q) _ _ rfl rfl _ _ _ _ _ _ (hk₂ p).2.1 (hk₁ q).2.1
          (isConnection_gaugeTransform e' (hk₂ p).1 (isConnection_rep d' _))
          (hfix₂ p (hp₂ p) 0 le_rfl) (hfix₁ q (hp₁ q) 0 le_rfl) with h | ⟨hb, -⟩
      · exact h
      · exact absurd hb (hne₁ q)
    · rcases hd (.inr p) (.inr q) _ _ rfl rfl _ _ _ _ _ _ (hk₂ p).2.1 (hk₂ q).2.1
          (isConnection_gaugeTransform e' (hk₂ p).1 (isConnection_rep d' _))
          (hfix₂ p (hp₂ p) 0 le_rfl) (hfix₂ q (hp₂ q) 0 le_rfl) with h | ⟨-, hs⟩
      · exact h
      have hb : p.1.1 = q.1.1 := by
        have hkp := (hk₂ p).2.1
        rw [hs] at hkp
        exact eq_of_gauge_reps_eq d' (hk₂ p).1 (hk₂ q).1 (homotopy_ends_eq H hkp (hk₂ q).2.1).2
      refine exists_disjoint_of_not_translate hX _ _ (fun T => -(2 * T)) (fun T => -(2 * T)) (-1)
        (f := e') (q := GaugeSpace.point (d'.rep c) (isConnection_rep d' c))
        (p := fun t => GaugeSpace.point (e := e') (A₂ p (-t)) (hA₂' p (-t)))
        (p' := fun t => GaugeSpace.point (e := e') (A₂ q (-t)) (hA₂' q (-t)))
        ((GaugeSpace.continuous_point (hA₂' q) fun i => ((hA₂ q).2.1.2.1 i).continuous).comp
          continuous_neg)
        (tendsto_point_flowLine_neg (isConnection_rep d' c) (hA₂ p).1 (hA₂ p).2.1)
        (tendsto_point_flowLine_neg (isConnection_rep d' c) (hA₂ q).1 (hA₂ q).2.1)
        (exists_point_neg_ne d' (hne₂ p) (hA₂ p)) (exists_point_neg_ne d' (hne₂ q) (hA₂ q))
        (hmov₂ p (hA₂' p)) (hmov₂ q (hA₂' q)) ?_
      rintro ⟨r, hr⟩
      have hAq := (hA₂ q).2.1
      rw [← hb] at hAq
      have hO := trajectory_orbit_eq_of_point_eq d'
        (isConnection_gaugeTransform e' (hA₂ p).1 (isConnection_rep d' c))
        (isConnection_gaugeTransform e' (hA₂ q).1 (isConnection_rep d' c))
        (hA₂ p).2.1 hAq (c := -(0 + r))
        (((point_congr (hA₂' p 0) (hA₂' p (-0)) (by rw [neg_zero])).trans (hr 0)))
      rw [hO₂, hO₂] at hO
      exact hne (congrArg Sum.inr (Subtype.ext (Prod.ext hb (Prod.ext hs hO))))
  · intro u B S L L' η hη k hk hS hmove hL hL' hu hnear T _
    obtain ⟨b, h, hh, rfl, hone, hker⟩ := hsplit u B S L L' η hη k hk hS hmove hL hL' hu hnear
    obtain ⟨p, hpb, hpO, hpL⟩ := exists_mem_brokenBefore H d d' hh ⟨hh, hL, hone⟩ hk hL' hker
    subst hpb
    refine (hsur₁ p u B S L h ⟨hh, hL, hone⟩ hpO.symm hS hu (by rwa [hpL]) T).mono fun n hn => ?_
    exact mem_iUnion.2 ⟨.inl p, hn⟩
  · intro u B S L L' η hη k hk hS hmove hL hL' hu hnear T _
    obtain ⟨b, h, hh, rfl, hker, hone⟩ := hsplit' u B S L L' η hη k hk hS hmove hL hL' hu hnear
    obtain ⟨p, L₀, k₀, hpb, hpL, hL₀, hpO, hL₀'⟩ :=
      exists_mem_brokenAfter H d d' hh hL hker hk hL' hone
    subst hpb hpL
    refine (hsur₂ p u B S L₀ h k₀ ⟨hh, hL, hker⟩ hL₀ hpO hS hu (by rwa [hL₀']) T).mono
      fun n hn => ?_
    exact mem_iUnion.2 ⟨.inr p, hn⟩
  · obtain ⟨T, hT, hTT⟩ := ((hsgn₁ p).and (eventually_gt_atTop T₀)).exists
    exact ⟨T, hTT, hT⟩
  · obtain ⟨T, hT, hTT⟩ := ((hsgn₂ p).and (eventually_gt_atTop T₀)).exists
    exact ⟨T, hTT, hT⟩

end FarTopology.InstantonClosed

end
