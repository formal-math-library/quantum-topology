/-
The sign of the glued borders of two trajectories of index one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSignTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SectionShift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlaneSign
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Signs of glued pairs of trajectories

The borders of two trajectories of index one, each positive on its velocity, are put side by
side in the order second, first: along the spliced path this border has the product of the two
signs, and its determinant on a plane is that of the two borders' values.  Translations keep
signs, and so does a segment on which one border frames.

## Main results

* `FarTopology.InstantonClosed.eventually_isPathSign_pair`: the sign of the glued borders.
* `FarTopology.InstantonClosed.IsPathSign.translate`: translations keep signs.
* `FarTopology.InstantonClosed.IsSwitchableFamily.isPathSign_right`: constancy along a segment.
* `FarTopology.InstantonClosed.planeDet_gluedBorder`: the determinant
  of glued borders.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {L : ℝ → Pair M → Pair M} {bA fα fβ fγ x₁ x₂ : Border (PairPath M) (PairPath M)}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The determinant of two borders of one equation put at two times. -/
theorem planeDet_gluedBorder (h₁ : x₁.n = 1) (h₂ : x₂.n = 1) (p : ℝ × ℝ)
    (hn : (gluedBorder x₂ x₁ p).n = 2) (v w : PairPath M) :
    planeDet (gluedBorder x₂ x₁ p) hn v w =
      x₂.Q (shift (-p.1) v) (Fin.cast h₂.symm 0) * x₁.Q (shift (-p.2) w) (Fin.cast h₁.symm 0) -
        x₁.Q (shift (-p.2) v) (Fin.cast h₁.symm 0) *
          x₂.Q (shift (-p.1) w) (Fin.cast h₂.symm 0) := by
  obtain ⟨m₁, n₁, ψ₁, Q₁, N₁⟩ := x₁
  obtain ⟨m₂, n₂, ψ₂, Q₂, N₂⟩ := x₂
  obtain rfl : n₁ = 1 := h₁
  obtain rfl : n₂ = 1 := h₂
  simp [planeDet, gluedBorder, Border.append, Border.transport, Border.Q, Border.n, Fin.append,
    Fin.addCases]

/-- **The sign is constant along a segment** on which one border frames every operator. -/
theorem IsSwitchableFamily.isPathSign_right {L : ℝ → ℝ → Pair M → Pair M}
    (h : IsSwitchableFamily e L fα fβ) (hb : ∀ σ ∈ Icc (0 : ℝ) 1, IsPathFraming e (L σ) bA)
    {s : ℤ} (hs : IsPathSign e (L 0) bA fα fβ s) : IsPathSign e (L 1) bA fα fβ s := by
  classical
  choose f hf using fun σ : Icc (0 : ℝ) 1 =>
    (h.switchable σ σ.2).exists_isPathSign (hb σ σ.2)
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun σ₀ => by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    filter_upwards [(h.eventually_isPathSign σ₀.2 (hb σ₀ σ₀.2) (hf σ₀).2).comap _] with τ hτ
    exact (h.switchable τ τ.2).isPathSign_unique (hb τ τ.2) hτ.2 (hf τ).2
  have h01 := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  obtain rfl := (h.switchable 0 (left_mem_Icc.2 zero_le_one)).isPathSign_unique (hb 0 (by simp))
    hs (hf ⟨0, left_mem_Icc.2 zero_le_one⟩).2
  rw [h01]
  exact (hf ⟨1, right_mem_Icc.2 zero_le_one⟩).2

section Translate

variable [CompactSpace M]

/-- **Translations keep signs of paths**, the border being carried along and the framings of the
ends kept. -/
theorem IsPathSign.translate {s : ℤ} (hs : IsPathSign e L bA fα fβ s) (c : ℝ) :
    IsPathSign e (fun t => L (t - c)) (bA.transport (shift c) (shift (-c))) fα fβ s := by
  obtain ⟨b, hb, R, hR⟩ := hs
  let C : BorderEquiv (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e : Set (PairPath M)) (evalForms M) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) :=
    { unknown := shiftEquiv M c
      rhs := shiftEquiv M c
      mem_unknown := shift_mem_iff c
      mem_rhs := shift_mem_iff c
      mem_form := fun q => ⟨fun h => by simpa [shift_shift] using comp_shift_mem_evalForms c h,
        fun h => comp_shift_mem_evalForms (-c) h⟩ }
  refine ⟨C.push b, C.isComplexFraming_push (D' := pathOperator (fun t => L (t - c)) fun _ => 1)
    (D := pathOperator L fun _ => 1) (J' := fun u t => pairI (u t)) (JT' := fun u t => pairI (u t))
    (fun u _ => pathOperator_shift L (fun _ => 1) c u) (fun u => rfl) (fun u => rfl) hb,
    R + |c|, fun p hp q hq => ?_⟩
  have hgl : ∀ (z y : Border (PairPath M) (PairPath M)) (r : ℝ × ℝ),
      gluedBorder (z.transport (shift c) (shift (-c))) y r = gluedBorder z y (r.1 + c, r.2) :=
    fun z y r => by simp only [gluedBorder, transport_shift_shift]
  have hpush : C.push b = b.transport (shift c) (shift (-c)) := by
    obtain ⟨m, n, φ, Q, N⟩ := b
    rfl
  have hop : ∀ r : ℝ × ℝ, switchOperator (fun t => L (t - c)) r =
      switchOperator L (r.1 + c, r.2) := fun r => by
    simp only [switchOperator]
    congr 1
    funext t
    rw [sub_sub]
  have hp' : p.2 + (R + |c|) ≤ p.1 := hp
  have hq' : q.1 + (R + |c|) ≤ q.2 := hq
  have key := hR (p.1 + c, p.2) (show p.2 + R ≤ p.1 + c by linarith [neg_abs_le c])
    (q.1 + c, q.2) (show q.1 + c + R ≤ q.2 by linarith [le_abs_self c])
  have hseg : (fun r : ℝ => switchOperator (fun t => L (t - c)) ((1 - r) • p + r • q)) =
      fun r : ℝ => switchOperator L ((1 - r) • (p.1 + c, p.2) + r • (q.1 + c, q.2)) := by
    funext r
    rw [hop]
    congr 1
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  rw [hpush, hgl, hgl, hseg]
  exact key

end Translate

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {A B : ℝ → Form M}

variable [CompactSpace M] {α β γ : Form M} {g : M → ℍ[ℝ]} {s t : ℤ}

/-- **The sign of glued trajectories of index one.**  Two trajectories, the second carried by `g`
to start at the end of the first, with borders of one equation positive on their velocities, give
borders glued in the order second, first with the product of their signs. -/
theorem eventually_isPathSign_pair (hS : HasSwitchTheory P π) (hg : g ∈ gaugeGroup M)
    (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ) (hγ : IsEndFraming P π γ fγ)
    (hβ' : IsEndFraming P π (gaugeTransform e g β) ((gaugeBorderEquiv e hg).push fβ))
    (hγ' : IsEndFraming P π (gaugeTransform e g γ) ((gaugeBorderEquiv e hg).push fγ))
    (hA : InstantonFloer.Closed.IsFlowLine P π α (gaugeTransform e g β) A)
    (hB : InstantonFloer.Closed.IsFlowLine P π β γ B)
    (hs : IsTrajectorySign P π fα ((gaugeBorderEquiv e hg).push fβ) A s)
    (ht : IsTrajectorySign P π fβ fγ B t)
    (hm₁ : x₁.m = 0) (hn₁ : x₁.n = 1) (hm₂ : x₂.m = 0) (hn₂ : x₂.n = 1)
    (hx₁ : IsPathFraming e (fun t => hessian P π (A t)) x₁)
    (hx₂ : IsPathFraming e (fun t => hessian P π (B t)) x₂)
    (hp₁ : IsPositiveOn x₁ (velocity A)) (hp₂ : IsPositiveOn x₂ (velocity B)) :
    ∀ᶠ T : ℝ in atTop,
      IsPathFraming e (fun u => hessian P π
          (preglue (gaugeTransform e g β) A (fun u => gaugeTransform e g (B u)) T u))
        (gluedBorder ((gaugeBorderEquiv e hg).push x₂) x₁ (T, -T)) ∧
      IsPathSign e (fun u => hessian P π
          (preglue (gaugeTransform e g β) A (fun u => gaugeTransform e g (B u)) T u))
        (gluedBorder ((gaugeBorderEquiv e hg).push x₂) x₁ (T, -T)) fα
        ((gaugeBorderEquiv e hg).push fγ) (s * t) := by
  have hAe := isEndPath_of_isFlowLine hA
  have hBe := isEndPath_of_isFlowLine hB
  have h₁ := hS.switchable _ _ A _ _ hα hβ' hAe
  have h₂ := hS.switchable _ _ B _ _ hβ hγ hBe
  obtain ⟨s', hsu', hs'⟩ := h₁.exists_isPathSign hx₁
  obtain ⟨t', htu', ht'⟩ := h₂.exists_isPathSign hx₂
  obtain rfl := h₁.eq_of_isTrajectorySign hs hm₁ hn₁ hx₁ hp₁ hs'
  obtain rfl := h₂.eq_of_isTrajectorySign ht hm₂ hn₂ hx₂ hp₂ ht'
  exact (hS.spliced _ _ _ A _ _ _ _ hα hβ' hγ' hAe
    (hBe.gaugeTransform hβ.1.1 hγ.1.1 hg)).eventually_isPathSign hx₁
    (hx₂.gaugeTransform hg hB.1) hs' (ht'.gaugeTransform hg hB.1) hsu' htu'

end FarTopology.InstantonClosed

end
