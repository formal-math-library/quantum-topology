/-
The sign of an arbitrary path of operators for framings of its two ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchHomotopy

/-!
# Signs of paths

A framing of the linearised operator of a path and framings of its two ends have one sign: the
sign across the switch square to a complex framing.  No equation is asked of the path and no
level of the framing.  The sign changes with the framing by its relative sign, is constant in
families, is multiplied along glued paths, and for a trajectory it is the sign of the trajectory.

## Main definitions

* `FarTopology.InstantonClosed.IsPathSign`: the sign.
* `FarTopology.InstantonClosed.IsSwitchable`: what the switch square of a path needs.

## Main results

* `FarTopology.InstantonClosed.IsSwitchable.exists_isPathSign`,
  `FarTopology.InstantonClosed.IsSwitchable.eq_relSign_mul`,
  `FarTopology.InstantonClosed.IsSwitchable.isPathSign_of_relSign_late`: existence and dependence.
* `FarTopology.InstantonClosed.IsSwitchableFamily.eventually_isPathSign`: constancy.
* `FarTopology.InstantonClosed.IsGluedPath.eventually_isPathSign`: products.
* `FarTopology.InstantonClosed.IsSwitchable.eq_of_isTrajectorySign`: trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The border frames the linearised operator of the path `L` on the orientation sections, with
an even number of vectors, so that borders glued after it keep relative signs of such framings. -/
def IsPathFraming (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (b : Border (PairPath M) (PairPath M)) : Prop :=
  Even b.m ∧ b.IsFraming (pathOperator L fun _ => 0) (orientationSubmodule e)
    (orientationSubmodule e) (evalForms M)

/-- The border is a complex framing of the complex linear operator of the path `L`. -/
def IsPathComplexFraming (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (c : Border (PairPath M) (PairPath M)) : Prop :=
  c.IsComplexFraming (pathOperator L fun _ => 1) (fun u t => pairI (u t)) (fun u t => pairI (u t))
    (orientationSubmodule e) (orientationSubmodule e) (evalForms M)

/-- Some complex framing and the framing `bA`, glued to the framings of the two ends, carry the
sign `s` across the switch square of the path `L`. -/
def IsPathSign (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (bA fα fβ : Border (PairPath M) (PairPath M)) (s : ℤ) : Prop :=
  ∃ c, IsPathComplexFraming e L c ∧ ∃ R : ℝ, ∀ p ∈ switchEarly R, ∀ q ∈ switchLate R,
    TransportSign (fun r : ℝ => switchOperator L ((1 - r) • p + r • q))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder bA fα p) (gluedBorder c fβ q) s

/-- The switch square of the path `L` with ends framed by `fα` and `fβ` is framed, its pieces
have framings, these glue, and glued they keep their relative signs. -/
structure IsSwitchable (e : OrientedFrame o) (L : ℝ → Pair M → Pair M)
    (fα fβ : Border (PairPath M) (PairPath M)) : Prop where
  linear : IsLinearMap ℝ fun u : orientationSubmodule e => pathOperator L (fun _ => 0) u
  framed : IsLocallyFramed e L
  exists_framing : ∃ b, IsPathFraming e L b
  exists_complex : ∃ c, IsPathComplexFraming e L c
  exists_glued : ∀ b c, IsPathFraming e L b → IsPathComplexFraming e L c →
    ∃ R, IsGluedFraming e L b fα (switchEarly R) ∧ IsGluedFraming e L c fβ (switchLate R)
  relSign_early : ∀ b b', IsPathFraming e L b → IsPathFraming e L b' → ∀ᶠ T : ℝ in atTop,
    relSign (switchOperator L (T, -T)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (gluedBorder b' fα (T, -T))
        (gluedBorder b fα (T, -T)) =
      relSign (pathOperator L fun _ => 0) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) b' b
  relSign_late : ∀ c c', IsPathComplexFraming e L c → IsPathComplexFraming e L c' →
    ∀ᶠ T : ℝ in atTop, relSign (switchOperator L (-T, T))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
      (gluedBorder c fβ (-T, T)) (gluedBorder c' fβ (-T, T)) = 1

variable {e : OrientedFrame o} {L : ℝ → Pair M → Pair M}
  {fα fβ fγ bA : Border (PairPath M) (PairPath M)}

/-- Glued framings on a set are glued framings on each smaller one. -/
theorem IsGluedFraming.mono {x y : Border (PairPath M) (PairPath M)} {S S' : Set (ℝ × ℝ)}
    (h : IsGluedFraming e L x y S) (hS : S' ⊆ S) : IsGluedFraming e L x y S' := fun p hp => by
  obtain ⟨g, V, hV, hg⟩ := h p (hS hp)
  exact ⟨g, V, nhdsWithin_mono _ hS hV, hg⟩

/-- On the set a glued framing frames. -/
theorem IsGluedFraming.isFraming {x y : Border (PairPath M) (PairPath M)} {S : Set (ℝ × ℝ)}
    (h : IsGluedFraming e L x y S) {p : ℝ × ℝ} (hp : p ∈ S) :
    (gluedBorder x y p).IsFraming (switchOperator L p) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
  obtain ⟨_, V, hV, -, hb⟩ := h p hp
  exact (hb p (mem_of_mem_nhdsWithin hp hV)).1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A later radius leaves fewer early points. -/
theorem switchEarly_anti {R R' : ℝ} (h : R ≤ R') : switchEarly R' ⊆ switchEarly R :=
  fun p (hp : p.2 + R' ≤ p.1) => show p.2 + R ≤ p.1 by linarith

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A later radius leaves fewer late points. -/
theorem switchLate_anti {R R' : ℝ} (h : R ≤ R') : switchLate R' ⊆ switchLate R :=
  fun p (hp : p.1 + R' ≤ p.2) => show p.1 + R ≤ p.2 by linarith

namespace IsSwitchable

variable (h : IsSwitchable e L fα fβ)
include h

/-- **Every framing has a sign.** -/
theorem exists_isPathSign (hb : IsPathFraming e L bA) :
    ∃ s, IsUnit s ∧ IsPathSign e L bA fα fβ s := by
  obtain ⟨c, hc⟩ := h.exists_complex
  obtain ⟨R, hE, hT⟩ := h.exists_glued bA c hb hc
  obtain ⟨s, hsu, hs⟩ := exists_switchSign h.framed hE hT
  exact ⟨s, hsu, c, hc, R, hs⟩

/-- **The sign changes with the framing by its relative sign.** -/
theorem eq_relSign_mul {bA' : Border (PairPath M) (PairPath M)} (hb : IsPathFraming e L bA)
    (hb' : IsPathFraming e L bA') {s s' : ℤ} (hs : IsPathSign e L bA fα fβ s)
    (hs' : IsPathSign e L bA' fα fβ s') :
    s' = relSign (pathOperator L fun _ => 0) (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e) (evalForms M) bA' bA * s := by
  obtain ⟨c, hc, R, hk⟩ := hs
  obtain ⟨c', hc', R', hk'⟩ := hs'
  obtain ⟨S, hE, hT⟩ := h.exists_glued bA c hb hc
  obtain ⟨S', hE', hT'⟩ := h.exists_glued bA' c' hb' hc'
  obtain ⟨T, ⟨h1, h2⟩, hR⟩ := (((h.relSign_early bA bA' hb hb').and
    (h.relSign_late c c' hc hc')).and
      (eventually_ge_atTop ((|R| + |R'| + |S| + |S'|) / 2))).exists
  have habs : ∀ x : ℝ, |x| ≤ |R| + |R'| + |S| + |S'| → x ≤ 2 * T := fun x hx =>
    (le_abs_self x).trans (hx.trans (by linarith))
  have mE : ∀ x : ℝ, |x| ≤ |R| + |R'| + |S| + |S'| → (T, -T) ∈ switchEarly x := fun x hx =>
    show -T + x ≤ T by linarith [habs x hx]
  have mL : ∀ x : ℝ, |x| ≤ |R| + |R'| + |S| + |S'| → (-T, T) ∈ switchLate x := fun x hx =>
    show -T + x ≤ T by linarith [habs x hx]
  have a₁ := abs_nonneg R
  have a₂ := abs_nonneg R'
  have a₃ := abs_nonneg S
  have a₄ := abs_nonneg S'
  have k := hk _ (mE R (by linarith)) _ (mL R (by linarith))
  have k' := hk' _ (mE R' (by linarith)) _ (mL R' (by linarith))
  have hch := transportSign_change_ends k
    (by simpa using hE.isFraming (mE S (by linarith)))
    (by simpa using hE'.isFraming (mE S' (by linarith)))
    (by simpa using hT.isFraming (mL S (by linarith)))
    (by simpa using hT'.isFraming (mL S' (by linarith)))
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, h1, h2, mul_one] at hch
  exact (hch.eq_sign k').symm

/-- A framing has one sign. -/
theorem isPathSign_unique (hb : IsPathFraming e L bA) {s s' : ℤ}
    (hs : IsPathSign e L bA fα fβ s) (hs' : IsPathSign e L bA fα fβ s') : s' = s := by
  have h1 := h.eq_relSign_mul hb hb hs hs'
  rwa [SingularInstanton.relSign_self hb.2 (Submodule.zero_mem _) (Submodule.zero_mem _)
    (by simpa using h.linear.map_zero), one_mul] at h1

/-- **Framings of the late end with one orientation give one sign.** -/
theorem isPathSign_of_relSign_late {fβ' : Border (PairPath M) (PairPath M)}
    (h' : IsSwitchable e L fα fβ') (hb : IsPathFraming e L bA)
    (hrel : ∀ c, IsPathComplexFraming e L c → ∀ᶠ T : ℝ in atTop,
      relSign (switchOperator L (-T, T)) (orientationSubmodule e : Set (PairPath M))
        (orientationSubmodule e) (evalForms M) (gluedBorder c fβ (-T, T))
        (gluedBorder c fβ' (-T, T)) = 1)
    {s : ℤ} (hs : IsPathSign e L bA fα fβ s) : IsPathSign e L bA fα fβ' s := by
  obtain ⟨c, hc, R, hk⟩ := hs
  obtain ⟨S, hE, hT⟩ := h.exists_glued bA c hb hc
  obtain ⟨S', hE', hT'⟩ := h'.exists_glued bA c hb hc
  obtain ⟨s', -, hk'⟩ := exists_switchSign h'.framed hE' hT'
  obtain ⟨T, h1, hR⟩ := ((hrel c hc).and
    (eventually_ge_atTop ((|R| + |S| + |S'|) / 2))).exists
  have mE : ∀ x : ℝ, |x| ≤ |R| + |S| + |S'| → (T, -T) ∈ switchEarly x := fun x hx =>
    show -T + x ≤ T by linarith [le_abs_self x]
  have mL : ∀ x : ℝ, |x| ≤ |R| + |S| + |S'| → (-T, T) ∈ switchLate x := fun x hx =>
    show -T + x ≤ T by linarith [le_abs_self x]
  have a₁ := abs_nonneg R
  have a₂ := abs_nonneg S
  have a₃ := abs_nonneg S'
  have k := hk _ (mE R (by linarith)) _ (mL R (by linarith))
  have k' := hk' _ (mE S' (by linarith)) _ (mL S' (by linarith))
  have fE : (gluedBorder bA fα (T, -T)).IsFraming (switchOperator L (T, -T))
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) :=
    hE.isFraming (mE S (by linarith))
  have hch := transportSign_change_ends k (by simpa using fE) (by simpa using fE)
    (by simpa using hT.isFraming (mL S (by linarith)))
    (by simpa using hT'.isFraming (mL S' (by linarith)))
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, h1, mul_one,
    SingularInstanton.relSign_self fE (Submodule.zero_mem _) (Submodule.zero_mem _)
      (h.framed _).1.map_zero, one_mul] at hch
  obtain rfl := hch.eq_sign k'
  exact ⟨c, hc, S', hk'⟩

/-- The sign is a unit. -/
theorem isUnit_of_isPathSign (hb : IsPathFraming e L bA) {s : ℤ}
    (hs : IsPathSign e L bA fα fβ s) : IsUnit s := by
  obtain ⟨s', hu, hs'⟩ := h.exists_isPathSign hb
  rwa [h.isPathSign_unique hb hs' hs]

end IsSwitchable

/-- The switch squares of the paths `L σ` for `σ` in the unit interval are framed together: each
path is switchable, a framing stays one near its parameter, and the radius from which the borders
glue is locally uniform. -/
structure IsSwitchableFamily (e : OrientedFrame o) (L : ℝ → ℝ → Pair M → Pair M)
    (fα fβ : Border (PairPath M) (PairPath M)) : Prop where
  switchable : ∀ σ ∈ Icc (0 : ℝ) 1, IsSwitchable e (L σ) fα fβ
  stable : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p g, g.IsFraming (switchOperator (L σ) p)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
      (fun z : ℝ × ℝ × ℝ => switchOperator (L z.1) z.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g
  uniform : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c, IsPathFraming e (L σ) b →
    IsPathComplexFraming e (L σ) c → ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
      IsPathFraming e (L τ) b ∧ IsPathComplexFraming e (L τ) c ∧
        IsGluedFraming e (L τ) b fα (switchEarly R) ∧ IsGluedFraming e (L τ) c fβ (switchLate R)

/-- **The sign of one framing is constant near each parameter.** -/
theorem IsSwitchableFamily.eventually_isPathSign {L : ℝ → ℝ → Pair M → Pair M}
    (h : IsSwitchableFamily e L fα fβ) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1)
    (hb : IsPathFraming e (L σ₀) bA) {s : ℤ} (hs : IsPathSign e (L σ₀) bA fα fβ s) :
    ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] σ₀, IsPathFraming e (L σ) bA ∧ IsPathSign e (L σ) bA fα fβ s := by
  obtain ⟨c, hc⟩ := (h.switchable σ₀ hσ₀).exists_complex
  obtain ⟨R, hR⟩ := h.uniform σ₀ hσ₀ bA c hb hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hR
  have key : ∀ σ ∈ Metric.ball σ₀ ε ∩ Icc (0 : ℝ) 1,
      IsPathFraming e (L σ) bA ∧ IsPathSign e (L σ) bA fα fβ s := by
    intro σ₁ hσ₁
    set γ : ℝ → ℝ := fun r => (1 - r) * σ₀ + r * σ₁ with hγ
    have hm : MapsTo γ (Icc 0 1) (Metric.ball σ₀ ε ∩ Icc (0 : ℝ) 1) := fun r hr => by
      have hconv : Convex ℝ (Metric.ball σ₀ ε ∩ Icc (0 : ℝ) 1) :=
        (convex_ball σ₀ ε).inter (convex_Icc 0 1)
      simpa [hγ] using hconv ⟨Metric.mem_ball_self hε, hσ₀⟩ hσ₁ (sub_nonneg.2 hr.2) hr.1
        (sub_add_cancel 1 r)
    have hf : IsLocallyFramedFamily e fun r => L (γ r) := fun r hr p => by
      obtain ⟨hlin, g, V, hV, hg⟩ := (h.switchable _ (hm hr).2).framed p
      refine ⟨hlin, ?_⟩
      obtain ⟨W, hW, hgW⟩ := h.stable _ (hm hr).2 p g (hg.1 p (mem_of_mem_nhds hV))
      have hF : Continuous fun z : ℝ × ℝ × ℝ => (γ z.1, z.2) := by fun_prop
      have hto : MapsTo (fun z : ℝ × ℝ × ℝ => (γ z.1, z.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
          (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => ⟨(hm hz.1).2, mem_univ _⟩
      refine ⟨g, _, hF.continuousWithinAt.tendsto_nhdsWithin hto hW, ?_⟩
      exact hgW.comp (γ := fun z : ℝ × ℝ × ℝ => (γ z.1, z.2)) hF.continuousOn fun _ hz => hz
    have hgl : ∀ x y p, (∀ r ∈ Icc (0 : ℝ) 1, (gluedBorder x y p).IsFraming
          (switchOperator (L (γ r)) p) (orientationSubmodule e) (orientationSubmodule e)
          (evalForms M)) →
        IsGluedFamily e (fun r => L (γ r)) (fun _ => x) (fun _ => y) fun _ => p := by
      intro x y p hfr r₀ hr₀
      obtain ⟨W, hW, hgW⟩ := h.stable _ (hm hr₀).2 p _ (hfr r₀ hr₀)
      have hF : Continuous fun r => (γ r, p) := by fun_prop
      have hto : MapsTo (fun r => (γ r, p)) (Icc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        fun r hr => ⟨(hm hr).2, mem_univ _⟩
      refine ⟨gluedBorder x y p, (fun r => (γ r, p)) ⁻¹' W ∩ Icc 0 1,
        inter_mem (hF.continuousWithinAt.tendsto_nhdsWithin hto hW) self_mem_nhdsWithin,
        hgW.comp (γ := fun r => (γ r, p)) hF.continuousOn fun _ hz => hz.1,
        fun r hr => ⟨hfr r hr.2, ?_⟩⟩
      rw [SingularInstanton.relSign_self (hfr r hr.2) (Submodule.zero_mem _)
          (Submodule.zero_mem _) (by simpa using (hf r hr.2 p).1.map_zero),
        SingularInstanton.relSign_self (hfr r₀ hr₀) (Submodule.zero_mem _)
          (Submodule.zero_mem _) (by simpa using (hf r₀ hr₀ p).1.map_zero)]
    have hp : ((R, 0) : ℝ × ℝ) ∈ switchEarly R := show 0 + R ≤ R by linarith
    have hq : ((0, R) : ℝ × ℝ) ∈ switchLate R := show 0 + R ≤ R by linarith
    have h₀ : σ₀ ∈ Metric.ball σ₀ ε ∩ Icc (0 : ℝ) 1 := ⟨Metric.mem_ball_self hε, hσ₀⟩
    obtain ⟨hb₀, hc₀, hE₀, hT₀⟩ := hball h₀
    obtain ⟨hb₁, hc₁, hE₁, hT₁⟩ := hball hσ₁
    obtain ⟨s₀, -, hs₀⟩ := exists_switchSign (h.switchable σ₀ hσ₀).framed hE₀ hT₀
    obtain ⟨s₁, -, hs₁⟩ := exists_switchSign (h.switchable σ₁ hσ₁.2).framed hE₁ hT₁
    obtain rfl := (h.switchable σ₀ hσ₀).isPathSign_unique hb hs ⟨c, hc₀, R, hs₀⟩
    have heq : s₀ = s₁ := by
      refine transportSign_switch_eq_of_family hf
        (x := fun _ => bA) (y := fun _ => fα) (x' := fun _ => c) (y' := fun _ => fβ)
        (P := fun _ => (R, 0)) (Q := fun _ => (0, R)) continuous_const continuous_const
        (hgl _ _ _ fun r hr => (hball (hm hr)).2.2.1.isFraming hp)
        (hgl _ _ _ fun r hr => (hball (hm hr)).2.2.2.isFraming hq) ?_ ?_
      · simpa [hγ] using hs₀ _ hp _ hq
      · simpa [hγ] using hs₁ _ hp _ hq
    exact ⟨hb₁, c, hc₁, R, heq ▸ hs₁⟩
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds σ₀ hε))
    self_mem_nhdsWithin) key

/-- The paths `L x` are glued from `L₁` at `a x` and `L₂` at `b x`, far apart: they are
switchable and their glued borders frame, complex if the pieces are, and keep their signs. -/
structure IsGluedPath {X : Type*} (e : OrientedFrame o) (l : Filter X)
    (L₁ L₂ : ℝ → Pair M → Pair M) (L : X → ℝ → Pair M → Pair M) (a b : X → ℝ)
    (fα fβ fγ : Border (PairPath M) (PairPath M)) : Prop where
  gap : Tendsto (fun x => b x - a x) l atTop
  switchable : ∀ᶠ x in l, IsSwitchable e (L x) fα fγ
  glued : ∀ x₁ x₂ c₁ c₂, IsPathFraming e L₁ x₁ → IsPathFraming e L₂ x₂ →
    IsPathComplexFraming e L₁ c₁ → IsPathComplexFraming e L₂ c₂ →
    IsGluedPiece e l L₁ L a (fun x => x₂.transport (shift (b x)) (shift (-b x))) ∧
      IsGluedPiece e l L₂ L b (fun x => c₁.transport (shift (a x)) (shift (-a x))) ∧
      ∃ R, ∀ᶠ x in l, IsPathFraming e (L x) (gluedBorder x₂ x₁ (b x, a x)) ∧
        IsPathComplexFraming e (L x) (gluedBorder c₁ c₂ (a x, b x)) ∧
        IsGluedFraming e (L x) (gluedBorder x₂ x₁ (b x, a x)) fα (switchEarly (R - a x)) ∧
        IsGluedFraming e (L x) (gluedBorder x₂ c₁ (b x, a x)) fβ
          (switchLate (a x + R) ∩ switchEarly (R - b x)) ∧
        IsGluedFraming e (L x) (gluedBorder c₁ c₂ (a x, b x)) fγ (switchLate (R + b x))

/-- **Signs multiply along glued paths.** -/
theorem IsGluedPath.eventually_isPathSign {X : Type*} {l : Filter X}
    {L₁ L₂ : ℝ → Pair M → Pair M} {L : X → ℝ → Pair M → Pair M} {a b : X → ℝ}
    (h : IsGluedPath e l L₁ L₂ L a b fα fβ fγ) {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hx₁ : IsPathFraming e L₁ x₁) (hx₂ : IsPathFraming e L₂ x₂) {s t : ℤ}
    (hs : IsPathSign e L₁ x₁ fα fβ s) (ht : IsPathSign e L₂ x₂ fβ fγ t) (hsu : IsUnit s)
    (htu : IsUnit t) :
    ∀ᶠ x in l, IsPathFraming e (L x) (gluedBorder x₂ x₁ (b x, a x)) ∧
      IsPathSign e (L x) (gluedBorder x₂ x₁ (b x, a x)) fα fγ (s * t) := by
  obtain ⟨c₁, hc₁, R₁, h₁⟩ := hs
  obtain ⟨c₂, hc₂, R₂, h₂⟩ := ht
  obtain ⟨hp₁, hp₂, R₀, hR₀⟩ := h.glued x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂
  set R := max R₀ (max R₁ R₂)
  have r₀ : R₀ ≤ R := le_max_left _ _
  have r₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have r₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have heven : Even (x₂.m * c₁.m + x₂.n * c₁.n) := by
    obtain ⟨k, l, ψ, Q, N, rfl, -⟩ := hc₁
    exact ((even_two.mul_left k).mul_left _).add ((even_two.mul_left l).mul_left _)
  have key := eventually_transportSign_glued_reversed (R := R) hsu htu h.gap
    (fun p hp q hq => h₁ p (switchEarly_anti r₁ hp) q (switchLate_anti r₁ hq))
    (fun p hp q hq => h₂ p (switchEarly_anti r₂ hp) q (switchLate_anti r₂ hq))
    (h.switchable.mono fun x hx => hx.framed) hp₁ hp₂
    (hR₀.mono fun x hx => hx.2.2.1.mono (switchEarly_anti (by linarith)))
    (hR₀.mono fun x hx => hx.2.2.2.1.mono
      (inter_subset_inter (switchLate_anti (by linarith)) (switchEarly_anti (by linarith))))
    (hR₀.mono fun x hx => hx.2.2.2.2.mono (switchLate_anti (by linarith))) heven
  filter_upwards [key, hR₀] with x hx hx₀
  refine ⟨hx₀.1, _, hx₀.2.1, max (R - a x) (R + b x), fun p hp q hq => ?_⟩
  exact hx p (switchEarly_anti (le_max_left _ _) hp) q (switchLate_anti (le_max_right _ _) hq)

section Trajectory

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {A : ℝ → Form M} {s σ : ℤ}

/-- Without deformation the operator of the path of Hessians is the linearised operator. -/
theorem pathOperator_hessian_zero (A : ℝ → Form M) :
    pathOperator (fun t => hessian P π (A t)) (fun _ => 0) = linearizedOperator P π A := by
  funext u t
  simp [pathOperator, deformedOperator, linearizedOperator, sub_eq_add_neg]

variable (h : IsSwitchable e (fun t => hessian P π (A t)) fα fβ)
include h

/-- **The sign of a path glues**, for every complex framing. -/
theorem IsSwitchable.gluesWithSign {c : Border (PairPath M) (PairPath M)}
    (hb : IsPathFraming e (fun t => hessian P π (A t)) bA)
    (hc : IsPathComplexFraming e (fun t => hessian P π (A t)) c)
    (hs : IsPathSign e (fun t => hessian P π (A t)) bA fα fβ s) :
    GluesWithSign P π bA c fα fβ A s := by
  obtain ⟨R, hE, hT⟩ := h.exists_glued bA c hb hc
  obtain ⟨s', -, hs'⟩ := exists_switchSign h.framed hE hT
  obtain rfl := h.isPathSign_unique hb hs ⟨c, hc, R, hs'⟩
  refine ⟨R / 2, fun T hT' => ?_⟩
  have key := hs' (T, -T) (show -T + R ≤ T by linarith) (-T, T) (show -T + R ≤ T by linarith)
  rw [coe_orientationSubmodule] at key
  have hop : (fun r : ℝ => switchOperator (fun t => hessian P π (A t))
      ((1 - r) • (T, -T) + r • (-T, T))) = fun r =>
      pathOperator (fun t => hessian P π (A (switchTime T r t)))
        fun t => Real.smoothTransition (-switchTime (-T) r t) := by
    funext r
    simp only [switchOperator, switchTime, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    congr 1
    · funext t; congr 2; ring
    · funext t; congr 1; ring
  rw [hop] at key
  simpa [gluedBorder] using key

/-- **The sign of a trajectory is that of its path** and of any framing by one equation which is
positive on the velocity. -/
theorem IsSwitchable.eq_of_isTrajectorySign (hσ : IsTrajectorySign P π fα fβ A σ)
    (hm : bA.m = 0) (hn : bA.n = 1) (hb : IsPathFraming e (fun t => hessian P π (A t)) bA)
    (hpos : IsPositiveOn bA (velocity A))
    (hs : IsPathSign e (fun t => hessian P π (A t)) bA fα fβ s) : s = σ := by
  obtain ⟨c, hc⟩ := h.exists_complex
  refine hσ.2.2 bA c ⟨hm, hn, ?_, hpos, ?_⟩ s (h.isUnit_of_isPathSign hb hs)
    (h.gluesWithSign hb hc hs)
  · rw [← pathOperator_hessian_zero, ← coe_orientationSubmodule]
    exact hb.2
  · rw [← coe_orientationSubmodule]
    exact hc

end Trajectory

end FarTopology.InstantonClosed

end
