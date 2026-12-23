/-
An exchange of states at the boundary whose first and third members have parametrisations which
run along each other.
-/
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.Wall.CapSurgery
import Canon.Lemmas.Skein.Wall.ChartShrink
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Parametrisations of an exchange of states which run along each other

In the picture of an exchange of states at the boundary (`Skein.StatedTangle.IsStateExchangeOff`)
the first member consists, inside the half-ball, of two strands ending on the boundary, and the
third of a cap.  Let the first member have a parametrisation with standard strands
(`Skein.KRel.IsStrandParam`) and the third a parametrisation which fits it
(`Skein.KRel.HasCapParam`): the two run along each other outside the part `x₀ ≤ 5/2` of the
half-ball.  Then the chart of the picture, shrunk along `x₀` so that its half-ball is this part
(`Skein.KRel.exists_chart_zone`), is the chart of a picture of the same exchange of states, and
the two parametrisations run along each other outside its half-ball.  The second member has the
parametrisation of the first, with other states.

Both parametrisations exist: the first member of an exchange of states has a parametrisation
with standard strands (`Skein.KRel.exists_param_standard_strands`), and the surgery at the cap
gives the third member a parametrisation which fits (`Skein.KRel.IsStrandParam.hasCapParam`).

## Main statements

* `Skein.IsTangleParam.mem_interior_coreDom`: a parameter of a core whose point is not over the
  end locus is an interior parameter.
* `Skein.StatedTangle.exists_param_runsAlong_of_hasCapParam`: the exchange of states in the
  shrunk chart, with its two parametrisations as a family over `Fin 2`.
* `Skein.StatedTangle.exists_param_runsAlong_of_isStateExchange`: every exchange of states is
  one whose first and third members have parametrisations which run along each other outside
  the half-ball of its picture.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A parameter of a core of a boundary tangle whose point does not lie over the end locus is
an interior parameter. -/
theorem IsTangleParam.mem_interior_coreDom {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam I X c a) {x : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ KRel.coreDom (n := n) (m := m) x) (hX : (KRel.core c a x s).1 ∉ X) :
    s ∈ interior (KRel.coreDom (n := n) (m := m) x) := by
  rcases x with i | j
  · change s ∈ interior (univ : Set ℝ)
    rw [interior_univ]
    trivial
  · change s ∈ interior (Icc (0 : ℝ) 1)
    rw [interior_Icc]
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    have hne : ∀ t ∈ ({0, 1} : Set ℝ), s ≠ t := by
      rintro t ht rfl
      exact hX (hp.2.1 j s ht 0 (by simp)).1
    exact ⟨lt_of_le_of_ne hs'.1 (hne 0 (by simp)).symm, lt_of_le_of_ne hs'.2 (hne 1 (by simp))⟩

namespace StatedTangle

open KRel

variable [IsManifold I ∞ S]

/-- **An exchange of states whose third member has a parametrisation which fits the standard
strands of the first.**  Let `T₁`, `T₂`, `T₃` be the members of an exchange of states in the
picture of the chart `ψ` and the change of heights `f`, let `T₁` have a parametrisation with
standard strands and let `T₃` have a parametrisation which fits it.  Then the three tangles are
the members of an exchange of states in the picture of a chart whose half-ball is the part
`x₀ ≤ 5/2` of the half-ball of `ψ`; the first two members have the given parametrisation of
`T₁`; and the parametrisations of `T₁` and `T₃` run along each other at all parameters whose
core point is outside the new half-ball and not over the boundary, the transversals through
the points of the new half-ball lying in it. -/
theorem exists_param_runsAlong_of_hasCapParam {o : Manifold.Orientation I S} {W : Set S}
    {μ ν : ℤˣ} {T₁ T₂ T₃ : StatedSurfaceTangle I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m}
    {eu el : Bool} {μu μl : ℝ} (hs : IsStrandParam o ψ f c a ju jl eu el μu μl)
    {σ : Fin m → Bool → ℤˣ} (hT₁ : T₁ = StatedTangle.ofParam hs.param σ)
    (hoff : Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' W))
    (h₃ : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : T₁.1.1 \ Prod.map ψ f '' standardHalfBall =
      T₃.1.1 \ Prod.map ψ f '' standardHalfBall)
    (h₂ : T₂.1.1 = T₁.1.1)
    (hno : NoEndBetween I T₃.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    (he₁ : T₁.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    (he₂ : T₂.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ)
    (hcap : HasCapParam I ψ f c a T₃) :
    ∃ (T₁' T₂' T₃' : StatedSurfaceTangle I S) (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
      (n m : Fin 2 → ℕ) (c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
      (a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ) (σ₁ σ₂ : Fin (m 0) → Bool → ℤˣ)
      (σ₃ : Fin (m 1) → Bool → ℤˣ) (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)),
      T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧
      T₁' = StatedTangle.ofParam (hc 0) σ₁ ∧ T₂' = StatedTangle.ofParam (hc 0) σ₂ ∧
      T₃' = StatedTangle.ofParam (hc 1) σ₃ ∧
      IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
      Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' W) ∧
      T₁'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
      T₃'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
      T₁'.1.1 \ Prod.map ψ f '' standardHalfBall = T₃'.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      NoEndBetween I T₃'.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
      T₁'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      T₂'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ ∧
      (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c k) (a k) x (s, t) ∈ Prod.map ψ f '' standardHalfBall →
        ∀ t' ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t') ∈ Prod.map ψ f '' standardHalfBall) ∧
      ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∉ Prod.map ψ f '' standardHalfBall →
        (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s := by
  obtain ⟨n₃, m₃, c₃, a₃, σ₃, hp₃, hT₃, htr₃, hrun, hrun₃⟩ := hcap
  have hp := hs.param
  have hB : T₁.1.1 = bandSystemSet c a := by rw [hT₁]; rfl
  -- the chart whose half-ball is the part `x₀ ≤ 5/2` of the half-ball
  obtain ⟨ψ', hψ', hball, h₁', h₃', hout', hup, hlow, h0⟩ :=
    exists_chart_zone hs.chart hs.height (hB ▸ hs.inter) h₃ hout
  -- the states of the second member on the parametrisation of the first
  obtain ⟨σ₂, hσ₂⟩ := T₂.exists_labels_of_bandSystemSet_eq hp (h₂.trans hB)
  have hT₂ : T₂ = StatedTangle.ofParam hp σ₂ := Subtype.ext (Prod.ext (h₂.trans hB) hσ₂)
  -- the two parametrisations as a family
  let P : Fin 2 → Σ n m : ℕ, (Fin n → ℝ × ℝ → S × ℝ) × (Fin m → ℝ × ℝ → S × ℝ) :=
    ![⟨n, m, c, a⟩, ⟨n₃, m₃, c₃, a₃⟩]
  refine ⟨T₁, T₂, T₃, ψ', f, fun k => (P k).1, fun k => (P k).2.1, fun k => (P k).2.2.1,
    fun k => (P k).2.2.2, σ, σ₂, σ₃, Fin.forall_fin_two.2 ⟨hp, hp₃⟩,
    TangleStack.isotopic_refl T₁, TangleStack.isotopic_refl T₂, TangleStack.isotopic_refl T₃,
    hT₁, hT₂, hT₃, hψ', hs.height, ?_, h₁', h₃', hout', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hball]
    exact hoff.mono_left (image_mono inter_subset_left)
  · rw [hup, hlow, h0]
    exact hno
  · rw [hup, hlow]
    exact he₁
  · rw [hup, hlow]
    exact he₂
  · rw [hball]
    exact Fin.forall_fin_two.2
      ⟨fun x s hx t ht hm t' ht' => hs.transversal_mem x hx ht ht' hm,
        fun x s hx t ht hm t' ht' => htr₃ x s hx t ht t' ht' hm⟩
  · rw [hball]
    exact Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2
          ⟨fun x s hx _ hb => RunsAlongAt.refl c a (hp.mem_interior_coreDom hx hb), hrun⟩,
        Fin.forall_fin_two.2
          ⟨hrun₃, fun x s hx _ hb => RunsAlongAt.refl c₃ a₃ (hp₃.mem_interior_coreDom hx hb)⟩⟩

/-- **An exchange of states with parametrisations which run along each other.**  An exchange
of states is isotopic, member by member, to an exchange of states with the same kind of chart
(off the wall if the first one is) whose first and third members have parametrisations which
run along each other at all parameters whose core point is outside the half-ball and not over
the boundary, the transversals through the points of the half-ball lying in the half-ball; the
second member has the parametrisation of the first. -/
theorem exists_param_runsAlong_of_isStateExchange [FiniteDimensional ℝ E] [T2Space S]
    (o : Manifold.Orientation I S) {W : Set S} (_ : IsWallCurve I W) (μ ν : ℤˣ)
    {T₁ T₂ T₃ : StatedSurfaceTangle I S} (h : IsStateExchangeOff o W μ ν T₁ T₂ T₃) :
    ∃ (T₁' T₂' T₃' : StatedSurfaceTangle I S) (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
      (n m : Fin 2 → ℕ) (c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ)
      (a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ) (σ₁ σ₂ : Fin (m 0) → Bool → ℤˣ)
      (σ₃ : Fin (m 1) → Bool → ℤˣ) (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)),
      T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧
      T₁' = StatedTangle.ofParam (hc 0) σ₁ ∧ T₂' = StatedTangle.ofParam (hc 0) σ₂ ∧
      T₃' = StatedTangle.ofParam (hc 1) σ₃ ∧
      IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
      Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' W) ∧
      T₁'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
      T₃'.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
      T₁'.1.1 \ Prod.map ψ f '' standardHalfBall = T₃'.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      NoEndBetween I T₃'.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
      T₁'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      T₂'.1.2 = addEnds T₃'.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ ∧
      (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c k) (a k) x (s, t) ∈ Prod.map ψ f '' standardHalfBall →
        ∀ t' ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t') ∈ Prod.map ψ f '' standardHalfBall) ∧
      ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∉ Prod.map ψ f '' standardHalfBall →
        (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s := by
  obtain ⟨ψ, f, hψ, hf, hoff, h₁, h₃, hout, h₂, hno, he₁, he₂⟩ := h
  obtain ⟨n, m, c, a, σ, ju, jl, eu, el, μu, μl, hs, hT₁⟩ :=
    exists_param_standard_strands hψ hf h₁
  have hB : T₁.1.1 = bandSystemSet c a := by rw [hT₁]; rfl
  exact exists_param_runsAlong_of_hasCapParam hs hT₁ hoff h₃ hout h₂ hno he₁ he₂
    (hs.hasCapParam h₃ (hB ▸ hout))

end StatedTangle

end Skein
