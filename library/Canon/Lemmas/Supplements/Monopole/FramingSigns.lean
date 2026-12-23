/-
The signs of a trajectory for other framings.
-/
import Canon.Lemmas.InstantonFloer.RelSignSubspace
import Canon.Lemmas.MonopoleFloer.Signs.Existence

/-!
# Signs of trajectories and framings

The sign of a trajectory is found by gluing for a border that orients the trajectory and for
framings of the operators of its ends.  For other framings it changes by their relative signs.  So
it depends on the orientations of the three determinant lines only.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsSigned.mul_eq_relSign`: signs of framings.
* `MonopoleFloer.mul_eq_relSign_of_isGluingSign`: **the signs for other framings.**
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.MonopoleKnot
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- **The signs of two framings of an operator** differ by their relative sign. -/
theorem IsSigned.mul_eq_relSign {δ : ℝ} {hδ : 0 < δ}
    {L : D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume}
    {σ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    {P : ExtendedPath D.Slice → ExtendedPath D.Slice} (hL : L.IsFredholm)
    (hP : (D.slowSpaces hδ (hasRates_mul δ)).Realises P L)
    {𝒟 : Set (D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume)}
    (hσ : Orients 𝒟 σ) (h𝒟 : L ∈ 𝒟) {f f' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    {s s' : ℤ} (hf : f.IsFraming P (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)) (hf' : f'.IsFraming P (weightedPaths D.Slice) (weightedPaths D.Slice)
        (evalForms D.Slice)) (hs : IsSigned hδ L σ f s) (hs' : IsSigned hδ L σ f' s') :
    s' * s = relSign P (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) f' f := by
  have h1 := hs.hasSign.isFraming hP hs.mem_evalForms fun l hl =>
    ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
      fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩
  have h2 := hs'.hasSign.isFraming hP hs'.mem_evalForms fun l hl =>
    ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
      fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩
  obtain ⟨R, hR, rfl⟩ := hs.hasSign
  obtain ⟨R', hR', rfl⟩ := hs'.hasSign
  rw [hσ.mul_eq_sign (hR'.toHasVectors.corner_eq ▸ h𝒟) (hR.toHasVectors.corner_eq ▸ h𝒟)
    hR'.isInvertible hR.isInvertible, ← hR'.relSign_eq hP hL h2 h1 hR]
  exact SingularInstanton.relSign_eq_of_le (U0 := slowPaths D.Slice 0) (T0 := slowPaths D.Slice 0)
    (slowPaths_le hδ.le) (slowPaths_le hδ.le) hf' h2 hf h1

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- Signs of equal products with equal parities. -/
private theorem mul_eq_of_signs {m m' k k' : ℕ} {s s' b b' f f' e g g' rb rf rg : ℤ} (hs : IsUnit s)
    (h : s = (-1) ^ (m * k) * (b * f * (e * g))) (h' : s' = (-1) ^ (m' * k') * (b' * f' * (e * g')))
    (hk : Even k' ↔ Even k) (hb : b' * b = rb) (hf : f' * f = rf) (hg : g' * g = rg) :
    s' * s = (-1) ^ (k * (m + m')) * (rb * rf * rg) := by
  have he : e * e = 1 := Int.isUnit_mul_self (isUnit_of_mul_isUnit_left
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (h ▸ hs))))
  have h1 : (-1 : ℤ) ^ (m' * k') = (-1) ^ (m' * k) := neg_one_pow_congr (by simp [Nat.even_mul, hk])
  rw [h, h', h1, ← hb, ← hf, ← hg, mul_comm k, add_mul, pow_add]
  linear_combination (-1) ^ (m' * k) * (-1) ^ (m * k) * (b' * b) * (f' * f) * (g' * g) * he

/-- A border of the operator of a path and itself orient the path in the same way. -/
private theorem relSign_self (h : AreSwitchedTerms hT q γ K N k' B)
    {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    relSign (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) b b = 1 := by
  have h1 := (switchedOperator_eq_iff (δ := 0) h.haveOperators_zero h.haveOperators_one ⊤ 0).1
  rw [switchedOperator_top_zero] at h1
  exact SingularInstanton.relSign_self hb (slowPaths D.Slice 0).zero_mem
    (slowPaths D.Slice 0).zero_mem h1.map_zero

/-- **The sign of a path** for other borders of its operator and of those of its ends. -/
private theorem mul_eq_relSign_of_isGluingSign (h : AreSwitchedTerms hT q γ K N k' B)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    {b b' f f' g g' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hb' : b'.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hf' : f'.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hg' : g'.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice)) {s s' : ℤ}
    (hs : IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b f g s)
    (hs' : IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b' f' g' s') :
    s' * s = (-1) ^ ((f.m + f.n) * (b.m + b'.m)) *
      (relSign (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
          (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) b' b *
        relSign (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
          (weightedPaths D.Slice) (evalForms D.Slice) f' f *
        relSign (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
          (weightedPaths D.Slice) (evalForms D.Slice) g' g) := by
  have h0 := (eventually_isGluingSign_iff.{0} h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply hgap hb hf hg).and (eventually_isGluingSign_iff.{0}
      h.haveOperators_zero h.haveOperators_one h.isSquareTerm h.adjoint_apply hgap hb' hf' hg')
  have h1 := eventually_exists_areSigns h.isSquareTerm h.adjoint_apply (𝓛 := Bool × Bool)
    fun z => (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)
  have h2 {a c : EReal} {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
      (hf : f.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ a c) (slowPaths D.Slice 0)
        (slowPaths D.Slice 0) (evalForms D.Slice)) :=
    eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
      h.adjoint_apply a c hf
  have h3 := eventually_realises_cylinderOperator h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply
  rw [← switchedOperator_top_zero] at hb hb' ⊢
  rw [← switchedOperator_zero_bot] at hf hf' ⊢
  rw [← switchedOperator_zero_top] at hg hg' ⊢
  obtain ⟨δ, ⟨⟨⟨h0, h0'⟩, σ, hσ⟩, ⟨⟨h4, h4'⟩, h5, h5'⟩, h6, h6'⟩, h3, hδ⟩ :=
    ((h0.and h1).and ((((h2 hb).and (h2 hb')).and ((h2 hf).and (h2 hf'))).and
      ((h2 hg).and (h2 hg')))).and (h3.and self_mem_nhdsWithin) |>.exists
  obtain ⟨e, h7⟩ := hσ.exists_isMultiple (s := (false, true)) (t := (false, false))
    (isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ ⊤)
    (isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm δ ⊥)
  obtain ⟨b₁, hb₁⟩ := h4 hδ (σ (true, true) (true, false))
  obtain ⟨b₂, hb₂⟩ := h4' hδ (σ (true, true) (true, false))
  obtain ⟨f₁, hf₁⟩ := h5 hδ (σ (true, false) (false, false))
  obtain ⟨f₂, hf₂⟩ := h5' hδ (σ (true, false) (false, false))
  obtain ⟨g₁, hg₁⟩ := h6 hδ (σ (true, true) (false, true))
  obtain ⟨g₂, hg₂⟩ := h6' hδ (σ (true, true) (false, true))
  have e1 := (h0 hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true))
    (y' := (false, true)) rfl rfl rfl rfl h7 hb₁ hf₁ hg₁ _).1 hs
  have e2 := (h0' hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true))
    (y' := (false, true)) rfl rfl rfl rfl h7 hb₂ hf₂ hg₂ _).1 hs'
  have t0 := tendsto_coe_add_atTop EReal.zero_ne_bot
  have t1 := tendsto_coe_add_atBot EReal.zero_ne_top
  have t2 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  have t3 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊤) l (𝓝 ⊤) :=
    tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm
  have k1 := hb₁.mul_eq_relSign (h3 hδ ⊤ 0).1 (h3 hδ ⊤ 0).2 (hσ.orients (true, true) (true, false))
    (cylinderOperator_mem t3 t0 t3 t1 rfl rfl) hb hb' hb₂
  have k2 := hf₁.mul_eq_relSign (h3 hδ 0 ⊥).1 (h3 hδ 0 ⊥).2
    (hσ.orients (true, false) (false, false)) (cylinderOperator_mem t0 t2 t1 t2 rfl rfl) hf hf' hf₂
  have k3 := hg₁.mul_eq_relSign (h3 hδ 0 ⊤).1 (h3 hδ 0 ⊤).2 (hσ.orients (true, true) (false, true))
    (cylinderOperator_mem t0 t3 t1 t3 rfl rfl) hg hg' hg₂
  have k4 : relSign (switchedOperator D.isLocalFrameOn D.field q γ 0 ⊥) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice) f' f ≠ 0 := by
    rw [← k2]
    have i1 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left
      (isUnit_of_mul_isUnit_right (e1 ▸ hs.1)))
    have i2 := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left
      (isUnit_of_mul_isUnit_right (e2 ▸ hs'.1)))
    exact (i2.mul i1).ne_zero
  have k5 : f'.n + f.m = f.n + f'.m := by_contra fun k5 => k4 (if_neg fun k6 => k5 k6.2.2)
  refine mul_eq_of_signs hs.1 e1 e2 ?_ k1 k2 k3
  rw [Nat.even_iff, Nat.even_iff]
  omega

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')
  {β f f' g g' : Border (ExtendedPath Y) (ExtendedPath Y)}
  (hβ : β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
    (evalForms Y))
  (hf : f.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
  (hf' : f'.IsFraming (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y))
  (hg : g.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y))
  (hg' : g'.IsFraming (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y))

include hu hu0 hq hγ hc hc' h₀ h₁ hβ hf hf' hg hg'

/-- **The signs of a trajectory for other framings** of its operator and of those of its ends differ
by the relative signs of the framings.  If an odd number of unknowns is added to the border of the
trajectory, then the index of the operator of the start enters. -/
theorem mul_eq_relSign_of_isGluingSign {β' : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hβ' : β'.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)) {s s' : ℤ}
    (hs : IsGluingSign he u q γ β f g s) (hs' : IsGluingSign he u q γ β' f' g' s') :
    s' * s = (-1) ^ ((f.m + f.n) * (β.m + β'.m)) *
      (relSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y) (evalForms Y)
          β' β *
        relSign (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) f' f *
        relSign (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) g' g) := by
  obtain ⟨_, _, _, _, _, _, hB, hgap⟩ :=
    exists_areSwitchedTerms_gap hu hu0 hq hγ hc hc' h₀ h₁
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact SliceDatum.mul_eq_relSign_of_isGluingSign
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hB hgap hβ hβ' hf hf' hg hg'
      hs hs'

/-- **Equivalent framings** of the operators of the ends give a trajectory the same sign. -/
theorem isGluingSign_iff_of_relSign_eq_one
    (h : relSign (endOperator he u q c) (weightedPaths Y) (weightedPaths Y) (evalForms Y) f' f = 1)
    (h' : relSign (endOperator he u q c') (weightedPaths Y) (weightedPaths Y) (evalForms Y) g' g = 1)
    {s : ℤ} : IsGluingSign he u q γ β f' g' s ↔ IsGluingSign he u q γ β f g s := by
  have h2 : relSign (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y) β β = 1 := by
    obtain ⟨_, _, _, _, _, _, hB, -⟩ := exists_areSwitchedTerms_gap hu hu0 hq hγ hc hc' h₀ h₁
    obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
    exact SliceDatum.relSign_self
      (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hB hβ
  have key {s₁ s₂ : ℤ} (h4 : IsGluingSign he u q γ β f g s₁) (h5 : IsGluingSign he u q γ β f' g' s₂) :
      s₂ = s₁ := by
    have h6 := mul_eq_relSign_of_isGluingSign hu hu0 hq hγ hc hc' h₀ h₁ hβ hf hf' hg hg' hβ h4 h5
    rw [h2, h, h', Even.neg_one_pow (by simp), mul_one, mul_one, mul_one] at h6
    exact Int.eq_of_mul_eq_one h6
  obtain ⟨s₁, h4⟩ := exists_isGluingSign hu hu0 hq hγ hc hc' h₀ h₁ hβ hf hg
  obtain ⟨s₂, h5⟩ := exists_isGluingSign hu hu0 hq hγ hc hc' h₀ h₁ hβ hf' hg'
  obtain rfl := key h4 h5
  exact ⟨fun h6 => key h4 h6 ▸ h4, fun h6 => key h6 h5 ▸ h5⟩

end MonopoleFloer
