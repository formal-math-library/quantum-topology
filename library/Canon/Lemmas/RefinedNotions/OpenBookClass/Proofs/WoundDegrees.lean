/-
The degrees of the generators of the wound family.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LabelledPotential
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundHandle
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundStepped

/-!
# Degrees of the wound generators

Let the lower circles, the wound family and the cores be a handle triple, and let the loops at the
generators of one class of the wound family have index `2 n - s j`, for their multiplicity `n`
before the last turn and their jump `j` across the longitude.  Then these generators have degrees
that classes of discs change by their index, less `2 n`, and by `s` times their step, and the
triangles from the falling longitude that avoid the points beside its turns keep the degree of the
diagram of the cores.

## Main results

* `RefinedNotions.exists_isStepDegree`: the degrees.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Degeneration FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FurtherProofs.OpenBook FloerTheory.AbsoluteGrading

noncomputable section

namespace RefinedNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {X : Type*} {π : X → Gen F.lower (F.wound (bumpShift n))}
  {b : X → Bool} {s : ℤ}

/-- The multiplicities of a class of discs between the lower circles and the cores agree at the
points beside the last turns. -/
theorem bumpPoint_eq_of_isDomain {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x y} {g : S → ℤ}
    (hg : IsDomain (range ∘ F.lower) (range ∘ F.core) φ g) {i j : ℕ} (hi : i < n) (hj : j < n) :
    g (F.bumpPoint n i) = g (F.bumpPoint n j) := by
  have hU : F.band F.μ ∘ Prod.mk F.s₀ '' Ioo 0 1 ⊆
      offCurves (range ∘ F.lower) (range ∘ F.core) := by
    rintro _ ⟨r, hr, rfl⟩
    have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    exact fun h => h.elim (F.notMem_lower hr1) (F.notMem_core hr1 hr.1.ne')
  have hmem {j : ℕ} (hj : j < n) : F.bumpPoint n j ∈ F.band F.μ ∘ Prod.mk F.s₀ '' Ioo 0 1 := by
    obtain ⟨h, -⟩ := bumpPoint_height hj
    exact ⟨_, ⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩
  exact hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
    F.isCurveFamily_core.isClosed_range (hU (hmem hj)) ((isPreconnected_Ioo.image _
      ((F.isBand F.μ).contMDiff.continuous.comp (Continuous.prodMk_right _)).continuousOn
        ).subset_connectedComponentIn (hmem hj) hU (hmem hi))

/-- **The degrees.** -/
theorem exists_isStepDegree (hn : 3 ≤ n)
    (h : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ)
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.wound (bumpShift n))) {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0)
    (hloop : ∀ x, HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n 1) F.μ (-s) (π x).1)
    (hjoin : ∀ x x', Nonempty (Cls F.lower (F.wound (bumpShift n)) (π x) (π x')))
    (hθ : IsTorsionGenerator (range ∘ F.wound (bumpShift n)) (range ∘ F.core) (F.bumpPoint n 1)
      ⟨_, F.woundTheta_mem (bumpShift n)⟩)
    {M : SymmetricProductSpace S d → ℤ} (hM : ∀ (v v' : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v v') (μ m : ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) (F.bumpPoint n 1) φ m →
          M v - M v' = μ - 2 * m) :
    ∃ deg : X → ℤ, IsStepDegree π b s deg ∧ ∀ x, b x = false → ∀ (v : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
        (torus (range ∘ F.core)) (π x).1 (F.woundTheta (bumpShift n)) v) (m : ℤ),
        HasShiftedIndex (F.bumpPoint n 1) ψ 0 → IsTriangleMultiplicity (F.bumpPoint n (n - 2)) ψ m →
          IsTriangleMultiplicity (F.bumpPoint n (n - 1)) ψ m → M v = deg x := by
  obtain ⟨hS, ha, hb, hc, hab, hac, -⟩ := id h.isPointed
  have := hS.compactSpace
  obtain ⟨ε, hε⟩ := F.exists_isGap
  have hbes := areBeside_bumpPoint hε (n := n) (m := n - 2) (by omega)
  have hoff := wound_returnHeight_add_notMem hε (n := n) (m := n - 2 + 1) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hbes hoff
  have hz : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) := fun h =>
    F.bumpPoint_notMem (by omega) (Or.inl h)
  have hG : ∀ x ∈ range fun x => (π x).1, x ∈ torus (range ∘ F.lower) ∩
      torus (range ∘ F.wound (bumpShift n)) ∧
        HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n 1) F.μ (-s) x := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(π x).2, hloop x⟩
  have hj : ∀ x ∈ range fun x => (π x).1, ∀ x' ∈ range fun x => (π x).1, Nonempty (WhitneyClass
      (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n))) x x') := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    exact hjoin x x'
  obtain ⟨A, hA⟩ := exists_potential ha.isCurveFamily hb.isCurveFamily hab.crosses hz
    (fun h => hoff (Or.inl h)) (hbes.mono fun p hp h => h (Or.inl hp)) hG hj
  have hMC : ∀ (v v' : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v v'),
      HasLabelledIndex F.lower F.core (F.bumpPoint n 1) (F.bumpPoint n (n - 2))
        (F.bumpPoint n (n - 1)) (-s) φ (M v - M v') := fun v v' φ => by
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha.isCurveFamily
      hc.isCurveFamily hac.crosses φ
    obtain ⟨g, hg⟩ := exists_isDomain φ
    have hj {j : ℕ} (hj : j < n) : F.bumpPoint n j ∈ offCurves (range ∘ F.lower) (range ∘ F.core) :=
      fun h => F.bumpPoint_notMem hj (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    have hm := fun {j : ℕ} (h : j < n) => (hg _ (hj h) _).2 rfl
    have e : g (F.bumpPoint n (n - 2)) = g (F.bumpPoint n (n - 1)) :=
      bumpPoint_eq_of_isDomain hg (by omega) (by omega)
    exact ⟨μ, _, _, _, hμ, hm (by omega), hm (by omega), hm (by omega), by
      rw [hM v v' φ μ _ hμ (hm (j := 1) (by omega)), e]
      ring⟩
  obtain ⟨κ, hκ⟩ := h.exists_forall_shiftedIndex_eq hP hne hoff hbes hG
    (F.woundTheta_mem (bumpShift n)) hθ (fun x hx x' hx' => by
      obtain ⟨φ⟩ := hj x hx x' hx'
      exact ⟨φ, hA x hx x' hx' φ⟩) hMC
  refine ⟨fun x => κ + A (π x).1 - s * (b x).toNat, fun x x' φ μ g N hμ hg hN => ?_,
    fun x hx v ψ m hψ hm hm' => ?_⟩
  · obtain ⟨μ', m₁, m₂, m₃, hμ', h₁, h₂, h₃, e⟩ := hA _ (mem_range_self x) _ (mem_range_self x') φ
    have hm := fun {j : ℕ} (h : j < n) => hg (F.bumpPoint n j) fun h' =>
      F.bumpPoint_notMem h (Or.inl h')
    rw [(hm (by omega) _).1 h₁, (hm (by omega) _).1 h₂, (hm (by omega) _).1 h₃,
      (DiagramClasses.existsUnique_hasClassMaslovIndex ha.isCurveFamily hb.isCurveFamily
        hab.crosses φ).unique hμ' hμ] at e
    show κ + A (π x).1 - s * (b x).toNat - (κ + A (π x').1 - s * (b x').toNat) = _
    linear_combination e + s * hN
  · have := hκ _ (mem_range_self x) v ψ 0 m m hψ hm hm'
    show M v = κ + A (π x).1 - s * (b x).toNat
    rw [hx, Bool.toNat_false, Nat.cast_zero]
    linear_combination this

end RefinedNotions

end
