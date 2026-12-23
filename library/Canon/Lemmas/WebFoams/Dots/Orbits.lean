/-
Smooth invariant functions tell apart the orbits of a compact group; conjugate families of
quaternions and rotations.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Superposition

/-!
# Orbits and smooth invariant functions

The mean over a compact group of a function which is positive at one vector and zero on an orbit is
a smooth invariant function.  So smooth invariant functions tell the orbits of a linear action
apart.  Hence two families of quaternions and of endomorphisms of `ℝ³` are conjugate under one unit
quaternion if all smooth invariant functions of finitely many members have equal values at them.

## Main results

* `WebFoams.exists_invariant_ne`: a smooth invariant function with different values.
* `WebFoams.exists_conj`: families with equal invariants are conjugate.
-/

open scoped ContDiff Quaternion Topology
open Set MeasureTheory Metric InstantonWeb
open FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel
open FurtherProofs.InstantonKnot (contDiff_integral_comp)
open FurtherProofs.InstantonKnot.Official (contDiff_conjTurn)

set_option maxSynthPendingDepth 3

noncomputable section

namespace WebFoams

/-- **Smooth invariant functions tell orbits apart.** -/
theorem exists_invariant_ne {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : G → V →ₗ[ℝ] V} (ha : Continuous fun p : G × V => a p.1 p.2) (hone : ∀ v, a 1 v = v)
    (hmul : ∀ g h v, a (g * h) v = a g (a h v)) {x y : V} (hxy : ∀ g, a g x ≠ y) :
    ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ (∀ g v, f (a g v) = f v) ∧ f x ≠ f y := by
  borelize G
  let μ : Measure G := Measure.haar
  have ha' (v : V) : Continuous fun g => a g⁻¹ v :=
    ha.comp (by fun_prop : Continuous fun g => (g⁻¹, v))
  have hO : (range fun g => a g⁻¹ x)ᶜ ∈ 𝓝 y :=
    (isCompact_range (ha' x)).isClosed.isOpen_compl.mem_nhds fun ⟨g, hg⟩ => hxy _ hg
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 hO
  let φ : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let L : V →ₗ[ℝ] C(G, V) :=
    { toFun := fun v => ⟨fun g => a g⁻¹ v, ha' v⟩
      map_add' := fun v w => by ext; simp
      map_smul' := fun c v => by ext; simp }
  refine ⟨fun v => ∫ g, φ (a g⁻¹ v) ∂μ, contDiff_infty.2 fun n => ?_, fun h v => ?_, ?_⟩
  · exact (contDiff_integral_comp μ φ.contDiff).comp (LinearMap.toContinuousLinearMap L).contDiff
  · refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_))
      (integral_mul_left_eq_self (fun g => φ (a g⁻¹ v)) h⁻¹)
    simp [mul_inv_rev, hmul]
  · refine (Eq.trans_lt (integral_eq_zero_of_ae (.of_forall fun g => ?_))
      (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
        (φ.continuous.comp (ha' y)) (.of_compactSpace _) (fun g => φ.nonneg) ?_)).ne
    · exact φ.zero_of_le_dist (not_lt.1 fun h => hrO (mem_closedBall.2 h.le) ⟨g, rfl⟩)
    · simp [hone, φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]

/-- Quaternions and endomorphisms of `ℝ³` under conjugation by a quaternion. -/
private def conjAction (k l : ℕ) (g : unitary ℍ[ℝ]) :
    (Fin k → ℍ[ℝ]) × (Fin l → End3) →ₗ[ℝ] (Fin k → ℍ[ℝ]) × (Fin l → End3) where
  toFun p := (fun i => g * p.1 i * star (g : ℍ[ℝ]), fun i => conjTurn g * p.2 i * star (conjTurn g))
  map_add' p q := by ext1 <;> ext1 <;> simp [mul_add, add_mul]
  map_smul' c p := by ext1 <;> ext1 <;> simp

/-- A unit quaternion with its rotation. -/
private theorem lifts (g : unitary ℍ[ℝ]) : LiftsRotation g (conjTurn g) :=
  liftsRotation_conjTurn (CStarRing.norm_coe_unitary g)

/-- **Families with equal invariants are conjugate.**  If all smooth invariant functions of finitely
many members have equal values at two families of quaternions and endomorphisms, then one unit
quaternion carries the first to the second. -/
theorem exists_conj {κ τ : Type*} {u u' : κ → ℍ[ℝ]} {v v' : τ → End3}
    (h : ∀ (k l : ℕ) (s : Fin k → κ) (t : Fin l → τ) (f : (Fin k → ℍ[ℝ]) × (Fin l → End3) → ℝ),
      ContDiff ℝ ∞ f → (∀ {g r}, LiftsRotation g r → ∀ a b,
        f (fun i => g * a i * star g, fun i => r * b i * star r) = f (a, b)) →
        f (u ∘ s, v ∘ t) = f (u' ∘ s, v' ∘ t)) :
    ∃ g r, LiftsRotation g r ∧ (∀ i, g * u i * star g = u' i) ∧ ∀ i, r * v i * star r = v' i := by
  have hturn : Continuous conjTurn := contDiff_conjTurn.continuous
  have : CompactSpace (unitary ℍ[ℝ]) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall 0 1).of_isClosed_subset isClosed_unitary fun g hg =>
      mem_closedBall_zero_iff.2 (CStarRing.norm_of_mem_unitary hg).le)
  -- finitely many members
  have hfin (k l : ℕ) (s : Fin k → κ) (t : Fin l → τ) :
      ∃ g, conjAction k l g (u ∘ s, v ∘ t) = (u' ∘ s, v' ∘ t) := by
    by_contra! hne
    have hone : conjTurn 1 = 1 := eq_of_lifts (lifts 1) liftsRotation_one
    have hmul (g g' : unitary ℍ[ℝ]) : conjTurn (g * g') = conjTurn g * conjTurn g' :=
      eq_of_lifts (lifts (g * g')) (lifts_mul (lifts g) (lifts g'))
    obtain ⟨f, hf, hinv, hfne⟩ := exists_invariant_ne (a := conjAction k l) (by
      simp only [conjAction, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop) (fun p => by simp [conjAction, hone])
      (fun g g' p => by simp [conjAction, hmul, mul_assoc]) hne
    refine hfne (h k l s t f hf fun {g r} hg a b => ?_)
    have hgu : g ∈ unitary ℍ[ℝ] := ⟨(unit_mul_star hg.1).2, (unit_mul_star hg.1).1⟩
    rw [← hinv ⟨g, hgu⟩ (a, b), eq_of_lifts hg (lifts ⟨g, hgu⟩)]
    rfl
  let C : κ ⊕ τ → Set (unitary ℍ[ℝ]) := Sum.elim (fun i => {g | g * u i * star (g : ℍ[ℝ]) = u' i})
    fun i => {g | conjTurn g * v i * star (conjTurn g) = v' i}
  have hC (i : κ ⊕ τ) : IsClosed (C i) := by
    rcases i with i | i
    all_goals exact isClosed_eq (by fun_prop) continuous_const
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hC fun s => by
    obtain ⟨g, hg⟩ := hfin _ _ (fun i => (s.toLeft.equivFin.symm i).1)
      fun i => (s.toRight.equivFin.symm i).1
    refine ⟨g, mem_iInter₂.2 fun i hi => ?_⟩
    rcases i with i | i
    · simpa [C, conjAction] using congrFun (congrArg Prod.fst hg)
        (s.toLeft.equivFin ⟨i, Finset.mem_toLeft.2 hi⟩)
    · simpa [C, conjAction] using congrFun (congrArg Prod.snd hg)
        (s.toRight.equivFin ⟨i, Finset.mem_toRight.2 hi⟩)
  rw [mem_iInter] at hg
  exact ⟨g, _, lifts g, fun i => hg (.inl i), fun i => hg (.inr i)⟩

end WebFoams
