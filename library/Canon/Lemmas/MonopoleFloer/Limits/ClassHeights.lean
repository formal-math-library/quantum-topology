/-
Heights for lines between finitely many critical classes.
-/
import Canon.Lemmas.MonopoleFloer.Limits.LineOrbits
import Canon.Lemmas.Topology.BrokenLines.Basic

/-!
# Lines between finitely many classes

Let lines on the blow-up run between rest points in finitely many classes, and let a function of the
classes fall along the lines that move.  Then the number of the classes which are lower is a height
that falls along the lines.

## Main definitions

* `MonopoleFloer.CriticalClass.IsRestPoint a x`: the triple `x` is a rest point in the class `a`.
* `MonopoleFloer.classOrbits hT hJ F`: the orbits of the rest points in the classes `F`.

## Main result

* `MonopoleFloer.exists_isDescending`: **the height falls**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction OrbitSpace)
open BrokenLines (IsDescending)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : Field Y → Field Y}

/-- The triple `x` is a rest point of the flow in Coulomb gauge, over a critical point in the class
`a`. -/
structure CriticalClass.IsRestPoint (a : CriticalClass e.isFrame u q)
    (x : FrameFields e.isFrame SpinorPair) : Prop where
  coulombField_eq_zero : coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0
  radius_nonneg : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius
  isRepresentedBy :
    a.IsRepresentedBy e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2)

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} (hJ : IsCircleAction b lam J)
  (F : Set (CriticalClass e.isFrame u q))

/-- The orbits of the rest points in the classes `F`. -/
def classOrbits : Set (OrbitSpace hJ) :=
  orbitPoint hJ hT '' {x | ∃ a ∈ F, a.IsRestPoint x}

variable {hT hJ F} [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame e.isFrame u q)

include hu hu0 hq

section

variable {a : CriticalClass e.isFrame u q} {x : FrameFields e.isFrame SpinorPair}
  (h : a.IsRestPoint x)
include h

/-- The triple of a rest point. -/
theorem CriticalClass.IsRestPoint.coe_eq :
    ⇑x = extendedSection (0, (pairPoint e.toFun (extendedSection.symm ⇑x).2).toPair) := by
  rw [toPair_pairPoint e.isFrame (isSmoothExtended_symm x.contMDiff).2
    (ne_zero_of_radius_pairPoint_nonneg h.radius_nonneg),
    ← ((coulombField_eq_zero_iff hu hu0 hq h.radius_nonneg).1 h.coulombField_eq_zero).1,
    Prod.mk.eta, LinearEquiv.apply_symm_apply]

/-- The one-form of a rest point is coclosed. -/
theorem CriticalClass.IsRestPoint.orbitAdjoint_eq_zero : orbitAdjoint e.isFrame u 0
    (pairPoint e.toFun (extendedSection.symm ⇑x).2).toPair = 0 := by
  rw [toPair_pairPoint e.isFrame (isSmoothExtended_symm x.contMDiff).2
    (ne_zero_of_radius_pairPoint_nonneg h.radius_nonneg)]
  exact ((coulombField_eq_zero_iff hu hu0 hq h.radius_nonneg).1 h.coulombField_eq_zero).2.2

/-- The orbit of a rest point. -/
theorem CriticalClass.IsRestPoint.isOrbit : a.IsOrbit hT hJ (orbitPoint hJ hT x) :=
  ⟨_, x, h.isRepresentedBy, h.coe_eq hu hu0 hq, rfl⟩

end

omit [T2Space Y] [ConnectedSpace Y] hu hu0 hq in
/-- Zeros of the vector field over the class `a` are rest points. -/
theorem CriticalClass.IsOrbit.isRestPoint {a : CriticalClass e.isFrame u q}
    {x : FrameFields e.isFrame SpinorPair} (h : a.IsOrbit hT hJ (orbitPoint hJ hT x))
    (h0 : coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0)
    (hr : 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius) : a.IsRestPoint x := by
  obtain ⟨c, y, hc, hy, h1⟩ := h
  obtain rfl := hT.embed_injective 2 (congrArg OrbitSpace.point h1)
  refine ⟨h0, hr, ?_⟩
  rwa [hy, LinearEquiv.symm_apply_apply, pairPoint_toPair hc.1.1]

variable (hR : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w)
include hR

/-- **A height for lines between finitely many classes**: the number of the classes which are
lower. -/
theorem exists_isDescending (hF : F.Finite) {K : Type*} [Preorder K]
    (H : CriticalClass e.isFrame u q → K)
    {V : Set (ℝ → FrameFields e.isFrame SpinorPair)}
    (hV : ∀ v ∈ V, FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t))
    (hlim : ∀ v ∈ V, ∃ a ∈ F, ∃ a' ∈ F, ∃ x x', a.IsRestPoint x ∧ a'.IsRestPoint x' ∧
      Tendsto (fun t => orbitPoint hJ hT (v t)) atBot (𝓝 (orbitPoint hJ hT x)) ∧
      Tendsto (fun t => orbitPoint hJ hT (v t)) atTop (𝓝 (orbitPoint hJ hT x')) ∧
      (H a' < H a ∨ ∀ t, v t = v 0)) :
    ∃ h, IsDescending (classOrbits hT hJ F) ((fun v t => orbitPoint hJ hT (v t)) '' V) h ∧
      ∀ (a : CriticalClass e.isFrame u q) p p', a.IsOrbit hT hJ p → a.IsOrbit hT hJ p' →
        h p = h p' := by
  obtain ⟨r, hr, hgap⟩ := exists_forall_dist_orbitPoint hu hu0 hJ hR hq hF
  let h (p : OrbitSpace hJ) : ℕ := {b ∈ F | ∃ a, a.IsOrbit hT hJ p ∧ H b < H a}.ncard
  have hh {a : CriticalClass e.isFrame u q} {p} (ha : a.IsOrbit hT hJ p) :
      h p = {b ∈ F | H b < H a}.ncard := by
    refine congrArg ncard (ext fun b => and_congr_right fun _ => ⟨fun ⟨a', ha', h⟩ => ?_,
      fun h => ⟨a, ha, h⟩⟩)
    rwa [ha.unique hu hu0 hq hR ha' .rfl]
  refine ⟨h, ⟨⟨r, hr, ?_⟩, ?_, ?_, ?_⟩, fun a p p' hp hp' => (hh hp).trans (hh hp').symm⟩
  · rintro _ ⟨x, ⟨a, haF, ha⟩, rfl⟩ _ ⟨x', ⟨a', haF', ha'⟩, rfl⟩
    exact or_iff_not_imp_right.2 fun h1 => (hgap a haF a' haF' _ _ x x' ha.isRepresentedBy
      ha'.isRepresentedBy (ha.coe_eq hu hu0 hq) (ha'.coe_eq hu hu0 hq)
      (ha.orbitAdjoint_eq_zero hu hu0 hq) (ha'.orbitAdjoint_eq_zero hu hu0 hq) (not_le.1 h1)).1
  · rintro _ ⟨v, hv, rfl⟩
    exact continuous_orbitPoint (isJetScale_freeOperator hu hu0 hn hT) (hV v hv)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, haF, a', haF', x, x', hx, hx', h1, h2, -⟩ := hlim v hv
    exact ⟨_, ⟨x, ⟨a, haF, hx⟩, rfl⟩, _, ⟨x', ⟨a', haF', hx'⟩, rfl⟩, h1, h2⟩
  · rintro _ _ ⟨⟨y, -, rfl⟩, ⟨y', -, rfl⟩, _, ⟨v, hv, rfl⟩, hr, t, ht⟩
    obtain ⟨a, haF, a', haF', x, x', hx, hx', h1, h2, h3⟩ := hlim v hv
    have h4 := (hx.isOrbit hu hu0 hq).congr hu hu0 hq hR (tendsto_nhds_unique_inseparable hr.1 h1)
    have h5 := (hx'.isOrbit hu hu0 hq).congr hu hu0 hq hR (tendsto_nhds_unique_inseparable hr.2 h2)
    rcases h3 with h3 | h3
    · rw [hh h4, hh h5]
      exact ncard_lt_ncard ⟨fun s hs => ⟨hs.1, hs.2.trans h3⟩,
        fun h => lt_irrefl _ (h ⟨haF', h3⟩).2⟩ (hF.subset (sep_subset _ _))
    · exact (ht (Metric.inseparable_iff.1 (tendsto_nhds_unique_inseparable
        (tendsto_const_nhds.congr fun s => congrArg (orbitPoint hJ hT) ((h3 t).trans (h3 s).symm))
        hr.1))).elim

end MonopoleFloer
