import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Topology.BranchedCover.Simple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tube meridians are meridians

* `Knot.Tube.exists_chart`: about a point of a component, a tubular neighbourhood `T` of a link is a
  chart in which the link is the axis.
* `Knot.Tube.exists_isMeridianAt`: in a tubular neighbourhood `T` of a link, the boundary circle
  `s ↦ T i (t, exp (2 π i s))` of the disc over each point of a component is a meridian.
-/

open Set Topology
open scoped Manifold

noncomputable section

/-- The map `r ↦ t + 2 arctan r` is open. -/
theorem isOpenMap_add_two_mul_arctan (t : ℝ) : IsOpenMap fun r : ℝ => t + 2 * Real.arctan r := by
  have h : IsOpenEmbedding (fun r : ℝ => ((Real.tanOrderIso.symm.toHomeomorph r : _) : ℝ)) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  exact ((Homeomorph.addLeft t).isOpenMap.comp
    ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap)).comp h.isOpenMap

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- In a tubular neighbourhood of a link, the discs over the points of a component that are not
opposite to a given one form a chart in which the link is the axis. -/
theorem exists_chart (T : Tube L) (i : Fin n) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph M (ℂ × ℝ), e.target = univ ∧
      (∀ z ∈ e.source, z ∈ L.carrier ↔ (e z).1 = 0) ∧ ∀ w, e.symm (w, 0) = T i (t, w) := by
  let g : ℂ × ℝ → M := fun q => T i (t + 2 * Real.arctan q.2, q.1)
  have hcont : Continuous g := (T.contMDiff i).continuous.comp
    ((continuous_const.add (continuous_const.mul
      (Real.continuous_arctan.comp continuous_snd))).prodMk continuous_fst)
  have hopen : IsOpenMap g := (T.isOpenMap i).comp
    (((isOpenMap_add_two_mul_arctan t).prodMap IsOpenMap.id).comp
      (Homeomorph.prodComm ℂ ℝ).isOpenMap)
  have hinj : Function.Injective g := fun a b hab => by
    obtain ⟨-, hw, k, hk⟩ := T.injective hab
    refine Prod.ext hw (Real.arctan_injective ?_)
    have ha := Real.arctan_mem_Ioo a.2
    have hb := Real.arctan_mem_Ioo b.2
    have hπ := Real.pi_pos
    have h0 : k = 0 := by
      by_contra hk0
      rcases Int.lt_or_gt_of_ne hk0 with h | h
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [ha.1, ha.2, hb.1, hb.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith [ha.1, ha.2, hb.1, hb.2]
    rw [h0] at hk
    push_cast at hk
    linarith
  let e := ((IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    hopen).toOpenPartialHomeomorph g).symm
  have ht : e.target = univ := rfl
  have hB : ∀ z ∈ e.source, z ∈ L.carrier ↔ (e z).1 = 0 := by
    intro z hz
    have hgz : g (e z) = z := e.left_inv hz
    constructor
    · intro hc
      obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      obtain ⟨x, hx⟩ := hj
      exact (T.injective (hgz.trans (hx.symm.trans (T.core j x).symm))).2.1
    · intro h0
      refine mem_iUnion.2 ⟨i, t + 2 * Real.arctan (e z).2, ?_⟩
      rw [← T.core, ← h0]
      exact hgz
  refine ⟨e, ht, hB, fun w => ?_⟩
  change g (w, (0 : ℝ)) = _
  simp [g]

/-- The boundary circle of the disc of a tube over a point of a component is a meridian of the
link. -/
theorem exists_isMeridianAt (T : Tube L) (i : Fin n) (t : ℝ) :
    ∃ (y : ↥L.carrierᶜ) (m : Path y y),
      (∀ s : unitInterval, (m s : M) = T i (t, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))) ∧
      IsMeridianAt L.carrier (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) := by
  obtain ⟨e, ht, hB, he⟩ := T.exists_chart i t
  exact ⟨_, (e.toFlatChart ht hB).meridian,
    fun s => (e.coe_toFlatChart_meridian ht hB s).trans (he _), e, _, _, Path.refl _, ht, hB,
    fun s => e.coe_toFlatChart_meridian ht hB s,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

end Knot.Tube
