/-
The fibre and the crossing of a transverse pair, seen over a local homeomorphism.
-/
import Canon.Lemmas.Topology.SliceChart
import Canon.Manifold3.ThurstonNorm.Proofs.PairLift
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Charts of the levels of a transverse pair

Over a local homeomorphism the fibre of the first map of a transverse pair over one is a surface
and the crossing of the two fibres a one-manifold, each with its boundary over the boundary.

## Main results

* `Circle.IsTransversePair.isManifold_fibre`
* `Circle.IsTransversePair.isManifold_crossing`
-/

open scoped Topology Manifold ContDiff
open Set Filter Topology Canon

namespace Circle

/-- In the right half of the circle one is the only point with imaginary part zero. -/
private theorem eq_one_iff_im {z : Circle} (h : 0 < (z : ℂ).re) : z = 1 ↔ (z : ℂ).im = 0 := by
  refine ⟨fun h => by simp [h], fun hi => Circle.ext ?_⟩
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, hi, mul_zero, add_zero] at hn
  refine Complex.ext ?_ (by simp [hi])
  rw [Circle.coe_one, Complex.one_re]
  nlinarith

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  {π : X → N} {f g : C(N, Circle)}

omit [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space X]
  [SecondCountableTopology X] in
/-- A local homeomorphism to a manifold with boundary has charts compatible with it. -/
private theorem exists_posChart (hπ : IsLocalHomeomorph π) {x : X}
    {e : OpenPartialHomeomorph N (EuclideanHalfSpace 3)} (he : π x ∈ e.source) {W : Set N}
    (hW : IsOpen W) (hxW : π x ∈ W) :
    ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace 3), x ∈ c.source ∧
      ∀ y ∈ c.source, π y ∈ e.source ∧ π y ∈ W ∧ c y = e (π y) ∧
        (π y ∈ manifoldBoundary 3 N ↔ (c y).val 0 = 0) := by
  obtain ⟨φ, hx, rfl⟩ := hπ x
  refine ⟨(φ.trans e).restrOpen (φ ⁻¹' W) (hW.preimage hπ.continuous),
    ⟨⟨hx, he⟩, hxW⟩, fun y hy => ?_⟩
  have hys : φ y ∈ e.source := hy.1.2
  refine ⟨hys, hy.2, rfl, ?_⟩
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hys, mem_manifoldBoundary_halfSpace_iff]
  rfl

/-- **The fibre is a surface** with its boundary over the boundary. -/
theorem IsTransversePair.isManifold_fibre (h : IsTransversePair f g) (hπ : IsLocalHomeomorph π)
    {O : Set X} (hO : IsOpen O) :
    IsTopologicalManifoldWithBoundary 2 {x | x ∈ O ∧ f (π x) = 1} ∧
      ∀ y : {x | x ∈ O ∧ f (π x) = 1},
        y ∈ manifoldBoundary 2 {x | x ∈ O ∧ f (π x) = 1} ↔ π y ∈ manifoldBoundary 3 N := by
  set S := {x | x ∈ O ∧ f (π x) = 1}
  let A : C(EuclideanHalfSpace 2, EuclideanHalfSpace 3) :=
    ⟨fun t => ⟨!₂[t.val 0, t.val 1, 0], by simpa using t.2⟩, by fun_prop⟩
  let B : C(EuclideanHalfSpace 3, EuclideanHalfSpace 2) :=
    ⟨fun q => ⟨!₂[q.val 0, q.val 1], by simpa using q.2⟩, by fun_prop⟩
  have hBA : ∀ t, B (A t) = t := fun t => Subtype.ext (by
    ext l
    fin_cases l <;> simp [A, B])
  have key : ∀ y : S, ∃ c : OpenPartialHomeomorph S (EuclideanHalfSpace 2), y ∈ c.source ∧
      ((c y).val 0 = 0 ↔ π y ∈ manifoldBoundary 3 N) := fun ⟨x, hxO, hx⟩ => by
    obtain ⟨v, hv0, hv, -⟩ := h.exists_pos_left (π x) hx
    have hspeed : angularSpeed (𝓡∂ 3) f (π x) v =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (f y : ℂ).im) (π x) v := by
      simp [angularSpeed, realDifferential, hx]
      rfl
    rw [hspeed] at hv
    obtain ⟨e, -, hpe, -, he⟩ := Canon.exists_levelChart isOpen_univ
      (contMDiff_im h.contMDiff_left).contMDiffOn (mem_univ (π x)) ⟨v, hv0, hv.ne'⟩
    obtain ⟨c, hxc, hc⟩ := exists_posChart hπ hpe (W := {p | 0 < (f p : ℂ).re})
      (isOpen_lt continuous_const (by fun_prop))
      (show 0 < (f (π x) : ℂ).re by simp [hx])
    obtain ⟨d, hd, hd'⟩ := (c.restrOpen O hO).exists_sliceChart (S := S) A B hBA (fun y hy => by
      obtain ⟨hys, hre, hcy, -⟩ := hc y hy.1
      have hA : A (B (c y)) = c y ↔ (c y).val 2 = 0 := by
        refine ⟨fun hA => ?_, fun h2 => Subtype.ext ?_⟩
        · rw [← hA]
          simp [A, B]
        · ext l
          fin_cases l <;> simp [A, B, h2]
      refine Iff.trans ?_ hA.symm
      rw [hcy, he _ hys, ← eq_one_iff_im hre]
      exact and_iff_right hy.2) (x := ⟨x, hxO, hx⟩) ⟨hxc, hxO⟩
    refine ⟨d, hd, ?_⟩
    obtain ⟨-, hAd⟩ := hd' _ hd
    rw [(hc x hxc).2.2.2, show c x = A (d ⟨x, hxO, hx⟩) from hAd.symm]
    simp [A]
  refine ⟨⟨inferInstance, inferInstance, fun y => ?_⟩, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := key y
    exact ⟨c, hc⟩
  · obtain ⟨c, hc, hc'⟩ := key y
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff c hc, mem_manifoldBoundary_halfSpace_iff]
    exact hc'

/-- **The crossing is a one-manifold** with its boundary over the boundary. -/
theorem IsTransversePair.isManifold_crossing (h : IsTransversePair f g)
    (hπ : IsLocalHomeomorph π) :
    IsTopologicalManifoldWithBoundary 1 {x | f (π x) = 1 ∧ g (π x) = 1} ∧
      ∀ y : {x | f (π x) = 1 ∧ g (π x) = 1},
        y ∈ manifoldBoundary 1 {x | f (π x) = 1 ∧ g (π x) = 1} ↔
          π y ∈ manifoldBoundary 3 N := by
  set S := {x | f (π x) = 1 ∧ g (π x) = 1}
  let A : C(EuclideanHalfSpace 1, EuclideanHalfSpace 3) :=
    ⟨fun t => ⟨t.val 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simpa using t.2⟩, by
        fun_prop⟩
  let B : C(EuclideanHalfSpace 3, EuclideanHalfSpace 1) :=
    ⟨fun q => ⟨q.val 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simpa using q.2⟩, by
        fun_prop⟩
  have hBA : ∀ t, B (A t) = t := fun t => Subtype.ext (by
    ext l
    fin_cases l
    simp [A, B])
  have key : ∀ y : S, ∃ c : OpenPartialHomeomorph S (EuclideanHalfSpace 1), y ∈ c.source ∧
      ((c y).val 0 = 0 ↔ π y ∈ manifoldBoundary 3 N) := fun ⟨x, hx1, hx2⟩ => by
    obtain ⟨e, i, k, hpe, hik, hi, hk, he⟩ := h.exists_chart (π x)
    obtain ⟨c, hxc, hc⟩ := exists_posChart hπ hpe
      (W := {p | 0 < (f p : ℂ).re} ∩ {p | 0 < (g p : ℂ).re})
      ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop)))
      ⟨show 0 < (f (π x) : ℂ).re by simp [hx1], show 0 < (g (π x) : ℂ).re by simp [hx2]⟩
    obtain ⟨d, hd, hd'⟩ := c.exists_sliceChart (S := S) A B hBA (fun y hy => by
      obtain ⟨hys, ⟨hre, hre'⟩, hcy, -⟩ := hc y hy
      have hA : A (B (c y)) = c y ↔ (c y).val i = 0 ∧ (c y).val k = 0 := by
        refine ⟨fun hA => ?_, fun h2 => Subtype.ext ?_⟩
        · rw [← hA]
          simp [A, B, hi, hk]
        · ext l
          have hl : l = 0 ∨ l = i ∨ l = k := by
            revert hik hi hk
            fin_cases l <;> fin_cases i <;> fin_cases k <;> simp
          rcases hl with rfl | rfl | rfl <;> simp_all [A, B]
      refine Iff.trans ?_ hA.symm
      rw [hcy, (he _ hys).1 hx1, (he _ hys).2 hx2]
      exact and_congr (eq_one_iff_im hre) (eq_one_iff_im hre')) (x := ⟨x, hx1, hx2⟩) hxc
    refine ⟨d, hd, ?_⟩
    obtain ⟨-, hAd⟩ := hd' _ hd
    rw [(hc x hxc).2.2.2, show c x = A (d ⟨x, hx1, hx2⟩) from hAd.symm]
    simp [A]
  refine ⟨⟨inferInstance, inferInstance, fun y => ?_⟩, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := key y
    exact ⟨c, hc⟩
  · obtain ⟨c, hc, hc'⟩ := key y
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff c hc, mem_manifoldBoundary_halfSpace_iff]
    exact hc'

end Circle
