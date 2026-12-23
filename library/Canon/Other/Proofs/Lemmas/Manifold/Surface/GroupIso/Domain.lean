import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Domains bordered by bands as marked surfaces

A compact domain bordered by bands in an oriented surface is a marked surface without marked
points, whose boundary consists of the cores of the bands.

## Main results

* `Canon.BandDomain.exists_markedSurface`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.BandDomain

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {ι : Type*} {e : ι → ℝ × ℝ → M} {S : Set M}

/-- Near each of its points the domain is the upper half in a smooth chart. -/
theorem exists_halfChart (h : BandDomain e S) {x : M} (hx : x ∈ S) :
    ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)), x ∈ c.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target ∧
      ∀ y ∈ c.source, y ∈ S ↔ 0 ≤ c y 0 := by
  rcases h.mem_or x hx with hint | ⟨i, θ, rfl⟩
  · set c := chartAt (EuclideanSpace ℝ (Fin 2)) x
    have hO : IsOpen (c.source ∩ c ⁻¹' {z | c x 0 - 1 < z 0} ∩ interior S) :=
      (c.continuousOn.isOpen_inter_preimage c.open_source
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))).inter isOpen_interior
    set d : EuclideanSpace ℝ (Fin 2) := (1 - c x 0) • EuclideanSpace.single 0 1
    refine ⟨(c.restrOpen _ hO).trans (Homeomorph.addRight d).toOpenPartialHomeomorph,
      by simp [c, hint], ?_, ?_, fun y hy => ?_⟩
    · exact ((contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
        ((contMDiffOn_chart (x := x)).mono fun y hy => hy.1.1)).congr fun y _ => rfl
    · exact ((contMDiffOn_chart_symm (x := x)).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => hz.2.1).congr
          fun z _ => rfl
    · have h1 : c x 0 - 1 < c y 0 := hy.1.2.1.2
      refine iff_of_true (interior_subset hy.1.2.2) ?_
      show 0 ≤ (c y + d) 0
      simp [d]
      linarith
  · let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.equiv (Fin 2) ℝ).trans ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))
    have hL : ∀ v, L v = (v 1, v 0) := fun v => rfl
    set P : EuclideanSpace ℝ (Fin 2) → M := e i ∘ L
    have hP : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ P := fun v =>
      (L.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := M)
        ((h.isBand i).isLocalDiffeomorph _)
    set v := L.symm (θ, 0)
    have hv : P v = e i (θ, 0) := by simp [P, v]
    set φ := (hP v).localInverse
    refine ⟨φ.toOpenPartialHomeomorph, hv ▸ (hP v).localInverse_mem_source, φ.contMDiffOn_toFun,
      φ.contMDiffOn_invFun, fun y hy => ?_⟩
    have hy' : P (φ y) = y := (hP v).localInverse_right_inv hy
    refine (iff_of_eq (congrArg (· ∈ S) hy'.symm)).trans ?_
    rw [show P (φ y) = e i (L (φ y)) from rfl, h.mem_iff, hL]
    rfl

/-- A compact domain bordered by bands in an oriented surface is a marked surface whose boundary
consists of the cores. -/
theorem exists_markedSurface [T2Space M] [SecondCountableTopology M] (h : BandDomain e S)
    (o : ManifoldOrientation (𝓡 2) M) (hS : IsCompact S) :
    ∃ (P : MarkedSurface) (Φ : P.carrier ≃ₜ S),
      ∀ x, x ∈ P.boundary ↔ ∃ i θ, e i (θ, 0) = Φ x := by
  classical
  obtain ⟨cs, hM, hval, hint, hret⟩ :=
    exists_isManifold_of_halfCharts (L := S) fun x hx => h.exists_halfChart hx
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hbij : ∀ x : S, Bijective (differential (𝓡∂ 2) (𝓡 2) (Subtype.val : S → M) x) := by
    intro x
    let r : M → S := fun y => if hy : y ∈ S then ⟨y, hy⟩ else x
    have hr : ∀ z : S, r z = z := fun z => dif_pos z.2
    have hd := ((hret r hr x x.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp
      (s := univ) x ((hval.mdifferentiable (by simp) x).hasMFDerivAt.hasMFDerivWithinAt)
      fun z _ => z.2
    have hid : HasMFDerivWithinAt (𝓡∂ 2) (𝓡∂ 2) (r ∘ Subtype.val) univ x
        (ContinuousLinearMap.id ℝ _) :=
      ((hasMFDerivAt_id x).congr_of_eventuallyEq
        (Eventually.of_forall fun z => hr z)).hasMFDerivWithinAt
    have he := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hd) (hasMFDerivWithinAt_univ.1 hid)
    have hinj : Injective (differential (𝓡∂ 2) (𝓡 2) (Subtype.val : S → M) x) := fun a b hab => by
      have ha := DFunLike.congr_fun he a
      have hb := DFunLike.congr_fun he b
      exact ha.symm.trans (Eq.trans (congrArg (fun u => mfderivWithin (𝓡 2) (𝓡∂ 2) r S x u) hab) hb)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨{
    carrier := S
    orientation := o.comap Subtype.val (hval.of_le (by simp)) hbij
    marked := ∅ }, Homeomorph.refl S, fun x => ?_⟩
  show x ∈ (𝓡∂ 2).boundary S ↔ _
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  show ¬ (𝓡∂ 2).IsInteriorPoint x ↔ _
  rw [hint]
  refine ⟨fun hx => (h.mem_or x x.2).resolve_left hx, fun ⟨i, θ, hx⟩ hi => ?_⟩
  exact (h.mem_manifoldBoundary_iff x).2 ⟨i, θ, hx⟩ (mem_manifoldInterior hi)

end Canon.BandDomain
