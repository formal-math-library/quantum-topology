import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSurface
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# The type of the end surface of an open product

In an oriented 3-manifold the end surface of the product of a closed surface with the line is a
closed orientable surface, and by its fundamental group it has the type of the surface.

## Main results

* `Canon.IsEndSurface.isSurfaceOfType`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {Sig N : Type} [TopologicalSpace Sig] [CompactSpace Sig] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {e : Sig × ℝ → N} {H : N → ℝ}

omit [SigmaCompactSpace N] in
/-- The end surface is homeomorphic to the surface of a closed oriented manifold. -/
theorem IsEndSurface.exists_homeomorph_closedOrientedManifold (o : ManifoldOrientation (𝓡 3) N)
    (he : IsOpenEmbedding e) (h : IsEndSurface e H) :
    ∃ S : ClosedOrientedManifold 2, Nonempty (S.carrier ≃ₜ endZeros e H) := by
  let U : TopologicalSpace.Opens N := ⟨range e, he.isOpen_range⟩
  let eU : Sig × ℝ ≃ₜ U := he.isEmbedding.toHomeomorph
  have : SigmaCompactSpace U := eU.symm.isClosedEmbedding.sigmaCompactSpace
  let g : U → ℝ := fun x => H x
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    h.smooth.comp_contMDiff contMDiff_subtype_val fun x => x.2
  have hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx => by
    rw [show g = H ∘ Subtype.val from rfl, mfderiv_comp x
      ((h.smooth.contMDiffAt (he.isOpen_range.mem_nhds x.2)).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)), mfderiv_subtype_val_eq_id]
    exact h.regular x x.2 hx
  obtain ⟨R, hR⟩ := h.eq_sign
  have hband : IsCompact {x : U | |g x| ≤ 1 / 2} := by
    refine (isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))).image eU.continuous
      |>.of_isClosed_subset (isClosed_le hg.continuous.abs continuous_const) fun x hx => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := eU.surjective x
    replace hx : |H (e (a, t))| ≤ 1 / 2 := hx
    refine ⟨(a, t), ⟨mem_univ a, ?_, ?_⟩, rfl⟩ <;> refine le_of_not_gt fun ht => ?_
    · rw [(hR a t).1 ht.le] at hx
      norm_num at hx
    · rw [(hR a t).2 ht.le] at hx
      norm_num at hx
  obtain ⟨m⟩ := Chartwise.nonempty_levelModel_of_isCompact (o.restrict U) hg hreg
    (half_pos one_pos) hband
  let f : m.surface.carrier → endZeros e H := fun p =>
    ⟨m.collar (p, 0), (m.collar (p, 0)).2, (m.zero_iff p 0).2 rfl⟩
  have hf : Continuous f := (continuous_subtype_val.comp
    (m.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  have hfb : Bijective f := ⟨fun p q hpq =>
      (Prod.ext_iff.1 (m.injective (Subtype.ext (congrArg Subtype.val hpq :)))).1,
    fun ⟨x, hxe, hx0⟩ => by
      obtain ⟨p, hp⟩ := m.range_zero.symm.subset
        (show (⟨x, hxe⟩ : U) ∈ {y | g y = 0} from hx0)
      exact ⟨p, Subtype.ext (congrArg Subtype.val hp :)⟩⟩
  exact ⟨m.surface, ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)⟩⟩

omit [SigmaCompactSpace N] in
/-- The end surface over a closed surface has the type of that surface. -/
theorem IsEndSurface.isSurfaceOfType (o : ManifoldOrientation (𝓡 3) N) (he : IsOpenEmbedding e)
    {g : ℕ} (hS : IsSurfaceOfType g 0 Sig) (h : IsEndSurface e H) :
    IsSurfaceOfType g 0 (endZeros e H) := by
  obtain ⟨S, ⟨φ⟩⟩ := h.exists_homeomorph_closedOrientedManifold o he
  refine ⟨(isOrientableManifold_of_manifoldOrientation S.orientation).of_homeomorph φ,
    isCompact_iff_compactSpace.1 (h.toIsEndLevel.isCompact_endZeros he),
    isConnected_iff_connectedSpace.1 h.isConnected_zeros, ?_, fun s => ?_⟩
  · have : IsEmpty (manifoldBoundary 2 (endZeros e H)) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨y, hy, -⟩ := (image_manifoldBoundary φ).symm.subset x.2
      exact hy (manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := S.carrier) ▸ mem_univ y)
    have : IsEmpty (ConnectedComponents (manifoldBoundary 2 (endZeros e H))) :=
      ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => isEmptyElim x⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  · let ι : C(endZeros e H, range e) :=
      ⟨inclusion (fun _ hx => hx.1), continuous_inclusion _⟩
    let ψ : ContinuousMap.HomotopyEquiv (range e) Sig :=
      he.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.trans
        (((ContinuousMap.HomotopyEquiv.refl _).prodCongr
          (ContractibleSpace.hequiv_unit ℝ).some).trans
            (Homeomorph.prodPUnit _).toHomotopyEquiv)
    have hπ : Bijective (FundamentalGroup.map ψ.toFun (ι s)) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv ψ).fullyFaithfulFunctor.map_bijective _ _
    exact (hS.firstHomology (ψ.toFun (ι s))).map fun a =>
      ((MulEquiv.ofBijective ((FundamentalGroup.map ψ.toFun (ι s)).comp (FundamentalGroup.map ι s))
        (hπ.comp (h.bijective s))).abelianizationCongr.toAdditive).trans a

end Canon

end
