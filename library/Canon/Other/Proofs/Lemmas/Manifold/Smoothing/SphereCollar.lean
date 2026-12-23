import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSurface
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# A smooth collar of a sphere in a product of a sphere with the line

A smooth structure on the product of the round sphere with the line has an end surface which is a
sphere, hence diffeomorphic to the round one, and so a smooth collar.

## Main results

* `Canon.Smoothing.exists_sphereCollar`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A smooth structure on the product of the sphere with the line has a continuous function equal
to `-1` and `1` towards the two ends, whose zero set is the middle sphere of a smooth collar on
which it has the sign of the height. -/
theorem exists_sphereCollar [T2Space N] [SigmaCompactSpace N]
    (o : ManifoldOrientation (𝓡 3) N)
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ N) :
    ∃ (H : N → ℝ) (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N) (R : ℝ), Continuous H ∧
      (∀ a t, (t ≤ -R → H (e (a, t)) = -1) ∧ (R ≤ t → H (e (a, t)) = 1)) ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧ Injective c ∧
      {x | H x = 0} = range (fun u => c (u, 0)) ∧
      (∀ u t, 0 < H (c (u, t)) ↔ 0 < t) ∧ (∀ u t, H (c (u, t)) = 0 ↔ t = 0) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨H, hH⟩ := exists_isEndSurface e.isOpenEmbedding
  have hr : range e = univ := e.range_coe
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := contMDiffOn_univ.1 (hr ▸ hH.smooth)
  have hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x =>
    hH.regular x (hr ▸ mem_univ x)
  obtain ⟨R, hR⟩ := hH.eq_sign
  have hband : IsCompact {x | |H x| ≤ 1 / 2} := by
    refine (isCompact_endBand e.continuous (-R) R).of_isClosed_subset
      (isClosed_le hHs.continuous.abs continuous_const) fun x hx => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective x
    replace hx : |H (e (a, t))| ≤ 1 / 2 := hx
    refine ⟨(a, t), ⟨mem_univ a, ?_, ?_⟩, rfl⟩ <;> refine le_of_not_gt fun ht => ?_
    · rw [(hR a t).1 ht.le] at hx
      norm_num at hx
    · rw [(hR a t).2 ht.le] at hx
      norm_num at hx
  obtain ⟨m⟩ := Chartwise.nonempty_levelModel_of_isCompact o hHs hreg (half_pos one_pos) hband
  set S := m.surface.carrier
  have hZ : endZeros e H = {x | H x = 0} := by simp [endZeros, hr]
  -- the surface is simply connected, hence a sphere
  let f : S → endZeros e H := fun p => ⟨m.collar (p, 0), hZ ▸ (m.zero_iff p 0).2 rfl⟩
  have hf : Continuous f := (m.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  have hfb : Bijective f := ⟨fun p q h => (Prod.ext_iff.1 (m.injective (congrArg Subtype.val h))).1,
    fun ⟨x, hx⟩ => by
      obtain ⟨p, hp⟩ := m.range_zero.symm.subset (hZ.subset hx)
      exact ⟨p, Subtype.ext hp⟩⟩
  let φ : S ≃ₜ endZeros e H := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have : SimplyConnectedSpace (endZeros e H) := by
    have : ConnectedSpace (endZeros e H) := isConnected_iff_connectedSpace.1 hH.isConnected_zeros
    have : ConnectedSpace S := φ.symm.surjective.connectedSpace φ.symm.continuous
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hp : PathConnectedSpace (endZeros e H) := φ.surjective.pathConnectedSpace φ.continuous
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      simplyConnectedSpace_sphere (by simp)
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv).simplyConnectedSpace
    have : SimplyConnectedSpace (range e) :=
      e.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ => ?_⟩
    have : Subsingleton (FundamentalGroup (endZeros e H) y) :=
      (hH.bijective y).injective.subsingleton
    exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
      (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))
  have : SimplyConnectedSpace S := φ.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨ψ⟩ := nonempty_homeomorph_sphere_of_simplyConnected (S := S)
    manifoldInterior_eq_univ_of_chartedSpace
  let T : ClosedOrientedManifold 2 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := ManifoldOrientation.sphere 2 }
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType m.surface
    (isSurfaceOfType_sphere.of_homeomorph ψ.symm)
  obtain ⟨e₂, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T isSurfaceOfType_sphere
  let Φ := e₂.trans e₁.symm
  refine ⟨H, fun q => m.collar (Φ q.1, q.2), R, hHs.continuous, hR, ?_, ?_, ?_,
    fun u t => m.pos_iff _ t, fun u t => m.zero_iff _ t⟩
  · exact fun q => ((Φ.isLocalDiffeomorph q.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)).comp (K := 𝓡 3) (P := N)
      (m.isLocalDiffeomorph _)
  · exact m.injective.comp fun q q' h =>
      Prod.ext (Φ.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  · rw [← m.range_zero]
    exact (Φ.surjective.range_comp fun p => m.collar (p, 0)).symm

end Canon.Smoothing

end
