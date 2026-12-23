import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# A regular level that is a sphere

A regular level in a compact oriented 3-manifold that off finitely many points is homeomorphic to
the sphere off finitely many points is the middle of a smooth collar on the round sphere: the
homeomorphism extends over the points.

## Main results

* `Canon.Chartwise.exists_sphereCollar_of_punctured`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A regular zero level homeomorphic, off finitely many points, to a sphere off finitely many
points has a collar on the round sphere, on which the function has the sign of the time. -/
theorem exists_sphereCollar_of_punctured (o : ManifoldOrientation (𝓡 3) N) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (A : Finset N) (F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (e : ↥({x | g x = 0} \ (A : Set N)) ≃ₜ
      ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      range (fun u => c (u, 0)) = {x | g x = 0} ∧ ∀ u t, 0 < g (c (u, t)) ↔ 0 < t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SigmaCompactSpace N := inferInstance
  obtain ⟨m⟩ := nonempty_levelModel_of_isCompact o hg hreg one_pos
    (isClosed_le hg.continuous.abs continuous_const).isCompact
  set S := m.surface.carrier
  let f : S → {x | g x = 0} := fun p => ⟨m.collar (p, 0), (m.zero_iff p 0).2 rfl⟩
  have hf : Continuous f := (m.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  have hfb : Bijective f :=
    ⟨fun p q h => (Prod.ext_iff.1 (m.injective (congrArg Subtype.val h))).1,
      fun ⟨x, hx⟩ => (m.range_zero.symm.subset hx).imp fun p hp => Subtype.ext hp⟩
  let φ : S ≃ₜ {x | g x = 0} := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  classical
  let P : Finset S := A.preimage (fun p => (φ p : N))
    (Subtype.val_injective.comp φ.injective).injOn
  have hP : ∀ p, p ∈ (P : Set S) ↔ (φ p : N) ∈ (A : Set N) := fun p => by simp [P]
  let e' : ↥(P : Set S)ᶜ ≃ₜ ↥({x | g x = 0} \ (A : Set N)) :=
    { toFun := fun p => ⟨(φ p : N), (φ p).2, fun h => p.2 ((hP _).2 h)⟩
      invFun := fun x => ⟨φ.symm ⟨x, x.2.1⟩, fun h => x.2.2 (by
        have := (hP _).1 h; rwa [φ.apply_symm_apply] at this)⟩
      left_inv := fun p => Subtype.ext (φ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨x, x.2.1⟩) :)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨ψ, -, -⟩ := exists_homeomorph_extend_compl (e'.trans e)
  let T : ClosedOrientedManifold 2 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := ManifoldOrientation.sphere 2 }
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType m.surface
    (isSurfaceOfType_sphere.of_homeomorph ψ.symm)
  obtain ⟨e₂, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T isSurfaceOfType_sphere
  let Φ := e₂.trans e₁.symm
  have hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => m.collar (Φ q.1, q.2) := fun q =>
    ((Φ.isLocalDiffeomorph q.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)).comp (K := 𝓡 3) (P := N)
      (m.isLocalDiffeomorph _)
  refine ⟨_, .of_continuous_injective_isOpenMap hd.contMDiff.continuous (m.injective.comp
      fun q q' h => Prod.ext (Φ.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :))
    hd.isLocalHomeomorph.isOpenMap, hd, ?_, fun u t => m.pos_iff _ t⟩
  rw [← m.range_zero]
  exact Φ.surjective.range_comp fun p => m.collar (p, 0)

end Canon.Chartwise

end
