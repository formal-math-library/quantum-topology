/-
The other components of a link and their tubes carried by a map defined off the last one.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece

/-!
# Tubes carried off the last component

A map which off the last component of a link is an injective, orientation preserving local
diffeomorphism carries the other components, with their solid tori, to a link with an oriented
tube.

## Main results

* `SeibergWitten.TorsionSide.exists_imageTube`: that link and tube.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The tubes of the other components are carried along.** -/
theorem exists_imageTube {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y}
    {n : ℕ} {L : Link (𝓡 3) M (n + 1)} (T : Tube L) (hT : T.PreservesOrientation o) {G : M → Y}
    (hinj : InjOn G (range (L (Fin.last n)))ᶜ)
    (hloc : ∀ x ∉ range (L (Fin.last n)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ range (L (Fin.last n)), o.PreservesAt oY G x) :
    ∃ (L' : Link (𝓡 3) Y n) (T' : Tube L'), (∀ i t, L' i t = G (L i.castSucc t)) ∧
      (∀ i p, T' i p = G (T i.castSucc p)) ∧ T'.PreservesOrientation oY := by
  have hother : ∀ (i : Fin n) p, T i.castSucc p ∉ range (L (Fin.last n)) := by
    rintro i p ⟨t, e⟩
    rw [← T.core] at e
    exact (Fin.castSucc_lt_last i).ne' (T.injective e).1
  have hcore : ∀ (i : Fin n) t, L i.castSucc t ∉ range (L (Fin.last n)) := fun i t =>
    T.core i.castSucc t ▸ hother i _
  let L' : Link (𝓡 3) Y n :=
    { isManifold := inferInstance
      t2Space := inferInstance
      toFun := fun i t => G (L i.castSucc t)
      contMDiff' := fun i t => (hloc _ (hcore i t)).contMDiffAt.comp t (L.contMDiff _ t)
      periodic' := fun i t => congrArg G (L.periodic _ t)
      mfderiv_ne_zero' := fun i t e => by
        have hd := hloc _ (hcore i t)
        rw [show (fun s => G (L i.castSucc s)) = G ∘ L i.castSucc from rfl,
          mfderiv_comp t (hd.mdifferentiableAt (by simp))
            ((L.contMDiff _ t).mdifferentiableAt (by simp))] at e
        refine L.mfderiv_ne_zero _ t (ContinuousLinearMap.ext fun v =>
          (hd.mfderivToContinuousLinearEquiv (by simp)).injective ?_)
        exact (DFunLike.congr_fun e v).trans
          (map_zero (mfderiv (𝓡 3) (𝓡 3) G (L i.castSucc t))).symm
      injective' := fun i j s t e => by
        obtain ⟨hij, hk⟩ := L.injective (hinj (hcore i s) (hcore j t) e)
        exact ⟨Fin.castSucc_injective n hij, hk⟩ }
  let T' : Tube L' :=
    { toFun := fun i p => G (T i.castSucc p)
      contMDiff' := fun i p => (hloc _ (hother i p)).contMDiffAt.comp p (T.contMDiff _ p)
      periodic' := fun i t w => congrArg G (T.periodic _ t w)
      mfderiv_injective' := fun i p => by
        have hd := hloc _ (hother i p)
        rw [show (fun x => G (T i.castSucc x)) = G ∘ T i.castSucc from rfl,
          mfderiv_comp p (hd.mdifferentiableAt (by simp))
            ((T.contMDiff _ p).mdifferentiableAt (by simp))]
        exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (T.mfderiv_injective _ p)
      injective' := fun i j s t w w' e => by
        obtain ⟨hij, hk⟩ := T.injective (hinj (hother i _) (hother j _) e)
        exact ⟨Fin.castSucc_injective n hij, hk⟩
      core' := fun i t => congrArg G (T.core _ t) }
  exact ⟨L', T', fun _ _ => rfl, fun _ _ => rfl, fun i x =>
    Manifold.Orientation.PreservesAt.comp (f := T i.castSucc) (g := G)
      (hor _ (hother i x)) (hT i.castSucc x) ((hloc _ (hother i x)).mdifferentiableAt (by simp))
      (((T.contMDiff_self i.castSucc) x).mdifferentiableAt (by simp))⟩

end SeibergWitten.TorsionSide

end
