/-
A compact 4-manifold that is a band up to corners.
-/
import Canon.Lemmas.Supplements.FilledBordism.BandFace
import Canon.Lemmas.Manifold.ImmersionHomeomorph
import Canon.Lemmas.FurtherNotions.FilledBordism.WholeBordism

/-!
# The 4-manifold of a band, up to corners

A band is the part of a closed 4-manifold between two heights where a function is not negative.  It
is a compact 4-manifold with corners.

## Main results

* `Supplements.IsBand.exists_homeomorph`: a compact 4-manifold that is mapped onto a band, by an
  injective continuous map, is homeomorphic to the 4-manifold with corners of the band.
-/

open Bundle Module Set Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FurtherNotions
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {N : Type} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {hF : finrank ℝ F = 4} {o : Manifold.Orientation J N}
  {r : ℕ} {v : N → Fin r → ℝ} {u : N → ℝ} {a b c d s t : ℝ} {K : Fin 1 → SimplexCategory}
  {C : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌}
  {E' H' V : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace V] [CompactSpace V] [ChartedSpace H' V]
  [IsManifold I ∞ V] {oV : Manifold.Orientation I V}

/-- **A compact 4-manifold that is mapped onto a band, by an injective continuous map, is the
4-manifold of the band up to corners**: there is a homeomorphism between them, and it is an oriented
diffeomorphism where the map is smooth and keeps the orientation. -/
theorem IsBand.exists_homeomorph
    (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) C = p)
    (hc : FurtherNotions.height p 0 s = c) (hd : FurtherNotions.height p (Fin.last _) t = d)
    (h : IsBand hF φ (p.1.2 0) o v u a b) (hac : a < c) (hdb : d < b) {W : Bordism.CornerPiece}
    {r' : ℕ} {j' : W.carrier → (Fin r' → ℝ) × (Fin 4 → ℝ)}
    (hW : IsWhole (positiveFrames hφ C s t) W j') (hfin : finrank ℝ E' = 4) {e : V → N}
    (he : Continuous e) (hi : Function.Injective e)
    (hr : range e = {y | 0 ≤ extendZero r (v y) 0 ∧ u y ∈ Icc c d}) {S : Set V} (hS : IsOpen S)
    (hes : ∀ x ∈ S, ContMDiffAt I J ∞ e x ∧ oV.PreservesAt o e x) :
    ∃ g : V ≃ₜ W.carrier, (∀ x, extend (j' (g x)) = extend (bandMap v u (e x))) ∧
      ∀ x ∈ S, ContMDiffAt I W.modelWithCorners ∞ g x ∧
        ContMDiffAt W.modelWithCorners I ∞ g.symm (g x) ∧ oV.PreservesAt W.orientation g x := by
  have := hW.1
  have : FiniteDimensional ℝ E' := finite_of_finrank_pos (hfin ▸ four_pos)
  let R := max r r'
  let g : V → (Fin r → ℝ) × (Fin 4 → ℝ) := fun x => bandMap v u (e x)
  have hg : ∀ x, extend (pad r R (g x)) = extend (g x) := fun x => extend_pad (le_max_left ..) _
  have hW' := hW.comp_pad (le_max_right r r')
  have hgs : ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ g x := fun x hx =>
    h.contMDiff.contMDiffAt.comp x (hes x hx).1
  have hpg : ∀ x ∈ S, ContMDiffAt I 𝓘(ℝ, (Fin R → ℝ) × (Fin 4 → ℝ)) ∞ (pad r R ∘ g) x :=
    fun x hx => (pad r R).contMDiff.contMDiffAt.comp x (hgs x hx)
  have hB := fun x (hx : x ∈ S) => h.exists_basis_of_preservesAt (hφ := hφ) hC hc hd hac hdb hfin
    ((hes x hx).1.mdifferentiableAt (by simp)) (hes x hx).2 (hr.subset ⟨x, rfl⟩).1
      (hr.subset ⟨x, rfl⟩).2
  have hdg : ∀ x ∈ S, Function.Injective
      (mfderiv I 𝓘(ℝ, (Fin R → ℝ) × (Fin 4 → ℝ)) (pad r R ∘ g) x) := fun x hx v w hvw => by
    have key := extend_mfderiv_comp (e := id) ((hpg x hx).mdifferentiableAt (by simp))
      ((hgs x hx).mdifferentiableAt (by simp)) mdifferentiableAt_id fun x => (hg x).symm
    refine injective_mfderiv_of_mem_positiveFrames (j := g) (hB x hx) (extend_injective ?_)
    have h1 := (key v).trans ((congrArg extend hvw).trans (key w).symm)
    rwa [mfderiv_id] at h1
  obtain ⟨Φ, hΦ, hΦs⟩ := Manifold.exists_homeomorph_of_range_eq hW'.2.1 hW'.2.2.1
    hW'.injective_mfderiv (g := pad r R ∘ g)
    ((pad r R).continuous.comp (h.contMDiff.continuous.comp he))
    (fun x y hxy => hi (h.injective (extend_injective
      ((hg x).symm.trans ((congrArg extend hxy).trans (hg y)))))) (by
      refine extend_injective.image_injective ?_
      rw [← range_comp, ← range_comp]
      refine Eq.trans ?_ hW'.2.2.2.1.symm
      refine Eq.trans ?_ (h.fst_image_positiveFrames (hφ := hφ) hC hc hd hac hdb).symm
      rw [← hr, ← range_comp]
      exact congrArg range (funext hg)) hS (fun x hx => (hpg x hx).contMDiffWithinAt) hdg
  have hΦg : ∀ x, extend (j' (Φ x)) = extend (g x) := fun x =>
    (extend_pad (le_max_right ..) _).symm.trans ((congrArg extend (hΦ x)).trans (hg x))
  exact ⟨Φ, hΦg, fun x hx => ⟨(hΦs x hx).1, (hΦs x hx).2, preservesAt_of_mem_positiveFrames
    ((hgs x hx).mdifferentiableAt (by simp)) (hW.2.1.mdifferentiableAt (by simp))
      ((hΦs x hx).1.mdifferentiableAt (by simp)) hΦg (hB x hx) (hW.2.2.2.2 (Φ x))⟩⟩

end Supplements

end
