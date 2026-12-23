/-
Frames of a three-manifold that are carried by a smooth family of diffeomorphisms.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily

/-!
# Carried frames

A smooth family of diffeomorphisms carries a positive frame to a smooth family of positive frames.

## Main result

* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_carriedFrame`
-/

open Manifold Module Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Family

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [BoundarylessManifold I X]

/-- The values of a one-form on a vector field that is carried by a smooth family of maps. -/
theorem contMDiff_pullback_family {η : (x : X) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) {θ : ℝ → X → X}
    (hθ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × X => θ p.1 p.2) {v : (x : X) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I X)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × X => pullback I I (θ p.1) η p.2 fun _ => v p.2 := by
  have h1 := contMDiffOn_verticalField (hv.contMDiffOn (s := univ))
  rw [univ_prod_univ, contMDiffOn_univ] at h1
  refine ((hη.pullback hθ).contMDiff_apply_vectorField h1).congr fun p => ?_
  have h2 : mfderiv (𝓘(ℝ).prod I) I (fun p : ℝ × X => θ p.1 p.2) p ((0 : ℝ), v p.2) =
      mfderiv I I (θ p.1) p.2 (v p.2) := by
    refine (mfderiv_prod_eq_add_apply (hθ.mdifferentiableAt (by simp))).trans ?_
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  refine congrArg (η (θ p.1 p.2)) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact h2.symm

end Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Carried frames**: the images of a positive frame under a smooth family of diffeomorphisms that
preserve the orientation. -/
theorem IsPositiveFrame.exists_carriedFrame [T2Space M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2)
    (ho : ∀ s, o.Preserves o (Φ s)) :
    ∃ f : ℝ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M =>
        frameMatrix he.isFrame (f p.1) p.2 i j) ∧ (∀ s, IsPositiveFrame o (f s)) ∧
          ∀ s y k, mfderiv (𝓡 3) (𝓡 3) (Φ s) y (e k y) = f s k (Φ s y) := by
  have hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := fun p =>
    contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint
  let f (s : ℝ) (i : Fin 3) (x : M) : TangentSpace (𝓡 3) x :=
    mfderiv (𝓡 3) (𝓡 3) (Φ s) ((Φ s).symm x) (e i ((Φ s).symm x))
  have hf (s : ℝ) (y : M) (k : Fin 3) : mfderiv (𝓡 3) (𝓡 3) (Φ s) y (e k y) = f s k (Φ s y) := by
    have h (z : M) (hz : z = y) : (mfderiv (𝓡 3) (𝓡 3) (Φ s) z (e k z) :
        EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) (Φ s) y (e k y) := by rw [hz]
    exact (h _ ((Φ s).symm_apply_apply y)).symm
  let Q (p : ℝ × M) : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix he.isFrame (f p.1) p.2
  have hQ (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j := by
    have h1 := contMDiff_pullback_family (isSmoothForm_ofFrame he.isFrame
      (a := fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) fun _ => contMDiff_const)
      (θ := fun s => Φ s) hΦ (contMDiffOn_univ.1 (he.isFrame.contMDiffOn i))
    refine (h1.comp (contMDiff_fst.prodMk hΦ')).congr fun p => ?_
    have h2 (z : M) (hz : z = p.2) (v : EuclideanSpace ℝ (Fin 3)) : he.isFrame.coeff j p.2 v =
        ofFrame he.isFrame (fun k _ => (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) z fun _ => v := by
      subst hz
      refine Eq.trans ?_ (ofFrame_apply he.isFrame _ _ v).symm
      simp [Pi.single_apply]
    exact h2 _ ((Φ p.1).apply_symm_apply p.2) _
  have hQ0 (s : ℝ) (x : M) : 0 < (Q (s, x)).det := by
    obtain ⟨y, rfl⟩ : ∃ y, Φ s y = x := (Φ s).surjective x
    obtain ⟨A, hA, h1⟩ := ho s y
    let b (x : M) := he.isFrame.toBasisAt (mem_univ x)
    have h2 := (reindex_map_orientation_eq_iff finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      A.finrank_eq (b y) (b (Φ s y)) A).1 (by rwa [he.orientation, he.orientation])
    have h3 : (b (Φ s y)).toMatrix (fun i => A (b y i)) = (Q (s, Φ s y))ᵀ := by
      ext i j
      have h4 : A (b y j) = f s j (Φ s y) := by
        rw [hA, ← hf]
        exact congrArg _ (he.isFrame.toBasisAt_coe (mem_univ y) j)
      rw [Basis.toMatrix_apply, h4, Matrix.transpose_apply]
      change _ = he.isFrame.coeff i (Φ s y) (f s j (Φ s y))
      rw [IsLocalFrameOn.coeff, dif_pos (mem_univ _)]
      rfl
    rwa [Basis.det_apply, h3, Matrix.det_transpose] at h2
  refine ⟨f, hQ, fun s => ?_, hf⟩
  have h1 := he.sum_smul (R := fun x => Q (s, x)) (fun i j =>
    (hQ i j).comp (contMDiff_const.prodMk contMDiff_id)) (hQ0 s)
  have h2 : (fun i x => ∑ j, Q (s, x) i j • e j x) = f s :=
    funext₂ fun i x => sum_frameMatrix_smul he.isFrame (f s) i x
  exact h2 ▸ h1

end SeibergWitten.HeegaardPlug
