/-
The faces of a band whose corners arise along two walls.
-/
import Canon.Lemmas.Supplements.FilledBordism.BandFace
import Canon.Lemmas.Supplements.FilledBordism.CornerPush
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# The faces of a band with corners

Let `κ` be the two-sided collar of a closed hypersurface `K` in a closed 4-manifold, and let two
walls cut `K` into three parts.  The height function of `Supplements.exists_isCornerHeight` and
the distance to `K` give a band.  Its faces are the three parts of `K`, two of which are pushed into
the 4-manifold.

## Main results

* `Supplements.IsBand.isFace_wall`: the first and the last part of `K` are levels of the height.
* `Supplements.IsBand.isFace_side`: the part between the walls is the coloured boundary.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FurtherNotions
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Orientation

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {N K S : Type} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 3) K]
  [IsManifold (𝓡∂ 3) ∞ K] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 3) S]
  [IsManifold (𝓡∂ 3) ∞ S] {oN : Manifold.Orientation J N} {oK : Manifold.Orientation (𝓡∂ 3) K}
  {oS : Manifold.Orientation (𝓡∂ 3) S} {κ : ℝ × K → N} {ι : S → K}
  (hκ : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) J κ)
  (hκo : (-(Manifold.lineOrientation.prod oK)).Preserves oN κ)
  (hι : MDifferentiable (𝓡∂ 3) (𝓡∂ 3) ι)

include hκ hκo hι

/-- The collar over a part of the hypersurface with the same orientation. -/
theorem preserves_collar_comp (hιo : oS.Preserves oK ι) :
    ((-Manifold.lineOrientation).prod oS).Preserves oN fun p => κ (p.1, ι p.2) := fun p => by
  rw [← Manifold.Orientation.neg_prod] at hκo
  exact Manifold.Orientation.PreservesAt.comp (g := κ) (f := Prod.map id ι) (hκo _)
    (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) (hιo _)
      mdifferentiableAt_id (hι _)) (hκ _) (mdifferentiableAt_id.prodMap (hι _))

/-- The reversed collar over a part of the hypersurface with the opposite orientation. -/
theorem preserves_neg_collar_comp (hιo : oS.Reverses oK ι) :
    ((-Manifold.lineOrientation).prod oS).Preserves oN fun p => κ (-p.1, ι p.2) := fun p => by
  rw [← Manifold.Orientation.prod_neg] at hκo
  have h : HasDerivAt (fun t : ℝ => -t) (-1) p.1 := (hasDerivAt_id _).neg
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) p.1 :=
    h.differentiableAt.mdifferentiableAt
  have ho := (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg h (by norm_num)
    (Manifold.lineOrientation.toFun 0)).of_neg_right
  exact Manifold.Orientation.PreservesAt.comp (g := κ) (f := Prod.map (fun t => -t) ι) (hκo _)
    (Manifold.Orientation.PreservesAt.prodMap ho (hιo _) hd (hι _)) (hκ _) (hd.prodMap (hι _))

end Orientation

section Faces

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
  {r : ℕ} {v : N → Fin r → ℝ} {u : N → ℝ} {a b c d s t : ℝ}
  {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 3) K]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 3) S] [IsManifold (𝓡∂ 3) ∞ S]
  {oS : Manifold.Orientation (𝓡∂ 3) S} {κ : ℝ × K → N} {ι : S → K} {w : K → ℝ}
  {L : Fin 1 → SimplexCategory} {C : (((filledBord E).obj (1 : ℕ)).obj (op L)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 L))) _⦋0⦌}
  (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    L).app (op ⦋0⦌) C = p)
  (hc : height p 0 s = c) (hd : height p (Fin.last _) t = d)
  (h : IsBand hF φ (p.1.2 0) o v u a b) (hac : a < c) (hdb : d < b)
  (hκ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) J ∞ κ) (hκi : Function.Injective κ)
  (hι : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι) (hιi : Function.Injective ι)

include hC hc hd h hac hdb hκ hκi hι hιi

/-- A level of the height that is a graph over a part of the hypersurface is a face. -/
theorem IsBand.isFace_wall (hcd : c = d) (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ w)
    (hw0 : ∀ x, w (ι x) ≤ 0) {ε : ℝ} (hε : ε * ε = 1)
    (ho : ((-Manifold.lineOrientation).prod oS).Preserves o fun p => κ (ε * p.1, ι p.2))
    (hu : ∀ p, w p.2 + foldStep p.1 < 3 / 4 → u (κ p) = ε * (w p.2 + foldStep p.1 - 3 / 2))
    (hr : (range fun x => κ (-w (ι x), ι x)) = {y | 0 ≤ extendZero r (v y) 0 ∧ u y = c}) :
    IsFace (positiveFrames hφ C s t) univ (fun v => v.2 3) oS fun x =>
      bandMap v u (κ (-w (ι x), ι x)) := by
  have h1 : ∀ x, κ (ε * (-ε * w (ι x)), ι x) = κ (-w (ι x), ι x) := fun x => by
    rw [neg_mul, mul_neg, ← mul_assoc, hε, one_mul]
  have h2 : ∀ y, (bandMap v u y).2 3 = u y := fun y =>
    Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u y)
  have h3 : IsFace (positiveFrames hφ C s t) univ (fun v => v.2 3) oS fun x =>
      bandMap v u (κ (ε * (-ε * w (ι x)), ι x)) := h.isFace (L := (ContinuousLinearMap.proj 3).comp
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin 4 → ℝ))) (A := univ) (f := fun v => v.2 3)
    (μ := fun p => κ (ε * p.1, ι p.2)) (ζ := fun x => -ε * w (ι x)) (oS := oS) hC hc hd hac hdb
    (fun _ => rfl) (contMDiff_const.mul (hw.comp hι)) (hκ.comp
      (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        (hι.comp contMDiff_snd))) (fun x => ho _)
    (fun x y hxy => hιi (congrArg Prod.snd (hκi hxy))) ?_
    (fun x => (h2 _).trans ((congrArg u (h1 x)).trans (hr.subset ⟨x, rfl⟩).2)) (fun x => ?_)
  · simpa only [h1] using h3
  · simp only [h1, hr, ← hcd, Icc_self]
    ext y
    simp
  · have h4 : HasDerivAt (fun t => ε * (w (ι x) + ε * t - 3 / 2)) 1 (-ε * w (ι x)) := by
      have h5 := ((((hasDerivAt_id (-ε * w (ι x))).const_mul ε).const_add (w (ι x))).sub_const
        (3 / 2)).const_mul ε
      rwa [mul_one, hε] at h5
    refine h4.congr_of_eventuallyEq ?_
    have h5 : ε * (-ε * w (ι x)) = -w (ι x) := by rw [neg_mul, mul_neg, ← mul_assoc, hε, one_mul]
    have h6 := hw0 x
    have h7 : Continuous fun t => ε * t := by fun_prop
    filter_upwards [(isOpen_lt continuous_const h7).mem_nhds
      (show -1 / 16 < ε * (-ε * w (ι x)) by rw [h5]; linarith),
      (isOpen_lt h7 continuous_const).mem_nhds
      (show ε * (-ε * w (ι x)) < 3 / 4 - w (ι x) by rw [h5]; linarith)] with t ht ht'
    have h8 := foldStep_of_ge (le_of_lt ht)
    have h9 := hu (ε * t, ι x) (by rw [h8]; linarith [show ε * t < 3 / 4 - w (ι x) from ht'])
    rw [h8] at h9
    exact (h2 _).trans h9

/-- A part of the hypersurface is the coloured boundary. -/
theorem IsBand.isFace_side
    (ho : ((-Manifold.lineOrientation).prod oS).Preserves o fun p => κ (p.1, ι p.2))
    (hf : ∀ p, extendZero r (v (κ p)) 0 = clampStep p.1)
    (hr : (range fun x => κ (0, ι x)) = {y | extendZero r (v y) 0 = 0 ∧ u y ∈ Icc c d}) :
    IsFace (positiveFrames hφ C s t) {y | y.1 0 = 0} (fun v => v.1 0) oS fun x =>
      bandMap v u (κ (0, ι x)) := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin r → ℝ) × (Fin 4 → ℝ) →L[ℝ] ℝ, ∀ y, extendZero r y.1 0 = L y := by
    by_cases h : 0 < r
    · exact ⟨(ContinuousLinearMap.proj (φ := fun _ : Fin r => ℝ) ⟨0, h⟩).comp
        (ContinuousLinearMap.fst ℝ _ _), fun y => (dif_pos h : _ = y.1 ⟨0, h⟩)⟩
    · exact ⟨0, fun y => dif_neg h⟩
  refine h.isFace (μ := fun p => κ (p.1, ι p.2)) (ζ := fun _ => 0) hC hc hd hac hdb hL
    contMDiff_const (hκ.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd))) (fun x => ho _)
    (fun x y hxy => hιi (congrArg Prod.snd (hκi hxy))) ?_
    (fun x => (hL _).symm.trans (hr.subset ⟨x, rfl⟩).1) (fun x => ?_)
  · rw [hr]
    ext y
    exact ⟨fun h => ⟨h.1.ge, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
  · exact (funext fun t => (hL _).symm.trans (hf (t, ι x)) :
      (fun t => L (bandMap v u (κ (t, ι x)))) = clampStep) ▸ hasDerivAt_clampStep_zero

end Faces

end Supplements
