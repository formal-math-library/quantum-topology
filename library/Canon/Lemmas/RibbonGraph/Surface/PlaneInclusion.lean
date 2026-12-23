/-
The inclusion of the open unit square into the plane is an equivalence of skein categories.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlaneSquare
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.Locality.System

/-!
# The open square in the plane

The map of the plane onto the open square is isotopic, through embeddings of the plane that keep
the orientation, to the identity. So following it by the inclusion of the square gives a functor
isomorphic to the identity of the skein category of the plane, and the inclusion of the square is
an equivalence of skein categories.

## Main statements

* `RibbonGraphB.isEmbeddingIsotopy_shrinkToOpenSquare`: the isotopy.
* `RibbonGraphB.SkeinCat.isEquivalence_inclusion_openSquare`: the equivalence.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open scoped ContDiff Topology Manifold Real

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The straight path from a point of the line to its image in the unit interval. -/
def shrinkLine (t x : ℝ) : ℝ :=
  (1 - t) * x + t * toUnitInterval x

/-- The straight path from the identity of the plane to the map onto the open square. -/
def shrinkToOpenSquare (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (shrinkLine t p.1, shrinkLine t p.2)

theorem shrinkToOpenSquare_zero : shrinkToOpenSquare 0 = id := by
  funext p
  simp [shrinkToOpenSquare, shrinkLine]

theorem shrinkToOpenSquare_one : shrinkToOpenSquare 1 = toOpenSquare := by
  funext p
  simp [shrinkToOpenSquare, shrinkLine, toOpenSquare]

/-- The derivative along the line. -/
theorem hasDerivAt_shrinkLine (t x : ℝ) :
    HasDerivAt (shrinkLine t) ((1 - t) + t * (1 / (1 + x ^ 2) / π)) x := by
  have h := ((hasDerivAt_id x).const_mul (1 - t)).add
    ((hasDerivAt_toUnitInterval x).const_mul t)
  rw [mul_one] at h
  exact h

/-- Along the path the derivative stays positive. -/
theorem shrinkLine_deriv_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    0 < (1 - t) + t * (1 / (1 + x ^ 2) / π) := by
  have h : 0 < 1 / (1 + x ^ 2) / π := by positivity
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · norm_num
  · nlinarith [ht.2, mul_pos h0 h]

/-- Along the path the maps of the line are increasing. -/
theorem strictMono_shrinkLine {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono (shrinkLine t) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_shrinkLine t) (shrinkLine_deriv_pos ht)

/-- The straight path is an isotopy of the plane. -/
theorem isEmbeddingIsotopy_shrinkToOpenSquare :
    IsEmbeddingIsotopy shrinkToOpenSquare (⊤ : Opens (ℝ × ℝ)) (⊤ : Opens (ℝ × ℝ)) where
  contMDiff := by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => shrinkToOpenSquare z.1 z.2 := by
      have h₁ := contDiff_toUnitInterval.comp (contDiff_fst.comp contDiff_snd :
        ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1)
      have h₂ := contDiff_toUnitInterval.comp (contDiff_snd.comp contDiff_snd :
        ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.2)
      exact (((contDiff_const.sub contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).add
        (contDiff_fst.mul h₁)).prodMk
        (((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).add
        (contDiff_fst.mul h₂))
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  mapsTo _ _ _ _ := trivial
  injOn t ht := fun p _ q _ h =>
    Prod.ext ((strictMono_shrinkLine ht).injective (congrArg Prod.fst h :))
      ((strictMono_shrinkLine ht).injective (congrArg Prod.snd h :))
  det_pos t ht p _ := by
    have h := ((hasDerivAt_shrinkLine t p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hasDerivAt_shrinkLine t p.2).hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    rw [mfderiv_eq_fderiv]
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det h.fderiv).symm
    rw [det_plane]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_mul, one_mul, mul_zero,
      sub_zero]
    exact mul_pos (shrinkLine_deriv_pos ht p.1) (shrinkLine_deriv_pos ht p.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

namespace SkeinCat

/-- The inclusion of an open subset in itself gives the identity functor. -/
theorem inclusion_refl {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] (U : Opens M) :
    inclusion k θ (le_refl U) = 𝟭 (SkeinCat k θ U (C := C)) := by
  have := inclusion_additive k θ (le_refl U) (C := C)
  exact functor_ext k θ (fun f g => Functor.map_add _) (fun a g => inclusion_map_smul k θ _ a g)
    (fun f g => rfl) (fun a g => rfl) (fun X => rfl) fun T =>
    (heq_of_eq (inclusion_map_homMk k θ _ T)).trans (homMk_heq_of_figure_eq k θ rfl rfl rfl)

/-- **The inclusion of the open square in the plane is an equivalence of skein categories.** -/
theorem isEquivalence_inclusion_openSquare (hθ : TensorCat.IsRibbon θ) :
    (inclusion k θ (le_top : openSquareOpens ≤ ⊤) :
      SkeinCat k θ (openSquareOpens : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ ⊤).IsEquivalence := by
  have hmem : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)), toOpenSquare p ∈ openSquareOpens :=
    fun p _ => range_toOpenSquare.le (mem_range_self p)
  let T : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ openSquareOpens :=
    induced k θ toOpenSquare hmem toOpenSquare_injective.injOn
      fun p _ => det_mfderiv_toOpenSquare_pos p
  have hid : ∀ p : ℝ × ℝ,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : ℝ × ℝ → ℝ × ℝ) p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := fun p => by
    rw [mfderiv_id]
    exact one_pos.trans_eq (by simp [ContinuousLinearMap.det])
  have hcomp : T ⋙ inclusion k θ (le_top : openSquareOpens ≤ ⊤) =
      induced k θ toOpenSquare (V := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial)
        toOpenSquare_injective.injOn fun p _ => det_mfderiv_toOpenSquare_pos p := by
    rw [← induced_id k θ (le_top : openSquareOpens ≤ ⊤) contMDiff_id injective_id hid
      fun _ _ => trivial]
    exact induced_comp k θ toOpenSquare contMDiff_toOpenSquare toOpenSquare_injective
      det_mfderiv_toOpenSquare_pos hmem id contMDiff_id injective_id hid (W := ⊤) (fun _ _ => trivial)
      contMDiff_toOpenSquare toOpenSquare_injective det_mfderiv_toOpenSquare_pos
      fun _ _ => trivial
  have hone : induced k θ toOpenSquare (V := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial)
      toOpenSquare_injective.injOn (fun p _ => det_mfderiv_toOpenSquare_pos p) ≅
      𝟭 (SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
    have h₀ : Function.Injective (shrinkToOpenSquare 0) := by
      rw [shrinkToOpenSquare_zero]; exact injective_id
    have h₁ : Function.Injective (shrinkToOpenSquare 1) := by
      rw [shrinkToOpenSquare_one]; exact toOpenSquare_injective
    eqToIso (by congr 1; exact shrinkToOpenSquare_one.symm) ≪≫
      (inducedIsoOfIsotopy k θ isEmbeddingIsotopy_shrinkToOpenSquare h₀ h₁
        (by rw [shrinkToOpenSquare_zero]; exact hid)
        (by rw [shrinkToOpenSquare_one]; exact det_mfderiv_toOpenSquare_pos)).symm ≪≫
      eqToIso ((by congr 1; exact shrinkToOpenSquare_zero : _ = _).trans
        ((induced_id k θ (le_refl ⊤) contMDiff_id injective_id hid fun _ _ => trivial).trans
          (inclusion_refl k θ ⊤)))
  have hT : T.IsEquivalence := isEquivalence_induced_toOpenSquare k θ hθ
  have : (T ⋙ inclusion k θ (le_top : openSquareOpens ≤ ⊤)).IsEquivalence := by
    rw [hcomp]
    exact Functor.isEquivalence_of_iso hone.symm
  exact Functor.isEquivalence_of_comp_left T _

end SkeinCat

end RibbonGraphB

end
