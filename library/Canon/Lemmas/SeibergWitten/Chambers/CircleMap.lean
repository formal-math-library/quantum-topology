/-
Maps to the circle with closed dual perturbations.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.HalfTurnDual

/-!
# Maps to the circle whose perturbation is closed

For every metric each class of `H¹(M; ℤ)` is that of a map to the circle with harmonic angular
form, so that the perturbations `r ⋆dφ` are closed two-forms of every Sobolev class.

## Main results

* `SeibergWitten.Chambers.exists_mapPerturbation_mem_closedTwoForms`: the map.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.Chambers

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Every class is that of a map to the circle with closed perturbations `r ⋆dφ`.** -/
theorem exists_mapPerturbation_mem_closedTwoForms
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ) :
    ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧ IsWindingHom F α ∧
      ∀ (r : ℝ) (k : ℕ), IsLimitInvariant.mapPerturbation g o r F ∈ closedTwoForms he k := by
  obtain ⟨G, hG, hGw⟩ := exists_contMDiff_isWindingHom_of_compact I α
  obtain ⟨b, f, hb, hf, hGe⟩ := exists_harmonic_angularForm he hG hGw.2.1
  have hT : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => CircleLattice.turn (-f y) :=
    CircleLattice.contDiff_turn.comp_contMDiff hf.neg
  have hw := isWindingHom_mul hGw (isWindingHom_turn (X := M) hf.neg.continuous)
  rw [add_zero] at hw
  refine ⟨fun y => G y * CircleLattice.turn (-f y),
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hG.prodMk_space hT), hw, fun r k => ?_⟩
  have hang : ∀ x i, angularForm I (fun y => G y * CircleLattice.turn (-f y)) x ![e i x] =
      b x i := fun x i => by
    have h1 : (![e i x] : Fin 1 → TangentSpace I x) = fun _ => e i x := List.ofFn_inj.mp rfl
    rw [h1, angularForm_mul I (hG.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
      (hGw.2.1 x) (CircleLattice.norm_turn _), ContinuousAlternatingMap.add_apply, hGe]
    have h2 : angularForm I (fun y => CircleLattice.turn (-f y)) x (fun _ => e i x) =
        -frameDeriv e i f x := by
      refine (angularForm_exp_apply I ((hf.neg).mdifferentiableAt (by simp)) _).trans ?_
      show mvfderiv I (fun y => -f y) x (e i x) = _
      rw [mvfderiv_fun_neg, neg_apply]
      rfl
    rw [h2]
    ring
  have heq : IsLimitInvariant.mapPerturbation g o r (fun y => G y * CircleLattice.turn (-f y)) =
      frameTwoForm he (r • b) := by
    refine eq_frameTwoForm_of_apply_succ he fun x i => ?_
    show r * hodgeStar g o 2 (angularForm I _) x ![e (i + 1) x, e (i + 2) x] = _
    rw [hodgeStar_one_form_apply_frame g o finrank_euclideanSpace_fin he hg ho, hang]
    rfl
  rw [heq]
  exact frameTwoForm_mem_closedTwoForms (Submodule.smul_mem _ _ hb) k

end SeibergWitten.Chambers
