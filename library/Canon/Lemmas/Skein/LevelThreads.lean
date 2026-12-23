/-
Threading along disjoint ribbons at one level of a thickened surface.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.GraphRibbon

/-!
# Threading along disjoint ribbons at one level

Disjoint annuli of a surface `F`, placed at one height of `F × ℝ`, are framed by the surface.
Threading polynomials along them gives the product of the polynomials at the classes of the cores in
the skein algebra of `F`.

## Main result

* `Skein.thread_level_eq_prod`
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along disjoint ribbons at one level** of a thickened surface gives the product of
the polynomials at the classes of the cores. -/
theorem thread_level_eq_prod {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ) (h : ℝ)
    (P : Fin n → R[X]) :
    threadFamily (thickenedOrientation o) A P (fun i q => (τ i q, h)) =
      ((List.finRange n).map fun i =>
        aeval (curveClass o R A (range fun t : ℝ => τ i (t, 0))) (P i)).prod := by
  induction n with
  | zero => exact thread_fin_zero _ A _ _
  | succ n ih =>
    have h1 := hτ.reindex (Fin.castSucc_injective n)
    have h2 := hτ.reindex (Function.injective_of_subsingleton fun _ : Fin 1 => Fin.last n)
    have key := thread_append_of_above o A
      (KCF.isBandFamily_graphRibbon (g := fun _ _ => h) h1 (fun _ => contDiff_const)
        fun _ _ _ => rfl)
      (KCF.isBandFamily_graphRibbon (g := fun _ _ => h) h2 (fun _ => contDiff_const)
        fun _ _ _ => rfl)
      (fun i _ s t s' t' ht ht' e => absurd (hτ.2.2.2.1 _ _ s t s' t' ht ht' e).1
        (Fin.castSucc_lt_last i).ne) (fun i => P i.castSucc) (fun _ => P (Fin.last n))
    rw [KCF.thread_graphRibbon o A h2 contDiff_const fun _ _ => rfl] at key
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_map]
    refine Eq.trans ?_ (key.trans (congrArg₂ _ (ih h1 fun i => P i.castSucc) (by simp)))
    rw [Fin.append_right_eq_snoc, Fin.append_right_eq_snoc]
    refine congrArg₂ _ ?_ ?_
    · exact (Fin.snoc_init_self P).symm
    · exact (Fin.snoc_init_self fun i q => (τ i q, h)).symm

end Skein

end
