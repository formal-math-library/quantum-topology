/-
The core curve of a slope of the boundary torus, moved into a 3-manifold along a collar.
-/
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Skein.CollarAction

/-!
# The core curve of a slope in a collar

Along an end collar of a torus the threaded element of a coprime slope `(p, q)` goes to the
class of a framed knot whose core is the slope curve of the torus of height `0` in the collar.

## Main results

* `Skein.IsCollarOfEnd.exists_hasCores_map_torusThreaded`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.IsCollarOfEnd

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M] {o : Manifold.Orientation I' M}
  {e : (Circle × Circle) × ℝ → M}

/-- The threaded element of a coprime slope goes to the class of a framed knot with the slope
curve of height `0` for its core. -/
theorem exists_hasCores_map_torusThreaded (h : IsCollarOfEnd Surface.torusOrientation o e)
    (R : Type*) [CommRing R] (A : Rˣ) {p q : ℤ} (hpq : IsCoprime p q) :
    ∃ (L : FramedLink I' M) (c : C(Circle, M)),
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e
          (torusThreaded R A (p, q)) = SkeinModule.mk o R A L ∧
        L.HasCores (fun _ : Fin 1 => c) ∧ ∀ z : Circle, c z = e ((z ^ p, z ^ q), 0) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at hpq
    exact not_isCoprime_zero_zero hpq
  set L₀ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
    FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc (-1) 1)
  have hβ := isBandFamily_verticalBand_const (n := 1) (γ := fun _ => Torus.slopeParam p q)
    (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => Torus.contMDiff_slopeParam p q) (fun _ => Torus.periodic_slopeParam p q)
    (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun _ t t' he => (Torus.slopeParam_eq_iff hpq).1 he)
    (fun i j hij _ => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  set β : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ :=
    fun _ => verticalBand (Torus.slopeParam p q) (fun _ => 0) 1
  have hset : (L₀ : Set ((Circle × Circle) × ℝ)) = bandSet β := by
    rw [coe_ofSet_torusCurve_prod_Icc hpq (by norm_num),
      bandSet_verticalBand_const_const _ 0 one_pos, iUnion_const,
      range_slopeParam_eq_torusCurve]
    norm_num
  have hcont : Continuous fun z : Circle => ((z ^ p, z ^ q), (0 : ℝ)) := by fun_prop
  refine ⟨L₀.map e, ⟨fun z => e ((z ^ p, z ^ q), 0), h.1.contMDiff.continuous.comp hcont⟩, ?_,
    ⟨fun i x => e (β i x), hβ.comp_of_preserves h.1.contMDiff h.2.1 h.2.2.1, ?_, fun i s => ?_⟩,
    fun z => rfl⟩
  · rw [← mk_ofSet_torusCurve_prod_Icc R A hpq (show (-1 : ℝ) < 1 by norm_num)]
    exact SkeinModule.map_mk h.1.contMDiff h.2.1 h.2.2.1 L₀
  · rw [FramedLink.coe_map h.1.contMDiff h.2.1 h.2.2.1 L₀, hset]
    ext x
    simp only [bandSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
  · show e _ = e _
    simp [β, Torus.slopeParam_eq]

end Skein.IsCollarOfEnd

end
