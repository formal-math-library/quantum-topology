/-
The ambient isotopy which moves the cores of a family of bands along the fibres of a fibre chart.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.VerticalMove
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Skein.IsotopyExtension.Stages

/-!
# Lifting the cores of bands by an ambient isotopy

The vertical move of `Canon/Lemmas/Skein/MarkedReidemeister/VerticalMove.lean` is a smooth family
of germs of bands; by the isotopy extension theorem its cores are moved by an ambient isotopy.

* `Skein.VerticalMove.exists_diffeomorph_lift`: the end `Θ` of an ambient isotopy which moves
  the point of parameter `s` of the core of the `i`-th band by the height `δ i s` in a fibre
  chart, provided that during the linear move no two points of the cores over one point of the
  base come to the same height.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Skein.VerticalMove

open Fibred Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {g : Fin n → ℝ × ℝ → M} {δ : Fin n → ℝ → ℝ}

/-- **Lifting cores by an ambient isotopy.**  Let `g` be a family of pairwise disjoint embedded
annuli and Möbius bands in a Hausdorff three-manifold and `χ` a fibre chart.  Let `δ i` be smooth
functions of period `2π` such that, on the support of `δ i`, the core of the `i`-th band runs in
the chart and has an immersed shadow.  If for no `lam ∈ [0, 1]` two different points of the cores
over the same point of the base are moved to the same height by `lam * δ`, there is a
diffeomorphism `Θ` of the manifold, the end of an ambient isotopy, which moves every point of
the cores in the chart by the height `δ i s`, and fixes the points of the cores where `δ`
vanishes. -/
theorem exists_diffeomorph_lift [T2Space M] (hE : Module.finrank ℝ E = 3)
    (hχ : IsFibreChart o p e χ) (hg : IsTwistedBandFamily I g)
    (hδ : ∀ i, ContDiff ℝ ∞ (δ i)) (hδper : ∀ i, Function.Periodic (δ i) (2 * Real.pi))
    (hsupp : ∀ i, ∀ s ∈ tsupport (δ i), g i (s, 0) ∈ range χ)
    (himm : ∀ i, ∀ s ∈ tsupport (δ i), shadowL (bandFrame χ (g i) s (1, 0)) ≠ 0)
    (hne : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ i j s t, s ∈ Ico 0 (2 * Real.pi) →
      t ∈ Ico 0 (2 * Real.pi) → (i, s) ≠ (j, t) →
      g i (s, 0) ∈ range χ → g j (t, 0) ∈ range χ → p (g i (s, 0)) = p (g j (t, 0)) →
      fibreInv χ (g i (s, 0)) 2 + lam * δ i s ≠ fibreInv χ (g j (t, 0)) 2 + lam * δ j t) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, IsotopyCarries I univ (id : M → M) Θ ∧
      (∀ i s, g i (s, 0) ∈ range χ →
        Θ (g i (s, 0)) = χ (fibreInv χ (g i (s, 0)) + heightLift (δ i s))) ∧
      ∀ i s, δ i s = 0 → Θ (g i (s, 0)) = g i (s, 0) := by
  have hgerm0 : IsTwistedBandGerm I g := hg.isTwistedBandGerm
  obtain ⟨θ, hθ, hθ1, hθeven, hθsupp⟩ := exists_cutoff hχ hgerm0 hδper hsupp
  have hθ0 : θ 0 = 1 := hθ1.eq_of_nhds
  set G : ℝ → Fin n → ℝ × ℝ → M := fun lam i => liftBand χ (g i) θ (δ i) lam with hGdef
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ => G z.1 i z.2 := fun i =>
    contMDiff_liftBand hχ (hg.1 i) hθ (hδ i) (hsupp i) (himm i) (hθsupp i)
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u) := fun u hu =>
    isTwistedBandGerm_liftBand hχ hgerm0 hθ hθ1 hθeven hδ hδper hsupp himm hθsupp u (hne u hu)
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isTwistedBandFamily_thinBand hG hgerm
  have hw : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨Φ, h1, h0, hK, hA⟩ :=
    isotopyCarries_family hE (G := fun u i q => G u i (q.1, min ε 1 * q.2))
      (fun i => by
        have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, min ε 1 * z.2.2) :=
          contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd))
        exact (hG i).comp h2.contMDiff)
      (fun u hu => hthin _ ⟨hw, min_le_left _ _⟩ u hu)
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_forall_apply_eq_snd Φ h1 1
  have key : ∀ i s, ψ (g i (s, 0)) = liftBand χ (g i) θ (δ i) 1 (s, 0) := by
    intro i s
    have h := hA (i, s, 0) (by simp)
    simp only [mul_zero, hGdef, liftBand_zero] at h
    rw [hψ, h]
  refine ⟨ψ, ⟨Φ, h1, h0, hK, fun a _ => Prod.ext (h1 (1, a)) (hψ a).symm⟩, fun i s hs => ?_,
    fun i s hs => ?_⟩
  · rw [key, liftBand_core hχ hθ0 hs, one_mul]
  · rw [key, liftBand_core_of_eq_zero hθ0 hs]

end Skein.VerticalMove
