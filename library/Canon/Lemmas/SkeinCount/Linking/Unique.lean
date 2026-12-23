/-
The intersection number of the boundary of a curve with a film is unique.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.Geometry.Manifold.SmoothHomotopyTrans
import Canon.Lemmas.Manifold.IntersectionLoops
import Canon.Lemmas.SkeinCount.Bands.BoundarySystems
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# The number `∂u · σ` is unique

The number of points of a closed curve on a film does not change as the curve moves off `γ`.  So the
intersection number of the boundary of a curve with a film does not depend on the parameters of the
boundary circles or on the homotopies that make them transverse to the film.

## Main results

* `SkeinsOnBranes.BraneFamily.Film.curveNumber_eq_of_homotopy`: the homotopy invariance.
* `SkeinsOnBranes.BraneFamily.Film.IsBoundaryNumber.unique`: the uniqueness.
* `SkeinsOnBranes.BraneFamily.Film.linkingNumber_eq`: the linking numbers in terms of this number.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {φ : B.Film} {s : P}

namespace BraneFamily.Film

/-- **Homotopy invariance**: a closed curve which moves off `γ` keeps the numbers of its points on
the parts of a film. -/
theorem curveNumber_eq_of_homotopy [T2Space M] [IM.Boundaryless] {H : ℝ × ℝ → M}
    (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) IM ∞ H) (hper : ∀ t θ, H (t, θ + 1) = H (t, θ))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ w, (w, H (t, θ)) ∉ B.crossing s)
    (h₀ : Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ => H (0, θ)) (φ.toFun s))
    (h₁ : Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) IM (fun θ => H (1, θ)) (φ.toFun s)) :
    φ.curveNumber s (fun θ => H (0, θ)) = φ.curveNumber s fun θ => H (1, θ) := by
  have hs (q : φ.carrier) (k : ℤ) : Finsupp.single (φ.component q) (φ.weight q * k) =
      k • Finsupp.single (φ.component q) (φ.weight q) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
  unfold curveNumber
  simp only [hs]
  refine Manifold.finsum_loop_eq_of_homotopy φ.orientation B.orientation
    (by rw [B.finrank_eq_three]) hH hper
    (g := φ.toFun s) (φ.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id))
    (isProperMap_slice φ.isProperMap_toFun s)
    (φ.component.isLocallyConstant.prodMk φ.weight.isLocallyConstant |>.comp
      fun p : ConnectedComponents M × ℤ => Finsupp.single p.1 p.2)
    (fun t ht θ b hb h => ?_) h₀ h₁
  obtain ⟨e, he⟩ := φ.exists_boundary_equiv s
  have h1 := (e ⟨b, hb⟩).2
  refine hγ t ht θ (e ⟨b, hb⟩).1.1 ?_
  rw [h, ← (he ⟨b, hb⟩).1]
  exact h1

/-- **The intersection number of the boundary of a curve with a film is unique.** -/
theorem IsBoundaryNumber.unique [T2Space M] [IM.Boundaryless] {u : NodalMap E X}
    {N N' : ConnectedComponents M →₀ ℤ} (hN : φ.IsBoundaryNumber s u N)
    (hN' : φ.IsBoundaryNumber s u N') : N = N' := by
  obtain ⟨n, c, h, hc, hcu, hh, rfl⟩ := hN
  obtain ⟨n', c', h', hc', hcu', hh', rfl⟩ := hN'
  obtain ⟨τ, θ, hθ, hθ1, hcθ⟩ :=
    IsBoundaryLoops.exists_reparam (γ := c) (γ' := c') ⟨hc, hcu⟩ ⟨hc', hcu'⟩
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the first curve goes back to the boundary, changes its parameter and moves on to the second
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IM ∞ fun q : ℝ × ℝ =>
      h (τ j) (1 - q.1, (1 - q.1) * q.2 + q.1 * θ j q.2) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1, (1 - q.1) * q.2 + q.1 * θ j q.2) := by
      have := (hθ j).comp (contDiff_snd (E := ℝ) (F := ℝ))
      exact (contDiff_const.sub contDiff_fst).prodMk
        (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add (contDiff_fst.mul this))
    have h2 := (hh (τ j)).1.comp h1.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  have hL : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IM ∞ (h' j) := by
    have h2 := (hh' j).1
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  obtain ⟨H, hH, hH0, hH1, hHt⟩ := Manifold.exists_contMDiff_homotopy_trans_through hK hL
    fun r => B.injective_map s (by
      simp only [sub_self, zero_mul, one_mul, zero_add]
      rw [((hh (τ j)).2.2 _).1, ((hh' j).2.2 _).1, (hcθ j r).2])
  have e0 : (fun r => H (0, r)) = fun r => h (τ j) (1, r) := funext fun r => by simp [hH0]
  have e1 : (fun r => H (1, r)) = fun r => h' j (1, r) := funext hH1
  rw [← e0, ← e1]
  refine φ.curveNumber_eq_of_homotopy ?_ (fun t r => ?_) (fun t ht r w => ?_)
    (e0 ▸ (hh (τ j)).2.1) (e1 ▸ (hh' j).2.1)
  · rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  · obtain ⟨a, -, ha | ha⟩ := hHt t
    · rw [ha, ha, ← (((hh (τ j)).2.2 ((1 - a) * r + a * θ j r)).2 (1 - a)).1, hθ1]
      congr 2
      ring
    · rw [ha, ha, (((hh' j).2.2 _).2 _).1]
  · obtain ⟨a, ha01, ha | ha⟩ := hHt t
    · rw [ha]
      exact (((hh (τ j)).2.2 _).2 _).2 ⟨by linarith [ha01.2], by linarith [ha01.1]⟩ w
    · rw [ha]
      exact (((hh' j).2.2 _).2 _).2 ha01 w

/-- The linking numbers in terms of any boundary number. -/
theorem linkingNumber_eq [T2Space M] [IM.Boundaryless] {u : NodalMap E X}
    {N : ConnectedComponents M →₀ ℤ} (hN : φ.IsBoundaryNumber s u N) :
    φ.linkingNumber s u = u.shiftNumber B s φ.chainComponent + N := by
  have h : ∃ N, φ.IsBoundaryNumber s u N := ⟨N, hN⟩
  rw [linkingNumber, dif_pos h, h.choose_spec.unique hN]

end BraneFamily.Film

end SkeinsOnBranes
