/-
Coordinates near the boundary of a chain with boundary two copies of a manifold.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.Manifold.CollarCoordinates

/-!
# Coordinates near a doubled boundary

Near two boundary components that are copies of `M` a manifold has coordinates in `ℝ × M`, which are
a local diffeomorphism: the height is positive over the first copy and negative over the second.

## Main results

* `SkeinsOnBranes.exists_sheetCoordinates`: the coordinates.
-/

open Function Manifold Set Topology
open scoped ContDiff

namespace SkeinsOnBranes

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

/-- The sign of a sheet and the projection of the sheets, on the products with the line. -/
private theorem contMDiff_sheetMap : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞
    fun p : ℝ × (M ⊕ M) => (sheetSign p.2 * p.1, Sum.elim id id p.2) := by
  have h : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (sheetSign : M ⊕ M → ℝ) := contMDiff_const.sumElim contMDiff_const
  exact ((h.comp contMDiff_snd).smul contMDiff_fst).prodMk
    ((contMDiff_id.sumElim contMDiff_id).comp contMDiff_snd)

private theorem surjective_mfderiv_sheetMap (p : ℝ × (M ⊕ M)) : Surjective
    (mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM)
      (fun p : ℝ × (M ⊕ M) => (sheetSign p.2 * p.1, Sum.elim id id p.2)) p) := by
  let κ : ℝ × (M ⊕ M) → ℝ × M := fun p => (sheetSign p.2 * p.1, Sum.elim id id p.2)
  have key {g : ℝ × M → ℝ × (M ⊕ M)} {x : ℝ × M} (hx : g x = p)
      (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) g x) (h : κ ∘ g = id) :
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) κ p) := by
    subst hx
    have h1 := mfderiv_comp x (contMDiff_sheetMap.mdifferentiableAt (by simp)) hg
    intro v
    refine ⟨_, (DFunLike.congr_fun h1 v).symm.trans ?_⟩
    rw [show (fun p : ℝ × (M ⊕ M) => (sheetSign p.2 * p.1, Sum.elim id id p.2)) ∘ g = id from h]
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ).prod IM) (x := x)) v
  obtain ⟨s, m | m⟩ := p
  · exact key (g := fun x => (x.1, .inl x.2)) (x := (s, m)) rfl ((contMDiff_fst.prodMk
      (ContMDiff.inl.comp contMDiff_snd)).mdifferentiableAt one_ne_zero)
      (funext fun x => by simp [κ, sheetSign])
  · exact key (g := fun x => (-x.1, .inr x.2)) (x := (-s, m)) (by simp) ((contMDiff_fst.neg.prodMk
      (ContMDiff.inr.comp contMDiff_snd)).mdifferentiableAt one_ne_zero)
      (funext fun x => by simp [κ, sheetSign])

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [Nonempty M]

/-- **Coordinates near the boundary** of a manifold with a collar of two copies of `M`. -/
theorem exists_sheetCoordinates {c : EuclideanHalfSpace 1 × (M ⊕ M) → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod IM) (𝓡∂ 4) ∞ c) (hinj : Injective c) :
    ∃ (τ : W → ℝ) (q : W → M), (∀ s b, τ (c (s, b)) = sheetSign b * halfLineCoord s) ∧
      (∀ s b, q (c (s, b)) = Sum.elim id id b) ∧
      ContMDiffOn (𝓡∂ 4) (𝓘(ℝ, ℝ).prod IM) ∞ (fun w => (τ w, q w)) (range c) ∧
      (∀ p, Surjective (mfderiv (𝓡∂ 4) (𝓘(ℝ, ℝ).prod IM) (fun w => (τ w, q w)) (c p))) ∧
      ∀ (b : M ⊕ M) (ν : TangentSpace (𝓡∂ 4) (c (halfLineMk 0, b))),
        IsOutwardPointing (𝓡∂ 4) (c (halfLineMk 0, b)) ν →
          ∃ r : ℝ, 0 < r ∧
            @id ℝ (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) τ (c (halfLineMk 0, b)) ν) = -(sheetSign b * r) := by
  obtain ⟨t, p, ht, hp, hs, hs', hν⟩ := exists_collarCoordinates hc hinj
  have ho : IsOpen (range c) := hc.isOpen_range
  refine ⟨fun w => sheetSign (p w) * t w, fun w => Sum.elim id id (p w),
    fun s b => by simp only [ht, hp], fun s b => by simp only [hp],
    contMDiff_sheetMap.comp_contMDiffOn hs, fun z => ?_, fun b ν h => ?_⟩
  · have h1 := mfderiv_comp (c z) (contMDiff_sheetMap.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (ho.mem_nhds (mem_range_self z))).mdifferentiableAt (by simp))
    exact h1 ▸ (surjective_mfderiv_sheetMap _).comp (hs' z)
  · have h1 := (hs.contMDiffAt (ho.mem_nhds (mem_range_self (halfLineMk 0, b))))
    have h2 : ∀ᶠ w in 𝓝 (c (halfLineMk 0, b)), sheetSign (p w) = sheetSign b := by
      refine h1.snd.continuousAt.eventually (p := fun b' => sheetSign b' = sheetSign b) ?_
      simp only [hp]
      rcases b with m | m
      · filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self m)]
        rintro _ ⟨m', rfl⟩
        rfl
      · filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self m)]
        rintro _ ⟨m', rfl⟩
        rfl
    have h3 := ((h1.fst.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul
      (sheetSign b)).congr_of_eventuallyEq (f₁ := fun w => sheetSign (p w) * t w)
        (h2.mono fun w hw => by simp [hw])
    have h4 (a x : ℝ) : a * x = -(a * -x) := by ring
    exact ⟨_, neg_pos.2 (hν b ν h), (DFunLike.congr_fun h3.mfderiv ν).trans (h4 (sheetSign b)
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) t (c (halfLineMk 0, b)) ν))⟩

end SkeinsOnBranes
