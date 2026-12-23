/-
Half-space boxes standing on the collar of an annulus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.Decomposition.Move

/-!
# Boxes on the annuli

A change of angle of variation below a turn and a change of height, both without critical points,
give an open smooth embedding of the half-space which at depth zero is the collar of an annulus in
these coordinates.  It runs the collar of the boundary in the direction of the depth, so the
points of positive depth are interior.

## Main results

* `Sutured.GoodSurface.exists_box`: the boxes.
* `Sutured.GoodSurface.box_mem_iff`: how a box meets `R₊`, `R₋` and the annuli.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg halfLineMk_coord
  halfLineCoord_mk_of_nonneg)

noncomputable section

namespace Sutured.GoodSurface

/-- The depth split off from the two coordinates along the boundary. -/
def halfSpaceSplit : EuclideanHalfSpace 3 ≃ₘ⟮𝓡∂ 3, (𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))⟯
    EuclideanHalfSpace 1 × (ℝ × ℝ) where
  toFun x := (halfLineMk (x.1 0), (x.1 1, x.1 2))
  invFun a := (𝓡∂ 3).symm !₂[halfLineCoord a.1, a.2.1, a.2.2]
  left_inv x := by
    refine Subtype.ext ?_
    rw [Manifold.HalfSpace.val_symm (by simp [halfLineCoord_mk_of_nonneg x.2, x.2])]
    ext i
    fin_cases i <;> simp [halfLineCoord_mk_of_nonneg x.2]
  right_inv a := by
    have h : ((𝓡∂ 3).symm !₂[halfLineCoord a.1, a.2.1, a.2.2]).1 =
        !₂[halfLineCoord a.1, a.2.1, a.2.2] :=
      Manifold.HalfSpace.val_symm (by simpa using halfLineCoord_nonneg a.1)
    simp [h, halfLineMk_coord]
  contMDiff_toFun := by
    have h : ∀ j, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 3 => x.1 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp (𝓡∂ 3).contMDiff
    exact (Manifold.contMDiff_halfLineMk_comp (h 0) fun x => x.2).prodMk ((h 1).prodMk (h 2))
  contMDiff_invFun := by
    refine Manifold.HalfSpace.contMDiff_symm_comp
      (p := fun a : EuclideanHalfSpace 1 × (ℝ × ℝ) => !₂[halfLineCoord a.1, a.2.1, a.2.2]) ?_
      fun a => by simpa using halfLineCoord_nonneg a.1
    have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        exacts [contDiff_fst, contDiff_fst.comp contDiff_snd, contDiff_snd.comp contDiff_snd]
    exact hl.comp_contMDiff ((Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd)))

/-- A smooth function without critical points is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, deriv f t ≠ 0) : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun t => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hf.contMDiff) ?_
  rw [mfderiv_eq_fderiv, ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
  have h : Bijective fun u : ℝ => u * deriv f t :=
    ⟨fun u v huv => mul_right_cancel₀ (hf' t) huv,
      fun v => ⟨v / deriv f t, div_mul_cancel₀ v (hf' t)⟩⟩
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- **Boxes.**  An angle `f` of variation below a turn and a height `g`, both without critical
points, give an open smooth embedding of the half-space which at depth zero is the collar of the
annulus in these coordinates and at positive depth is interior. -/
theorem exists_box (i : Fin γ.numAnnuli) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ u, deriv f u ≠ 0) (hturn : ∀ u u', |f u - f u'| < 2 * π) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ v, deriv g v ≠ 0) :
    ∃ b : EuclideanHalfSpace 3 → M, Topology.IsOpenEmbedding b ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ b ∧ (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) b x)) ∧
      (∀ x, x.1 0 = 0 → b x = γ.collar i (Circle.exp (f (x.1 1)), g (x.1 2))) ∧
      ∀ x, 0 < x.1 0 → (𝓡∂ 3).IsInteriorPoint (b x) := by
  obtain ⟨c, hc, hco, hc0, hcint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  set F : ℝ × ℝ → Circle × ℝ := fun p => (Circle.exp (f p.1), g p.2) with hF
  have hF' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ F := fun p =>
    IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_of_deriv_ne_zero hf hf').prodMap
        (isLocalDiffeomorph_of_deriv_ne_zero hg hg')) p)
      ((Manifold.isLocalDiffeomorph_circleExp.prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) _)
  have hq : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) (𝓡∂ 3) ∞
      fun a : EuclideanHalfSpace 1 × (ℝ × ℝ) => c (a.1, γ.collarToBoundary i (F a.2)) := fun a =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞
      ).isLocalDiffeomorph.prodMap fun p =>
        IsLocalDiffeomorphAt.comp _ _ (hF' p) (γ.isLocalDiffeomorph_collarToBoundary i _)) a)
      (hc _)
  set b : EuclideanHalfSpace 3 → M := fun x =>
    c (halfLineMk (x.1 0), γ.collarToBoundary i (F (x.1 1, x.1 2))) with hb
  have hbl : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ b := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (halfSpaceSplit.isLocalDiffeomorph x) (hq _)
  have hinjd : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ t, deriv h t ≠ 0) → Injective h :=
    fun h hh hh' u v huv => by
      rcases lt_trichotomy u v with huv' | huv' | huv'
      · obtain ⟨w, -, hw⟩ := exists_deriv_eq_zero huv' hh.continuous.continuousOn huv
        exact absurd hw (hh' w)
      · exact huv'
      · obtain ⟨w, -, hw⟩ := exists_deriv_eq_zero huv' hh.continuous.continuousOn huv.symm
        exact absurd hw (hh' w)
  have hFi : Injective F := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    have hlt := hturn p.1 q.1
    rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    exact Prod.ext (hinjd f hf hf' hk) (hinjd g hg hg' h2)
  have hbi : Injective b := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hco.injective h)
    exact halfSpaceSplit.injective (Prod.ext h1 (hFi (γ.injective_collarToBoundary i h2)))
  refine ⟨b, .of_continuous_injective_isOpenMap hbl.contMDiff.continuous hbi hbl.isOpenMap,
    hbl.contMDiff, fun x => ((hbl x).mfderivToContinuousLinearEquiv (by simp)).bijective,
    fun x hx => ?_, fun x hx => ?_⟩
  · show c (halfLineMk (x.1 0), _) = _
    rw [hx, hc0]
    rfl
  · exact hcint _ _ (by rwa [halfLineCoord_mk_of_nonneg x.2])

/-- A map which at depth zero is the collar of an annulus in some angle and the height `g` and at
positive depth is interior meets `R₊`, `R₋` and the annuli where the height tells. -/
theorem box_mem_iff {i : Fin γ.numAnnuli} {b : EuclideanHalfSpace 3 → M}
    {a : EuclideanHalfSpace 3 → Circle} {g : ℝ → ℝ}
    (h0 : ∀ x, x.1 0 = 0 → b x = γ.collar i (a x, g (x.1 2)))
    (hpos : ∀ x, 0 < x.1 0 → (𝓡∂ 3).IsInteriorPoint (b x)) (x : EuclideanHalfSpace 3) :
    (b x ∈ γ.rPlus ↔ x.1 0 = 0 ∧ 1 ≤ g (x.1 2)) ∧
      (b x ∈ γ.rMinus ↔ x.1 0 = 0 ∧ g (x.1 2) ≤ -1) ∧
      (b x ∈ γ.annuli ↔ x.1 0 = 0 ∧ |g (x.1 2)| ≤ 1) := by
  rcases (show (0 : ℝ) ≤ x.1 0 from x.2).eq_or_lt with hx | hx
  · rw [h0 x hx.symm, γ.mem_rPlus_iff, γ.mem_rMinus_iff, SuturedManifold.collar_mem_annuli_iff,
      mem_Icc, abs_le]
    simp [← hx]
  · have hb : b x ∉ (𝓡∂ 3).boundary M :=
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hpos x hx)
    have hne : ¬x.1 0 = 0 := hx.ne'
    refine ⟨iff_of_false (fun h => hb ?_) fun h => hne h.1,
      iff_of_false (fun h => hb ?_) fun h => hne h.1,
      iff_of_false (fun h => hb ?_) fun h => hne h.1⟩
    · rw [γ.boundary_eq]
      exact .inl (.inl (.inl h))
    · rw [γ.boundary_eq]
      exact .inl (.inl (.inr h))
    · obtain ⟨j, p, -, hp⟩ := mem_iUnion.1 h
      exact hp ▸ γ.collar_subset j (mem_range_self p)

end Sutured.GoodSurface
