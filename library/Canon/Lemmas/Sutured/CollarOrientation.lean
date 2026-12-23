/-
The orientation of a circle of collars in the boundary of an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Lemmas.Sutured.OutwardField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Orienting a collar in the boundary

An immersed plane in the boundary of an oriented 3-manifold makes positive frames with the outward
vectors either in its own sense at every point or in the reversed sense at every point.  So a
collar `Circle × ℝ → ∂M` satisfies the orientation condition of a suture after composing it with
the identity or with the inversion of the circle.

## Main results

* `Sutured.forall_isPositiveFrame_or_reversed`: the dichotomy for an immersed plane.
* `Sutured.forall_isPositiveFrame_collar_or_inv`: the dichotomy for a collar.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The determinant of a vector and two vectors with first coordinate zero. -/
theorem spaceDet_of_apply_zero (u x y : E3) (hx : x 0 = 0) (hy : y 0 = 0) :
    spaceDet ![u, x, y] = u 0 * (x 1 * y 2 - x 2 * y 1) := by
  simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
    hx, hy]
  ring

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The determinant of a vector and two vectors tangent to the boundary. -/
theorem frameDet_of_apply_zero {p : M} {ν x y : TangentSpace (𝓡∂ 3) p}
    (hx : (show E3 from x) 0 = 0) (hy : (show E3 from y) 0 = 0) :
    frameDet ![ν, x, y] = (show E3 from ν) 0 *
      ((show E3 from x) 1 * (show E3 from y) 2 - (show E3 from x) 2 * (show E3 from y) 1) :=
  spaceDet_of_apply_zero _ _ _ hx hy

/-- Whether two vectors tangent to the boundary complete an outward vector to a positive frame
does not depend on the outward vector. -/
theorem isPositiveFrame_congr_outward {p : M} {ν ν' x y : TangentSpace (𝓡∂ 3) p}
    (hν : (show E3 from ν) 0 < 0) (hν' : (show E3 from ν') 0 < 0)
    (hx : (show E3 from x) 0 = 0) (hy : (show E3 from y) 0 = 0)
    (h : IsPositiveFrame o p ![ν, x, y]) : IsPositiveFrame o p ![ν', x, y] := by
  rw [isPositiveFrame_iff_det, frameDet_of_apply_zero hx hy] at h ⊢
  nlinarith [mul_pos (neg_pos.2 hν') h, neg_pos.2 hν]

variable [CompactSpace M] [T2Space M] (o)

/-- **An immersed plane in the boundary has one sense.**  Outward vectors and the velocities of
the plane along its coordinates are positive frames everywhere, or become so everywhere when the
first velocity is reversed. -/
theorem forall_isPositiveFrame_or_reversed {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g) (hb : ∀ u, g u ∈ (𝓡∂ 3).boundary M)
    (hinj : ∀ u, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u)) :
    (∀ u ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν → IsPositiveFrame o (g u)
      ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ)]) ∨
    ∀ u ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν → IsPositiveFrame o (g u)
      ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((-1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ)] := by
  obtain ⟨F, hF, hFb⟩ := exists_outward_field (M := M)
  let D : ∀ u, ℝ × ℝ →L[ℝ] E3 := fun u => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u
  have hd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u := fun u =>
    (hg u).mdifferentiableAt (by simp)
  have h0 : ∀ u e, D u e 0 = 0 := fun u e =>
    Manifold.mfderiv_apply_zero_eq_zero (hd u) BoundarylessManifold.isInteriorPoint (hb u) e
  let frame : ℝ → ∀ u, Fin 3 → TangentSpace (𝓡∂ 3) (g u) := fun a u =>
    ![F (g u), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((a, 0) : ℝ × ℝ),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ)]
  have hdet : ∀ a u, frameDet (frame a u) = (show E3 from F (g u)) 0 *
      (a * (D u (1, 0) 1 * D u (0, 1) 2 - D u (1, 0) 2 * D u (0, 1) 1)) := fun a u => by
    have ha : D u ((a, 0) : ℝ × ℝ) = a • D u (1, 0) := by
      rw [← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
    refine (frameDet_of_apply_zero (h0 u _) (h0 u _)).trans ?_
    show _ * (D u (a, 0) 1 * D u (0, 1) 2 - D u (a, 0) 2 * D u (0, 1) 1) = _
    rw [ha, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hne : ∀ u, D u (1, 0) 1 * D u (0, 1) 2 - D u (1, 0) 2 * D u (0, 1) 1 ≠ 0 := fun u hm => by
    have hzero : ∀ j : Fin 3, D u (D u (0, 1) j, -(D u (1, 0) j)) = 0 := fun j => by
      have e : D u (D u (0, 1) j, -(D u (1, 0) j)) =
          D u (0, 1) j • D u (1, 0) - D u (1, 0) j • D u (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_sub]
        congr 1
        ext <;> simp
      rw [e]
      ext i
      fin_cases i <;> fin_cases j <;> simp [h0] <;> linarith
    have hcol : ∀ j : Fin 3, D u (1, 0) j = 0 := fun j => by
      have h := hinj u ((hzero j).trans (map_zero (D u)).symm)
      simpa using congrArg Prod.snd h
    have h1 : D u (1, 0) = 0 := PiLp.ext hcol
    have h := hinj u (h1.trans (map_zero (D u)).symm)
    exact one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0)
  have hsign : ∀ u, IsPositiveFrame o (g u) (frame 1 u) ↔
      ¬ IsPositiveFrame o (g u) (frame (-1) u) := fun u => by
    simp only [isPositiveFrame_iff_det, hdet, one_mul, neg_one_mul, mul_neg, neg_pos, not_lt]
    refine ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm ?_)⟩
    refine mul_ne_zero ?_ (mul_ne_zero (hFb _ (hb u)).ne (hne u))
    unfold Manifold.Orientation.sign
    split_ifs <;> norm_num
  have hvel : ∀ e : ℝ × ℝ, Continuous fun u =>
      (⟨g u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u e⟩ : TangentBundle (𝓡∂ 3) M) := fun e =>
    (hg.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := e))))
  have hopen : ∀ a, IsOpen {u | IsPositiveFrame o (g u) (frame a u)} := fun a =>
    isOpen_iff_mem_nhds.2 fun u hu => eventually_isPositiveFrame (π := g) (v := frame a)
      (fun i => by
        fin_cases i
        exacts [(hF.comp hg.continuous).continuousAt, (hvel (a, 0)).continuousAt,
          (hvel (0, 1)).continuousAt]) hu
  have hcl : IsClopen {u | IsPositiveFrame o (g u) (frame 1 u)} :=
    ⟨isOpen_compl_iff.1 (by
      rw [show {u | IsPositiveFrame o (g u) (frame 1 u)}ᶜ =
        {u | IsPositiveFrame o (g u) (frame (-1) u)} from
          ext fun u => by simp [hsign u]]
      exact hopen _), hopen _⟩
  rcases isClopen_iff.1 hcl with h | h
  · refine Or.inr fun u ν hν => ?_
    have hpos : IsPositiveFrame o (g u) (frame (-1) u) := not_not.1 fun hn =>
      eq_empty_iff_forall_notMem.1 h u ((hsign u).2 hn)
    exact isPositiveFrame_congr_outward (hFb _ (hb u))
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2 (h0 u _) (h0 u _) hpos
  · refine Or.inl fun u ν hν => ?_
    exact isPositiveFrame_congr_outward (hFb _ (hb u))
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2 (h0 u _) (h0 u _)
      (eq_univ_iff_forall.1 h u)

/-- **A collar has one sense.**  An immersed collar `Circle × ℝ` in the boundary satisfies the
orientation condition of a suture as it stands or after the circle is inverted. -/
theorem forall_isPositiveFrame_collar_or_inv {c : Circle × ℝ → M}
    (hc : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c)
    (hb : ∀ p, c p ∈ (𝓡∂ 3).boundary M)
    (hli : ∀ (z : Circle) (t a b : ℝ),
      a • (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z * Circle.exp s, t)) 0 (1 : ℝ)) +
        b • (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z, s)) t (1 : ℝ)) = 0 →
      a = 0 ∧ b = 0) :
    (∀ (z : Circle) (t : ℝ) ν, Manifold.IsOutwardPointing (𝓡∂ 3) (c (z, t)) ν →
      IsPositiveFrame o (c (z, t))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z * Circle.exp s, t)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z, s)) t (1 : ℝ)]) ∨
    ∀ (z : Circle) (t : ℝ) ν, Manifold.IsOutwardPointing (𝓡∂ 3) (c (z⁻¹, t)) ν →
      IsPositiveFrame o (c (z⁻¹, t))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c ((z * Circle.exp s)⁻¹, t)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (z⁻¹, s)) t (1 : ℝ)] := by
  let g : ℝ × ℝ → M := fun u => c (Circle.exp u.1, u.2)
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g :=
    hc.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  have hcurve : ∀ (u e : ℝ × ℝ) (L : ℝ → ℝ × ℝ) (s : ℝ), L s = u → HasDerivAt L e s →
      (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (g ∘ L) s (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u e := fun u e L s hs hL => by
    subst hs
    have h := mfderiv_comp_apply s ((hg (L s)).mdifferentiableAt (by simp))
      hL.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, hL.hasFDerivAt.fderiv] at h
    exact h.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g (L s)) (one_smul ℝ e))
  have hshift : ∀ θ t k : ℝ, HasDerivAt (fun s : ℝ => ((θ + k * s, t) : ℝ × ℝ)) (k, 0) 0 :=
    fun θ t k => (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add θ :
      HasDerivAt (fun s : ℝ => θ + k * s) k 0).prodMk (hasDerivAt_const _ _)
  have hvert : ∀ θ t : ℝ, HasDerivAt (fun s : ℝ => ((θ, s) : ℝ × ℝ)) (0, 1) t :=
    fun θ t => (hasDerivAt_const _ _).prodMk (hasDerivAt_id t)
  have hz : ∀ θ t : ℝ, (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun s : ℝ => c (Circle.exp θ * Circle.exp s, t)) 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g (θ, t) ((1, 0) : ℝ × ℝ) := fun θ t => by
    rw [show (fun s : ℝ => c (Circle.exp θ * Circle.exp s, t)) =
      g ∘ fun s : ℝ => (θ + 1 * s, t) from funext fun s => by simp [g, Circle.exp_add]]
    exact hcurve _ _ _ _ (by simp) (hshift θ t 1)
  have ht : ∀ θ t : ℝ, (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun s : ℝ => c (Circle.exp θ, s)) t (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g (θ, t) ((0, 1) : ℝ × ℝ) := fun θ t =>
    hcurve _ _ _ _ rfl (hvert θ t)
  have hinj : ∀ u, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u) := by
    rintro ⟨θ, t⟩
    let L : ℝ × ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g (θ, t)
    show Injective L
    refine (injective_iff_map_eq_zero L).2 fun ⟨a, b⟩ hab => ?_
    have h := hli (Circle.exp θ) t a b (by
      rw [hz, ht]
      show a • L (1, 0) + b • L (0, 1) = 0
      rw [← map_smul, ← map_smul, ← map_add, ← hab]
      congr 1
      ext <;> simp)
    rw [h.1, h.2]
    rfl
  rcases forall_isPositiveFrame_or_reversed o hg (fun u => hb _) hinj with h | h
  · refine Or.inl fun z t ν hν => ?_
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact (congrArg₂ (fun a b : E3 => IsPositiveFrame o _ ![(ν : E3), a, b]) (hz θ t)
      (ht θ t)).mpr (h (θ, t) ν hν)
  · refine Or.inr fun z t => ?_
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have he : (fun s : ℝ => c ((Circle.exp θ * Circle.exp s)⁻¹, t)) =
        g ∘ fun s : ℝ => (-θ + (-1) * s, t) :=
      funext fun s => by simp [g, Circle.exp_add, Circle.exp_neg, mul_comm]
    rw [he, show (Circle.exp θ)⁻¹ = Circle.exp (-θ) from (Circle.exp_neg θ).symm]
    intro ν hν
    exact (congrArg₂ (fun a b : E3 => IsPositiveFrame o _ ![(ν : E3), a, b])
      (hcurve _ _ _ _ (by simp) (hshift (-θ) t (-1))) (ht (-θ) t)).mpr (h (-θ, t) ν hν)

end Sutured

end
