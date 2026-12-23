/-
Rotations of annular links about the axis.
-/
import Canon.Diagram.AnnularPresents
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Reidemeister.Weighted.Hits

/-!
# Rotating an annular link about the axis

A rotation about the vertical axis carries an annular link to an annularly isotopic one, the
vertical projection to the rotated diagram, signed Gauss data to signed Gauss data and the
meetings with the ray of direction `α` to those with the ray of direction `α + θ`.

## Main results

* `Reidemeister.exists_rotated`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Reidemeister

open Diagram

/-- The rotation of space by the angle `θ` about the vertical axis. -/
def axisRot (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[Real.cos θ * p 0 - Real.sin θ * p 1,
        Real.sin θ * p 0 + Real.cos θ * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

/-- The rotation in coordinates. -/
theorem axisRot_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisRot θ p = !₂[Real.cos θ * p 0 - Real.sin θ * p 1,
      Real.sin θ * p 0 + Real.cos θ * p 1, p 2] := rfl

/-- The rotation lies above the rotation of the plane. -/
theorem vertProj_axisRot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    vertProj (axisRot θ p) = planeRot θ (vertProj p) := by
  ext i
  fin_cases i <;> simp [vertProj, axisRot_apply, planeRot]

/-- The rotation keeps the height. -/
theorem axisRot_two (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : axisRot θ p 2 = p 2 := by
  simp [axisRot_apply]

/-- The rotation by the angle zero is the identity. -/
theorem axisRot_zero (p : EuclideanSpace ℝ (Fin 3)) : axisRot 0 p = p := by
  ext i
  fin_cases i <;> simp [axisRot_apply]

/-- The rotation is injective. -/
theorem axisRot_injective (θ : ℝ) : Function.Injective (axisRot θ) := by
  intro p q h
  have hp := planeRot_neg_planeRot θ (vertProj p)
  rw [← vertProj_axisRot, h, vertProj_axisRot, planeRot_neg_planeRot] at hp
  have h2 : p 2 = q 2 := by rw [← axisRot_two θ p, h, axisRot_two]
  ext i
  fin_cases i
  · simpa [vertProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hp.symm
  · simpa [vertProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hp.symm
  · exact h2

/-- The rotation keeps the distance from the axis. -/
theorem sq_add_sq_axisRot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisRot θ p 0 ^ 2 + axisRot θ p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp [axisRot_apply]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The rotation of the plane is linear. -/
theorem planeRot_smul_add_smul (θ a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeRot θ (a • u + b • v) = a • planeRot θ u + b • planeRot θ v := by
  ext i
  fin_cases i <;> simp [planeRot] <;> ring

/-- The rotation of the plane is injective. -/
theorem planeRot_injective (θ : ℝ) : Function.Injective (planeRot θ) :=
  Function.LeftInverse.injective (planeRot_neg_planeRot θ)

/-- The rotation of the plane fixes the origin. -/
theorem planeRot_apply_zero (θ : ℝ) : planeRot θ 0 = 0 := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- The rotation of the plane keeps oriented areas. -/
theorem planeDet_planeRot (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (planeRot θ u) (planeRot θ v) = planeDet u v := by
  simp [planeDet, planeRot]
  linear_combination (u 0 * v 1 - u 1 * v 0) * Real.sin_sq_add_cos_sq θ

/-- The rotation of the plane keeps the norm. -/
theorem norm_planeRot (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ‖planeRot θ u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [planeRot, Fin.sum_univ_two]
  linear_combination (u 0 ^ 2 + u 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The rotation of the plane turns the rays. -/
theorem planeRot_rayPoint (θ α r : ℝ) :
    planeRot θ (AnnularPD.rayPoint α r) = AnnularPD.rayPoint (α + θ) r := by
  ext i
  fin_cases i <;> simp [planeRot, AnnularPD.rayPoint, Real.cos_add, Real.sin_add] <;> ring

variable {k : ℕ}

/-- The link rotated about the axis. -/
def rotatedLink (θ : ℝ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k :=
  Knot.Link.ofContDiff (fun i t => axisRot θ (K i t))
    (fun i => (axisRot θ).contDiff.comp (K.contDiff i))
    (fun i => K.periodic_comp_left (axisRot θ) i)
    (fun i t => by
      have h : deriv (fun t => axisRot θ (K i t)) t = axisRot θ (deriv (K i) t) :=
        ((axisRot θ).hasFDerivAt.comp_hasDerivAt t
          ((K.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
      rw [h]
      exact fun h => K.deriv_ne_zero i t (axisRot_injective θ (h.trans (map_zero _).symm)))
    (fun i j s t h => K.injective (axisRot_injective θ h))

/-- The components of the rotated link. -/
@[simp] theorem rotatedLink_apply (θ : ℝ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (i : Fin k) (t : ℝ) : rotatedLink θ K i t = axisRot θ (K i t) := rfl

/-- The velocity of a rotated component. -/
theorem deriv_rotated (θ : ℝ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (i : Fin k)
    (t : ℝ) : deriv (fun t => axisRot θ (K i t)) t = axisRot θ (deriv (K i) t) :=
  ((axisRot θ).hasFDerivAt.comp_hasDerivAt t
    ((K.contDiff i).differentiable (by simp) t).hasDerivAt).deriv

/-- **A rotation about the axis is an annular isotopy.** -/
theorem annularIsotopic_rotatedLink {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hK : K.IsAnnular) (θ : ℝ) : K.AnnularIsotopic (rotatedLink θ K) := by
  refine ⟨1, fun u => rotatedLink (u * θ) K, fun i => ?_, ?_, by simp, fun u i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    have hK' : ContDiff ℝ ∞ fun p : ℝ × ℝ => K i p.2 := (K.contDiff i).comp contDiff_snd
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (p.1 * θ) :=
      Real.contDiff_cos.comp (contDiff_fst.mul contDiff_const)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (p.1 * θ) :=
      Real.contDiff_sin.comp (contDiff_fst.mul contDiff_const)
    rw [contDiff_euclidean] at hK' ⊢
    intro j
    fin_cases j
    · exact (hc.mul (hK' 0)).sub (hs.mul (hK' 1))
    · exact (hs.mul (hK' 0)).add (hc.mul (hK' 1))
    · exact hK' 2
  · have e : K.reindex 1 = K := by cases K; rfl
    rw [e]
    cases hL : K
    simp only [rotatedLink, zero_mul, axisRot_zero]
    rfl
  · obtain ⟨h1, h2⟩ := hK i t
    refine ⟨?_, ?_⟩
    · rwa [rotatedLink_apply, sq_add_sq_axisRot]
    · rwa [rotatedLink_apply, axisRot_two]

/-- **The rotated diagram.**  A diagram of an annular link turned by `θ` is the projection of an
annularly isotopic link off which the same Gauss data are read, and its meetings with the ray of
direction `α + θ` are the turned meetings with the ray of direction `α`. -/
theorem exists_rotated {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hK : K.IsAnnular)
    {P : PlaneDiagram k} (hP : P.IsProjectionOf K) (θ : ℝ) :
    ∃ (K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (P' : PlaneDiagram k),
      K.AnnularIsotopic K' ∧ P'.IsProjectionOf K' ∧
      (∀ {C : Type} {T : Fin k → ℝ} {pt : C → Bool → Fin k × ℝ} {sgn : C → Bool}
        {nxt : C × Bool → C × Bool} {loops : ℕ},
        GaussReadOff T (fun i => K i) pt sgn nxt loops →
          GaussReadOff T (fun i => K' i) pt sgn nxt loops) ∧
      ∀ {N : ℕ} {α : ℝ} {x : Fin N → Fin k × ℝ}, IsRayHits P α x →
        IsRayHits P' (α + θ) x := by
  have hP0 : ∀ i t, P i t = vertProj (K i t) := hP.1
  have hPd : ∀ i t, deriv (P i) t = vertProj (deriv (K i) t) := fun i t => by
    rw [show P i = fun t => vertProj (K i t) from funext (hP0 i),
      deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t)]
  have hd : ∀ i t, deriv (rotatedLink θ K i) t = axisRot θ (deriv (K i) t) := deriv_rotated θ K
  have hproj : ∀ i t, vertProj (rotatedLink θ K i t) = planeRot θ (P i t) := fun i t => by
    rw [rotatedLink_apply, vertProj_axisRot, hP0]
  have hproj' : ∀ i t, vertProj (deriv (rotatedLink θ K i) t) = planeRot θ (deriv (P i) t) :=
    fun i t => by rw [hd, vertProj_axisRot, hPd]
  have himm : ∀ i t, vertProj (deriv (rotatedLink θ K i) t) ≠ 0 := by
    intro i t h
    rw [hproj', ← planeRot_apply_zero θ] at h
    exact P.deriv_ne_zero i t (planeRot_injective θ h)
  have htrans : ∀ i j s t, vertProj (rotatedLink θ K i s) = vertProj (rotatedLink θ K j t) →
      ¬ SameParam i j s t → LinearIndependent ℝ
        ![vertProj (deriv (rotatedLink θ K i) s), vertProj (deriv (rotatedLink θ K j) t)] := by
    intro i j s t h hne
    rw [hproj, hproj] at h
    rw [LinearIndependent.pair_iff]
    intro a b hab
    rw [hproj', hproj', ← planeRot_smul_add_smul, ← planeRot_apply_zero θ] at hab
    exact LinearIndependent.pair_iff.1 (P.transversal' i j s t (planeRot_injective θ h) hne) a b
      (planeRot_injective θ hab)
  have htriple : ∀ i j l s t u, vertProj (rotatedLink θ K i s) = vertProj (rotatedLink θ K j t) →
      vertProj (rotatedLink θ K j t) = vertProj (rotatedLink θ K l u) →
      SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u := by
    intro i j l s t u h h'
    rw [hproj, hproj] at h h'
    exact P.no_triple' i j l s t u (planeRot_injective θ h) (planeRot_injective θ h')
  refine ⟨rotatedLink θ K, PlaneDiagram.ofLink _ himm htrans htriple,
    annularIsotopic_rotatedLink hK θ, PlaneDiagram.isProjectionOf_ofLink _ himm htrans htriple,
    fun {C T pt sgn nxt loops} h => ?_, fun {N α x} hx => ?_⟩
  · have hsame : ∀ y z : Fin k × ℝ, SameShadowAt (fun i => rotatedLink θ K i) y z ↔
        SameShadowAt (fun i => K i) y z := by
      intro y z
      have e : ∀ a b : EuclideanSpace ℝ (Fin 3),
          a 0 = b 0 ∧ a 1 = b 1 ↔ vertProj a = vertProj b := by
        intro a b
        refine ⟨fun h => by simp [vertProj, h.1, h.2], fun h => ⟨?_, ?_⟩⟩
        · simpa [vertProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
        · simpa [vertProj] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
      unfold SameShadowAt
      rw [e, e, hproj, hproj, (planeRot_injective θ).eq_iff, hP0, hP0]
    have hturn : ∀ y z : Fin k × ℝ, turn (fun i => rotatedLink θ K i) y z =
        turn (fun i => K i) y z := by
      intro y z
      simp only [turn]
      rw [hd, hd]
      simp [axisRot_apply]
      linear_combination (deriv (K y.1) y.2 0 * deriv (K z.1) z.2 1 -
        deriv (K y.1) y.2 1 * deriv (K z.1) z.2 0) * Real.sin_sq_add_cos_sq θ
    refine ⟨fun c => (hsame _ _).2 (h.shadow c), fun c => ?_, h.inj,
      fun y z hy hne => h.complete y z ((hsame _ _).1 hy) hne, fun c => ?_, fun c => ?_, h.next,
      h.loops_eq⟩
    · simpa only [rotatedLink_apply, axisRot_two] using h.height c
    · rw [hturn]
      exact h.turn_ne c
    · rw [hturn]
      exact h.sgn_iff c
  · have happ : ∀ i t, PlaneDiagram.ofLink _ himm htrans htriple i t = planeRot θ (P i t) :=
      fun i t => hproj i t
    have hder : ∀ i t, deriv (PlaneDiagram.ofLink _ himm htrans htriple i) t =
        planeRot θ (deriv (P i) t) := fun i t => by
      rw [← hproj']
      exact deriv_vertProj_comp (((rotatedLink θ K).contDiff i).differentiable (by simp) t)
    refine ⟨?_, fun m => ?_, fun i t ⟨r, hr, e⟩ => hx.exhaust i t ⟨r, hr, ?_⟩, fun m => ?_⟩
    · intro m m' hm
      simp only [happ, norm_planeRot]
      exact hx.strictMono hm
    · obtain ⟨r, hr, e⟩ := hx.onRay m
      exact ⟨r, hr, by rw [happ, e, planeRot_rayPoint]⟩
    · rw [happ, ← planeRot_rayPoint] at e
      exact planeRot_injective θ e
    · rw [hder, happ, planeDet_planeRot]
      exact hx.transversal m

end Reidemeister
