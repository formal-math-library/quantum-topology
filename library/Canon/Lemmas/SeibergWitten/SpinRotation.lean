/-
Change of the frame of the spinor bundle by a map to the unit quaternions: the spin-c structures
of a frame field and of its rotated field have the same Seiberg-Witten equations.
-/
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Canon.Lemmas.SeibergWitten.PillowField
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock

/-!
# Rotation of the spinor frame

In the frame model spinors are functions with values in the quaternions, Clifford multiplication
is left multiplication and the complex structure of the spin-c structure of a nowhere zero field
with direction `n` is right multiplication by `-n`.  Let `g` be a map to the unit quaternions.
Right multiplication by `g` commutes with Clifford multiplication and carries the complex
structure of the third frame field `e 2`, with direction `k`, to that of the field with direction
`n = star g * k * g`.  So it is an isomorphism from the spin-c structure of `e 2` to that of the
rotated field, and it carries the gauge field `A₀ + i a` of the first to the gauge field
`A₀ + i (a + θ)` of the second, where `θ = 2 (dg g⁻¹)_k` is twice the `k`-component of the
right-invariant Maurer-Cartan form of `g`.

The Seiberg-Witten map is equivariant: `SeibergWitten.seibergWittenAt_mul_rotation`, at a point
of any three-manifold with a frame.  The proof uses every term which the direction of the field
contributes to the equations: the term `-(1/2) ψ (e i n) n` of the connection on spinors, the
quadratic map, and the curvature `-n · (e i n × e j n)` of the base gauge field, which cancels
against the exterior derivative of `θ` by the Maurer-Cartan equation.

On the flat three-torus the equivariance is proved for all configurations of Sobolev class
`L²_1`: `SeibergWitten.ae_seibergWittenAt_mul_rotation_torusFrame`.

## Main definitions and results

* `SeibergWitten.rotatedAxis G`: the vector of `star G * k * G`.
* `SeibergWitten.seibergWittenAt_mul_rotation`: the equivariance at a point.
* `Manifold.FlatTorus.frameDeriv_torusFrame_mul`, `Manifold.FlatTorus.frameDeriv_torusFrame_comm`,
  `Manifold.FlatTorus.isWeakFrameDeriv_mul_quaternion`: product rules and commuting derivatives
  on the flat torus.
* `SeibergWitten.rotationForm g i`: the vector of `(e i g) * star g`.
* `SeibergWitten.ae_seibergWittenAt_mul_rotation_torusFrame`: the equivariance on the flat
  three-torus, for configurations of class `L²_1`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

/-! ### Quaternion algebra -/

/-- The image of the third basis vector under the rotation of the quaternion `G`: the vector of
the imaginary parts of `star G * k * G`.  For `G` of norm one it is a unit vector. -/
def rotatedAxis (G : ℍ[ℝ]) : Fin 3 → ℝ :=
  ![(star G * imQ (Pi.single 2 1) * G).imI, (star G * imQ (Pi.single 2 1) * G).imJ,
    (star G * imQ (Pi.single 2 1) * G).imK]

/-- The derivative of the rotated axis when `G` moves with velocity `r * G`, for an imaginary
quaternion `r`: the vector of the imaginary parts of `star G * (k * r - r * k) * G`. -/
def rotatedAxisDeriv (G : ℍ[ℝ]) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(star G * (imQ (Pi.single 2 1) * imQ r - imQ r * imQ (Pi.single 2 1)) * G).imI,
    (star G * (imQ (Pi.single 2 1) * imQ r - imQ r * imQ (Pi.single 2 1)) * G).imJ,
    (star G * (imQ (Pi.single 2 1) * imQ r - imQ r * imQ (Pi.single 2 1)) * G).imK]

/-- The rotated axis, as an imaginary quaternion. -/
theorem imQ_rotatedAxis (G : ℍ[ℝ]) :
    imQ (rotatedAxis G) = star G * imQ (Pi.single 2 1) * G := by
  ext <;> simp [rotatedAxis, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The derivative of the rotated axis, as an imaginary quaternion: the derivative of
`star G * k * G` in the direction `r * G`. -/
theorem imQ_rotatedAxisDeriv (G : ℍ[ℝ]) (r : Fin 3 → ℝ) :
    imQ (rotatedAxisDeriv G r) =
      star (imQ r * G) * imQ (Pi.single 2 1) * G + star G * imQ (Pi.single 2 1) * (imQ r * G) := by
  ext <;> simp [rotatedAxisDeriv, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The rotated axis has length `|G|²`. -/
theorem sum_rotatedAxis_sq (G : ℍ[ℝ]) : ∑ j, rotatedAxis G j ^ 2 = normSq G ^ 2 := by
  simp only [Quaternion.normSq_def']
  simp [rotatedAxis, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- Right multiplication by the rotated axis is right multiplication by `k` before the
rotation. -/
theorem mul_imQ_rotatedAxis (G ψ : ℍ[ℝ]) :
    ψ * G * imQ (rotatedAxis G) = normSq G • (ψ * imQ (Pi.single 2 1) * G) := by
  simp only [Quaternion.normSq_def']
  ext <;> simp [rotatedAxis, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The terms which the rotation adds to the connection on spinors: the derivative `ψ * (r * G)`
of the factor `G`, the term of the derivative of the rotated axis and the term of the one-form
`2 r₂` cancel when `G` has norm one. -/
theorem mul_rotation_connection (G ψ : ℍ[ℝ]) (r : Fin 3 → ℝ) :
    ψ * (imQ r * G)
      - (1 / 2 : ℝ) • (ψ * G * imQ (rotatedAxisDeriv G r) * imQ (rotatedAxis G))
      - (r 2) • (ψ * G * imQ (rotatedAxis G)) =
    (1 - (normSq G) ^ 2) • (ψ * (imQ r * G))
      + ((normSq G) ^ 2 - normSq G) • (r 2 • (ψ * imQ (Pi.single 2 1) * G)) := by
  simp only [Quaternion.normSq_def']
  ext <;> simp [rotatedAxis, rotatedAxisDeriv, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The quadratic map of the rotated spinor for the rotated axis is the quadratic map of the
spinor for the third basis vector, up to the factor `|G|⁴`. -/
theorem quadratic_mul_rotation (G ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    (quadratic (rotatedAxis G) (ψ * G) v).im =
      (normSq G) ^ 2 * (quadratic (Pi.single 2 1) ψ v).im := by
  simp only [Quaternion.normSq_def']
  simp [quadratic, spinorInner, spinorSMul, clifford, rotatedAxis, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  ring

/-- The triple product of the rotated axis with two of its derivatives: four times the third
component of the vector product of the two velocities, up to the factor `|G|⁶`. -/
theorem rotatedAxis_dotProduct_crossProduct (G : ℍ[ℝ]) (r r' : Fin 3 → ℝ) :
    rotatedAxis G ⬝ᵥ crossProduct (rotatedAxisDeriv G r) (rotatedAxisDeriv G r') =
      (normSq G) ^ 3 * (4 * crossProduct r r' 2) := by
  simp only [Quaternion.normSq_def']
  simp [rotatedAxis, rotatedAxisDeriv, crossProduct, dotProduct, Fin.sum_univ_three, imQ_re,
    imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The Maurer-Cartan equation in the `k`-component, at a point: for velocities `r * G` and
`r' * G` the `k`-component of `(r' * G) * star (r * G) - (r * G) * star (r' * G)` is twice the
third component of the vector product of `r` and `r'`, up to the factor `|G|²`. -/
theorem imK_mul_star_sub_mul_star (G : ℍ[ℝ]) (r r' : Fin 3 → ℝ) :
    ((imQ r' * G) * star (imQ r * G) - (imQ r * G) * star (imQ r' * G)).imK =
      normSq G * (2 * crossProduct r r' 2) := by
  simp only [Quaternion.normSq_def']
  simp [crossProduct, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-! ### Equivariance of the Seiberg-Witten map at a point -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Right multiplication by a map to the unit quaternions carries the connection on spinors of
the spin-c structure of the third frame field to that of the rotated field.  At the point `x`
the map has the value `G`, of norm one, and the derivatives `r i * G` along the frame, with
`r i` imaginary; the field `u` has the direction `rotatedAxis G` at `x`, with derivatives
`rotatedAxisDeriv G (r i)`; and the one-form changes by `2 (r i)₂`. -/
theorem spinorDeriv_mul_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (G : ℍ[ℝ]) (hG : normSq G = 1)
    (r : Fin 3 → Fin 3 → ℝ) (hd : direction he u x = rotatedAxis G)
    (hdq : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (rotatedAxisDeriv G (r i)))
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he u x (a + fun i => 2 * r i 2) (ψ * G)
        (fun j => dψ j * G + ψ * (imQ (r j) * G)) i =
      spinorDeriv he (e 2) x a ψ dψ i * G := by
  have h1 := mul_rotation_connection G ψ (r i)
  have h2 := mul_imQ_rotatedAxis G ψ
  rw [hG] at h1 h2
  simp only [one_pow, sub_self, zero_smul, add_zero, one_smul] at h1 h2
  have h0 : frameDeriv e i (fun y => imQ (direction he (e 2) y)) x = 0 := by
    rw [direction_frame_eq]
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  have hd2 : direction he (e 2) x = Pi.single 2 1 := congrFun (direction_frame_eq he 2) x
  simp only [spinorDeriv, hd, hdq, h0, hd2, Pi.add_apply, mul_zero, zero_mul, smul_zero,
    sub_zero]
  rw [h2]
  have h3 : ψ * (imQ (r i) * G) = (1 / 2 : ℝ) • (ψ * G * imQ (rotatedAxisDeriv G (r i)) *
      imQ (rotatedAxis G)) + (r i 2) • (ψ * imQ (Pi.single 2 1) * G) := by
    rw [← h2]
    rw [sub_sub, sub_eq_zero] at h1
    exact h1
  rw [h3]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
  module

/-- **The Seiberg-Witten map is equivariant under rotations of the spinor frame**, at a point of
a three-manifold with a frame.  Let a map to the unit quaternions have the value `G` at `x` and
the derivatives `r i * G` along the frame, with `r i` imaginary; let the field `u` have the
direction `rotatedAxis G` at `x`, with derivatives `rotatedAxisDeriv G (r i)`; and let `dθ` be
derivatives at `x` of the one-form `θ = 2 (r ·)₂`, twice the `k`-component of the right-invariant
Maurer-Cartan form, which satisfy the Maurer-Cartan equation
`(dθ) (e i, e j) = 4 (r i × r j)₂`.  Then the Seiberg-Witten map of the spin-c structure of `u`
at the jet of `(ψ * G, a + θ)` is that of the spin-c structure of the frame field `e 2` at the
jet of `(ψ, a)`, with its spinor component multiplied on the right by `G`. -/
theorem seibergWittenAt_mul_rotation (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (G : ℍ[ℝ]) (hG : normSq G = 1)
    (r : Fin 3 → Fin 3 → ℝ) (hd : direction he u x = rotatedAxis G)
    (hdq : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (rotatedAxisDeriv G (r i)))
    (hdn : ∀ i, frameDeriv e i (direction he u) x = rotatedAxisDeriv G (r i))
    (dθ : Fin 3 → Fin 3 → ℝ)
    (hθ : ∀ i j, dθ i j - dθ j i - ∑ k, structureFunction he i j k x * (2 * r k 2) =
      4 * crossProduct (r i) (r j) 2)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt he u η x ((ψ * G, a + fun i => 2 * r i 2),
        fun j => (dψ j * G + ψ * (imQ (r j) * G), da j + dθ j)) =
      ((seibergWittenAt he (e 2) η x ((ψ, a), fun j => (dψ j, da j))).1 * G,
        (seibergWittenAt he (e 2) η x ((ψ, a), fun j => (dψ j, da j))).2) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · show dirac he u x (a + fun i => 2 * r i 2) (ψ * G)
        (fun j => dψ j * G + ψ * (imQ (r j) * G)) = dirac he (e 2) x a ψ dψ * G
    unfold dirac
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spinorDeriv_mul_rotation he u x G hG r hd hdq ψ a dψ i]
    simp only [clifford, mul_assoc]
  · show (1 / 2) * (quadratic (direction he u x) (ψ * G) (Pi.single k 1)).im
        - (curvature he u x (a + fun i => 2 * r i 2) (fun i => da i + dθ i) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x]) =
      (1 / 2) * (quadratic (direction he (e 2) x) ψ (Pi.single k 1)).im
        - (curvature he (e 2) x a (fun i => da i) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x])
    have hd2 : direction he (e 2) x = Pi.single 2 1 := congrFun (direction_frame_eq he 2) x
    have hq := quadratic_mul_rotation G ψ (Pi.single k 1)
    have ht := rotatedAxis_dotProduct_crossProduct G (r (k + 1)) (r (k + 2))
    rw [hG] at hq ht
    rw [hd, hq, hd2, curvature_frame]
    unfold curvature
    rw [hd, hdn, hdn, ht]
    have h := hθ (k + 1) (k + 2)
    simp only [Pi.add_apply, Fin.sum_univ_three] at h ⊢
    linear_combination -h

end Pointwise

end SeibergWitten

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product rule on the flat torus for functions with values in a normed algebra. -/
theorem frameDeriv_torusFrame_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {a b : FlatTorus d → A} (ha : ContDiff ℝ 1 (a ∘ proj)) (hb : ContDiff ℝ 1 (b ∘ proj))
    (i : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (fun q => a q * b q) q =
      frameDeriv torusFrame i a q * b q + a q * frameDeriv torusFrame i b q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj, frameDeriv_torusFrame_proj]
  have h := (((ha.differentiable one_ne_zero) x).hasFDerivAt.mul'
    ((hb.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  have h' : fderiv ℝ ((fun q => a q * b q) ∘ proj) x =
      (a ∘ proj) x • fderiv ℝ (b ∘ proj) x +
        (fderiv ℝ (a ∘ proj) x).smulRight ((b ∘ proj) x) := h
  rw [h']
  simp [add_comm]

/-- The derivative along a coordinate field of a smooth function on the torus is smooth. -/
theorem contDiff_frameDeriv_torusFrame {f : FlatTorus d → V} (hf : ContDiff ℝ ∞ (f ∘ proj))
    (i : Fin d) : ContDiff ℝ ∞ (frameDeriv torusFrame i f ∘ proj) := by
  have hg : frameDeriv torusFrame i f ∘ proj =
      fun x => fderiv ℝ (f ∘ proj) x (EuclideanSpace.single i 1) :=
    funext (frameDeriv_torusFrame_proj i f)
  rw [hg]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivatives along the coordinate fields of the torus commute on smooth functions. -/
theorem frameDeriv_torusFrame_comm {f : FlatTorus d → V} (hf : ContDiff ℝ ∞ (f ∘ proj))
    (i j : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (frameDeriv torusFrame j f) q =
      frameDeriv torusFrame j (frameDeriv torusFrame i f) q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have key : ∀ i j : Fin d, frameDeriv torusFrame i (frameDeriv torusFrame j f) (proj x) =
      fderiv ℝ (fderiv ℝ (f ∘ proj)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    intro i j
    have hg : frameDeriv torusFrame j f ∘ proj =
        fun y => fderiv ℝ (f ∘ proj) y (EuclideanSpace.single j 1) :=
      funext (frameDeriv_torusFrame_proj j f)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ proj)) x :=
      ((hf.fderiv_right (m := 1) (by norm_num; decide)).differentiable one_ne_zero) x
    rw [frameDeriv_torusFrame_proj, hg, fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  rw [key i j, key j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top))
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The conjugate of a quaternion, as a continuous linear map: `star q = 2 Re q - q`. -/
theorem star_eq_clm (q : ℍ[ℝ]) :
    ((2 : ℝ) • (SeibergWitten.quaternionCoord 0).smulRight (1 : ℍ[ℝ])
      - ContinuousLinearMap.id ℝ ℍ[ℝ]) q = star q := by
  have h0 : SeibergWitten.quaternionCoord 0 q = q.re := rfl
  ext <;> simp [h0]
  ring

/-- The conjugate of a continuously differentiable quaternion valued function on the torus is
continuously differentiable. -/
theorem contDiff_star_comp_proj {n : WithTop ℕ∞} {g : FlatTorus d → ℍ[ℝ]}
    (hg : ContDiff ℝ n (g ∘ proj)) : ContDiff ℝ n ((fun q => star (g q)) ∘ proj) := by
  have e : ((fun q => star (g q)) ∘ proj) =
      ⇑((2 : ℝ) • (SeibergWitten.quaternionCoord 0).smulRight (1 : ℍ[ℝ])
        - ContinuousLinearMap.id ℝ ℍ[ℝ]) ∘ (g ∘ proj) :=
    funext fun x => (star_eq_clm _).symm
  rw [e]
  exact ContinuousLinearMap.contDiff _ |>.comp hg

/-- The derivative of the conjugate is the conjugate of the derivative. -/
theorem frameDeriv_torusFrame_star {g : FlatTorus d → ℍ[ℝ]} (hg : ContDiff ℝ 1 (g ∘ proj))
    (i : Fin d) (q : FlatTorus d) :
    frameDeriv torusFrame i (fun q => star (g q)) q = star (frameDeriv torusFrame i g q) := by
  have h := frameDeriv_torusFrame_clm_comp ((2 : ℝ) • (SeibergWitten.quaternionCoord 0).smulRight
    (1 : ℍ[ℝ]) - ContinuousLinearMap.id ℝ ℍ[ℝ]) hg i q
  simp only [star_eq_clm] at h
  exact h

/-- **The product rule for a smooth quaternion factor on the right**, on the flat torus: if `dψ`
is a weak derivative of the square integrable function `ψ` along the `j`-th coordinate field and
`g` is smooth, then `dψ * g + ψ * (e j g)` is a weak derivative of `ψ * g`. -/
theorem isWeakFrameDeriv_mul_quaternion {j : Fin d} {ψ dψ g : FlatTorus d → ℍ[ℝ]}
    (hg : ContDiff ℝ ∞ (g ∘ proj))
    (h : IsWeakFrameDeriv isLocalFrameOn_torusFrame j ψ dψ)
    (hψ : MemLp ψ 2 (frameVolume (torusFrame (d := d)))) :
    IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => ψ q * g q)
      (fun q => dψ q * g q + ψ q * frameDeriv torusFrame j g q) := by
  have hg1 : ContDiff ℝ 1 (g ∘ proj) := hg.of_le (by simp)
  have hprob := isProbabilityMeasure_frameVolume_torusFrame (d := d)
  have key : ∀ (p : Fin 4) (b : ℍ[ℝ]), IsWeakFrameDeriv isLocalFrameOn_torusFrame j
      (fun q => SeibergWitten.quaternionCoord p (g q) • (ψ q * b))
      (fun q => SeibergWitten.quaternionCoord p (g q) • (dψ q * b) +
        SeibergWitten.quaternionCoord p (frameDeriv torusFrame j g q) • (ψ q * b)) := by
    intro p b
    have hc : ContDiff ℝ ∞ ((fun q => SeibergWitten.quaternionCoord p (g q)) ∘ proj) :=
      (SeibergWitten.quaternionCoord p).contDiff.comp hg
    have hA := (h.clm_comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip b)).smul_left
      (a := fun q => SeibergWitten.quaternionCoord p (g q))
      ((contMDiff_iff_contDiff_comp_proj _).2 hc)
      (continuous_frameDeriv_torusFrame (hc.of_le (by simp)) j)
      ((((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip b).comp_memLp' hψ).locallyIntegrable
        (by norm_num))
    refine hA.congr (ae_of_all _ fun q => ?_) (ae_of_all _ fun q => ?_)
    · simp
    · simp only [frameDeriv_torusFrame_clm_comp (SeibergWitten.quaternionCoord p) hg1 j q]
      simp
  have h0 : ∀ G : ℍ[ℝ], SeibergWitten.quaternionCoord 0 G = G.re := fun _ => rfl
  have h1 : ∀ G : ℍ[ℝ], SeibergWitten.quaternionCoord 1 G = G.imI := fun _ => rfl
  have h2 : ∀ G : ℍ[ℝ], SeibergWitten.quaternionCoord 2 G = G.imJ := fun _ => rfl
  have h3 : ∀ G : ℍ[ℝ], SeibergWitten.quaternionCoord 3 G = G.imK := fun _ => rfl
  refine ((((key 0 1).add (key 1 (SeibergWitten.imQ (Pi.single 0 1)))).add
    (key 2 (SeibergWitten.imQ (Pi.single 1 1)))).add
    (key 3 (SeibergWitten.imQ (Pi.single 2 1)))).congr (ae_of_all _ fun q => ?_)
    (ae_of_all _ fun q => ?_)
  · simp only [h0, h1, h2, h3]
    ext <;> simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK] <;> ring
  · simp only [h0, h1, h2, h3]
    ext <;> simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK] <;> ring

end FlatTorus

end Manifold

namespace SeibergWitten

/-! ### Rotations of the spinor frame on the flat three-torus -/

/-- The right-invariant Maurer-Cartan form of a map `g` from the flat three-torus to the
quaternions, on the `i`-th coordinate field: the vector of the imaginary parts of
`(e i g) * star g`. -/
def rotationForm (g : FlatTorus 3 → ℍ[ℝ]) (i : Fin 3) (q : FlatTorus 3) : Fin 3 → ℝ :=
  ![(frameDeriv torusFrame i g q * star (g q)).imI,
    (frameDeriv torusFrame i g q * star (g q)).imJ,
    (frameDeriv torusFrame i g q * star (g q)).imK]

section Torus

variable {g : FlatTorus 3 → ℍ[ℝ]}

/-- For a map to the unit quaternions `(e i g) * star g` is an imaginary quaternion. -/
theorem re_frameDeriv_mul_star (hg : ContDiff ℝ 1 (g ∘ proj)) (hn : ∀ q, normSq (g q) = 1)
    (i : Fin 3) (q : FlatTorus 3) : (frameDeriv torusFrame i g q * star (g q)).re = 0 := by
  have hs := contDiff_star_comp_proj hg
  have hconst : (fun q => g q * star (g q)) = fun _ => (1 : ℍ[ℝ]) := by
    funext q
    rw [Quaternion.self_mul_star, hn]
    simp
  have h := frameDeriv_torusFrame_mul hg hs i q
  rw [hconst, frameDeriv_torusFrame_const, frameDeriv_torusFrame_star hg] at h
  have h2 : (0 : ℍ[ℝ]).re = (frameDeriv torusFrame i g q * star (g q)
      + g q * star (frameDeriv torusFrame i g q)).re := congrArg (fun x : ℍ[ℝ] => x.re) h
  have h3 : (g q * star (frameDeriv torusFrame i g q)).re =
      (frameDeriv torusFrame i g q * star (g q)).re := by
    rw [← Quaternion.re_star (frameDeriv torusFrame i g q * star (g q)), star_mul, star_star]
  rw [Quaternion.re_add, h3, Quaternion.re_zero] at h2
  linarith

/-- The derivatives of a map to the unit quaternions are `r * g` with `r` the imaginary
quaternion of the Maurer-Cartan form. -/
theorem frameDeriv_eq_imQ_rotationForm_mul (hg : ContDiff ℝ 1 (g ∘ proj))
    (hn : ∀ q, normSq (g q) = 1) (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i g q = imQ (rotationForm g i q) * g q := by
  have h1 : imQ (rotationForm g i q) = frameDeriv torusFrame i g q * star (g q) := by
    ext
    · rw [imQ_re, re_frameDeriv_mul_star hg hn]
    · simp [imQ_imI, rotationForm]
    · simp [imQ_imJ, rotationForm]
    · simp [imQ_imK, rotationForm]
  rw [h1, mul_assoc, Quaternion.star_mul_self, hn]
  simp

/-- The derivatives of `star g * k * g`, the imaginary quaternion of the rotated axis. -/
theorem frameDeriv_star_mul_mul (hg : ContDiff ℝ 1 (g ∘ proj)) (hn : ∀ q, normSq (g q) = 1)
    (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i (fun y => star (g y) * imQ (Pi.single 2 1) * g y) q =
      imQ (rotatedAxisDeriv (g q) (rotationForm g i q)) := by
  have hs := contDiff_star_comp_proj hg
  have hk : ContDiff ℝ 1 ((fun _ : FlatTorus 3 => imQ (Pi.single 2 1)) ∘ proj) := contDiff_const
  have hsk : ContDiff ℝ 1 ((fun y => star (g y) * imQ (Pi.single 2 1)) ∘ proj) := hs.mul hk
  rw [frameDeriv_torusFrame_mul hsk hg, frameDeriv_torusFrame_mul hs hk,
    frameDeriv_torusFrame_const, frameDeriv_torusFrame_star hg, mul_zero, add_zero,
    imQ_rotatedAxisDeriv, ← frameDeriv_eq_imQ_rotationForm_mul hg hn]

/-- The vector of the imaginary parts of a quaternion, as a continuous linear map built from the
coordinates. -/
theorem pi_quaternionCoord_imQ (v : Fin 3 → ℝ) :
    (ContinuousLinearMap.pi fun j : Fin 3 => quaternionCoord j.succ) (imQ v) = v := by
  funext j
  fin_cases j <;> rfl

/-- The function `(e l g) * star g` on the torus is continuously differentiable. -/
theorem contDiff_frameDeriv_mul_star (hg : ContDiff ℝ ∞ (g ∘ proj)) (l : Fin 3) :
    ContDiff ℝ 1 ((fun q => frameDeriv torusFrame l g q * star (g q)) ∘ proj) :=
  ((contDiff_frameDeriv_torusFrame hg l).of_le (by simp)).mul
    (contDiff_star_comp_proj (hg.of_le (by simp)))

/-- **The Maurer-Cartan equation** for the `k`-component of `dg g⁻¹`, for a smooth map `g` from
the flat three-torus to the unit quaternions: the exterior derivative of the one-form
`θ = 2 (dg g⁻¹)_k` on the coordinate fields `e i, e j` is four times the third component of the
vector product of the Maurer-Cartan form on `e i` and `e j`. -/
theorem frameDeriv_rotationForm_sub (hg : ContDiff ℝ ∞ (g ∘ proj)) (hn : ∀ q, normSq (g q) = 1)
    (i j : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i (fun q => 2 * rotationForm g j q 2) q
      - frameDeriv torusFrame j (fun q => 2 * rotationForm g i q 2) q =
      4 * crossProduct (rotationForm g i q) (rotationForm g j q) 2 := by
  have hg1 : ContDiff ℝ 1 (g ∘ proj) := hg.of_le (by simp)
  have hs := contDiff_star_comp_proj hg1
  have key : ∀ i l : Fin 3, frameDeriv torusFrame i (fun q => 2 * rotationForm g l q 2) q =
      2 * (frameDeriv torusFrame i (frameDeriv torusFrame l g) q * star (g q)
        + frameDeriv torusFrame l g q * star (frameDeriv torusFrame i g q)).imK := by
    intro i l
    have h := frameDeriv_torusFrame_clm_comp ((2 : ℝ) • quaternionCoord 3)
      (contDiff_frameDeriv_mul_star hg l) i q
    rw [frameDeriv_torusFrame_mul ((contDiff_frameDeriv_torusFrame hg l).of_le (by simp)) hs,
      frameDeriv_torusFrame_star hg1] at h
    exact h
  rw [key i j, key j i, frameDeriv_torusFrame_comm hg i j q]
  have hM := imK_mul_star_sub_mul_star (g q) (rotationForm g i q) (rotationForm g j q)
  rw [← frameDeriv_eq_imQ_rotationForm_mul hg1 hn, ← frameDeriv_eq_imQ_rotationForm_mul hg1 hn,
    hn] at hM
  simp only [Quaternion.imK_add, Quaternion.imK_sub] at hM ⊢
  linear_combination 2 * hM

/-- A field on the flat three-torus whose direction is the imaginary quaternion
`star g * k * g` has the direction `rotatedAxis g`. -/
theorem direction_eq_rotatedAxis_of_imQ {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u q) =
      star (g q) * imQ (Pi.single 2 1) * g q) :
    direction (isLocalFrameOn_torusFrame (d := 3)) u = fun q => rotatedAxis (g q) := by
  funext q
  have h1 := hu q
  rw [← imQ_rotatedAxis] at h1
  have h2 := congrArg (ContinuousLinearMap.pi fun j : Fin 3 => quaternionCoord j.succ) h1
  rwa [pi_quaternionCoord_imQ, pi_quaternionCoord_imQ] at h2

/-- The derivatives of the direction of a field with direction `star g * k * g`, for a map `g`
to the unit quaternions. -/
theorem frameDeriv_direction_of_imQ (hg : ContDiff ℝ 1 (g ∘ proj)) (hn : ∀ q, normSq (g q) = 1)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u q) =
      star (g q) * imQ (Pi.single 2 1) * g q) (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i (direction (isLocalFrameOn_torusFrame (d := 3)) u) q =
      rotatedAxisDeriv (g q) (rotationForm g i q) := by
  have hsm : ContDiff ℝ 1 ((fun y => star (g y) * imQ (Pi.single 2 1) * g y) ∘ proj) :=
    ((contDiff_star_comp_proj hg).mul contDiff_const).mul hg
  have h1 := frameDeriv_torusFrame_clm_comp
    (ContinuousLinearMap.pi fun j : Fin 3 => quaternionCoord j.succ) hsm i q
  rw [frameDeriv_star_mul_mul hg hn, pi_quaternionCoord_imQ] at h1
  have hfun : (fun q => rotatedAxis (g q)) = fun q =>
      (ContinuousLinearMap.pi fun j : Fin 3 => quaternionCoord j.succ)
        (star (g q) * imQ (Pi.single 2 1) * g q) := by
    funext y
    rw [← imQ_rotatedAxis, pi_quaternionCoord_imQ]
  rw [← h1, direction_eq_rotatedAxis_of_imQ hu, hfun]

/-- **The Seiberg-Witten map is equivariant under rotations of the spinor frame**, on the flat
three-torus, for configurations of Sobolev class `L²_1`.  Let `g` be a smooth map to the unit
quaternions and `u` a field with direction `star g * k * g`.  If the configuration `c'` has the
spinor `ψ * g` and the one-form `a + 2 (dg g⁻¹)_k`, where `(ψ, a)` are the spinor and the
one-form of the configuration `c`, then almost everywhere the Seiberg-Witten map of the spin-c
structure of `u` at `c'` is that of the spin-c structure of the third coordinate field at `c`,
with its spinor component multiplied on the right by `g`.  The weak derivatives of `c'` are
given by the product rule. -/
theorem ae_seibergWittenAt_mul_rotation_torusFrame (hg : ContDiff ℝ ∞ (g ∘ proj))
    (hn : ∀ q, normSq (g q) = 1) {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u q) =
      star (g q) * imQ (Pi.single 2 1) * g q)
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ)
    {c c' : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (h : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), (c'.1 q).1 = ((c.1 q).1.1 * g q,
      fun i => (c.1 q).1.2 i + 2 * (frameDeriv torusFrame i g q * star (g q)).imK)) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
      seibergWittenAt isLocalFrameOn_torusFrame u η q (c'.1 q) =
        ((seibergWittenAt isLocalFrameOn_torusFrame (torusFrame 2) η q (c.1 q)).1 * g q,
          (seibergWittenAt isLocalFrameOn_torusFrame (torusFrame 2) η q (c.1 q)).2) := by
  have hg1 : ContDiff ℝ 1 (g ∘ proj) := hg.of_le (by simp)
  -- the direction of `u` and its derivatives
  have hdir := direction_eq_rotatedAxis_of_imQ hu
  have hdq : ∀ (q : FlatTorus 3) (i : Fin 3), frameDeriv torusFrame i
      (fun y => imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u y)) q =
      imQ (rotatedAxisDeriv (g q) (rotationForm g i q)) := by
    intro q i
    rw [(funext hu : (fun y => imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u y)) =
      fun y => star (g y) * imQ (Pi.single 2 1) * g y)]
    exact frameDeriv_star_mul_mul hg1 hn i q
  have hdn : ∀ (q : FlatTorus 3) (i : Fin 3), frameDeriv torusFrame i
      (direction (isLocalFrameOn_torusFrame (d := 3)) u) q =
      rotatedAxisDeriv (g q) (rotationForm g i q) := fun q i =>
    frameDeriv_direction_of_imQ hg1 hn hu i q
  -- the one-form `θ = 2 (dg g⁻¹)_k`
  set θ : FlatTorus 3 → Fin 3 → ℝ := fun q l => 2 * rotationForm g l q 2 with hθ
  have hθc : ContDiff ℝ 1 (θ ∘ proj) := by
    refine contDiff_pi.2 fun l => ?_
    exact (((2 : ℝ) • quaternionCoord 3).contDiff.comp (contDiff_frameDeriv_mul_star hg l))
  have hθd : ∀ (j l : Fin 3) (q : FlatTorus 3), frameDeriv torusFrame j θ q l =
      frameDeriv torusFrame j (fun q => 2 * rotationForm g l q 2) q := fun j l q =>
    (frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.proj l) hθc j q).symm
  -- weak derivatives of the two configurations
  have hψ : ∀ j, IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => (c.1 q).1.1)
      (fun q => ((c.1 q).2 j).1) := fun j =>
    (c.2 j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have ha : ∀ j, IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => (c.1 q).1.2)
      (fun q => ((c.1 q).2 j).2) := fun j =>
    (c.2 j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hψ' : ∀ j, IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => (c'.1 q).1.1)
      (fun q => ((c'.1 q).2 j).1) := fun j =>
    (c'.2 j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have ha' : ∀ j, IsWeakFrameDeriv isLocalFrameOn_torusFrame j (fun q => (c'.1 q).1.2)
      (fun q => ((c'.1 q).2 j).2) := fun j =>
    (c'.2 j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hmem : MemLp (fun q => (c.1 q).1.1) 2 (frameVolume (torusFrame (d := 3))) :=
    (Lp.memLp c.1).fst.fst
  have e1 : ∀ j, ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), ((c'.1 q).2 j).1 =
      ((c.1 q).2 j).1 * g q + (c.1 q).1.1 * frameDeriv torusFrame j g q := by
    intro j
    have hL := (isWeakFrameDeriv_mul_quaternion hg (hψ j) hmem).congr
      (f' := fun q => (c'.1 q).1.1)
      (by filter_upwards [h] with q hq; rw [hq]) (ae_eq_refl _)
    exact (hψ' j).ae_eq hL
  have e2 : ∀ j, ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), ((c'.1 q).2 j).2 =
      ((c.1 q).2 j).2 + frameDeriv torusFrame j θ q := by
    intro j
    have hL := ((ha j).add (isWeakFrameDeriv_torusFrame hθc j)).congr
      (f' := fun q => (c'.1 q).1.2)
      (by
        filter_upwards [h] with q hq
        rw [hq]
        funext l
        simp [hθ, rotationForm]) (ae_eq_refl _)
    exact (ha' j).ae_eq hL
  filter_upwards [h, ae_all_iff.2 e1, ae_all_iff.2 e2] with q hq h1 h2
  have hG := seibergWittenAt_mul_rotation isLocalFrameOn_torusFrame u η q (g q) (hn q)
    (fun i => rotationForm g i q) (congrFun hdir q) (hdq q) (hdn q)
    (fun j => frameDeriv torusFrame j θ q)
    (fun i j => by
      simp only [structureFunction_torusFrame, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [hθd, hθd]
      exact frameDeriv_rotationForm_sub hg hn i j q)
    (c.1 q).1.1 (c.1 q).1.2 (fun j => ((c.1 q).2 j).1) (fun j => ((c.1 q).2 j).2)
  rw [← hG]
  congr 1
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => Prod.ext ?_ ?_)
  · rw [hq]
  · rw [hq]
    funext l
    simp [rotationForm]
  · rw [h1 j, frameDeriv_eq_imQ_rotationForm_mul hg1 hn]
  · rw [h2 j]

/-- For a smooth map `g` to the unit quaternions and a field with direction `star g * k * g`,
the curvature of the gauge field `A₀ + i a` on the coordinate fields `e i, e j` of the flat
three-torus is `(d a) (e i, e j)` minus four times the third component of the vector product of
the Maurer-Cartan form of `g` on `e i` and `e j`: the base gauge field is not flat where the
latter does not vanish. -/
theorem curvature_torusFrame_rotation (hg : ContDiff ℝ ∞ (g ∘ proj))
    (hn : ∀ q, normSq (g q) = 1) {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u q) =
      star (g q) * imQ (Pi.single 2 1) * g q)
    (q : FlatTorus 3) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature (isLocalFrameOn_torusFrame (d := 3)) u q a da i j =
      da i j - da j i - 4 * crossProduct (rotationForm g i q) (rotationForm g j q) 2 := by
  have hg1 : ContDiff ℝ 1 (g ∘ proj) := hg.of_le (by simp)
  have ht := rotatedAxis_dotProduct_crossProduct (g q) (rotationForm g i q) (rotationForm g j q)
  rw [hn] at ht
  unfold curvature
  rw [frameDeriv_direction_of_imQ hg1 hn hu, frameDeriv_direction_of_imQ hg1 hn hu,
    direction_eq_rotatedAxis_of_imQ hu, ht]
  simp [structureFunction_torusFrame]

/-- The field on the flat three-torus whose coordinates in the coordinate frame are those of
`star g * k * g`: for a map `g` to the unit quaternions, the third coordinate field rotated by
`g`. -/
def rotatedField (g : FlatTorus 3 → ℍ[ℝ]) (q : FlatTorus 3) : TangentSpace (𝓡 3) q :=
  ∑ i, rotatedAxis (g q) i • torusFrame i q

/-- The direction of the rotated field is `star g * k * g`, where `g` has norm one. -/
theorem imQ_direction_rotatedField (q : FlatTorus 3) (hn : normSq (g q) = 1) :
    imQ (direction (isLocalFrameOn_torusFrame (d := 3)) (rotatedField g) q) =
      star (g q) * imQ (Pi.single 2 1) * g q := by
  have hx : q ∈ (univ : Set (FlatTorus 3)) := mem_univ q
  have hc : ∀ j, (isLocalFrameOn_torusFrame (d := 3)).coeff j q (rotatedField g q) =
      rotatedAxis (g q) j := by
    intro j
    unfold rotatedField
    rw [map_sum]
    simp only [map_smul, (isLocalFrameOn_torusFrame (d := 3)).coeff_self hx, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← imQ_rotatedAxis]
  congr 1
  unfold direction
  simp only [hc, sum_rotatedAxis_sq, hn]
  simp

/-- The embedding of the complex numbers in the quaternions which sends `i` to the `k`-th
imaginary unit, as a continuous linear map. -/
def complexToQuaternion (k : Fin 3) : ℂ →L[ℝ] ℍ[ℝ] :=
  Complex.reCLM.smulRight (1 : ℍ[ℝ]) + Complex.imCLM.smulRight (imQ (Pi.single k 1))

/-- The embedding of the complex numbers in the quaternions preserves the square of the norm. -/
theorem normSq_complexToQuaternion (k : Fin 3) (z : ℂ) :
    normSq (complexToQuaternion k z) = z.re ^ 2 + z.im ^ 2 := by
  rw [Quaternion.normSq_def']
  fin_cases k <;> simp [complexToQuaternion, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The map `exp (2 π q₀ i) * exp (2 π q₁ j)` from the flat three-torus to the unit quaternions:
the product of the first character, read in the complex line of `i`, and of the second one, read
in the complex line of `j`. -/
def rotationExample (q : FlatTorus 3) : ℍ[ℝ] :=
  complexToQuaternion 0 (torusPhase (Pi.single 0 1) q) *
    complexToQuaternion 1 (torusPhase (Pi.single 1 1) q)

/-- The example is smooth. -/
theorem contDiff_rotationExample : ContDiff ℝ ∞ (rotationExample ∘ proj) :=
  ((complexToQuaternion 0).contDiff.comp (contDiff_torusPhase (Pi.single 0 1 : Fin 3 → ℤ))).mul
    ((complexToQuaternion 1).contDiff.comp (contDiff_torusPhase (Pi.single 1 1 : Fin 3 → ℤ)))

/-- The example has values of norm one. -/
theorem normSq_rotationExample (q : FlatTorus 3) : normSq (rotationExample q) = 1 := by
  unfold rotationExample
  rw [map_mul, normSq_complexToQuaternion, normSq_complexToQuaternion,
    torusPhase_re_sq_add_im_sq, torusPhase_re_sq_add_im_sq, mul_one]

/-- The characters of the torus take the value one at the origin. -/
theorem torusPhase_apply_zero (n : Fin 3 → ℤ) : torusPhase n (0 : FlatTorus 3) = 1 := by
  rw [← proj_zero, torusPhase_proj]
  simp

/-- The derivatives of the example at the origin: `2 π i` along the first coordinate field,
`2 π j` along the second and zero along the third. -/
theorem frameDeriv_rotationExample_zero (i : Fin 3) :
    frameDeriv torusFrame i rotationExample 0 =
      ![(2 * Real.pi) • imQ (Pi.single 0 1), (2 * Real.pi) • imQ (Pi.single 1 1), 0] i := by
  have h0 : ContDiff ℝ 1 (torusPhase (Pi.single 0 1 : Fin 3 → ℤ) ∘ proj) :=
    (contDiff_torusPhase _).of_le (by simp)
  have h1 : ContDiff ℝ 1 (torusPhase (Pi.single 1 1 : Fin 3 → ℤ) ∘ proj) :=
    (contDiff_torusPhase _).of_le (by simp)
  unfold rotationExample
  rw [frameDeriv_torusFrame_mul ((complexToQuaternion 0).contDiff.comp h0)
      ((complexToQuaternion 1).contDiff.comp h1),
    frameDeriv_torusFrame_clm_comp (complexToQuaternion 0) h0,
    frameDeriv_torusFrame_clm_comp (complexToQuaternion 1) h1, frameDeriv_torusPhase,
    frameDeriv_torusPhase, torusPhase_apply_zero, torusPhase_apply_zero]
  fin_cases i <;> ext <;>
    simp [complexToQuaternion, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- **The base gauge field of the rotated field of the example is not flat**: at the origin of
the flat three-torus its curvature on the coordinate fields `e 0, e 1` is `-16 π²`. -/
theorem curvature_rotatedField_rotationExample_zero :
    curvature (isLocalFrameOn_torusFrame (d := 3)) (rotatedField rotationExample) 0 0 0 0 1 =
      -(16 * Real.pi ^ 2) := by
  rw [curvature_torusFrame_rotation contDiff_rotationExample normSq_rotationExample
    (fun q => imQ_direction_rotatedField q (normSq_rotationExample q))]
  have hg0 : rotationExample 0 = 1 := by
    unfold rotationExample
    rw [torusPhase_apply_zero, torusPhase_apply_zero]
    ext <;> simp [complexToQuaternion]
  simp [rotationForm, frameDeriv_rotationExample_zero, hg0, crossProduct, imQ_imI, imQ_imJ,
    imQ_imK]
  ring

end Torus

end SeibergWitten
