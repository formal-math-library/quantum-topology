/-
The second tube of a presentation of a lens space, and the gluing map of the two tubes.
-/
import Canon.Lemmas.Skein.LensSpace.TorusChart
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Torus.Automorphism

/-!
# The two tubes of a lens space and their gluing map

Let `π` present the oriented three-manifold `M` as the lens space `L(p, q)`
(`Skein.Lens.IsCover`), and let `a`, `b` be integers with `a q - b p = -1`.  The exchange
`(z, w) ↦ (w, z)` of the two complex coordinates of the sphere (`Skein.Lens.swap`) turns `π`
into a presentation `π ∘ swap` of `M` as the lens space `L(p, -a)`, with the two cores and the
two solid tori exchanged (`Skein.Lens.IsCover.comp_swap`).  So the tube chart of `π ∘ swap` is a
tube around the second core of `π`.

The torus charts of the two presentations differ by the gluing map
`((l, m), t) ↦ ((l^{-a} m^{-p}, l^{-b} m^{-q}), -t)` of the thickened torus
(`Skein.Lens.gluing`, `Skein.Lens.IsCover.torusChart_swap`): the torus automorphism of the
matrix `-(a p; b q)`, with the heights reversed.  It is smooth and orientation-preserving, and
its inverse is the gluing map of the integers `-q`, `b`, `p`, `-a`.

## Main definitions and results

* `Skein.Lens.swap`, `Skein.Lens.IsCover.comp_swap`, `Skein.Lens.coreA_comp_swap`,
  `Skein.Lens.coreB_comp_swap`, `Skein.Lens.solidA_comp_swap`, `Skein.Lens.solidB_comp_swap`.
* `Skein.Lens.gluing`, `Skein.Lens.gluing_gluing`, `Skein.Lens.contMDiff_gluing`,
  `Skein.Lens.injective_gluing`, `Skein.Lens.preserves_gluing`.
* `Skein.Lens.IsCover.torusChart_swap`: the torus chart of `π ∘ swap` is the torus chart of `π`
  after the gluing map.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### The exchange of the two complex coordinates -/

/-- The first complex coordinate of the exchanged vector is the second coordinate. -/
theorem fstC_swapPairs (v : EuclideanSpace ℝ (Fin 4)) :
    fstC (Manifold.swapPairs v) = sndC v := by
  rw [Manifold.swapPairs_apply]
  apply Complex.ext <;> simp [fstC, sndC]

/-- The second complex coordinate of the exchanged vector is the first coordinate. -/
theorem sndC_swapPairs (v : EuclideanSpace ℝ (Fin 4)) :
    sndC (Manifold.swapPairs v) = fstC v := by
  rw [Manifold.swapPairs_apply]
  apply Complex.ext <;> simp [fstC, sndC]

/-- The exchange `(z, w) ↦ (w, z)` of the two complex coordinates, on the unit sphere of
`ℝ⁴ = ℂ²`. -/
def swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv Manifold.swapPairs x

/-- The first complex coordinate of the exchanged point is the second coordinate. -/
theorem fstC_swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    fstC (swap x : EuclideanSpace ℝ (Fin 4)) = sndC (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [swap, Manifold.coe_sphereEquiv, fstC_swapPairs]

/-- The second complex coordinate of the exchanged point is the first coordinate. -/
theorem sndC_swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sndC (swap x : EuclideanSpace ℝ (Fin 4)) = fstC (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [swap, Manifold.coe_sphereEquiv, sndC_swapPairs]

/-- The exchange of the two complex coordinates is an involution of the sphere. -/
theorem swap_swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : swap (swap x) = x := by
  apply Subtype.ext
  refine ext_coords ?_ ?_
  · rw [fstC_swap, sndC_swap]
  · rw [sndC_swap, fstC_swap]

/-- The exchange of the two complex coordinates is onto. -/
theorem surjective_swap : Surjective swap :=
  fun x => ⟨swap x, swap_swap x⟩

/-- The exchange of the two complex coordinates is a smooth map of the sphere. -/
theorem contMDiff_swap : ContMDiff (𝓡 3) (𝓡 3) ∞ swap :=
  (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs).of_le le_top

/-- The exchange of the two complex coordinates preserves the orientation of the sphere. -/
theorem preserves_swap :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) swap :=
  (Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2
    (by rw [Kirby.det_swapPairs]; exact one_pos)

/-- The exchange of the two complex coordinates commutes with the projection of the nonzero
vectors to the sphere. -/
theorem swap_unitize {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    swap (RP3.unitize v) = RP3.unitize (Manifold.swapPairs v) := by
  have hv' : Manifold.swapPairs v ≠ 0 := by
    rwa [Ne, LinearIsometryEquiv.map_eq_zero_iff]
  apply Subtype.ext
  rw [swap, Manifold.coe_sphereEquiv, RP3.coe_unitize hv, RP3.coe_unitize hv', map_smul,
    LinearIsometryEquiv.norm_map]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The presentation with the two sides exchanged -/

omit [TopologicalSpace M] in
/-- The first core of the exchanged presentation is the second core. -/
theorem coreA_comp_swap (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) :
    coreA (π ∘ swap) = coreB π := by
  rw [coreA, coreB, image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change fstC (swap y : EuclideanSpace ℝ (Fin 4)) = 0
    rw [fstC_swap]
    exact hy
  · intro hx
    refine ⟨swap x, ?_, swap_swap x⟩
    change sndC (swap x : EuclideanSpace ℝ (Fin 4)) = 0
    rw [sndC_swap]
    exact hx

omit [TopologicalSpace M] in
/-- The second core of the exchanged presentation is the first core. -/
theorem coreB_comp_swap (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) :
    coreB (π ∘ swap) = coreA π := by
  rw [coreA, coreB, image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change sndC (swap y : EuclideanSpace ℝ (Fin 4)) = 0
    rw [sndC_swap]
    exact hy
  · intro hx
    refine ⟨swap x, ?_, swap_swap x⟩
    change fstC (swap x : EuclideanSpace ℝ (Fin 4)) = 0
    rw [fstC_swap]
    exact hx

omit [TopologicalSpace M] in
/-- The first solid torus of the exchanged presentation is the second solid torus. -/
theorem solidA_comp_swap (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) :
    solidA (π ∘ swap) = solidB π := by
  rw [solidA, solidB, image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ‖fstC (swap y : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖sndC (swap y : EuclideanSpace ℝ (Fin 4))‖
    rw [fstC_swap, sndC_swap]
    exact hy
  · intro hx
    refine ⟨swap x, ?_, swap_swap x⟩
    change ‖sndC (swap x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖fstC (swap x : EuclideanSpace ℝ (Fin 4))‖
    rw [fstC_swap, sndC_swap]
    exact hx

omit [TopologicalSpace M] in
/-- The second solid torus of the exchanged presentation is the first solid torus. -/
theorem solidB_comp_swap (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) :
    solidB (π ∘ swap) = solidA π := by
  rw [solidA, solidB, image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ‖sndC (swap y : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖fstC (swap y : EuclideanSpace ℝ (Fin 4))‖
    rw [fstC_swap, sndC_swap]
    exact hy
  · intro hx
    refine ⟨swap x, ?_, swap_swap x⟩
    change ‖fstC (swap x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖sndC (swap x : EuclideanSpace ℝ (Fin 4))‖
    rw [fstC_swap, sndC_swap]
    exact hx

/-- A presentation of `M` as the lens space `L(p, q)`, composed with the exchange of the two
complex coordinates, presents `M` as the lens space `L(p, -a)`, where `a q - b p = -1`: the
integer `-a` is an inverse of `q` modulo `p`. -/
theorem IsCover.comp_swap {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsCover p q o π) {a b : ℤ}
    (hdet : a * q - b * p = -1) : IsCover p (-a) o (π ∘ swap) where
  contMDiff := h.contMDiff.comp contMDiff_swap
  surjective := h.surjective.comp surjective_swap
  preserves := fun x => (h.preserves (swap x)).comp (preserves_swap x)
    (h.contMDiff.mdifferentiableAt (by simp)) (contMDiff_swap.mdifferentiableAt (by simp))
  eq_iff := fun x y => by
    have hζ : ∀ k : ℤ, Circle.exp (2 * Real.pi / p) ^ (-a * (q * k)) =
        Circle.exp (2 * Real.pi / p) ^ k := fun k => by
      have e : -a * (q * k) = k + (p : ℤ) * (-b * k) := by linear_combination (-k) * hdet
      rw [e, zpow_add, zpow_mul, zpow_natCast, Circle.exp_two_pi_div_pow_self, one_zpow, mul_one]
    rw [Function.comp_apply, Function.comp_apply, h.eq_iff]
    simp only [fstC_swap, sndC_swap]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨q * k, h2, by rw [hζ k]; exact h1⟩
    · rintro ⟨k, h1, h2⟩
      refine ⟨-a * k, h2, ?_⟩
      have e : q * (-a * k) = -a * (q * k) := by ring
      rw [e, hζ k]
      exact h1

/-! ### The gluing map -/

/-- The gluing map of the two tubes of the lens space `L(p, q)`, for integers `a`, `b` with
`a q - b p = -1`: the map `((l, m), t) ↦ ((l^{-a} m^{-p}, l^{-b} m^{-q}), -t)` of the thickened
torus, the torus automorphism of the matrix `-(a p; b q)` with the heights reversed. -/
def gluing (a b : ℤ) (p : ℕ) (q : ℤ) (x : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  (Torus.linMap (-a) (-p) (-b) (-q) x.1, -x.2)

/-- The gluing map in coordinates. -/
theorem gluing_apply (a b : ℤ) (p : ℕ) (q : ℤ) (l m : Circle) (t : ℝ) :
    gluing a b p q ((l, m), t) =
      ((l ^ (-a) * m ^ (-(p : ℤ)), l ^ (-b) * m ^ (-q)), -t) :=
  rfl

/-- The gluing map of the integers `-q`, `b`, `p`, `-a` is inverse to the gluing map of `a`,
`b`, `p`, `q`. -/
theorem gluing_gluing {a b : ℤ} {p : ℕ} {q : ℤ} (hdet : a * q - b * p = -1)
    (x : (Circle × Circle) × ℝ) : gluing (-q) b p (-a) (gluing a b p q x) = x := by
  obtain ⟨y, t⟩ := x
  have e1 : q * -a + -(p : ℤ) * -b = 1 := by linarith
  have e2 : q * -(p : ℤ) + -(p : ℤ) * -q = 0 := by ring
  have e3 : -b * -a + a * -b = 0 := by ring
  have e4 : -b * -(p : ℤ) + a * -q = 1 := by linarith
  simp only [gluing, Torus.linMap_comp, neg_neg]
  rw [e1, e2, e3, e4, Torus.linMap_one]
  rfl

/-- The gluing map is injective. -/
theorem injective_gluing {a b : ℤ} {p : ℕ} {q : ℤ} (hdet : a * q - b * p = -1) :
    Injective (gluing a b p q) :=
  LeftInverse.injective (gluing_gluing hdet)

/-- The gluing map is smooth. -/
theorem contMDiff_gluing (a b : ℤ) (p : ℕ) (q : ℤ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (gluing a b p q) :=
  ((Torus.contMDiff_linMap (-a) (-p) (-b) (-q)).comp contMDiff_fst).prodMk contMDiff_snd.neg

/-- The gluing map preserves the orientation of the thickened torus: it reverses the torus and
the heights. -/
theorem preserves_gluing {a b : ℤ} {p : ℕ} {q : ℤ} (hdet : a * q - b * p = -1) :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) (gluing a b p q) := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  have h0 : Surface.torusOrientation.Preserves (-Surface.torusOrientation)
      (Torus.linMap (-a) (-p) (-b) (-q)) :=
    Surface.reverses_torusOrientation_linMap (by linarith)
  have h2 := Manifold.Orientation.Preserves.prodMap h0 h1
    ((Torus.contMDiff_linMap (-a) (-p) (-b) (-q)).mdifferentiable (by simp))
    differentiable_neg.mdifferentiable
  rw [Manifold.Orientation.neg_prod_neg] at h2
  exact h2

/-! ### The two torus charts -/

/-- The identity of roots behind the gluing map: with `l = α ^ p` and the root
`α ^ (-a) m⁻¹` of the first coordinate `l ^ (-a) m ^ (-p)` of the glued point, the second
complex coordinate of the tube point of `π` is `α`. -/
theorem zpow_mul_inv_gluing {a b : ℤ} {p : ℕ} {q : ℤ} (hdet : a * q - b * p = -1)
    (α m : Circle) : (α ^ (-a) * m⁻¹) ^ q * ((α ^ p) ^ (-b) * m ^ (-q))⁻¹ = α := by
  have h1 : (α ^ (-a) * m⁻¹) ^ q = α ^ (-a * q) * m ^ (-q) := by
    rw [mul_zpow, ← zpow_mul, inv_zpow, zpow_neg]
  have h2 : ((α ^ p) ^ (-b) * m ^ (-q))⁻¹ = α ^ ((p : ℤ) * b) * m ^ q := by
    rw [mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_neg, neg_neg, mul_neg, neg_neg]
  have e : -a * q + (p : ℤ) * b = 1 := by linarith
  rw [h1, h2, mul_mul_mul_comm, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, mul_one, e,
    zpow_one]

/-- The torus chart of the exchanged presentation is the torus chart of the presentation after
the gluing map. -/
theorem IsCover.torusChart_swap {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsCover p q o π) (hp : p ≠ 0)
    {a b : ℤ} (hdet : a * q - b * p = -1) (x : (Circle × Circle) × ℝ) :
    torusChart p (-a) (π ∘ swap) x = torusChart p q π (gluing a b p q x) := by
  obtain ⟨⟨l, m⟩, t⟩ := x
  set α : Circle := root p l with hα
  have hαp : α ^ p = l := root_pow hp l
  have hβ : (α ^ (-a) * m⁻¹) ^ p = l ^ (-a) * m ^ (-(p : ℤ)) := by
    rw [mul_pow, ← hαp, ← zpow_natCast (α ^ (-a)) p, ← zpow_natCast α p, ← zpow_mul, ← zpow_mul,
      mul_comm (-a) (p : ℤ), inv_pow, zpow_neg, zpow_natCast]
  rw [(h.comp_swap hdet).torusChart_eq hp hαp, gluing_apply, h.torusChart_eq hp hβ,
    Function.comp_apply, tubePoint, tubePoint, swap_unitize (tubeVec_ne_zero _ _ _)]
  congr 1
  have hvec : Manifold.swapPairs (tubeVec (-a) α ((Real.exp t : ℂ) * (starRingEnd ℂ) (m : ℂ))) =
      Real.exp t • tubeVec q (α ^ (-a) * m⁻¹)
        ((Real.exp (-t) : ℂ) * (starRingEnd ℂ) ((l ^ (-b) * m ^ (-q) : Circle) : ℂ)) := by
    refine ext_coords ?_ ?_
    · rw [fstC_swapPairs, fstC_smul, tubeVec, tubeVec, sndC_vec, fstC_vec, Circle.coe_mul,
        Circle.coe_inv_eq_conj]
      ring
    · rw [sndC_swapPairs, sndC_smul, tubeVec, tubeVec, fstC_vec, sndC_vec,
        ← Circle.coe_inv_eq_conj, ← hαp]
      have h3 := congrArg (fun z : Circle => (z : ℂ)) (zpow_mul_inv_gluing hdet α m)
      simp only [Circle.coe_mul] at h3
      have h4 : (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one]
      calc (α : ℂ) = (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) *
            (((α ^ (-a) * m⁻¹) ^ q : Circle) * (((α ^ p) ^ (-b) * m ^ (-q))⁻¹ : Circle)) := by
            rw [h4, one_mul, h3]
        _ = _ := by ring
  rw [hvec, RP3.unitize_smul_of_pos (Real.exp_pos t) (tubeVec_ne_zero _ _ _)]

end Skein.Lens
