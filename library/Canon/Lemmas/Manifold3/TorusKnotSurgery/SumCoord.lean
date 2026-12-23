/-
The coordinates of a weighted circle action on the 3-sphere off the two exceptional circles.
-/
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Canon.Lemmas.Manifold3.UnknotSurgery

/-!
# Orbit and fibre coordinates of a weighted circle action

Let `u r + v s = 1`.  For the action `θ • (a, b) = (θ ^ r a, θ ^ s b)` of the circle on the unit
sphere of `ℂ²`, a point with `a, b ≠ 0` is given by its fibre coordinate
`(a/‖a‖) ^ u (b/‖b‖) ^ v` on the circle and its orbit coordinate
`(‖b‖/‖a‖) (a/‖a‖) ^ (-s) (b/‖b‖) ^ r` in the punctured plane.  A point with `b ≠ 0` is given by
the unit number `b/‖b‖` and the point `a/‖b‖` of the plane: the same coordinates for the action
that rotates `b` alone, of which the circle `b = 0` is fixed.

## Main definitions

* `Manifold3.TorusKnotSum.ofPair`: the point of the sphere on the ray of a pair.
* `Manifold3.TorusKnotSum.orbitCoord`, `Manifold3.TorusKnotSum.fibreCoord`,
  `Manifold3.TorusKnotSum.point`: the coordinates and their inverse.
* `Manifold3.TorusKnotSum.planeCoord`, `Manifold3.TorusKnotSum.planePoint`: the coordinates of the
  action that rotates the second coordinate alone.

## Main results

* `Manifold3.TorusKnotSum.point_coord`, `Manifold3.TorusKnotSum.orbitCoord_point`,
  `Manifold3.TorusKnotSum.fibreCoord_point`: they are inverse to each other.
* `Manifold3.TorusKnotSum.contMDiffAt_orbitCoord`, `Manifold3.TorusKnotSum.contMDiffAt_point`:
  they are smooth.
-/

open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction

noncomputable section

namespace Manifold3.TorusKnotSum

/-! ### Points from pairs -/

/-- The point of the 3-sphere on the ray through the pair `(a, b)`, which is not zero. -/
def ofPair (a b : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Schoenflies.sphereRetraction 3 (UnknotSurgery.ofCoords a b)

/-- A nonzero pair gives a nonzero vector of `ℝ⁴`. -/
theorem ofCoords_ne_zero {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : UnknotSurgery.ofCoords a b ≠ 0 := by
  intro h0
  have ha := UnknotSurgery.zCoord_ofCoords a b
  have hb := UnknotSurgery.wCoord_ofCoords a b
  rw [h0] at ha hb
  rcases h with h | h
  · exact h (ha.symm.trans (by apply Complex.ext <;> simp [Knot.SphereTube.zCoord]))
  · exact h (hb.symm.trans (by apply Complex.ext <;> simp [Knot.SphereTube.wCoord]))

/-- The coordinates of `ofPair a b` are a positive multiple of `(a, b)`. -/
theorem exists_coord_ofPair {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ fstCoord (ofPair a b) = (c : ℂ) * a ∧
      sndCoord (ofPair a b) = (c : ℂ) * b := by
  refine ⟨‖UnknotSurgery.ofCoords a b‖⁻¹, inv_pos.2 (norm_pos_iff.2 (ofCoords_ne_zero h)), ?_, ?_⟩
  all_goals
    simp only [fstCoord, sndCoord, ofPair, Schoenflies.coe_sphereRetraction (ofCoords_ne_zero h)]
    apply Complex.ext <;> simp [UnknotSurgery.ofCoords]

/-- A point is `ofPair` of its coordinates. -/
theorem ofPair_coord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ofPair (fstCoord x) (sndCoord
    x) = x := by
  unfold ofPair
  rw [show UnknotSurgery.ofCoords (fstCoord x) (sndCoord x) = (x : EuclideanSpace ℝ (Fin 4)) from
    UnknotSurgery.ofCoords_zCoord_wCoord _, Schoenflies.sphereRetraction_coe]

/-- A positive multiple of a pair gives the same point. -/
theorem ofPair_smul {c : ℝ} (hc : 0 < c) (a b : ℂ) :
    ofPair ((c : ℂ) * a) ((c : ℂ) * b) = ofPair a b := by
  unfold ofPair
  rw [← Schoenflies.sphereRetraction_smul hc (UnknotSurgery.ofCoords a b)]
  congr 1
  ext i
  fin_cases i <;> simp [UnknotSurgery.ofCoords]

/-- The first coordinate of the point through `(a, b)` vanishes iff `a` does. -/
theorem fstCoord_ofPair_eq_zero_iff {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    fstCoord (ofPair a b) = 0 ↔ a = 0 := by
  obtain ⟨c, hc, h₁, -⟩ := exists_coord_ofPair h
  simp [h₁, hc.ne']

/-- The second coordinate of the point through `(a, b)` vanishes iff `b` does. -/
theorem sndCoord_ofPair_eq_zero_iff {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    sndCoord (ofPair a b) = 0 ↔ b = 0 := by
  obtain ⟨c, hc, -, h₂⟩ := exists_coord_ofPair h
  simp [h₂, hc.ne']

/-- At no point of the sphere do both coordinates vanish. -/
theorem coord_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : fstCoord x ≠ 0 ∨ sndCoord x ≠
    0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  simpa [h.1, h.2] using norm_sq_add_norm_sq x

/-! ### Directions -/

/-- The direction of a nonzero number is not `0`. -/
theorem dir_ne_zero {z : ℂ} (hz : z ≠ 0) : dir z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dir hz]
  exact one_ne_zero

/-- The direction ignores positive factors. -/
theorem dir_ofReal_mul {c : ℝ} (hc : 0 < c) (z : ℂ) : dir ((c : ℂ) * z) = dir z := by
  rw [dir, dir, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]

/-- The direction of a number of modulus `1` is itself. -/
theorem dir_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : dir z = z := by
  rw [dir, hz, Complex.ofReal_one, div_one]

/-- A number is its modulus times its direction. -/
theorem norm_mul_dir (z : ℂ) : (‖z‖ : ℂ) * dir z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dir]
  · rw [dir, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]

/-- Products of powers of directions of nonzero numbers have modulus `1`. -/
theorem norm_dir_zpow_mul_dir_zpow {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (m n : ℤ) :
    ‖dir a ^ m * dir b ^ n‖ = 1 := by
  rw [norm_mul, norm_zpow, norm_zpow, norm_dir ha, norm_dir hb, one_zpow, one_zpow, one_mul]

/-- Integer powers of a smooth function are smooth where it is not `0`. -/
theorem contDiffAt_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0) (m : ℤ) :
    ContDiffAt ℝ ∞ (fun y => f y ^ m) x := by
  rcases m with n | n
  · simpa using hf.pow n
  · simp only [zpow_negSucc]
    exact (hf.pow (n + 1)).inv (pow_ne_zero _ h)

/-- The direction of a smooth function is smooth where the function is not `0`. -/
theorem contDiffAt_dir_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    {x : E} (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => dir (f y)) x :=
  (UnknotSurgery.contDiffAt_phase h).comp x hf

/-! ### The coordinates -/

/-- The fibre coordinate `(a/‖a‖) ^ u (b/‖b‖) ^ v` of the point `(a, b)`. -/
def fibreCoord (u v : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := dir (fstCoord x) ^ u
    * dir (sndCoord x) ^ v

/-- The orbit coordinate `(‖b‖/‖a‖) (a/‖a‖) ^ (-s) (b/‖b‖) ^ r` of the point `(a, b)`. -/
def orbitCoord (r s : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ((‖sndCoord x‖ / ‖fstCoord x‖ : ℝ) : ℂ) * (dir (fstCoord x) ^ (-s) * dir (sndCoord x) ^ r)

/-- The point with fibre coordinate the direction of `f` and orbit coordinate `ζ`. -/
def point (u v r s : ℤ) (f ζ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ofPair (dir f ^ r * dir ζ ^ (-v)) ((‖ζ‖ : ℂ) * (dir f ^ s * dir ζ ^ u))

/-- The plane coordinate `a/‖b‖` of the point `(a, b)`. -/
def planeCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := fstCoord x / (‖sndCoord x‖ : ℂ)

/-- The point with plane coordinate `w` whose second coordinate has the direction of `f`. -/
def planePoint (w f : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ofPair w (dir f)

variable {u v r s : ℤ}

/-- The fibre coordinate is not `0` off the two axes. -/
theorem fibreCoord_ne_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha : fstCoord x ≠ 0) (hb
    : sndCoord x ≠ 0) :
    fibreCoord u v x ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (dir_ne_zero ha)) (zpow_ne_zero _ (dir_ne_zero hb))

/-- The fibre coordinate has modulus `1` off the two axes. -/
theorem norm_fibreCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha : fstCoord x ≠ 0) (hb :
    sndCoord x ≠ 0) :
    ‖fibreCoord u v x‖ = 1 :=
  norm_dir_zpow_mul_dir_zpow ha hb u v

/-- The orbit coordinate has modulus `‖b‖ / ‖a‖`. -/
theorem norm_orbitCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha : fstCoord x ≠ 0) (hb :
    sndCoord x ≠ 0) :
    ‖orbitCoord r s x‖ = ‖sndCoord x‖ / ‖fstCoord x‖ := by
  rw [orbitCoord, norm_mul, norm_dir_zpow_mul_dir_zpow ha hb, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The orbit coordinate is not `0` off the two axes. -/
theorem orbitCoord_ne_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha : fstCoord x ≠ 0) (hb
    : sndCoord x ≠ 0) :
    orbitCoord r s x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_orbitCoord ha hb]
  exact div_ne_zero (norm_ne_zero_iff.2 hb) (norm_ne_zero_iff.2 ha)

/-- A point given by nonzero fibre and orbit data has nonzero first coordinate. -/
theorem point_fst_ne_zero {f ζ : ℂ} (hf : f ≠ 0) (hζ : ζ ≠ 0) :
    fstCoord (point u v r s f ζ) ≠ 0 := by
  have h : dir f ^ r * dir ζ ^ (-v) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (dir_ne_zero hf)) (zpow_ne_zero _ (dir_ne_zero hζ))
  rw [point, Ne, fstCoord_ofPair_eq_zero_iff (Or.inl h)]
  exact h

/-- A point given by nonzero fibre and orbit data has nonzero second coordinate. -/
theorem point_snd_ne_zero {f ζ : ℂ} (hf : f ≠ 0) (hζ : ζ ≠ 0) :
    sndCoord (point u v r s f ζ) ≠ 0 := by
  have h : (‖ζ‖ : ℂ) * (dir f ^ s * dir ζ ^ u) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hζ))
      (mul_ne_zero (zpow_ne_zero _ (dir_ne_zero hf)) (zpow_ne_zero _ (dir_ne_zero hζ)))
  rw [point, Ne, sndCoord_ofPair_eq_zero_iff (Or.inr h)]
  exact h

/-- The coordinates determine the point. -/
theorem point_coord (huv : u * r + v * s = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha :
    fstCoord x ≠ 0)
    (hb : sndCoord x ≠ 0) : point u v r s (fibreCoord u v x) (orbitCoord r s x) = x := by
  have hA : dir (fstCoord x) ≠ 0 := dir_ne_zero ha
  have hB : dir (sndCoord x) ≠ 0 := dir_ne_zero hb
  have hr : 0 < ‖sndCoord x‖ / ‖fstCoord x‖ := div_pos (norm_pos_iff.2 hb) (norm_pos_iff.2 ha)
  have h1 : dir (fibreCoord u v x) = fibreCoord u v x :=
    dir_of_norm_eq_one (norm_fibreCoord ha hb)
  have h2 : dir (orbitCoord r s x) =
      dir (fstCoord x) ^ (-s) * dir (sndCoord x) ^ r := by
    rw [orbitCoord, dir_ofReal_mul hr,
      dir_of_norm_eq_one (norm_dir_zpow_mul_dir_zpow ha hb _ _)]
  have e₁ : dir (fibreCoord u v x) ^ r * dir (orbitCoord r s x) ^ (-v) = dir (fstCoord x) := by
    rw [h1, h2, fibreCoord, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ hA, ← zpow_add₀ hB, show u * r + -s * -v = 1 by linarith,
      show v * r + r * -v = 0 by ring, zpow_one, zpow_zero, mul_one]
  have e₂ : dir (fibreCoord u v x) ^ s * dir (orbitCoord r s x) ^ u = dir (sndCoord x) := by
    rw [h1, h2, fibreCoord, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      mul_mul_mul_comm, ← zpow_add₀ hA, ← zpow_add₀ hB, show u * s + -s * u = 0 by ring,
      show v * s + r * u = 1 by linarith, zpow_one, zpow_zero, one_mul]
  rw [point, e₁, e₂, norm_orbitCoord ha hb, ← ofPair_smul (norm_pos_iff.2 ha),
    norm_mul_dir, ← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (norm_ne_zero_iff.2 ha), norm_mul_dir, ofPair_coord]

/-- The directions and the ratio of the norms of the coordinates of `point u v r s f ζ`. -/
theorem dir_coord_point {f ζ : ℂ} (hf : f ≠ 0) (hζ : ζ ≠ 0) :
    dir (fstCoord (point u v r s f ζ)) = dir f ^ r * dir ζ ^ (-v) ∧
      dir (sndCoord (point u v r s f ζ)) = dir f ^ s * dir ζ ^ u ∧
      ‖sndCoord (point u v r s f ζ)‖ / ‖fstCoord (point u v r s f ζ)‖ = ‖ζ‖ := by
  have hA : ‖dir f ^ r * dir ζ ^ (-v)‖ = 1 := norm_dir_zpow_mul_dir_zpow hf hζ _ _
  have hB : ‖dir f ^ s * dir ζ ^ u‖ = 1 := norm_dir_zpow_mul_dir_zpow hf hζ _ _
  have hA0 : dir f ^ r * dir ζ ^ (-v) ≠ 0 := by
    rw [← norm_ne_zero_iff, hA]
    exact one_ne_zero
  obtain ⟨c, hc, h₁, h₂⟩ := exists_coord_ofPair (b := (‖ζ‖ : ℂ) * (dir f ^ s * dir ζ ^ u))
    (Or.inl hA0)
  refine ⟨?_, ?_, ?_⟩
  · rw [point, h₁, dir_ofReal_mul hc, dir_of_norm_eq_one hA]
  · rw [point, h₂, dir_ofReal_mul hc, dir_ofReal_mul (norm_pos_iff.2 hζ), dir_of_norm_eq_one hB]
  · rw [point, h₁, h₂]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_norm]
    simp [norm_dir hf, norm_dir hζ, hc.ne']

/-- The fibre coordinate of a point given by its coordinates. -/
theorem fibreCoord_point (huv : u * r + v * s = 1) {f ζ : ℂ} (hf : f ≠ 0) (hζ : ζ ≠ 0) :
    fibreCoord u v (point u v r s f ζ) = dir f := by
  obtain ⟨h₁, h₂, -⟩ := dir_coord_point (u := u) (v := v) (r := r) (s := s) hf hζ
  rw [fibreCoord, h₁, h₂, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add₀ (dir_ne_zero hf), ← zpow_add₀ (dir_ne_zero hζ),
    show r * u + s * v = 1 by linarith, show -v * u + u * v = 0 by ring, zpow_one, zpow_zero,
    mul_one]

/-- The orbit coordinate of a point given by its coordinates. -/
theorem orbitCoord_point (huv : u * r + v * s = 1) {f ζ : ℂ} (hf : f ≠ 0) (hζ : ζ ≠ 0) :
    orbitCoord r s (point u v r s f ζ) = ζ := by
  obtain ⟨h₁, h₂, h₃⟩ := dir_coord_point (u := u) (v := v) (r := r) (s := s) hf hζ
  rw [orbitCoord, h₁, h₂, h₃, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add₀ (dir_ne_zero hf), ← zpow_add₀ (dir_ne_zero hζ),
    show r * -s + s * r = 0 by ring, show -v * -s + u * r = 1 by linarith, zpow_one, zpow_zero,
    one_mul, norm_mul_dir]

/-- A point given by its plane coordinate has nonzero second coordinate. -/
theorem planePoint_snd_ne_zero {w f : ℂ} (hf : f ≠ 0) : sndCoord (planePoint w f) ≠ 0 := by
  rw [planePoint, Ne, sndCoord_ofPair_eq_zero_iff (Or.inr (dir_ne_zero hf))]
  exact dir_ne_zero hf

/-- The plane coordinate of a point given by its coordinates. -/
theorem planeCoord_planePoint {w f : ℂ} (hf : f ≠ 0) :
    planeCoord (planePoint w f) = w ∧ dir (sndCoord (planePoint w f)) = dir f := by
  obtain ⟨c, hc, h₁, h₂⟩ := exists_coord_ofPair (a := w) (Or.inr (dir_ne_zero hf))
  constructor
  · rw [planeCoord, planePoint, h₁, h₂, norm_mul, norm_dir hf, Complex.norm_real,
      Real.norm_of_nonneg hc.le, mul_one, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  · rw [planePoint, h₂, dir_ofReal_mul hc, dir_of_norm_eq_one (norm_dir hf)]

/-- The plane coordinates determine the point. -/
theorem planePoint_coord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hb : sndCoord x ≠ 0) :
    planePoint (planeCoord x) (sndCoord x) = x := by
  rw [planePoint, ← ofPair_smul (norm_pos_iff.2 hb), norm_mul_dir, planeCoord,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)), ofPair_coord]

/-! ### Smoothness -/

/-- The first coordinate is smooth on the sphere. -/
theorem contMDiff_fstCoord : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x : sphere (0 : EuclideanSpace ℝ (Fin
    4)) 1 => fstCoord x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact UnknotSurgery.contDiff_zCoord.contMDiff.comp contMDiff_coe_sphere

/-- The second coordinate is smooth on the sphere. -/
theorem contMDiff_sndCoord : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x : sphere (0 : EuclideanSpace ℝ (Fin
    4)) 1 => sndCoord x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact UnknotSurgery.contDiff_wCoord.contMDiff.comp contMDiff_coe_sphere

/-- The pair of coordinates is smooth on the sphere. -/
theorem contMDiffAt_coords (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (fstCoord
        y, sndCoord y)) x :=
  (contMDiff_fstCoord x).prodMk_space (contMDiff_sndCoord x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `ofPair` of two smooth functions without common zero is smooth. -/
theorem contMDiffAt_ofPair {a b : M → ℂ} {x : M} (ha : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a x)
    (hb : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ b x) (h : a x ≠ 0 ∨ b x ≠ 0) :
    ContMDiffAt I (𝓡 3) ∞ (fun y => ofPair (a y) (b y)) x := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => UnknotSurgery.ofCoords p.1 p.2 := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  exact (Manifold.contMDiffAt_sphereRetraction (ofCoords_ne_zero h)).comp x
    (h1.contDiffAt.comp_contMDiffAt (ha.prodMk_space hb))

/-- The fibre coordinate is smooth off the two axes. -/
theorem contMDiffAt_fibreCoord (u v : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha :
    fstCoord x ≠ 0) (hb : sndCoord x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fibreCoord u v) x := by
  have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => dir p.1 ^ u * dir p.2 ^ v) (fstCoord x, sndCoord x) :=
    (contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_fst ha) (dir_ne_zero ha) u).mul
      (contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_snd hb) (dir_ne_zero hb) v)
  exact ContDiffAt.comp_contMDiffAt (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (fstCoord y, sndCoord y)) h
    (contMDiffAt_coords x)

/-- The orbit coordinate is smooth off the two axes. -/
theorem contMDiffAt_orbitCoord (r s : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha :
    fstCoord x ≠ 0) (hb : sndCoord x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (orbitCoord r s) x := by
  have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ((‖p.2‖ / ‖p.1‖ : ℝ) : ℂ) *
      (dir p.1 ^ (-s) * dir p.2 ^ r)) (fstCoord x, sndCoord x) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_snd.norm ℝ hb).div (contDiffAt_fst.norm ℝ ha) (norm_ne_zero_iff.2 ha))).mul
    ((contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_fst ha) (dir_ne_zero ha) _).mul
      (contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_snd hb) (dir_ne_zero hb) _))
  exact ContDiffAt.comp_contMDiffAt (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (fstCoord y, sndCoord y)) h
    (contMDiffAt_coords x)

/-- The plane coordinate is smooth where the second coordinate is not `0`. -/
theorem contMDiffAt_planeCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hb : sndCoord x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ planeCoord x := by
  have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 / (‖p.2‖ : ℂ)) (fstCoord x, sndCoord x) :=
    contDiffAt_fst.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_snd.norm ℝ hb)).inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)))
  exact ContDiffAt.comp_contMDiffAt (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (fstCoord y, sndCoord y)) h
    (contMDiffAt_coords x)

/-- The point with given coordinates depends smoothly on them. -/
theorem contMDiffAt_point (u v r s : ℤ) {f ζ : M → ℂ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hζ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ ζ x) (hf0 : f x ≠ 0)
    (hζ0 : ζ x ≠ 0) : ContMDiffAt I (𝓡 3) ∞ (fun y => point u v r s (f y) (ζ y)) x := by
  have h₁ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => dir p.1 ^ r * dir p.2 ^ (-v)) (f x, ζ x) :=
    (contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_fst hf0) (dir_ne_zero hf0) _).mul
      (contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_snd hζ0) (dir_ne_zero hζ0) _)
  have h₂ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (‖p.2‖ : ℂ) * (dir p.1 ^ s * dir p.2 ^ u))
      (f x, ζ x) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.norm ℝ hζ0)).mul
      ((contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_fst hf0) (dir_ne_zero hf0) _).mul
        (contDiffAt_zpow (contDiffAt_dir_comp contDiffAt_snd hζ0) (dir_ne_zero hζ0) _))
  exact contMDiffAt_ofPair (ContDiffAt.comp_contMDiffAt (f := fun y => (f y, ζ y)) h₁
      (hf.prodMk_space hζ))
    (ContDiffAt.comp_contMDiffAt (f := fun y => (f y, ζ y)) h₂ (hf.prodMk_space hζ))
    (Or.inl (mul_ne_zero (zpow_ne_zero _ (dir_ne_zero hf0)) (zpow_ne_zero _ (dir_ne_zero hζ0))))

/-- The point with given plane coordinates depends smoothly on them. -/
theorem contMDiffAt_planePoint {w f : M → ℂ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w x) (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hf0 : f x ≠ 0) :
    ContMDiffAt I (𝓡 3) ∞ (fun y => planePoint (w y) (f y)) x :=
  contMDiffAt_ofPair hw ((contDiffAt_dir_comp contDiffAt_id hf0).comp_contMDiffAt hf)
    (Or.inr (dir_ne_zero hf0))

end Manifold3.TorusKnotSum
