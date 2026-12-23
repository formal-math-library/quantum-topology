/-
The shears of the plane act on the skein algebra of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.StraightMove
import Canon.Lemmas.Skein.Punctured.Line
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Torus.AutomorphismOrientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Surface.Torus

/-!
# The shears of the plane act on the skein algebra of the once-punctured torus

An integer matrix of determinant `1` acts on the plane by a linear map which preserves the
integer lattice, and on the torus `Circle × Circle` by an automorphism which fixes the neutral
element.  The automorphism therefore restricts to a diffeomorphism of the once-punctured torus,
covered by the linear map, and this diffeomorphism preserves orientation.  It induces an
automorphism of the skein algebra which carries the class of a lifted curve to the class of the
image of the curve under the linear map.

The shears `(x, y) ↦ (x + k y, y)` and `(x, y) ↦ (x, y + k x)` are the cases used to reduce the
position of a curve with respect to the walls.  For them the inverse automorphism carries the
possible classes of simple closed curves to possible classes: the unit to the unit, the class of
a curve of slope `w` to the class of a curve of the sheared slope (its lift is a straight line),
and the class of the loop round the puncture to a multiple of itself (the sheared circle is
joined to the circle by one straight move, during which one coordinate does not change).

## Main definitions and results

* `Skein.Punctured.IsPLoop.linLift`, `Skein.Punctured.IsPLoop.shearX`,
  `Skein.Punctured.IsPLoop.shearY`: images of lifted simple closed curves.
* `Skein.Punctured.linDiffeomorph`: the diffeomorphism of the punctured torus of an integer
  matrix of determinant `1`; `Skein.Punctured.linDiffeomorph_proj`: it is covered by the linear
  map; `Skein.Punctured.linDiffeomorph_preserves`: it preserves every orientation.
* `Skein.Punctured.linAlgEquiv`: the induced automorphism of the skein algebra;
  `Skein.Punctured.linAlgEquiv_pClass`, `Skein.Punctured.linAlgEquiv_slopeClass`: its values on
  classes of lifted curves and on the classes of the curves of the various slopes.
* `Skein.Punctured.lMove_add_smul`: a straight move along a shear.
* `Skein.Punctured.exists_algEquiv_shearX`, `Skein.Punctured.exists_algEquiv_shearY`: the
  automorphisms of the two families of shears.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-! ### Integer matrices of determinant `1`, the lattice and lifted curves -/

/-- A linear map of the plane with an integer matrix of determinant `1` carries exactly the
points of the integer lattice to points of the integer lattice. -/
theorem linLift_mem_lattice_iff {a b c d : ℤ} (h : a * d - b * c = 1) {p : ℝ × ℝ} :
    Torus.linLift a b c d p ∈ lattice ↔ p ∈ lattice := by
  have hR : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  constructor
  · rintro ⟨⟨m, n⟩, hmn⟩
    rw [Torus.linLift_apply] at hmn
    have h1 : (m : ℝ) = a * p.1 + b * p.2 := congrArg Prod.fst hmn
    have h2 : (n : ℝ) = c * p.1 + d * p.2 := congrArg Prod.snd hmn
    refine ⟨(d * m - b * n, a * n - c * m), Prod.ext ?_ ?_⟩
    · change ((d * m - b * n : ℤ) : ℝ) = p.1
      push_cast
      rw [h1, h2]
      linear_combination p.1 * hR
    · change ((a * n - c * m : ℤ) : ℝ) = p.2
      push_cast
      rw [h1, h2]
      linear_combination p.2 * hR
  · rintro ⟨⟨m, n⟩, rfl⟩
    refine ⟨(a * m + b * n, c * m + d * n), ?_⟩
    rw [Torus.linLift_apply]
    refine Prod.ext ?_ ?_
    · change ((a * m + b * n : ℤ) : ℝ) = a * (m : ℝ) + b * (n : ℝ)
      push_cast
      ring
    · change ((c * m + d * n : ℤ) : ℝ) = c * (m : ℝ) + d * (n : ℝ)
      push_cast
      ring

/-- An integer matrix of determinant `1` carries pairs of coprime integers to pairs of coprime
integers. -/
theorem isCoprime_linLift {a b c d : ℤ} (h : a * d - b * c = 1) {w : ℤ × ℤ}
    (hw : IsCoprime w.1 w.2) : IsCoprime (a * w.1 + b * w.2) (c * w.1 + d * w.2) := by
  obtain ⟨u, v, huv⟩ := hw
  exact ⟨d * u - c * v, a * v - b * u, by linear_combination (u * w.1 + v * w.2) * h + huv⟩

/-- An integer matrix of determinant `1` carries only pairs of coprime integers to pairs of
coprime integers. -/
theorem isCoprime_of_isCoprime_linLift {a b c d : ℤ} (h : a * d - b * c = 1) {w : ℤ × ℤ}
    (hw : IsCoprime (a * w.1 + b * w.2) (c * w.1 + d * w.2)) : IsCoprime w.1 w.2 := by
  have h' : d * a - -b * -c = 1 := by rw [← h]; ring
  have key := isCoprime_linLift h' (w := (a * w.1 + b * w.2, c * w.1 + d * w.2)) hw
  have e1 : d * (a * w.1 + b * w.2) + -b * (c * w.1 + d * w.2) = w.1 := by
    linear_combination w.1 * h
  have e2 : -c * (a * w.1 + b * w.2) + a * (c * w.1 + d * w.2) = w.2 := by
    linear_combination w.2 * h
  rwa [e1, e2] at key

/-- The image of a lifted simple closed curve under a linear map of the plane with an integer
matrix of determinant `1` is a lifted simple closed curve, advancing by the image of the
vector. -/
theorem IsPLoop.linLift {γ : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hγ : IsPLoop γ w) {a b c d : ℤ}
    (h : a * d - b * c = 1) :
    IsPLoop (fun s => Torus.linLift a b c d (γ s)) (a * w.1 + b * w.2, c * w.1 + d * w.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hγ
  refine ⟨(Torus.linLift a b c d).contDiff.comp h1, fun s => ?_, fun s => ?_, fun s => ?_,
    fun s s' hs => ?_⟩
  · change Torus.linLift a b c d (γ (s + 1)) = Torus.linLift a b c d (γ s) + _
    rw [h2, map_add, Torus.linLift_apply a b c d ((w.1 : ℝ), (w.2 : ℝ))]
    push_cast
    rfl
  · have hd : HasDerivAt γ (deriv γ s) s :=
      ((h1.differentiable (by simp)) s).hasDerivAt
    have hd' : HasDerivAt (fun s => Torus.linLift a b c d (γ s))
        (Torus.linLift a b c d (deriv γ s)) s :=
      (Torus.linLift a b c d).hasFDerivAt.comp_hasDerivAt s hd
    rw [hd'.deriv]
    intro h0
    exact h3 s ((Torus.linLiftEquiv h).map_eq_zero_iff.1 h0)
  · rw [linLift_mem_lattice_iff h]
    exact h4 s
  · rw [← map_sub, linLift_mem_lattice_iff h] at hs
    exact h5 s s' hs

/-- The shear `(x, y) ↦ (x + k y, y)` is the linear map with matrix rows `(1, k)`, `(0, 1)`. -/
theorem shearX_eq_linLift (k : ℤ) (p : ℝ × ℝ) : shearX k p = Torus.linLift 1 k 0 1 p := by
  simp [shearX, Torus.linLift_apply]

/-- The shear `(x, y) ↦ (x, y + k x)` is the linear map with matrix rows `(1, 0)`, `(k, 1)`. -/
theorem shearY_eq_linLift (k : ℤ) (p : ℝ × ℝ) : shearY k p = Torus.linLift 1 0 k 1 p := by
  simp [shearY, Torus.linLift_apply, add_comm]

/-- The image of a lifted simple closed curve under the shear `(x, y) ↦ (x + k y, y)`. -/
theorem IsPLoop.shearX {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (k : ℤ) :
    IsPLoop (fun s => shearX k (c s)) (w.1 + k * w.2, w.2) := by
  have h := hc.linLift (a := 1) (b := k) (c := 0) (d := 1) (by ring)
  simpa only [← shearX_eq_linLift, one_mul, zero_mul, zero_add] using h

/-- The image of a lifted simple closed curve under the shear `(x, y) ↦ (x, y + k x)`. -/
theorem IsPLoop.shearY {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (k : ℤ) :
    IsPLoop (fun s => shearY k (c s)) (w.1, w.2 + k * w.1) := by
  have h := hc.linLift (a := 1) (b := 0) (c := k) (d := 1) (by ring)
  simpa only [← shearY_eq_linLift, one_mul, zero_mul, add_zero, add_comm (k * w.1)] using h

/-! ### The diffeomorphism of the punctured torus -/

/-- The covering of the torus by the plane intertwines the linear map of the plane with a given
integer matrix and the endomorphism of the torus with the same matrix. -/
theorem linMap_pexp (a b c d : ℤ) (p : ℝ × ℝ) :
    Torus.linMap a b c d (pexp p) = pexp (Torus.linLift a b c d p) := by
  rw [pexp, pexp, Torus.linMap_torus, map_smul]

/-- The endomorphism of the torus attached to an integer matrix of determinant `1` carries the
punctured torus into itself: it is injective and fixes the removed point. -/
theorem linMap_mem_puncturedTorus {a b c d : ℤ} (h : a * d - b * c = 1) {x : Circle × Circle}
    (hx : x ∈ Surface.puncturedTorus) : Torus.linMap a b c d x ∈ Surface.puncturedTorus := by
  change Torus.linMap a b c d x ≠ 1
  intro h1
  apply hx
  have h2 := Torus.linMap_inverse_left h x
  rw [h1] at h2
  rw [← h2]
  simp [Torus.linMap]

/-- The diffeomorphism of the punctured torus induced by the integer matrix of determinant `1`
with rows `(a, b)` and `(c, d)`: the restriction of the automorphism
`(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus, which fixes the removed point. -/
def linDiffeomorph {a b c d : ℤ} (h : a * d - b * c = 1) :
    Diffeomorph ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus
      Surface.puncturedTorus ∞ where
  toFun x := ⟨Torus.linMap a b c d x, linMap_mem_puncturedTorus h x.2⟩
  invFun x := ⟨Torus.linMap d (-b) (-c) a x,
    linMap_mem_puncturedTorus (by rw [← h]; ring) x.2⟩
  left_inv x := Subtype.ext (Torus.linMap_inverse_left h x)
  right_inv x := Subtype.ext (Torus.linMap_inverse_right h x)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((Torus.contMDiff_linMap a b c d).comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((Torus.contMDiff_linMap d (-b) (-c) a).comp contMDiff_subtype_val)

/-- The underlying point of the torus of a value of `Skein.Punctured.linDiffeomorph`. -/
theorem coe_linDiffeomorph {a b c d : ℤ} (h : a * d - b * c = 1) (x : Surface.puncturedTorus) :
    ((linDiffeomorph h x : Surface.puncturedTorus) : Circle × Circle) =
      Torus.linMap a b c d x :=
  rfl

/-- The diffeomorphism of the punctured torus induced by an integer matrix of determinant `1`
is covered by the linear map of the plane with the same matrix. -/
theorem linDiffeomorph_proj {a b c d : ℤ} (h : a * d - b * c = 1) {p : ℝ × ℝ}
    (hp : p ∉ lattice) : linDiffeomorph h (proj p) = proj (Torus.linLift a b c d p) := by
  apply Subtype.ext
  rw [coe_linDiffeomorph, coe_proj_of_notMem hp,
    coe_proj_of_notMem (mt (linLift_mem_lattice_iff h).1 hp), linMap_pexp]

/-- The diffeomorphism of the punctured torus induced by an integer matrix of determinant `1`
preserves every orientation of the punctured torus: an orientation of the connected punctured
torus is the restriction of an orientation of the torus, which the automorphism of the torus
preserves. -/
theorem linDiffeomorph_preserves {a b c d : ℤ} (h : a * d - b * c = 1) :
    o'.Preserves o' (linDiffeomorph h) := by
  have : PreconnectedSpace Surface.puncturedTorus :=
    Subtype.preconnectedSpace Torus.isConnected_ne_one.isPreconnected
  obtain ⟨o, rfl⟩ : ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      o' = o.restrictOpens Surface.puncturedTorus := by
    rcases Manifold.Orientation.eq_or_eq_neg o'
      (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) with h1 | h1
    · exact ⟨_, h1⟩
    · exact ⟨-Surface.torusOrientation, h1.trans (Manifold.Orientation.ext fun x => rfl)⟩
  intro x
  refine Skein.preservesAt_restrictOpens_of_comp
    (((linDiffeomorph h).contMDiff x).mdifferentiableAt (by simp)) ?_
  exact Manifold.Orientation.PreservesAt.comp (f := Subtype.val) (g := Torus.linMap a b c d)
    (Torus.linMap_preserves o h _)
    (Manifold.Orientation.restrictOpens_preserves o Surface.puncturedTorus x)
    ((Torus.contMDiff_linMap a b c d _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero)

/-- The diffeomorphism of the punctured torus induced by an integer matrix of determinant `1`
carries the set covered by a system of plane curves off the lattice to the set covered by the
images of the curves under the linear map with the same matrix. -/
theorem linDiffeomorph_image_pSet {a b c d : ℤ} (h : a * d - b * c = 1) {n : ℕ}
    {γ : Fin n → ℝ → ℝ × ℝ} (hγ : ∀ i s, γ i s ∉ lattice) :
    linDiffeomorph h '' pSet γ = pSet fun i s => Torus.linLift a b c d (γ i s) := by
  rw [pSet, pSet, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact congrArg range (funext fun s => linDiffeomorph_proj h (hγ i s))

/-! ### The automorphism of the skein algebra -/

/-- The automorphism of the skein algebra of the punctured torus induced by an integer matrix
of determinant `1`, through the diffeomorphism `Skein.Punctured.linDiffeomorph`. -/
def linAlgEquiv {a b c d : ℤ} (h : a * d - b * c = 1) :
    SkeinAlgebra o' R A ≃ₐ[R] SkeinAlgebra o' R A :=
  SkeinAlgebra.mapAlgEquiv (linDiffeomorph h) (linDiffeomorph_preserves o' h)

/-- The automorphism of the skein algebra induced by an integer matrix of determinant `1`
carries the class of a system of lifted curves to the class of the images of the curves under
the linear map of the plane with the same matrix. -/
theorem linAlgEquiv_pClass {a b c d : ℤ} (h : a * d - b * c = 1) {n : ℕ}
    {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ) :
    linAlgEquiv o' R A h (pClass o' R A γ) =
      pClass o' R A fun i s => Torus.linLift a b c d (γ i s) := by
  have hoff : ∀ i s, γ i s ∉ lattice := fun i s => by
    obtain ⟨w, hw⟩ := hγ.1 i
    exact hw.2.2.2.1 s
  rw [linAlgEquiv, SkeinAlgebra.mapAlgEquiv_apply, pClass_eq_mk_ofSet,
    SkeinAlgebra.map_mk_ofSet_prod o' o' R A (linDiffeomorph h).contMDiff
      (linDiffeomorph h).injective (linDiffeomorph_preserves o' h) (exists_framedLink_pSet hγ),
    linDiffeomorph_image_pSet h hoff, pClass_eq_mk_ofSet]

/-- The automorphism of the skein algebra induced by an integer matrix of determinant `1`
carries the class of a lifted simple closed curve to the class of its image under the linear
map of the plane with the same matrix. -/
theorem linAlgEquiv_pClass_single {a b c d : ℤ} (h : a * d - b * c = 1) {γ : ℝ → ℝ × ℝ}
    {w : ℤ × ℤ} (hγ : IsPLoop γ w) :
    linAlgEquiv o' R A h (pClass o' R A ![γ]) =
      pClass o' R A ![fun s => Torus.linLift a b c d (γ s)] := by
  rw [linAlgEquiv_pClass o' R A h (isPMulti_single hγ)]
  congr 1
  funext i
  rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]

/-- The automorphism of the skein algebra induced by an integer matrix of determinant `1`
carries the class of the curve of slope `w` to the class of the curve whose slope is the image
of `w` under the matrix: the image of the straight line of direction `w` is a straight line. -/
theorem linAlgEquiv_slopeClass {a b c d : ℤ} (h : a * d - b * c = 1) {w : ℤ × ℤ}
    (hw : IsCoprime w.1 w.2) :
    linAlgEquiv o' R A h (slopeClass o' R A w) =
      slopeClass o' R A (a * w.1 + b * w.2, c * w.1 + d * w.2) := by
  have hloop := isPLoop_slopeLoop hw
  rw [slopeClass, linAlgEquiv_pClass_single o' R A h hloop]
  have hfun : (fun s => Torus.linLift a b c d (slopeLoop w s)) = fun s : ℝ =>
      Torus.linLift a b c d
          ((1 / (2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2))) • (-(w.2 : ℝ), (w.1 : ℝ))) +
        s • ((((a * w.1 + b * w.2, c * w.1 + d * w.2) : ℤ × ℤ).1 : ℝ),
          (((a * w.1 + b * w.2, c * w.1 + d * w.2) : ℤ × ℤ).2 : ℝ)) := by
    funext s
    rw [slopeLoop, map_add]
    congr 1
    rw [map_smul, Torus.linLift_apply a b c d ((w.1 : ℝ), (w.2 : ℝ))]
    push_cast
    rfl
  have hoff : ∀ s : ℝ, Torus.linLift a b c d
      ((1 / (2 * ((w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2))) • (-(w.2 : ℝ), (w.1 : ℝ))) +
        s • ((((a * w.1 + b * w.2, c * w.1 + d * w.2) : ℤ × ℤ).1 : ℝ),
          (((a * w.1 + b * w.2, c * w.1 + d * w.2) : ℤ × ℤ).2 : ℝ)) ∉ lattice := fun s => by
    rw [← congrFun hfun s, linLift_mem_lattice_iff h]
    exact hloop.2.2.2.1 s
  rw [hfun]
  exact pClass_line o' R A (isCoprime_linLift h hw) hoff

/-- If a lifted curve `c₁` is carried to the circle round the origin by the linear map of an
integer matrix of determinant `1`, and is joined to the circle by a straight move, then the
inverse of the automorphism of the skein algebra induced by the matrix multiplies the class of
the loop round the puncture by a scalar. -/
theorem exists_symm_linAlgEquiv_punctureClass {a b c d : ℤ} (h : a * d - b * c = 1)
    {c₁ : ℝ → ℝ × ℝ} (hloop : IsPLoop c₁ 0) (hmove : LMove c₁ punctureLoop)
    (himg : ∀ s, Torus.linLift a b c d (c₁ s) = punctureLoop s) :
    ∃ r : R, (linAlgEquiv o' R A h).symm (punctureClass o' R A) = r • punctureClass o' R A := by
  obtain ⟨r, hr⟩ := exists_smul_pClass_of_lMove o' R A (isPMulti_single hloop)
    (isPMulti_single isPLoop_punctureLoop) (Fin.forall_fin_one.2 hmove)
  have hΦ : linAlgEquiv o' R A h (pClass o' R A ![c₁]) = punctureClass o' R A := by
    rw [linAlgEquiv_pClass_single o' R A h hloop, punctureClass, funext himg]
  exact ⟨r, ((AlgEquiv.symm_apply_eq _).2 hΦ.symm).trans hr⟩

/-- If the inverse of the automorphism of the skein algebra induced by an integer matrix of
determinant `1` multiplies the class of the loop round the puncture by a scalar, it carries the
possible classes of the curves advancing by the image of `w` under the matrix to the possible
classes of the curves advancing by `w`. -/
theorem isStdLoop_symm_linAlgEquiv {a b c d : ℤ} (h : a * d - b * c = 1)
    (hd : ∃ r : R, (linAlgEquiv o' R A h).symm (punctureClass o' R A) =
      r • punctureClass o' R A) (w : ℤ × ℤ) {y : SkeinAlgebra o' R A}
    (hy : IsStdLoop o' R A (a * w.1 + b * w.2, c * w.1 + d * w.2) y) :
    IsStdLoop o' R A w ((linAlgEquiv o' R A h).symm y) := by
  obtain ⟨r, hy | hy | ⟨hcop, hy⟩⟩ := hy
  · exact ⟨r, Or.inl (by rw [hy, map_smul, map_one])⟩
  · obtain ⟨r', hr'⟩ := hd
    exact ⟨r * r', Or.inr (Or.inl (by rw [hy, map_smul, hr', smul_smul]))⟩
  · have hw : IsCoprime w.1 w.2 := isCoprime_of_isCoprime_linLift h hcop
    exact ⟨r, Or.inr (Or.inr ⟨hw, by
      rw [hy, map_smul, ← linAlgEquiv_slopeClass o' R A h hw, AlgEquiv.symm_apply_apply]⟩)⟩

/-! ### A straight move along a shear -/

/-- **A straight move along a shear.**  Let `e` be a linear form which takes integer values on
the lattice and `n` a vector with `e n = 0`.  Let `c'` be a lifted simple closed curve on which
`e` has absolute value less than `1`, let `s₀` be a parameter with `e (c' s₀) = 0` at which `e`
is positive on the velocity, and let the sheared curve `c' + (l * e ∘ c') • n` be a lifted simple
closed curve as well.  Then the sheared curve is joined to `c'` by a straight move: during the
move the form `e` does not change along the curve, so that a point of the curve is congruent to
a lattice point, or to the point of parameter `s₀`, only where `e` vanishes, and there the point
does not move. -/
theorem lMove_add_smul {c' : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc' : IsPLoop c' w) (e : ℝ × ℝ →L[ℝ] ℝ)
    {n : ℝ × ℝ} (he : e n = 0) (hint : ∀ p ∈ lattice, ∃ m : ℤ, e p = m)
    (hsmall : ∀ s, |e (c' s)| < 1) (l : ℝ)
    (hc : IsPLoop (fun s => c' s + (l * e (c' s)) • n) w) {s₀ : ℝ} (h0 : e (c' s₀) = 0)
    (hν : 0 < e (deriv c' s₀)) : LMove (fun s => c' s + (l * e (c' s)) • n) c' := by
  have hform : ∀ (t s : ℝ), AffineMap.lineMap (k := ℝ) (c' s + (l * e (c' s)) • n) (c' s) t =
      c' s + ((1 - t) * (l * e (c' s))) • n := fun t s => by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  have hzero : ∀ s (m : ℤ), e (c' s) = m → e (c' s) = 0 := fun s m hm => by
    have h1 : |(m : ℝ)| < 1 := hm ▸ hsmall s
    have h2 : |m| < 1 := by exact_mod_cast h1
    rw [hm, Int.abs_lt_one_iff.1 h2, Int.cast_zero]
  refine ⟨w, s₀, e, hc, hc', fun t _ s hmem => ?_, ?_, hν, fun t _ s hmem => ?_⟩
  · rw [hform] at hmem
    obtain ⟨m, hm⟩ := hint _ hmem
    rw [map_add, map_smul, he, smul_zero, add_zero] at hm
    rw [hzero s m hm, mul_zero, mul_zero, zero_smul, add_zero] at hmem
    exact hc'.2.2.2.1 s hmem
  · have hd : HasDerivAt c' (deriv c' s₀) s₀ :=
      ((hc'.1.differentiable (by simp)) s₀).hasDerivAt
    have hde : HasDerivAt (fun s => e (c' s)) (e (deriv c' s₀)) s₀ :=
      e.hasFDerivAt.comp_hasDerivAt s₀ hd
    have hdc : HasDerivAt (fun s => c' s + (l * e (c' s)) • n)
        (deriv c' s₀ + (l * e (deriv c' s₀)) • n) s₀ :=
      hd.add ((hde.const_mul l).smul_const n)
    rw [hdc.deriv, map_add, map_smul, he, smul_zero, add_zero]
    exact hν
  · rw [hform, hform, h0, mul_zero, mul_zero, zero_smul, add_zero] at hmem
    obtain ⟨m, hm⟩ := hint _ hmem
    rw [map_sub, map_add, map_smul, he, smul_zero, add_zero, h0, sub_zero] at hm
    rw [hzero s m hm, mul_zero, mul_zero, zero_smul, add_zero] at hmem
    obtain ⟨j, hj⟩ := hc'.2.2.2.2 s s₀ hmem
    exact ⟨-j, by rw [hj]; push_cast; ring⟩

/-! ### The sheared circles round the origin -/

/-- The velocity of the circle round the origin at the parameter `s` is
`(-sin (2πs), cos (2πs))`. -/
theorem hasDerivAt_punctureLoop_neg_sin_cos (s : ℝ) :
    HasDerivAt punctureLoop (-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s)) s := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hc := (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s h1
  have hs := (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h1
  have h2 : HasDerivAt
      (fun y : ℝ => (1 / (2 * Real.pi)) • (Real.cos (2 * Real.pi * y), Real.sin (2 * Real.pi * y)))
      ((1 / (2 * Real.pi)) • (-Real.sin (2 * Real.pi * s) * (2 * Real.pi),
        Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s :=
    (hc.prodMk hs).const_smul (1 / (2 * Real.pi))
  have e : ((1 / (2 * Real.pi)) • (-Real.sin (2 * Real.pi * s) * (2 * Real.pi),
      Real.cos (2 * Real.pi * s) * (2 * Real.pi)) : ℝ × ℝ) =
        (-Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s)) := by
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  rw [e] at h2
  exact h2

/-- Both coordinates of the points of the circle round the origin have absolute value less
than `1`. -/
theorem abs_punctureLoop_lt_one (s : ℝ) :
    |(punctureLoop s).1| < 1 ∧ |(punctureLoop s).2| < 1 := by
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hlt : 1 / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]
    exact hpi
  have key : ∀ x : ℝ, |x| ≤ 1 → |1 / (2 * Real.pi) * x| < 1 := fun x hx => by
    rw [abs_mul, abs_of_pos hpos]
    calc 1 / (2 * Real.pi) * |x| ≤ 1 / (2 * Real.pi) * 1 :=
          mul_le_mul_of_nonneg_left hx hpos.le
      _ < 1 := by rw [mul_one]; exact hlt
  exact ⟨key _ (Real.abs_cos_le_one _), key _ (Real.abs_sin_le_one _)⟩

/-- The image of the circle round the origin under the shear `(x, y) ↦ (x + k y, y)` is the
lift of a simple closed curve which does not advance. -/
theorem isPLoop_shearX_punctureLoop (k : ℤ) :
    IsPLoop (fun s => shearX k (punctureLoop s)) 0 := by
  have h := isPLoop_punctureLoop.shearX k
  rwa [show ((0 : ℤ × ℤ).1 + k * (0 : ℤ × ℤ).2, (0 : ℤ × ℤ).2) = 0 from
    Prod.ext (by simp) rfl] at h

/-- The image of the circle round the origin under the shear `(x, y) ↦ (x, y + k x)` is the
lift of a simple closed curve which does not advance. -/
theorem isPLoop_shearY_punctureLoop (k : ℤ) :
    IsPLoop (fun s => shearY k (punctureLoop s)) 0 := by
  have h := isPLoop_punctureLoop.shearY k
  rwa [show ((0 : ℤ × ℤ).1, (0 : ℤ × ℤ).2 + k * (0 : ℤ × ℤ).1) = 0 from
    Prod.ext rfl (by simp)] at h

/-- The image of the circle round the origin under the shear `(x, y) ↦ (x + k y, y)` is joined
to the circle by a straight move: the second coordinate does not change, and the point of
parameter `0` is the only point of the circle with second coordinate `0` and positive first
coordinate. -/
theorem lMove_shearX_punctureLoop (k : ℤ) :
    LMove (fun s => shearX k (punctureLoop s)) punctureLoop := by
  have hfun : (fun s => shearX k (punctureLoop s)) = fun s => punctureLoop s +
      ((k : ℝ) * ContinuousLinearMap.snd ℝ ℝ ℝ (punctureLoop s)) • ((1 : ℝ), (0 : ℝ)) := by
    funext s
    ext <;> simp [shearX]
  have hc := isPLoop_shearX_punctureLoop k
  rw [hfun] at hc ⊢
  refine lMove_add_smul isPLoop_punctureLoop (ContinuousLinearMap.snd ℝ ℝ ℝ) (by simp) ?_
    (fun s => (abs_punctureLoop_lt_one s).2) k hc (s₀ := 0) ?_ ?_
  · rintro p ⟨⟨m, n⟩, rfl⟩
    exact ⟨n, rfl⟩
  · simp [punctureLoop]
  · rw [(hasDerivAt_punctureLoop_neg_sin_cos 0).deriv]
    simp

/-- The image of the circle round the origin under the shear `(x, y) ↦ (x, y + k x)` is joined
to the circle by a straight move: the first coordinate does not change, and the point of
parameter `-1/4` is the only point of the circle with first coordinate `0` and negative second
coordinate. -/
theorem lMove_shearY_punctureLoop (k : ℤ) :
    LMove (fun s => shearY k (punctureLoop s)) punctureLoop := by
  have hfun : (fun s => shearY k (punctureLoop s)) = fun s => punctureLoop s +
      ((k : ℝ) * ContinuousLinearMap.fst ℝ ℝ ℝ (punctureLoop s)) • ((0 : ℝ), (1 : ℝ)) := by
    funext s
    ext <;> simp [shearY]
  have hc := isPLoop_shearY_punctureLoop k
  have hq : 2 * Real.pi * (-1 / 4) = -(Real.pi / 2) := by ring
  rw [hfun] at hc ⊢
  refine lMove_add_smul isPLoop_punctureLoop (ContinuousLinearMap.fst ℝ ℝ ℝ) (by simp) ?_
    (fun s => (abs_punctureLoop_lt_one s).1) k hc (s₀ := -1 / 4) ?_ ?_
  · rintro p ⟨⟨m, n⟩, rfl⟩
    exact ⟨m, rfl⟩
  · simp [punctureLoop, hq]
  · rw [(hasDerivAt_punctureLoop_neg_sin_cos (-1 / 4)).deriv, hq]
    simp

/-! ### The automorphisms of the shears -/

/-- The shear `(x, y) ↦ (x + k y, y)` induces an automorphism of the skein algebra which carries
the class of a curve to the class of its image; its inverse carries the possible classes of the
curves advancing by the image of `w` to those of the curves advancing by `w`. -/
theorem exists_algEquiv_shearX (k : ℤ) :
    ∃ Φ : SkeinAlgebra o' R A ≃ₐ[R] SkeinAlgebra o' R A,
      (∀ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w →
        Φ (pClass o' R A ![c]) = pClass o' R A ![fun s => shearX k (c s)]) ∧
      ∀ (w : ℤ × ℤ) (y : SkeinAlgebra o' R A),
        IsStdLoop o' R A (w.1 + k * w.2, w.2) y → IsStdLoop o' R A w (Φ.symm y) := by
  have h : (1 : ℤ) * 1 - k * 0 = 1 := by ring
  refine ⟨linAlgEquiv o' R A h, fun c w hc => ?_, fun w y hy => ?_⟩
  · rw [linAlgEquiv_pClass_single o' R A h hc]
    simp only [← shearX_eq_linLift]
  · have hd := exists_symm_linAlgEquiv_punctureClass o' R A h
      (isPLoop_shearX_punctureLoop (-k)) (lMove_shearX_punctureLoop (-k)) fun s => by
        rw [← shearX_eq_linLift]
        ext <;> simp [shearX]
    have e : ((1 : ℤ) * w.1 + k * w.2, (0 : ℤ) * w.1 + 1 * w.2) = (w.1 + k * w.2, w.2) := by
      simp
    rw [← e] at hy
    exact isStdLoop_symm_linAlgEquiv o' R A h hd w hy

/-- The shear `(x, y) ↦ (x, y + k x)` induces an automorphism of the skein algebra which carries
the class of a curve to the class of its image; its inverse carries the possible classes of the
curves advancing by the image of `w` to those of the curves advancing by `w`. -/
theorem exists_algEquiv_shearY (k : ℤ) :
    ∃ Φ : SkeinAlgebra o' R A ≃ₐ[R] SkeinAlgebra o' R A,
      (∀ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w →
        Φ (pClass o' R A ![c]) = pClass o' R A ![fun s => shearY k (c s)]) ∧
      ∀ (w : ℤ × ℤ) (y : SkeinAlgebra o' R A),
        IsStdLoop o' R A (w.1, w.2 + k * w.1) y → IsStdLoop o' R A w (Φ.symm y) := by
  have h : (1 : ℤ) * 1 - 0 * k = 1 := by ring
  refine ⟨linAlgEquiv o' R A h, fun c w hc => ?_, fun w y hy => ?_⟩
  · rw [linAlgEquiv_pClass_single o' R A h hc]
    simp only [← shearY_eq_linLift]
  · have hd := exists_symm_linAlgEquiv_punctureClass o' R A h
      (isPLoop_shearY_punctureLoop (-k)) (lMove_shearY_punctureLoop (-k)) fun s => by
        rw [← shearY_eq_linLift]
        ext <;> simp [shearY]
    have e : ((1 : ℤ) * w.1 + 0 * w.2, k * w.1 + 1 * w.2) = (w.1, w.2 + k * w.1) := by
      simp [add_comm]
    rw [← e] at hy
    exact isStdLoop_symm_linAlgEquiv o' R A h hd w hy

end Skein.Punctured
