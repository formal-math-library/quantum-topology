/-
Fibred diffeomorphisms of three-space which commute with the lattice `ℤ² × 0`.
-/
import Canon.Lemmas.Skein.Shadow.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fibred maps of `ℝ³` commuting with the lattice `ℤ² × 0`

A diagram of a framed link of the thickened torus, in the coordinates of the universal cover
(`Skein.Shadow.IsDiagram`), is moved in two ways: by a diffeomorphism of the plane of the shadows
which commutes with the integer translations, the heights being kept; and by changing the
heights, over each point of the plane by an increasing affine map.  This file treats both at
once: the maps `Skein.Shadow.fibreMap ψ α β`.

## Main definitions and results

* `Skein.Shadow.fibreMap ψ α β`: the point with shadow `x` and height `z` goes to the point with
  shadow `ψ x` and height `α x * z + β x`.
* `Skein.Shadow.IsFibreData ψ ψ' α β`: the hypotheses on `ψ`, `α`, `β`.
* `Skein.Shadow.IsFibreData.isDiagram`: the image of a diagram is a diagram.
* `Skein.Shadow.IsFibreData.ncard_crossingSet`: the shadow keeps its number of double points.
* `Skein.Shadow.bandIsotopic_fibreMap`: a smooth family of such maps starting at the identity
  moves a framed link by an isotopy of bands.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Shadow

/-- The map of `ℝ³` which moves the shadow of a point by the map `ψ` of the plane and its height
by the affine map with the coefficients `α x`, `β x` at the shadow `x`. -/
def fibreMap (ψ : ℝ × ℝ → ℝ × ℝ) (α β : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(ψ (shadow p)).1, (ψ (shadow p)).2, α (shadow p) * p 2 + β (shadow p)]

/-- The shadow of the image of a point under a fibred map. -/
@[simp]
theorem shadow_fibreMap (ψ : ℝ × ℝ → ℝ × ℝ) (α β : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shadow (fibreMap ψ α β p) = ψ (shadow p) := by
  simp [fibreMap]

/-- The height of the image of a point under a fibred map. -/
@[simp]
theorem fibreMap_apply_two (ψ : ℝ × ℝ → ℝ × ℝ) (α β : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    fibreMap ψ α β p 2 = α (shadow p) * p 2 + β (shadow p) := by
  simp [fibreMap]

/-- A point of `ℝ³` is given by its shadow and its height. -/
theorem eq_of_shadow_eq_of_apply_two_eq {p q : EuclideanSpace ℝ (Fin 3)} (h : shadow p = shadow q)
    (hz : p 2 = q 2) :
    p = q := by
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact hz

/-- Two points have the same shadow modulo `ℤ²` exactly when their shadows differ by a vector
with integer coordinates. -/
theorem sameShadow_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    SameShadow p q ↔ ∃ k l : ℤ, shadow p = shadow q + ((k : ℝ), (l : ℝ)) := by
  constructor
  · rintro ⟨⟨k, hk⟩, l, hl⟩
    refine ⟨k, l, Prod.ext ?_ ?_⟩
    · simp only [shadow_apply, Prod.fst_add]
      linarith
    · simp only [shadow_apply, Prod.snd_add]
      linarith
  · rintro ⟨k, l, h⟩
    have h0 : p 0 = q 0 + k := congrArg Prod.fst h
    have h1 : p 1 = q 1 + l := congrArg Prod.snd h
    exact ⟨⟨k, by linarith⟩, l, by linarith⟩

/-- Having the same shadow modulo `ℤ²` is symmetric. -/
theorem SameShadow.symm {p q : EuclideanSpace ℝ (Fin 3)} (h : SameShadow p q) : SameShadow q p := by
  obtain ⟨⟨k, hk⟩, l, hl⟩ := h
  exact ⟨⟨-k, by push_cast; linarith⟩, -l, by push_cast; linarith⟩

/-- Having the same shadow modulo `ℤ²` is transitive. -/
theorem SameShadow.trans {p q r : EuclideanSpace ℝ (Fin 3)} (h : SameShadow p q)
    (h' : SameShadow q r) :
    SameShadow p r := by
  obtain ⟨⟨k, hk⟩, l, hl⟩ := h
  obtain ⟨⟨k', hk'⟩, l', hl'⟩ := h'
  exact ⟨⟨k + k', by push_cast; linarith⟩, l + l', by push_cast; linarith⟩

/-- The determinant of the images of two vectors of the plane under a linear map is the
determinant of the vectors times that of the images of the two basis vectors. -/
theorem det_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a b : ℝ × ℝ) :
    det (L a) (L b) = det (L (1, 0)) (L (0, 1)) * det a b := by
  have ha : a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hb : b = b.1 • ((1 : ℝ), (0 : ℝ)) + b.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hLa : L a = a.1 • L (1, 0) + a.2 • L (0, 1) := by
    conv_lhs => rw [ha]
    rw [map_add, map_smul, map_smul]
  have hLb : L b = b.1 • L (1, 0) + b.2 • L (0, 1) := by
    conv_lhs => rw [hb]
    rw [map_add, map_smul, map_smul]
  rw [hLa, hLb]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- An injective linear map of the plane carries two vectors with nonzero determinant to two
vectors with nonzero determinant. -/
theorem det_map_ne_zero {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Function.Injective L) {a b : ℝ × ℝ}
    (h : det a b ≠ 0) : det (L a) (L b) ≠ 0 := by
  rw [det_map]
  refine mul_ne_zero (fun h0 => ?_) h
  set p := L (1, 0) with hp
  set q := L (0, 1) with hq
  simp only [det] at h0
  have h1 : L (q.2, -p.2) = 0 := by
    have e : ((q.2, -p.2) : ℝ × ℝ) = q.2 • ((1 : ℝ), (0 : ℝ)) + (-p.2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, ← hp, ← hq]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      ring
  have h2 : L (q.1, -p.1) = 0 := by
    have e : ((q.1, -p.1) : ℝ × ℝ) = q.1 • ((1 : ℝ), (0 : ℝ)) + (-p.1) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, ← hp, ← hq]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
      linarith
  have h3 := hL (h1.trans (map_zero L).symm)
  have h4 := hL (h2.trans (map_zero L).symm)
  have hp0 : p = 0 := by
    ext
    · simpa using (congrArg Prod.snd h4)
    · simpa using (congrArg Prod.snd h3)
  have h5 := hL (hp0.trans (map_zero L).symm)
  simpa using congrArg Prod.fst h5

/-- The maps `ψ`, `α`, `β` define a diffeomorphism `fibreMap ψ α β` of `ℝ³` commuting with the
lattice `ℤ² × 0`: `ψ` is a smooth map of the plane with the smooth inverse `ψ'`, commuting with
the integer translations, and `α`, `β` are smooth functions on the plane, invariant under the
integer translations, with `α` positive. -/
structure IsFibreData (ψ ψ' : ℝ × ℝ → ℝ × ℝ) (α β : ℝ × ℝ → ℝ) : Prop where
  /-- The map of the plane is smooth. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- The inverse map of the plane is smooth. -/
  smooth_inv : ContDiff ℝ ∞ ψ'
  /-- The second map is a left inverse of the first. -/
  left_inv : ∀ x, ψ' (ψ x) = x
  /-- The second map is a right inverse of the first. -/
  right_inv : ∀ x, ψ (ψ' x) = x
  /-- The map of the plane commutes with the integer translations. -/
  equivariant : ∀ (x : ℝ × ℝ) (k l : ℤ), ψ (x + ((k : ℝ), (l : ℝ))) = ψ x + ((k : ℝ), (l : ℝ))
  /-- The vertical scale is smooth. -/
  smooth_scale : ContDiff ℝ ∞ α
  /-- The vertical shift is smooth. -/
  smooth_shift : ContDiff ℝ ∞ β
  /-- The vertical scale is invariant under the integer translations. -/
  periodic_scale : ∀ (x : ℝ × ℝ) (k l : ℤ), α (x + ((k : ℝ), (l : ℝ))) = α x
  /-- The vertical shift is invariant under the integer translations. -/
  periodic_shift : ∀ (x : ℝ × ℝ) (k l : ℤ), β (x + ((k : ℝ), (l : ℝ))) = β x
  /-- The vertical scale is positive. -/
  pos : ∀ x, 0 < α x

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A family of fibred maps depending smoothly on a parameter, applied to points depending
smoothly on a parameter, depends smoothly on the parameter. -/
theorem contDiff_fibreMap_comp {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {A B : ℝ → ℝ × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2)
    (hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => A p.1 p.2)
    (hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 p.2) {g : X → ℝ}
    {f : X → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => fibreMap (Ψ (g x)) (A (g x)) (B (g x)) (f x) := by
  have hs : ContDiff ℝ ∞ fun x => (g x, shadow (f x)) := hg.prodMk (shadow.contDiff.comp hf)
  have h1 : ContDiff ℝ ∞ fun x => Ψ (g x) (shadow (f x)) := hΨ.comp hs
  have h2 : ContDiff ℝ ∞ fun x => A (g x) (shadow (f x)) := hA.comp hs
  have h3 : ContDiff ℝ ∞ fun x => B (g x) (shadow (f x)) := hB.comp hs
  have hz : ContDiff ℝ ∞ fun x => f x 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hf
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [fibreMap] using h1.fst
  · simpa [fibreMap] using h1.snd
  · simpa [fibreMap] using (h2.mul hz).add h3

end Smooth

namespace IsFibreData

variable {ψ ψ' : ℝ × ℝ → ℝ × ℝ} {α β : ℝ × ℝ → ℝ}

/-- The map of the plane commutes with the integer translations, in the other direction. -/
theorem map_sub_int (h : IsFibreData ψ ψ' α β) (x : ℝ × ℝ) (k l : ℤ) :
    ψ (x - ((k : ℝ), (l : ℝ))) = ψ x - ((k : ℝ), (l : ℝ)) := by
  have h1 := h.equivariant (x - ((k : ℝ), (l : ℝ))) k l
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

/-- The map of the plane is injective. -/
theorem injective (h : IsFibreData ψ ψ' α β) : Function.Injective ψ :=
  Function.LeftInverse.injective h.left_inv

/-- A fibred map preserves the relation of having the same shadow modulo `ℤ²`. -/
theorem sameShadow_iff (h : IsFibreData ψ ψ' α β) {p q : EuclideanSpace ℝ (Fin 3)} :
    SameShadow (fibreMap ψ α β p) (fibreMap ψ α β q) ↔ SameShadow p q := by
  rw [Shadow.sameShadow_iff, Shadow.sameShadow_iff, shadow_fibreMap, shadow_fibreMap]
  constructor
  · rintro ⟨k, l, hkl⟩
    refine ⟨k, l, h.injective ?_⟩
    rw [hkl, h.equivariant]
  · rintro ⟨k, l, hkl⟩
    exact ⟨k, l, by rw [hkl, h.equivariant]⟩

/-- Over the same point of the torus a fibred map preserves the equality of heights. -/
theorem apply_two_eq_iff (h : IsFibreData ψ ψ' α β) {p q : EuclideanSpace ℝ (Fin 3)}
    (hs : SameShadow p q) :
    fibreMap ψ α β p 2 = fibreMap ψ α β q 2 ↔ p 2 = q 2 := by
  obtain ⟨k, l, hkl⟩ := Shadow.sameShadow_iff.1 hs
  rw [fibreMap_apply_two, fibreMap_apply_two, hkl, h.periodic_scale, h.periodic_shift]
  constructor
  · intro h1
    have h2 : α (shadow q) * p 2 = α (shadow q) * q 2 := by linarith
    exact mul_left_cancel₀ (h.pos _).ne' h2
  · intro h1
    rw [h1]

/-- A fibred map preserves the relation of differing by an element of the lattice. -/
theorem sub_mem_gridLattice_iff (h : IsFibreData ψ ψ' α β) {p q : EuclideanSpace ℝ (Fin 3)} :
    fibreMap ψ α β p - fibreMap ψ α β q ∈ gridLattice ↔ p - q ∈ gridLattice := by
  rw [Shadow.sub_mem_gridLattice_iff, Shadow.sub_mem_gridLattice_iff, h.sameShadow_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (h.apply_two_eq_iff h1).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (h.apply_two_eq_iff h1).2 h2⟩

/-- The fibred map of smooth maps is smooth. -/
theorem contDiff_comp (h : IsFibreData ψ ψ' α β) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => fibreMap ψ α β (f x) :=
  contDiff_fibreMap_comp (Ψ := fun _ => ψ) (A := fun _ => α) (B := fun _ => β)
    (h.smooth.comp contDiff_snd) (h.smooth_scale.comp contDiff_snd)
    (h.smooth_shift.comp contDiff_snd) (g := fun _ => 0) contDiff_const hf

/-- A fibred map has a smooth left inverse. -/
theorem exists_leftInverse (h : IsFibreData ψ ψ' α β) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ Θ ∧ ∀ p, Θ (fibreMap ψ α β p) = p := by
  have hα : ContDiff ℝ ∞ fun y => (α (ψ' y))⁻¹ :=
    (h.smooth_scale.comp h.smooth_inv).inv fun y => (h.pos _).ne'
  have hβ : ContDiff ℝ ∞ fun y => -(β (ψ' y)) * (α (ψ' y))⁻¹ :=
    (h.smooth_shift.comp h.smooth_inv).neg.mul hα
  refine ⟨fibreMap ψ' (fun y => (α (ψ' y))⁻¹) (fun y => -(β (ψ' y)) * (α (ψ' y))⁻¹), ?_,
    fun p => ?_⟩
  · exact contDiff_fibreMap_comp (Ψ := fun _ => ψ') (A := fun _ y => (α (ψ' y))⁻¹)
      (B := fun _ y => -(β (ψ' y)) * (α (ψ' y))⁻¹) (h.smooth_inv.comp contDiff_snd)
      (hα.comp contDiff_snd) (hβ.comp contDiff_snd) (g := fun _ => 0) contDiff_const contDiff_id
  · refine eq_of_shadow_eq_of_apply_two_eq ?_ ?_
    · rw [shadow_fibreMap, shadow_fibreMap, h.left_inv]
    · rw [fibreMap_apply_two, shadow_fibreMap, h.left_inv, fibreMap_apply_two]
      linear_combination (p 2) * inv_mul_cancel₀ (h.pos (shadow p)).ne'

/-- The derivative of the map of the plane is injective. -/
theorem injective_fderiv (h : IsFibreData ψ ψ' α β) (x : ℝ × ℝ) :
    Function.Injective (fderiv ℝ ψ x) := by
  have h1 : HasFDerivAt (fun y => ψ' (ψ y)) ((fderiv ℝ ψ' (ψ x)).comp (fderiv ℝ ψ x)) x :=
    ((h.smooth_inv.differentiable (by simp)) _).hasFDerivAt.comp x
      ((h.smooth.differentiable (by simp)) x).hasFDerivAt
  have h2 : (fun y => ψ' (ψ y)) = id := funext h.left_inv
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_id x)
  intro a b hab
  have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L a) h3
  have h5 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L b) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4 h5
  rw [← h4, ← h5, hab]

/-- The derivative of the map of the plane is invariant under the integer translations. -/
theorem fderiv_add_int (h : IsFibreData ψ ψ' α β) (x : ℝ × ℝ) (k l : ℤ) :
    fderiv ℝ ψ (x + ((k : ℝ), (l : ℝ))) = fderiv ℝ ψ x := by
  have h1 : (fun y => ψ (y + ((k : ℝ), (l : ℝ)))) = fun y => ψ y + ((k : ℝ), (l : ℝ)) :=
    funext fun y => h.equivariant y k l
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := ψ) (x := x) ((k : ℝ), (l : ℝ))
  rw [← h2, h1, fderiv_add_const]

/-- The shadow of the derivative of the image of a map under a fibred map. -/
theorem shadow_fderiv_comp (h : IsFibreData ψ ψ' α β) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (x w : X) :
    shadow (fderiv ℝ (fun y => fibreMap ψ α β (f y)) x w) =
      fderiv ℝ ψ (shadow (f x)) (shadow (fderiv ℝ f x w)) := by
  have hd : DifferentiableAt ℝ (fun y => fibreMap ψ α β (f y)) x :=
    (h.contDiff_comp hf).differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => shadow (fibreMap ψ α β (f y)))
      (shadow.comp (fderiv ℝ (fun y => fibreMap ψ α β (f y)) x)) x :=
    shadow.hasFDerivAt.comp x hd.hasFDerivAt
  have h2 : HasFDerivAt (fun y => ψ (shadow (f y)))
      ((fderiv ℝ ψ (shadow (f x))).comp (shadow.comp (fderiv ℝ f x))) x :=
    ((h.smooth.differentiable (by simp)) _).hasFDerivAt.comp x
      (shadow.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt)
  have h3 : (fun y => shadow (fibreMap ψ α β (f y))) = fun y => ψ (shadow (f y)) :=
    funext fun y => shadow_fibreMap ψ α β (f y)
  rw [h3] at h1
  exact congrArg (fun L : X →L[ℝ] ℝ × ℝ => L w) (h1.unique h2)

/-- The image of a family of bands modulo the lattice under a fibred map is such a family. -/
theorem isBandFamilyMod (h : IsFibreData ψ ψ' α β) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b) :
    IsBandFamilyMod gridLattice fun i p => fibreMap ψ α β (b i p) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨Θ, hΘ, hinv⟩ := h.exists_leftInverse
  refine ⟨fun i => h.contDiff_comp (h1 i), fun i s t => h.sub_mem_gridLattice_iff.2 (h2 i s t),
    fun i s t ht => ?_, fun i j s t s' t' ht ht' hmem =>
      h4 i j s t s' t' ht ht' (h.sub_mem_gridLattice_iff.1 hmem)⟩
  have hd : DifferentiableAt ℝ (fun p => fibreMap ψ α β (b i p)) (s, t) :=
    (h.contDiff_comp (h1 i)).differentiable (by simp) _
  have hc : HasFDerivAt (fun p => Θ (fibreMap ψ α β (b i p)))
      ((fderiv ℝ Θ (fibreMap ψ α β (b i (s, t)))).comp
        (fderiv ℝ (fun p => fibreMap ψ α β (b i p)) (s, t))) (s, t) :=
    (hΘ.differentiable (by simp) _).hasFDerivAt.comp (s, t) hd.hasFDerivAt
  have he : (fun p => Θ (fibreMap ψ α β (b i p))) = b i := funext fun p => hinv _
  rw [he] at hc
  have h5 := h3 i s t ht
  rw [hc.fderiv, ContinuousLinearMap.coe_comp] at h5
  exact Function.Injective.of_comp h5

/-- The velocity of the shadow of the image of a curve under a fibred map. -/
theorem shadow_deriv_comp (h : IsFibreData ψ ψ' α β) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c)
    (s : ℝ) : shadow (deriv (fun x => fibreMap ψ α β (c x)) s) =
      fderiv ℝ ψ (shadow (c s)) (shadow (deriv c s)) :=
  h.shadow_fderiv_comp hc s 1

end IsFibreData

/-- The map of the fundamental square `[0, 1)²` induced by a map of the plane: apply the map
and reduce the two coordinates modulo `1`. -/
def squareMap (ψ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract (ψ x).1, Int.fract (ψ x).2)

namespace IsFibreData

variable {ψ ψ' : ℝ × ℝ → ℝ × ℝ} {α β : ℝ × ℝ → ℝ}

/-- The map of the fundamental square induced by the map of the plane of a fibred map is
injective on the square. -/
theorem injOn_squareMap (h : IsFibreData ψ ψ' α β) :
    InjOn (squareMap ψ) {x | x.1 ∈ Ico (0 : ℝ) 1 ∧ x.2 ∈ Ico (0 : ℝ) 1} := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ hxy
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (congrArg Prod.fst hxy)
  obtain ⟨l, hl⟩ := Int.fract_eq_fract.1 (congrArg Prod.snd hxy)
  have h1 : ψ x = ψ (y + ((k : ℝ), (l : ℝ))) := by
    rw [h.equivariant]
    ext
    · simp only [Prod.fst_add]
      linarith
    · simp only [Prod.snd_add]
      linarith
  have h2 := h.injective h1
  have h3 : x.1 = y.1 + k := congrArg Prod.fst h2
  have h4 : x.2 = y.2 + l := congrArg Prod.snd h2
  have hk0 : k = 0 := by
    have h5 : (k : ℝ) < 1 := by linarith [hx1.2, hy1.1]
    have h6 : (-1 : ℝ) < k := by linarith [hx1.1, hy1.2]
    have h7 : k < 1 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  have hl0 : l = 0 := by
    have h5 : (l : ℝ) < 1 := by linarith [hx2.2, hy2.1]
    have h6 : (-1 : ℝ) < l := by linarith [hx2.1, hy2.2]
    have h7 : l < 1 := by exact_mod_cast h5
    have h8 : -1 < l := by exact_mod_cast h6
    omega
  rw [hk0] at h3
  rw [hl0] at h4
  ext
  · simpa using h3
  · simpa using h4

/-- The double points of the shadow of the images of curves under a fibred map are the images of
the double points of the shadow of the curves under the induced map of the fundamental
square. -/
theorem crossingSet_comp (h : IsFibreData ψ ψ' α β) {n : ℕ}
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    crossingSet (fun i s => fibreMap ψ α β (γ i s)) = squareMap ψ '' crossingSet γ := by
  have hcoord : ∀ p : EuclideanSpace ℝ (Fin 3), fibreMap ψ α β p 0 = (ψ (shadow p)).1 ∧
      fibreMap ψ α β p 1 = (ψ (shadow p)).2 := fun p => by simp [fibreMap]
  ext y
  constructor
  · rintro ⟨hy1, hy2, i, j, s, s', ⟨a, ha⟩, ⟨b, hb⟩, hss, hne⟩
    have hss' := h.sameShadow_iff.1 hss
    refine ⟨(Int.fract (γ i s 0), Int.fract (γ i s 1)),
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        i, j, s, s', ⟨⌊γ i s 0⌋, Int.self_sub_fract _⟩, ⟨⌊γ i s 1⌋, Int.self_sub_fract _⟩, hss',
        fun e => hne ((h.apply_two_eq_iff hss').2 e)⟩, ?_⟩
    have e1 : ((Int.fract (γ i s 0), Int.fract (γ i s 1)) : ℝ × ℝ) =
        shadow (γ i s) - (((⌊γ i s 0⌋ : ℤ) : ℝ), ((⌊γ i s 1⌋ : ℤ) : ℝ)) := by
      rfl
    have e2 : ψ (Int.fract (γ i s 0), Int.fract (γ i s 1)) =
        ψ (shadow (γ i s)) - (((⌊γ i s 0⌋ : ℤ) : ℝ), ((⌊γ i s 1⌋ : ℤ) : ℝ)) := by
      rw [e1, h.map_sub_int]
    rw [(hcoord _).1] at ha
    rw [(hcoord _).2] at hb
    ext
    · show Int.fract (ψ (Int.fract (γ i s 0), Int.fract (γ i s 1))).1 = y.1
      rw [e2, Prod.fst_sub, show (ψ (shadow (γ i s))).1 - ((⌊γ i s 0⌋ : ℤ) : ℝ) =
        y.1 + ((a - ⌊γ i s 0⌋ : ℤ) : ℝ) by push_cast; linarith, Int.fract_add_intCast]
      exact Int.fract_eq_self.2 hy1
    · show Int.fract (ψ (Int.fract (γ i s 0), Int.fract (γ i s 1))).2 = y.2
      rw [e2, Prod.snd_sub, show (ψ (shadow (γ i s))).2 - ((⌊γ i s 1⌋ : ℤ) : ℝ) =
        y.2 + ((b - ⌊γ i s 1⌋ : ℤ) : ℝ) by push_cast; linarith, Int.fract_add_intCast]
      exact Int.fract_eq_self.2 hy2
  · rintro ⟨x, ⟨-, -, i, j, s, s', ⟨a, ha⟩, ⟨b, hb⟩, hss, hne⟩, rfl⟩
    have e1 : shadow (γ i s) = x + ((a : ℝ), (b : ℝ)) := by
      ext
      · simp only [shadow_apply, Prod.fst_add]
        linarith
      · simp only [shadow_apply, Prod.snd_add]
        linarith
    have e2 : ψ (shadow (γ i s)) = ψ x + ((a : ℝ), (b : ℝ)) := by
      rw [e1, h.equivariant]
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      i, j, s, s', ⟨⌊(ψ x).1⌋ + a, ?_⟩, ⟨⌊(ψ x).2⌋ + b, ?_⟩, h.sameShadow_iff.2 hss,
      fun e => hne ((h.apply_two_eq_iff hss).1 e)⟩
    · show fibreMap ψ α β (γ i s) 0 - Int.fract (ψ x).1 = _
      rw [(hcoord _).1, e2, Prod.fst_add, Int.fract]
      push_cast
      ring
    · show fibreMap ψ α β (γ i s) 1 - Int.fract (ψ x).2 = _
      rw [(hcoord _).2, e2, Prod.snd_add, Int.fract]
      push_cast
      ring

/-- **A fibred map keeps the number of crossings.**  The shadows of curves and of their images
under a fibred diffeomorphism commuting with the lattice have the same number of double
points. -/
theorem ncard_crossingSet (h : IsFibreData ψ ψ' α β) {n : ℕ}
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (crossingSet fun i s => fibreMap ψ α β (γ i s)).ncard = (crossingSet γ).ncard := by
  rw [h.crossingSet_comp]
  have hsub : crossingSet γ ⊆ {x | x.1 ∈ Ico (0 : ℝ) 1 ∧ x.2 ∈ Ico (0 : ℝ) 1} :=
    fun x hx => ⟨hx.1, hx.2.1⟩
  exact (h.injOn_squareMap.mono hsub).ncard_image

/-- The images under a fibred map of curves which project regularly project regularly. -/
theorem isRegularCores (h : IsFibreData ψ ψ' α β) {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hreg : IsRegularCores γ) :
    IsRegularCores fun i s => fibreMap ψ α β (γ i s) := by
  refine ⟨fun i s => ?_, fun i j s s' hs hne => ?_, fun i j k s s' s'' h1 h2 h3 h4 => ?_, ?_⟩
  · rw [h.shadow_deriv_comp (hγ i)]
    intro h0
    exact hreg.immersed i s (h.injective_fderiv _ (h0.trans (map_zero _).symm))
  · have hs' := h.sameShadow_iff.1 hs
    have hne' : γ i s 2 ≠ γ j s' 2 := fun e => hne ((h.apply_two_eq_iff hs').2 e)
    rw [h.shadow_deriv_comp (hγ i), h.shadow_deriv_comp (hγ j)]
    obtain ⟨k, l, hkl⟩ := Shadow.sameShadow_iff.1 hs'
    rw [hkl, h.fderiv_add_int]
    exact det_map_ne_zero (h.injective_fderiv _) (hreg.transverse i j s s' hs' hne')
  · have h1' := h.sameShadow_iff.1 h1
    have h2' := h.sameShadow_iff.1 h2
    have h3' : γ i s 2 ≠ γ j s' 2 := fun e => h3 ((h.apply_two_eq_iff h1').2 e)
    have h4' : γ i s 2 ≠ γ k s'' 2 := fun e => h4 ((h.apply_two_eq_iff h2').2 e)
    exact (h.apply_two_eq_iff (h1'.symm.trans h2')).2
      (hreg.no_triple i j k s s' s'' h1' h2' h3' h4')
  · rw [h.crossingSet_comp]
    exact hreg.finite.image _

/-- **The image of a diagram under a fibred map is a diagram.** -/
theorem isDiagram (h : IsFibreData ψ ψ' α β) {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsDiagram b) : IsDiagram fun i p => fibreMap ψ α β (b i p) := by
  refine ⟨h.isBandFamilyMod hb.isBandFamilyMod, fun i s => ?_, ?_⟩
  · rw [h.shadow_fderiv_comp (hb.isBandFamilyMod.1 i),
      h.shadow_fderiv_comp (hb.isBandFamilyMod.1 i)]
    exact det_map_ne_zero (h.injective_fderiv _) (hb.flat i s)
  · exact h.isRegularCores
      (fun i => (hb.isBandFamilyMod.1 i).comp (contDiff_id.prodMk contDiff_const)) hb.regular

end IsFibreData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Isotopy by a family of fibred maps.**  A smooth family of fibred diffeomorphisms commuting
with the lattice, starting at the identity, moves the framed link of a family of bands modulo
the lattice by an isotopy of bands. -/
theorem bandIsotopic_fibreMap [T2Space M] [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice)
    {Ψ Ψ' : ℝ → ℝ × ℝ → ℝ × ℝ} {A B : ℝ → ℝ × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2)
    (hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => A p.1 p.2)
    (hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFibreData (Ψ u) (Ψ' u) (A u) (B u))
    (h0 : ∀ p, fibreMap (Ψ 0) (A 0) (B 0) p = p) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b)
    (hb' : IsBandFamilyMod gridLattice fun i p => fibreMap (Ψ 1) (A 1) (B 1) (b i p)) :
    (hπ.link hb).BandIsotopic (hπ.link hb') := by
  refine hπ.bandIsotopic (F := fun u i p => fibreMap (Ψ u) (A u) (B u) (b i p))
    (fun i => contDiff_fibreMap_comp hΨ hA hB contDiff_fst ((hb.1 i).comp contDiff_snd))
    (fun u hu => (h u hu).isBandFamilyMod hb) ?_ (hπ.coe_link _)
  rw [hπ.coe_link]
  congr 2
  funext i p
  exact (h0 _).symm

end Shadow

end Skein
