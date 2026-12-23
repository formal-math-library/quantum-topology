/-
Exchange of the two solid tori in a surgery on a knot whose complement is a solid torus.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology

/-!
# Exchange of the two solid tori

The 3-sphere is the union of two solid tori: the standard tube `T` of the great circle and the
standard tube `T'` of the complementary great circle, whose image is the complement of the great
circle.  Off the two cores they parametrize the same points, with the two angular coordinates
exchanged and the radius inverted:
`T (a, exp (u + b i)) = T' (b, exp (-u + a i))`.

A surgery on the great circle replaces the first solid torus by a new one, so the result is
again a union of two solid tori, and either of them can be taken for the new one.  For gluing
data `e`, `h` with matrix entries `p`, `q`, `r`, `s` this gives gluing data with the entries
`p`, `-r`, `-q`, `s`: the surgery with coefficient `p / q` is also the surgery with coefficient
`p / -r`, where `q r ≡ -1` modulo `p`.  As `r` may be changed by multiples of `p`, the
surgeries on the great circle with coefficients `p / q` and `p / q'` agree whenever
`q q' ≡ 1` modulo `p`; these are the homeomorphisms `L(p, q) ≅ L(p, q')` of lens spaces, with
their orientations.

The file works with the bare maps and does not depend on any definition of surgery.

## Main results

* `Manifold3.SurgeryData.exists_add_mul`: the completing integers `r`, `s` of gluing data can
  be changed to `r + k p`, `s + k q`.
* `Knot.Tube.preserves_of_swap`: two tubes related by the exchange of the angular coordinates
  preserve orientation together.
* `Manifold3.SurgeryData.exists_exchange`: the exchange of the two solid tori, for a knot whose
  complement is the image of a second tube.
* `Manifold3.UnknotSurgery.complTube`, `Manifold3.UnknotSurgery.range_complTube`,
  `Manifold3.UnknotSurgery.tube_eq_complTube`: the tube of the complementary great circle of
  the 3-sphere, its image and its relation to the standard tube of the great circle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Manifold3

/-- The exchange of the two angular coordinates of a solid torus, with the radius inverted: in
the coordinates `(t, u + θ i)` of `ℝ × ℂ` it is `(t, u, θ) ↦ (θ, -u, t)`. -/
def swapCoord : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
  (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    (-(Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) +
      (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℂ))

/-- The values of the exchange of the angular coordinates. -/
theorem swapCoord_apply (x : ℝ × ℂ) :
    swapCoord x = (x.2.im, -(x.2.re : ℂ) + (x.1 : ℂ) * Complex.I) := by
  refine Prod.ext ?_ ?_
  · simp [swapCoord]
  · simp [swapCoord]
    ring

/-- The exchange of the angular coordinates with inverted radius has determinant one. -/
theorem det_swapCoord : LinearMap.det (swapCoord : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = 1 := by
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
    realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two, swapCoord_apply]

/-- The exchange of the angular coordinates with inverted radius preserves the standard
orientation of `ℝ × ℂ`. -/
theorem preservesAt_swapCoord (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) swapCoord x := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [swapCoord.hasFDerivAt.fderiv]
  change 0 < LinearMap.det (swapCoord : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
  rw [det_swapCoord]
  exact one_pos

/-- The exchange of the angular coordinates, in exponential coordinates. -/
theorem expCoord_swapCoord (x : ℝ × ℂ) :
    expCoord (swapCoord x) =
      (x.2.im, Complex.exp (-(x.2.re : ℂ) + (x.1 : ℂ) * Complex.I)) := by
  rw [swapCoord_apply]
  rfl

end Manifold3

namespace Knot.Tube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n n' : ℕ} {L : Link (𝓡 3) Y n} {L' : Link (𝓡 3) Y n'}

/-- If two tubes parametrize the same points with the two angular coordinates exchanged and the
radius inverted, and the first preserves orientation, then so does the second. -/
theorem preserves_of_swap {T : Tube L} {T' : Tube L'} {i : Fin n} {j : Fin n'}
    (hswap : ∀ a b u : ℝ, T i (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
      T' j (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)))
    {oY : Manifold.Orientation (𝓡 3) Y}
    (hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oY (T i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oY (T' j) := by
  have key : T i ∘ Manifold3.expCoord =
      T' j ∘ (Manifold3.expCoord ∘ Manifold3.swapCoord) := by
    funext x
    obtain ⟨a, w⟩ := x
    change T i (a, Complex.exp w) = T' j (Manifold3.expCoord (Manifold3.swapCoord (a, w)))
    rw [Manifold3.expCoord_swapCoord, ← hswap, Complex.re_add_im]
  have hdE : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Manifold3.expCoord z := fun z =>
    (Manifold3.hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
  have hdS : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Manifold3.swapCoord z := fun z =>
    Manifold3.swapCoord.differentiableAt.mdifferentiableAt
  have hdT : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) z := fun z =>
    ((T.contMDiff_self i) z).mdifferentiableAt (by simp)
  have hdT' : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) z := fun z =>
    ((T'.contMDiff_self j) z).mdifferentiableAt (by simp)
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt oY (T i ∘ Manifold3.expCoord) 0 :=
    Manifold.Orientation.PreservesAt.comp (hT _) (Manifold3.preservesAt_expCoord 0) (hdT _)
      (hdE 0)
  rw [key] at h1
  have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (Manifold3.expCoord ∘ Manifold3.swapCoord) 0 :=
    Manifold.Orientation.PreservesAt.comp (Manifold3.preservesAt_expCoord _)
      (Manifold3.preservesAt_swapCoord 0) (hdE _) (hdS 0)
  exact T'.preserves_of_preservesAt j
    (Manifold.Orientation.PreservesAt.of_comp_right h2 h1 (hdT' _) ((hdE _).comp 0 (hdS 0)))

end Knot.Tube

namespace Manifold3.SurgeryData

section AddMul

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q r s : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {e : L.complement → M} {h : Fin n → ℝ × ℂ → M}

/-- The twist of `ℝ × ℂ` in polar coordinates of the plane: the angle `θ` at the parameter `t`
becomes `θ + k t`. -/
theorem twistMap_exp (k : ℤ) (t u θ : ℝ) :
    Knot.Tube.twistMap k (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      (t, Complex.exp ((u : ℂ) + ((θ + (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  unfold Knot.Tube.twistMap
  refine Prod.ext rfl ?_
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The twist of `ℝ × ℂ` is surjective. -/
theorem surjective_twistMap (k : ℤ) : Function.Surjective (Knot.Tube.twistMap k) := fun x =>
  ⟨Knot.Tube.twistMap (-k) x, by
    have h := Knot.Tube.twistMap_neg_twistMap (-k) x
    rwa [neg_neg] at h⟩

/-- **The completing integers of a surgery can be changed.**  Gluing data whose matrices have
the entries `p i`, `q i`, `r i`, `s i` give, for any integers `k i`, gluing data with the entries
`p i`, `q i`, `r i + k i p i`, `s i + k i q i`: the new solid tori are reparametrized by the
twists `(t, w) ↦ (t, e^{i k t} w)`, which preserve orientation. -/
theorem exists_add_mul (k : Fin n → ℤ)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hho : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oM (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ h' : Fin n → ℝ × ℂ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h' i)) ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
        oM (h' i)) ∧
      (range e ∪ ⋃ i, range (h' i)) = univ ∧
      ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i ((q i : ℝ) * θ + ((s i + k i * q i : ℤ) : ℝ) * t,
          Complex.exp ((u : ℂ) +
            (((p i : ℝ) * θ + ((r i + k i * p i : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hts : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Knot.Tube.twistMap (k i)) := fun i =>
    (Knot.Tube.contDiff_twistMap (k i)).contMDiff
  refine ⟨fun i => h i ∘ Knot.Tube.twistMap (k i), fun i => (hhs i).comp (hts i), fun i x => ?_,
    ?_, fun i y t u θ hy => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hho i _)
      (Knot.Tube.preservesAt_twistMap (k i) x) ((hhs i).mdifferentiableAt (by simp))
      ((hts i).mdifferentiableAt (by simp))
  · rw [← hcov]
    congr 2
    funext i
    exact (surjective_twistMap (k i)).range_comp (h i)
  · change e y = h i (Knot.Tube.twistMap (k i) _)
    rw [twistMap_exp]
    have h1 : (q i : ℝ) * θ + ((s i + k i * q i : ℤ) : ℝ) * t =
        (q i : ℝ) * (θ + (k i : ℝ) * t) + (s i : ℝ) * t := by
      push_cast
      ring
    have h2 : (p i : ℝ) * θ + ((r i + k i * p i : ℤ) : ℝ) * t =
        (p i : ℝ) * (θ + (k i : ℝ) * t) + (r i : ℝ) * t := by
      push_cast
      ring
    refine hglue i y t u (θ + (k i : ℝ) * t) ?_
    rw [hy, h1, h2]

end AddMul

section Exchange

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L L' : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {N : Type*} [TopologicalSpace N]
  {e : L.complement → N} {h : Fin 1 → ℝ × ℂ → N} {p q r s : Fin 1 → ℤ}

/-- A tube `T'` of a second knot whose image is the complement of the knot `L`, as a map onto
this complement. -/
def ontoComplement (hrange : range (T' 0) = (L.complement : Set Y)) (x : ℝ × ℂ) :
    L.complement :=
  ⟨T' 0 x, by
    have h : T' 0 x ∈ (L.complement : Set Y) := hrange ▸ mem_range_self x
    exact h⟩

/-- The point of the ambient manifold underlying a value of `ontoComplement`. -/
theorem coe_ontoComplement (hrange : range (T' 0) = (L.complement : Set Y)) (x : ℝ × ℂ) :
    (ontoComplement hrange x : Y) = T' 0 x := rfl

/-- Every point of the complement of `L` lies on the tube `T'`. -/
theorem surjective_ontoComplement (hrange : range (T' 0) = (L.complement : Set Y)) :
    Function.Surjective (ontoComplement hrange) := by
  intro y
  have hy : (y : Y) ∈ range (T' 0) := by
    rw [hrange]
    exact y.2
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- Two points of `ℝ × ℂ` give the same point of the complement exactly when they have the same
disc coordinate and their circle coordinates differ by a multiple of `2π`. -/
theorem ontoComplement_eq_iff (hrange : range (T' 0) = (L.complement : Set Y))
    {x x' : ℝ × ℂ} :
    ontoComplement hrange x = ontoComplement hrange x' ↔
      x.2 = x'.2 ∧ ∃ k : ℤ, x.1 - x'.1 = k * (2 * Real.pi) := by
  obtain ⟨t, w⟩ := x
  obtain ⟨t', w'⟩ := x'
  rw [Subtype.ext_iff, coe_ontoComplement, coe_ontoComplement, T'.apply_eq_iff]
  simp

/-- The tube `T'` is smooth as a map onto the complement of `L`. -/
theorem contMDiff_ontoComplement (hrange : range (T' 0) = (L.complement : Set Y)) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ontoComplement hrange) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact T'.contMDiff_self 0

/-- The differential of the tube `T'`, as a map onto the complement of `L`, is the
differential of `T'`. -/
theorem mfderiv_ontoComplement (hrange : range (T' 0) = (L.complement : Set Y)) (x : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ontoComplement hrange) x =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' 0) x := by
  have hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ontoComplement hrange) x :=
    (contMDiff_ontoComplement hrange).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : L.complement → Y)
      (ontoComplement hrange x) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp x hv hΦ
  rw [Manifold.mfderiv_opens_subtype_val] at hc
  have h1 : (Subtype.val : L.complement → Y) ∘ ontoComplement hrange = T' 0 := rfl
  rw [h1] at hc
  rw [hc]
  rfl

/-- The differential of the tube `T'`, as a map onto the complement of `L`, is bijective. -/
theorem bijective_mfderiv_ontoComplement (hrange : range (T' 0) = (L.complement : Set Y))
    (x : ℝ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ontoComplement hrange) x) := by
  rw [mfderiv_ontoComplement]
  exact T'.mfderiv_self_bijective 0 x

/-- If the tube `T'` preserves orientation, it does so as a map onto the complement of `L`
with the restricted orientation. -/
theorem ontoComplement_preserves [IsManifold (𝓡 3) ∞ Y]
    (hrange : range (T' 0) = (L.complement : Set Y)) {oY : Manifold.Orientation (𝓡 3) Y}
    (hT' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oY
      (T' 0)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (oY.restrictOpens L.complement) (ontoComplement hrange) := by
  intro x
  obtain ⟨A, hA, hAo⟩ := hT' x
  exact ⟨A, fun v => (hA v).trans
    (congrArg (fun D => D v) (mfderiv_ontoComplement hrange x).symm), hAo⟩

/-- The map of the complement of `L` which is given by `h 0` in the coordinates of the tube
`T'`. -/
def swapMap (hrange : range (T' 0) = (L.complement : Set Y)) (h : Fin 1 → ℝ × ℂ → N)
    (y : L.complement) : N :=
  h 0 (Function.surjInv (surjective_ontoComplement hrange) y)

/-- The map `swapMap` in the coordinates of the tube `T'`, when the maps `h i` are the
parametrizations of a tube: it is `h 0`. -/
theorem swapMap_ontoComplement [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (hrange : range (T' 0) = (L.complement : Set Y))
    {K : Knot.Link (𝓡 3) N 1} {T'' : Knot.Tube K} (hT'' : ∀ i x, T'' i x = h i x)
    (x : ℝ × ℂ) : swapMap hrange h (ontoComplement hrange x) = h 0 x := by
  have h1 := Function.surjInv_eq (surjective_ontoComplement hrange) (ontoComplement hrange x)
  rw [ontoComplement_eq_iff] at h1
  obtain ⟨hw, k, hk⟩ := h1
  unfold swapMap
  rw [← hT'', ← hT'']
  obtain ⟨t, w⟩ := x
  generalize Function.surjInv (surjective_ontoComplement hrange)
    (ontoComplement hrange (t, w)) = x' at *
  obtain ⟨t', w'⟩ := x'
  exact T''.apply_eq_iff.2 ⟨rfl, hw, k, hk⟩

/-- The gluing rule after the exchange of the two solid tori: a point of the complement of `L`
with coordinates `(-r θ + s t, exp (u + (p θ - q t) i))` in the tube `T` goes, under the map
`swapMap`, to the image under `e` of the point with coordinates `(t, exp (u + θ i))` in the
tube `T'`. -/
theorem swapMap_glue [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (hrange : range (T' 0) = (L.complement : Set Y))
    (hswap : ∀ a b u : ℝ, T 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
      T' 0 (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)))
    {K : Knot.Link (𝓡 3) N 1} {T'' : Knot.Tube K} (hT'' : ∀ i x, T'' i x = h i x)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (y : L.complement) (t u θ : ℝ)
    (hy : (y : Y) = T 0 (((-r) 0 : ℝ) * θ + (s 0 : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p 0 : ℝ) * θ + ((-q) 0 : ℝ) * t : ℝ) : ℂ) * Complex.I))) :
    swapMap hrange h y =
      e (ontoComplement hrange (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) := by
  have hd : (s 0 : ℝ) * (p 0 : ℝ) - (q 0 : ℝ) * (r 0 : ℝ) = 1 := by exact_mod_cast hdet 0
  have h1 : y = ontoComplement hrange ((p 0 : ℝ) * θ + ((-q) 0 : ℝ) * t,
      Complex.exp (-(u : ℂ) + ((((-r) 0 : ℝ) * θ + (s 0 : ℝ) * t : ℝ) : ℂ) * Complex.I)) :=
    Subtype.ext (by rw [hy, hswap]; rfl)
  rw [h1, swapMap_ontoComplement hrange hT'']
  have e1 : (q 0 : ℝ) * (((-r) 0 : ℝ) * θ + (s 0 : ℝ) * t) +
      (s 0 : ℝ) * ((p 0 : ℝ) * θ + ((-q) 0 : ℝ) * t) = θ := by
    simp only [Pi.neg_apply, Int.cast_neg]
    linear_combination θ * hd
  have e2 : (p 0 : ℝ) * (((-r) 0 : ℝ) * θ + (s 0 : ℝ) * t) +
      (r 0 : ℝ) * ((p 0 : ℝ) * θ + ((-q) 0 : ℝ) * t) = t := by
    simp only [Pi.neg_apply, Int.cast_neg]
    linear_combination t * hd
  have h2 := hglue 0 (ontoComplement hrange (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    ((p 0 : ℝ) * θ + ((-q) 0 : ℝ) * t) (-u) (((-r) 0 : ℝ) * θ + (s 0 : ℝ) * t) (by
      rw [e1, e2, hswap θ t (-u), coe_ontoComplement]
      simp)
  rw [h2]
  simp

/-- **Exchange of the two solid tori.**  Let `L` be a knot in a 3-manifold `Y` whose complement
is itself an open solid torus: the image of a tube `T'` of a second knot, which parametrizes
the points of the tube `T` of `L` off the core with the two angular coordinates exchanged and
the radius inverted.  Let `e`, `h`, `r`, `s` be the data of a surgery on `L` along `T` with
coefficient `p / q`, in a Hausdorff manifold `N`.  Then `N` carries the data of the surgery
with coefficient `p / -r`: the complement of `L` is now mapped onto the new solid torus of the
old data, by `h` read in the coordinates of `T'`, and the new solid torus is the image under
`e` of the complement of `L`, parametrized by `T'`.  The matrix of the new data has the entries
`p`, `-r`, `-q`, `s`. -/
theorem exists_exchange [IsManifold (𝓡 3) ∞ Y] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oY : Manifold.Orientation (𝓡 3) Y} {oN : Manifold.Orientation (𝓡 3) N}
    (hrange : range (T' 0) = (L.complement : Set Y))
    (hswap : ∀ a b u : ℝ, T 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
      T' 0 (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)))
    (hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oY
      (T 0))
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oN e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hho : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oN (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ (e' : L.complement → N) (h' : Fin 1 → ℝ × ℂ → N),
      Topology.IsOpenEmbedding e' ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e' ∧
      (∃ oU : Manifold.Orientation (𝓡 3) L.complement,
        oU.Preserves oY Subtype.val ∧ oU.Preserves oN e') ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h' i)) ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
        oN (h' i)) ∧
      (range e' ∪ ⋃ i, range (h' i)) = univ ∧
      ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i (((-r) i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + ((-q) i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e' y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T'', hT''⟩ := exists_tube he.isEmbedding hhs hbh hdet hglue
  obtain ⟨oU, hU, hUe⟩ := heo
  obtain rfl : oU = oY.restrictOpens L.complement :=
    Manifold.Orientation.eq_restrictOpens_of_preserves hU
  have hτo := ontoComplement_preserves hrange
    (Knot.Tube.preserves_of_swap (i := 0) (j := 0) hswap hT)
  have hτs := contMDiff_ontoComplement (T' := T') hrange
  have hτd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ontoComplement hrange) x := fun x =>
    hτs.mdifferentiableAt (by simp)
  have hcomp : swapMap hrange h ∘ ontoComplement hrange = h 0 :=
    funext (swapMap_ontoComplement hrange hT'')
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (swapMap hrange h) := by
    intro y
    obtain ⟨x, rfl⟩ := surjective_ontoComplement hrange y
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (f := ontoComplement hrange) (f' := h 0)
      (by simp) (hτs x) (bijective_mfderiv_ontoComplement hrange x) (hhs 0 x)
      (Eventually.of_forall fun z => swapMap_ontoComplement hrange hT'' z)
  have hrg : range (swapMap hrange h) = range (h 0) := by
    rw [← hcomp, (surjective_ontoComplement hrange).range_comp]
  refine ⟨swapMap hrange h, fun _ => e ∘ ontoComplement hrange, ?_, hsm, ⟨_, hU, ?_⟩, fun _ =>
    hes.comp hτs, fun _ x => ?_, ?_, fun i y t u θ hy => ?_⟩
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuous ?_ ?_
    · intro y y' hyy
      obtain ⟨x, rfl⟩ := surjective_ontoComplement hrange y
      obtain ⟨x', rfl⟩ := surjective_ontoComplement hrange y'
      rw [swapMap_ontoComplement hrange hT'', swapMap_ontoComplement hrange hT'', ← hT'',
        ← hT''] at hyy
      obtain ⟨t, w⟩ := x
      obtain ⟨t', w'⟩ := x'
      obtain ⟨-, hw, k, hk⟩ := T''.apply_eq_iff.1 hyy
      exact (ontoComplement_eq_iff hrange).2 ⟨hw, k, hk⟩
    · intro V hV
      have himg : swapMap hrange h '' V = h 0 '' (ontoComplement hrange ⁻¹' V) := by
        rw [← hcomp, image_comp, image_preimage_eq V (surjective_ontoComplement hrange)]
      rw [himg]
      have hopen : IsOpenMap (h 0) := by
        have h0 : h 0 = T'' 0 := funext fun x => (hT'' 0 x).symm
        rw [h0]
        exact T''.isOpenMap 0
      exact hopen _ (hV.preimage hτs.continuous)
  · intro y
    obtain ⟨x, rfl⟩ := surjective_ontoComplement hrange y
    refine Manifold.Orientation.PreservesAt.of_comp_right (hτo x) ?_
      (hsm.mdifferentiableAt (by simp)) (hτd x)
    rw [hcomp]
    exact hho 0 x
  · exact Manifold.Orientation.PreservesAt.comp (hUe _) (hτo x)
      (hes.mdifferentiableAt (by simp)) (hτd x)
  · rw [hrg, ← hcov]
    have h1 : (⋃ _ : Fin 1, range (e ∘ ontoComplement hrange)) = range e := by
      rw [iUnion_const, (surjective_ontoComplement hrange).range_comp]
    have h2 : (⋃ i : Fin 1, range (h i)) = range (h 0) := by
      ext m
      simp [Fin.exists_fin_one]
    rw [h1, h2, union_comm]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact swapMap_glue hrange hswap hT'' hdet hglue y t u θ hy

end Exchange

end Manifold3.SurgeryData

namespace Manifold3.UnknotSurgery

open Knot.SphereTube

/-- Exchanging the two complex coordinates twice gives the point back. -/
theorem swapFun_swapFun (y : EuclideanSpace ℝ (Fin 4)) : swapFun (swapFun y) = y := by
  rw [swapFun, swapFun, zCoord_ofCoords, wCoord_ofCoords, ofCoords_zCoord_wCoord]

/-- The exchange of the two complex coordinates is smooth. -/
theorem contDiff_swapFun : ContDiff ℝ ∞ swapFun :=
  contDiffOn_univ.1 (contDiff_ofCoords contDiff_wCoord.contDiffOn contDiff_zCoord.contDiffOn)

/-- The standard tube of the complementary great circle, as a map into `ℝ⁴`:
`(t, z) ↦ (z, e^{it}) / √(1 + |z|²)`. -/
def complTubeFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := swapFun (tubeFun 0 p)

/-- The tube of the complementary great circle is smooth as a map into `ℝ⁴`. -/
theorem contDiff_complTubeFun : ContDiff ℝ ∞ complTubeFun :=
  contDiff_swapFun.comp (contDiff_tubeFun 0)

/-- The derivative of the tube of the complementary great circle is injective. -/
theorem fderiv_complTubeFun_injective (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ complTubeFun p) := by
  have h1 : swapFun ∘ complTubeFun = tubeFun 0 := funext fun x => swapFun_swapFun _
  have hd1 : DifferentiableAt ℝ complTubeFun p :=
    contDiff_complTubeFun.differentiable (by simp) p
  have hd2 : DifferentiableAt ℝ swapFun (complTubeFun p) :=
    contDiff_swapFun.differentiable (by simp) _
  have h2 := fderiv_comp p hd2 hd1
  rw [h1] at h2
  intro v w hvw
  apply fderiv_tubeFun_injective 0 p
  rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]

/-- The standard tube of the complementary great circle, as a map into the 3-sphere. -/
def complTubeMap : ℝ × ℂ → S3 :=
  Set.codRestrict complTubeFun (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    swapFun_tubeFun_mem_sphere

/-- The point of `ℝ⁴` underlying a point of the tube of the complementary great circle. -/
theorem coe_complTubeMap (p : ℝ × ℂ) :
    ((complTubeMap p : S3) : EuclideanSpace ℝ (Fin 4)) = swapFun (tubeFun 0 p) := rfl

/-- The tube of the complementary great circle is a smooth map into the 3-sphere. -/
theorem contMDiff_complTubeMap :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ complTubeMap :=
  contMDiff_codRestrict contDiff_complTubeFun swapFun_tubeFun_mem_sphere

/-- The differential of the tube of the complementary great circle, as a map into the 3-sphere,
is injective. -/
theorem mfderiv_complTubeMap_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) complTubeMap p) :=
  mfderiv_codRestrict_injective contDiff_complTubeFun swapFun_tubeFun_mem_sphere p
    (fderiv_complTubeFun_injective p)

/-- The tube of the complementary great circle has period `2π` in the circle variable. -/
theorem complTubeMap_add_two_pi (t : ℝ) (w : ℂ) :
    complTubeMap (t + 2 * Real.pi, w) = complTubeMap (t, w) :=
  Subtype.ext (congrArg swapFun (tubeFun_add_two_pi 0 t w))

/-- Two points of `ℝ × ℂ` with the same image under the tube of the complementary great circle
have the same disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem complTubeMap_injective {p q : ℝ × ℂ} (h : complTubeMap p = complTubeMap q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * Real.pi) := by
  have h1 : swapFun (tubeFun 0 p) = swapFun (tubeFun 0 q) := congrArg Subtype.val h
  have h2 := congrArg swapFun h1
  rw [swapFun_swapFun, swapFun_swapFun] at h2
  exact tubeFun_injective 0 h2

/-- The complementary great circle `t ↦ (0, 0, cos t, sin t)` of the 3-sphere, as a knot: the
core of the solid torus that is left when the standard tube of the great circle is removed. -/
def complCircle : Knot.Link (𝓡 3) S3 1 where
  toFun _ t := complTubeMap (t, 0)
  contMDiff' _ :=
    Knot.Tube.contMDiff_comp_curve contMDiff_complTubeMap contDiff_id contDiff_const
  periodic' _ t := complTubeMap_add_two_pi t 0
  mfderiv_ne_zero' _ t :=
    Knot.Tube.mfderiv_comp_ne_zero contMDiff_complTubeMap (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_complTubeMap_injective _)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (complTubeMap_injective h).2⟩

/-- The standard tube of the complementary great circle:
`(t, z) ↦ (z, e^{it}) / √(1 + |z|²)`.  Its image is the complement of the great circle. -/
def complTube : Knot.Tube complCircle where
  toFun _ := complTubeMap
  contMDiff' _ := contMDiff_complTubeMap
  periodic' _ t w := complTubeMap_add_two_pi t w
  mfderiv_injective' _ p := mfderiv_complTubeMap_injective p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, complTubeMap_injective h⟩
  core' _ _ := rfl

/-- The image of the tube of the complementary great circle is the complement of the great
circle. -/
theorem range_complTube : range (complTube 0) = (greatCircle.complement : Set S3) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact swapFun_tubeFun_mem_complement p
  · intro hy
    obtain ⟨p, hp⟩ := surjective_complMap ⟨y, hy⟩
    exact ⟨p, congrArg Subtype.val hp⟩

/-- The normalising factors of the two tubes at corresponding points. -/
theorem rho_exp_neg (a b u : ℝ) :
    rho (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)) =
      rho (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) * Real.exp (-u) := by
  have h1 : ‖Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)‖ = Real.exp (-u) := by
    rw [Complex.norm_exp]
    simp
  have h2 : ‖Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)‖ = Real.exp u := by
    rw [Complex.norm_exp]
    simp
  have h3 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine (sq_eq_sq₀ (rho_pos _).le (mul_nonneg (rho_pos _).le (Real.exp_pos _).le)).1 ?_
  rw [mul_pow, rho_sq, rho_sq, h1, h2]
  linear_combination (-(Real.exp u * Real.exp (-u)) - 1) * h3

/-- The two standard tubes of the 3-sphere parametrize the same points off their cores, with
the two angular coordinates exchanged and the radius inverted. -/
theorem tube_eq_complTube (a b u : ℝ) :
    tube 0 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
      complTube 0 (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)) := by
  apply Subtype.ext
  change tubeFun 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
    swapFun (tubeFun 0 (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)))
  have hρ' : ((rho (b, Complex.exp (-(u : ℂ) + (a : ℂ) * Complex.I)))⁻¹ : ℝ) =
      (rho (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)))⁻¹ * Real.exp u := by
    rw [rho_exp_neg a b u, mul_inv, Real.exp_neg, inv_inv]
  rw [← ofCoords_zCoord_wCoord (tubeFun 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)))]
  unfold swapFun
  rw [zCoord_tubeFun, wCoord_tubeFun, zCoord_tubeFun, wCoord_tubeFun, twist_zero, twist_zero,
    hρ']
  congr 1
  · simp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · simp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]

end Manifold3.UnknotSurgery
