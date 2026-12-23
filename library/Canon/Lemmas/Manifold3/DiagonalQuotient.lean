import Canon.Lemmas.Manifold3.SphereCircleComplement
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus

/-!
# The quotient of an open solid-torus piece of the sphere by a diagonal rotation

Let `D` be an open subset of `ℂ` that is invariant under the rotations about the origin, and let
`W` be the set of the points `(z, w)` of the unit sphere of `ℂ²` with `z ≠ 0` and `w ∈ D`. The
diagonal rotation `(z, w) ↦ (ζ z, ζ w)` by a primitive `p`-th root of unity `ζ` preserves `W`, and
the quotient of `W` by the cyclic group that it generates is homeomorphic to `W` itself.

In the coordinates `(w, v)`, `v = z / ‖z‖`, of `complCircleHomeomorph`, in which the complement of
the circle `z = 0` is the product of the open unit disc and the circle, the quotient map is
`(w, v) ↦ (v⁻¹ w, v ^ p)`: a shear followed by the `p`-th power of the circle, which is an open
map.

## Main definitions and results

* `Manifold3.ComplexSphere.exists_circle_pow_eq`, `Manifold3.ComplexSphere.isOpenMap_circle_pow`:
  the `p`-th power map of the circle is onto and open, for `p ≠ 0`.
* `Manifold3.ComplexSphere.twistPow`: the map `(w, v) ↦ (v⁻¹ w, v ^ p)` of the open solid torus;
  `isOpenMap_twistPow`, `twistPow_eq_iff`: it is open, and its fibres are the orbits of the
  diagonal rotations by the `p`-th roots of unity.
* `Manifold3.ComplexSphere.pieceHomeomorph`: the piece `W` in the coordinates `(w, v)`.
* `Manifold3.ComplexSphere.nonempty_homeomorph_image_of_diagonal`: the image of `W` in a quotient
  of the sphere whose fibres are the orbits of the diagonal rotation is homeomorphic to `W`.
-/

open Metric Set Topology

namespace Manifold3.ComplexSphere

/-- Every point of the circle has a `p`-th root, for `p ≠ 0`. -/
theorem exists_circle_pow_eq {p : ℕ} (hp : p ≠ 0) (c : Circle) : ∃ u : Circle, u ^ p = c := by
  refine ⟨Circle.exp (Complex.arg c / p), ?_⟩
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp), Circle.exp_arg]

/-- The map `u ↦ u ^ p` of the circle is open, for `p ≠ 0`: it is a continuous surjective
homomorphism of a compact group onto a Hausdorff group. -/
theorem isOpenMap_circle_pow {p : ℕ} (hp : p ≠ 0) : IsOpenMap fun u : Circle => u ^ p := by
  have hq : IsQuotientMap (powMonoidHom p : Circle →* Circle) :=
    IsQuotientMap.of_compact_t2 (continuous_pow p) (exists_circle_pow_eq hp)
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap

/-- The product `a w` of a point `a` of the circle and a point `w` of the open unit disc, a point
of the open unit disc. -/
noncomputable def discRot (a : Circle) (w : ball (0 : ℂ) 1) : ball (0 : ℂ) 1 :=
  ⟨(a : ℂ) * (w : ℂ), by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp w.2⟩

/-- The underlying complex number of `discRot a w` is `a w`. -/
@[simp]
theorem coe_discRot (a : Circle) (w : ball (0 : ℂ) 1) : (discRot a w : ℂ) = (a : ℂ) * (w : ℂ) :=
  rfl

/-- Rotating by `a⁻¹` undoes rotating by `a`. -/
@[simp]
theorem discRot_inv_discRot (a : Circle) (w : ball (0 : ℂ) 1) : discRot a⁻¹ (discRot a w) = w := by
  refine Subtype.ext ?_
  rw [coe_discRot, coe_discRot, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
    one_mul]

/-- Rotating by `a` undoes rotating by `a⁻¹`. -/
@[simp]
theorem discRot_discRot_inv (a : Circle) (w : ball (0 : ℂ) 1) : discRot a (discRot a⁻¹ w) = w := by
  refine Subtype.ext ?_
  rw [coe_discRot, coe_discRot, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
    one_mul]

/-- The shear `(w, v) ↦ (v⁻¹ w, v)` of the product of the open unit disc and the circle, a
homeomorphism with inverse `(w, v) ↦ (v w, v)`. -/
noncomputable def shear : ball (0 : ℂ) 1 × Circle ≃ₜ ball (0 : ℂ) 1 × Circle where
  toFun q := (discRot q.2⁻¹ q.1, q.2)
  invFun q := (discRot q.2 q.1, q.2)
  left_inv q := Prod.ext (discRot_discRot_inv q.2 q.1) rfl
  right_inv q := Prod.ext (discRot_inv_discRot q.2 q.1) rfl
  continuous_toFun := by
    have h0 : Continuous fun q : ball (0 : ℂ) 1 × Circle => q.2⁻¹ := continuous_snd.inv
    have h1 : Continuous fun q : ball (0 : ℂ) 1 × Circle => ((q.2⁻¹ : Circle) : ℂ) :=
      continuous_subtype_val.comp h0
    have h2 : Continuous fun q : ball (0 : ℂ) 1 × Circle => (q.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.prodMk (Continuous.subtype_mk (h1.mul h2) _) continuous_snd
  continuous_invFun := by
    have h1 : Continuous fun q : ball (0 : ℂ) 1 × Circle => (q.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous fun q : ball (0 : ℂ) 1 × Circle => (q.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.prodMk (Continuous.subtype_mk (h1.mul h2) _) continuous_snd

/-- The map `(w, v) ↦ (v⁻¹ w, v ^ p)` of the product of the open unit disc and the circle: the
quotient map of the diagonal rotations `(w, v) ↦ (ξ w, ξ v)` by the `p`-th roots of unity `ξ`. -/
noncomputable def twistPow (p : ℕ) (q : ball (0 : ℂ) 1 × Circle) : ball (0 : ℂ) 1 × Circle :=
  (discRot q.2⁻¹ q.1, q.2 ^ p)

/-- The map `(w, v) ↦ (v⁻¹ w, v ^ p)` is continuous. -/
theorem continuous_twistPow (p : ℕ) : Continuous (twistPow p) :=
  (continuous_fst.comp shear.continuous).prodMk (continuous_snd.pow p)

/-- The map `(w, v) ↦ (v⁻¹ w, v ^ p)` is open, for `p ≠ 0`. -/
theorem isOpenMap_twistPow {p : ℕ} (hp : p ≠ 0) : IsOpenMap (twistPow p) := by
  have h : IsOpenMap (Prod.map id (fun u : Circle => u ^ p) ∘ shear) :=
    (IsOpenMap.id.prodMap (isOpenMap_circle_pow hp)).comp shear.isOpenMap
  exact h

/-- Two points `(w, v)` and `(w', v')` have the same image under `(w, v) ↦ (v⁻¹ w, v ^ p)` exactly
when `(w', v') = (ξ w, ξ v)` for a `p`-th root of unity `ξ`. -/
theorem twistPow_eq_iff {p : ℕ} {q q' : ball (0 : ℂ) 1 × Circle} :
    twistPow p q = twistPow p q' ↔
      ∃ ξ : Circle, ξ ^ p = 1 ∧ q'.2 = ξ * q.2 ∧ (q'.1 : ℂ) = (ξ : ℂ) * (q.1 : ℂ) := by
  constructor
  · intro h
    have h1 : (discRot q.2⁻¹ q.1 : ℂ) = discRot q'.2⁻¹ q'.1 :=
      congrArg (fun r : ball (0 : ℂ) 1 × Circle => (r.1 : ℂ)) h
    have h2 : q.2 ^ p = q'.2 ^ p := congrArg Prod.snd h
    refine ⟨q'.2 * q.2⁻¹, ?_, ?_, ?_⟩
    · rw [mul_pow, inv_pow, h2, mul_inv_cancel]
    · rw [inv_mul_cancel_right]
    · have h3 : (q'.1 : ℂ) = (q'.2 : ℂ) * ((q'.2⁻¹ : Circle) : ℂ) * (q'.1 : ℂ) := by
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
      rw [coe_discRot, coe_discRot] at h1
      rw [h3, mul_assoc, ← h1, Circle.coe_mul, mul_assoc]
  · rintro ⟨ξ, hξ, h2, h1⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((q.2⁻¹ : Circle) : ℂ) * (q.1 : ℂ) = ((q'.2⁻¹ : Circle) : ℂ) * (q'.1 : ℂ)
      rw [h1, h2, mul_inv_rev, Circle.coe_mul, mul_assoc, ← mul_assoc ((ξ⁻¹ : Circle) : ℂ),
        ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
    · show q.2 ^ p = q'.2 ^ p
      rw [h2, mul_pow, hξ, one_mul]

/-- The points `(z, w)` of the unit sphere of `ℂ²` with `z ≠ 0` and `w ∈ D`, in the coordinates
`(w, z / ‖z‖)` of `complCircleHomeomorph`: they form the set of the points `(w, v)` of the product
of the open unit disc and the circle with `w ∈ D`. -/
noncomputable def pieceHomeomorph (D : Set ℂ) :
    ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
        (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D} ≃ₜ
      ↥{q : ball (0 : ℂ) 1 × Circle | (q.1 : ℂ) ∈ D} where
  toFun a := ⟨complCircleHomeomorph ⟨a.1, a.2.1⟩, a.2.2⟩
  invFun q := ⟨(complCircleHomeomorph.symm q.1).1, (complCircleHomeomorph.symm q.1).2, q.2⟩
  left_inv a := by
    have h := complCircleHomeomorph.symm_apply_apply ⟨a.1, a.2.1⟩
    exact Subtype.ext (congrArg (fun y : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0} => y.1) h)
  right_inv q := Subtype.ext (complCircleHomeomorph.apply_symm_apply q.1)
  continuous_toFun := Continuous.subtype_mk (complCircleHomeomorph.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _)) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (complCircleHomeomorph.symm.continuous.comp continuous_subtype_val)) _

/-- The circle coordinate of a point `(z, w)` of the piece is `z / ‖z‖`. -/
theorem coe_pieceHomeomorph_snd (D : Set ℂ)
    (a : ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
        (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D}) :
    ((pieceHomeomorph D a).1.2 : ℂ) =
      (a.1 : EuclideanSpace ℂ (Fin 2)) 0 / (‖(a.1 : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) :=
  rfl

/-- Let `x`, `y` be points of the unit sphere of `ℂ²`, the first coordinate of `x` being non-zero,
and let `ξ` be a point of the circle. If `y₀ / ‖y₀‖ = ξ x₀ / ‖x₀‖` and `y₁ = ξ x₁`, then
`y₀ = ξ x₀`. -/
theorem coord_zero_eq_mul_of_direction {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hx : (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0) {ξ : Circle}
    (h0 : (y : EuclideanSpace ℂ (Fin 2)) 0 / (‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) =
      (ξ : ℂ) * ((x : EuclideanSpace ℂ (Fin 2)) 0 / (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ)))
    (h1 : (y : EuclideanSpace ℂ (Fin 2)) 1 = (ξ : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    (y : EuclideanSpace ℂ (Fin 2)) 0 = (ξ : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 0 := by
  have hn1 : ‖(y : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
    rw [h1, norm_mul, Circle.norm_coe, one_mul]
  have hn0 : ‖(y : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
    rw [norm_coord_zero_eq_sqrt y, norm_coord_zero_eq_sqrt x, hn1]
  have hxn : ((‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  rw [hn0] at h0
  field_simp at h0
  exact h0

variable {Y : Type*} [TopologicalSpace Y] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Y}
  {ζ : Circle} {p : ℕ}

/-- Quotient of a rotation-invariant open piece `{(z, w) | z ≠ 0, w ∈ D}` of the sphere by the
diagonal rotation of order `p` is homeomorphic to the piece itself. -/
theorem nonempty_homeomorph_image_of_diagonal (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    {D : Set ℂ} (hD : IsOpen D) (hrot : ∀ (a : Circle) (w : ℂ), w ∈ D → (a : ℂ) * w ∈ D) :
    Nonempty (↥(f '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
        (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D}) ≃ₜ
      ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧
        (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D}) := by
  -- the piece is open and saturated, so `f` restricts to a quotient map onto its image
  have hWo : IsOpen {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D} :=
    (isOpen_ne_fun (continuous_coord 0) continuous_const).inter (hD.preimage (continuous_coord 1))
  have hsat : f ⁻¹' (f '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D}) =
      {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D} := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨k, h0, h1⟩ := (hfib x y).mp hxy
      refine ⟨?_, ?_⟩
      · rw [h0]
        exact mul_ne_zero (Circle.coe_ne_zero _) hx.1
      · rw [h1]
        exact hrot _ _ hx.2
    · exact fun hy => ⟨y, hy, rfl⟩
  have hso : IsOpen (f '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D}) := by
    rw [← hf.isOpen_preimage, hsat]
    exact hWo
  let g : ↥{x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D} →
      ↥(f '' {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 ∧ (x : EuclideanSpace ℂ (Fin 2)) 1 ∈ D}) :=
    fun a => ⟨f a.1, mem_image_of_mem f a.2⟩
  have hg : IsQuotientMap g := by
    have h := (hf.restrictPreimage_isOpen hso).comp (Homeomorph.setCongr hsat.symm).isQuotientMap
    exact h
  -- the model map `(w, v) ↦ (v⁻¹ w, v ^ p)` on the points with `w ∈ D` is an open quotient map
  have hMo : IsOpen {q : ball (0 : ℂ) 1 × Circle | (q.1 : ℂ) ∈ D} :=
    hD.preimage (continuous_subtype_val.comp continuous_fst)
  have hmem : ∀ q : ball (0 : ℂ) 1 × Circle, (q.1 : ℂ) ∈ D → ((twistPow p q).1 : ℂ) ∈ D :=
    fun q hq => hrot _ _ hq
  let Ψ : ↥{q : ball (0 : ℂ) 1 × Circle | (q.1 : ℂ) ∈ D} →
      ↥{q : ball (0 : ℂ) 1 × Circle | (q.1 : ℂ) ∈ D} :=
    fun q => ⟨twistPow p q.1, hmem q.1 q.2⟩
  have hΨo : IsOpenMap Ψ :=
    ((isOpenMap_twistPow hp).comp hMo.isOpenMap_subtype_val).subtype_mk _
  have hΨc : Continuous Ψ :=
    ((continuous_twistPow p).comp continuous_subtype_val).subtype_mk _
  have hΨs : Function.Surjective Ψ := by
    rintro ⟨⟨w, c⟩, hq⟩
    obtain ⟨u, hu⟩ := exists_circle_pow_eq hp c
    exact ⟨⟨(discRot u w, u), hrot u _ hq⟩,
      Subtype.ext (Prod.ext (discRot_inv_discRot u w) hu)⟩
  have hΦ : IsQuotientMap (Ψ ∘ pieceHomeomorph D) :=
    (hΨo.isQuotientMap hΨc hΨs).comp (pieceHomeomorph D).isQuotientMap
  -- the two quotient maps have the same fibres
  have key : ∀ a b, g a = g b ↔ (Ψ ∘ pieceHomeomorph D) a = (Ψ ∘ pieceHomeomorph D) b := by
    intro a b
    have e1 : g a = g b ↔ f a.1 = f b.1 := Subtype.ext_iff
    have e2 : (Ψ ∘ pieceHomeomorph D) a = (Ψ ∘ pieceHomeomorph D) b ↔
        twistPow p (pieceHomeomorph D a).1 = twistPow p (pieceHomeomorph D b).1 := Subtype.ext_iff
    rw [e1, e2, hfib, twistPow_eq_iff]
    constructor
    · rintro ⟨k, h0, h1⟩
      refine ⟨ζ ^ k, ?_, Circle.ext ?_, h1⟩
      · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
          one_zpow]
      · rw [Circle.coe_mul, coe_pieceHomeomorph_snd, coe_pieceHomeomorph_snd, h0, norm_mul,
          Circle.norm_coe, one_mul, mul_div_assoc]
    · rintro ⟨ξ, hξ, h2, h1⟩
      obtain ⟨k, rfl⟩ := exists_zpow_eq_of_pow_eq_one hζ hp hξ
      have h2' := congrArg (fun u : Circle => (u : ℂ)) h2
      simp only [Circle.coe_mul] at h2'
      rw [coe_pieceHomeomorph_snd, coe_pieceHomeomorph_snd] at h2'
      exact ⟨k, coord_zero_eq_mul_of_direction a.2.1 h2' h1, h1⟩
  exact ⟨(hg.homeomorphOfKerEq hΦ key).trans (pieceHomeomorph D).symm⟩

end Manifold3.ComplexSphere
