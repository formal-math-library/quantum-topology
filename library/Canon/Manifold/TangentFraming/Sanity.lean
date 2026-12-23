import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Bordism.Unoriented.Witnesses.KleinBottle
import Canon.Lemmas.Bordism.Higher.CircleFraming
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.SmoothTrivialisation
import Canon.Manifold.Framing.Sanity
import Canon.Manifold.FramingHomotopy.Sanity
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.TangentFraming
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tests for framings of manifolds

* The inverse of a continuous trivialisation by linear isomorphisms is continuous, so a family
  is a framing as soon as the map `(p, v) ↦ (p, F p v)` is continuous; a framing is a
  homeomorphism from `M × ℝⁿ` onto the tangent bundle with these values.
* Examples: the identity trivialisation of `ℝⁿ`; the coordinate vector fields of the flat torus;
  the rotation field of the circle, a closed manifold charted over the half-line; the three
  vector fields `x ↦ x i`, `x j`, `x k` of the 3-sphere of unit quaternions.
* Non-example: a family of isometries of `ℝ²` whose first vector field alone is continuous.
* Non-example: a trivialisation of `ℝ³` that jumps across a plane.  Each of its members is a
  continuous linear isomorphism; the family is not continuous.
* Non-example on a closed manifold: a trivialisation of the flat torus that jumps across two
  parallel subtori.
* A segment `[x, y]`, a manifold with boundary that Mathlib charts by `s ↦ s - x` away from `y`
  and by `s ↦ y - s` at `y`.  Its coordinate vector field is a framing; read in the preferred
  charts it is `1` at the points other than `y` and `-1` at `y`.  The family that reads `1` at
  every point is not a framing, although it is continuous as a map to `ℝ`: it is the coordinate
  field on `[x, y)` and its opposite at `y`.
* A framing, in terms of vector fields: the family is a framing exactly when the `n` vector
  fields `p ↦ F p eᵢ` are continuous sections of the tangent bundle.
* Rescaling a framing by a continuous function without zeros gives a framing, and so does
  composing it with a linear automorphism of `ℝⁿ`: the general linear group, and in it the
  orthogonal group, acts on the framings of a manifold.
* A framing of an oriented manifold for its orientation, `Manifold.IsFraming`, is a framing
  whose members carry the standard orientation of `ℝⁿ` to the orientation of the manifold.
* The framing of a closed framed manifold embedded as a framed bordism is a framing.
* Smooth framings. A smooth isomorphism of vector bundles `M × ℝⁿ ≅ TM` is a framing; on a
  σ-compact Hausdorff smooth manifold every framing is joined to a smooth one by a path of
  framings, and so a framing exists exactly when such a smooth isomorphism does.
* Relative to one framing, the framings are the continuous maps to the linear automorphisms of
  `ℝⁿ`.  A framing orients the manifold, so the Klein bottle has none.
* In dimension one an orientation gives a framing, unique up to homotopy; in dimension zero
  there is exactly one framing.
-/

namespace Manifold

open scoped Manifold ContDiff Topology
open Module

section Continuity

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- The inverse of a continuous trivialisation of the tangent bundle by linear isomorphisms is
continuous: in a local trivialisation of the tangent bundle the family is a continuous family
of invertible matrices, and inversion of matrices is continuous. -/
theorem continuous_symm_of_continuous_trivialisation
    (h : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) :
    Continuous fun x : TangentBundle I M => (x.proj, (F x.proj).symm x.2) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀.proj with he
  have hx₀ : x₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀.proj
  let A : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun p =>
    LinearMap.toContinuousLinearMap ((e.linearMapAt ℝ p).comp (F p).toLinearMap)
  have hA_apply : ∀ p ∈ e.baseSet, ∀ v, A p v = (e ⟨p, F p v⟩).2 := by
    intro p hp v
    show e.linearMapAt ℝ p (F p v) = _
    rw [e.coe_linearMapAt_of_mem hp]
  have hA : ContinuousOn A e.baseSet := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h2 : Continuous fun p : M => (⟨p, F p v⟩ : TangentBundle I M) :=
      h.comp (continuous_id.prodMk continuous_const)
    have h1 : ContinuousOn (fun p : M => (e ⟨p, F p v⟩).2) e.baseSet :=
      continuous_snd.comp_continuousOn
        (e.continuousOn.comp h2.continuousOn fun p hp => e.mem_source.2 hp)
    exact h1.congr fun p hp => hA_apply p hp v
  have hinj : ∀ p ∈ e.baseSet, Function.Injective (A p) := by
    intro p hp v w hvw
    rw [hA_apply p hp, hA_apply p hp] at hvw
    have h3 : e ⟨p, F p v⟩ = e ⟨p, F p w⟩ := by
      refine Prod.ext ?_ hvw
      rw [e.coe_fst (e.mem_source.2 hp), e.coe_fst (e.mem_source.2 hp)]
    have h4 := e.injOn (e.mem_source.2 hp) (e.mem_source.2 hp) h3
    exact (F p).injective (Bundle.TotalSpace.mk_inj.1 h4)
  have hinv : ∀ p ∈ e.baseSet, (A p).IsInvertible := fun p hp =>
    ⟨(LinearEquiv.ofInjectiveEndo (A p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
      (hinj p hp)).toContinuousLinearEquiv, by ext v; rfl⟩
  have hsymm : ∀ x : TangentBundle I M, x.proj ∈ e.baseSet →
      (A x.proj).inverse (e x).2 = (F x.proj).symm x.2 := by
    intro x hx
    rw [(hinv _ hx).inverse_apply_eq, hA_apply _ hx, LinearEquiv.apply_symm_apply]
  have hcont : ContinuousAt
      (fun x : TangentBundle I M => (x.proj, (A x.proj).inverse (e x).2)) x₀ := by
    have hp : ContinuousAt (fun x : TangentBundle I M => x.proj) x₀ :=
      (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) (TangentSpace I)).continuousAt
    have hAp : ContinuousAt (fun x : TangentBundle I M => A x.proj) x₀ :=
      ContinuousAt.comp (f := fun x : TangentBundle I M => x.proj)
        (hA.continuousAt (e.open_baseSet.mem_nhds hx₀)) hp
    have hI : ContinuousAt (fun x : TangentBundle I M => (A x.proj).inverse) x₀ :=
      ContinuousAt.comp (f := fun x : TangentBundle I M => A x.proj)
        (g := ContinuousLinearMap.inverse)
        ((hinv _ hx₀).contDiffAt_map_inverse (n := 0)).continuousAt hAp
    have he2 : ContinuousAt (fun x : TangentBundle I M => (e x).2) x₀ :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hx₀))).snd
    exact hp.prodMk (hI.clm_apply he2)
  refine hcont.congr ?_
  filter_upwards [e.open_source.mem_nhds (e.mem_source.2 hx₀)] with x hx
  rw [hsymm x (e.mem_source.1 hx)]

/-- A family of linear isomorphisms is a framing as soon as the map `(p, v) ↦ (p, F p v)` is
continuous: its inverse is then continuous. -/
theorem isTangentFraming_iff_continuous :
    IsTangentFraming F ↔ Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle I M) :=
  ⟨fun h => h.1, fun h => ⟨h, continuous_symm_of_continuous_trivialisation h⟩⟩

/-- A framing is a homeomorphism from `M × ℝⁿ` onto the tangent bundle of `M` that sends
`(p, v)` to the tangent vector `F p v` at `p`: it commutes with the projections to `M` and is
linear on the fibres, an isomorphism of vector bundles. -/
theorem isTangentFraming_iff_exists_homeomorph :
    IsTangentFraming F ↔ ∃ e : M × EuclideanSpace ℝ (Fin n) ≃ₜ TangentBundle I M,
      ∀ q, e q = ⟨q.1, F q.1 q.2⟩ := by
  refine ⟨fun h => ⟨
    { toFun := fun q => ⟨q.1, F q.1 q.2⟩
      invFun := fun x => (x.proj, (F x.proj).symm x.2)
      left_inv := fun q => Prod.ext rfl ((F q.1).symm_apply_apply q.2)
      right_inv := fun x => by
        cases x
        exact congrArg _ ((F _).apply_symm_apply _)
      continuous_toFun := h.1
      continuous_invFun := h.2 }, fun q => rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  refine isTangentFraming_iff_continuous.2 ?_
  have h : (fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) = e :=
    funext fun q => (he q).symm
  rw [h]
  exact e.continuous

end Continuity

section Examples

/-- Example. The identity trivialisation of `ℝⁿ`, whose vector fields are the constant
coordinate fields, is a framing. -/
theorem isTangentFraming_euclidean_refl (n : ℕ) :
    IsTangentFraming (I := 𝓡 n)
      (fun _ : EuclideanSpace ℝ (Fin n) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :=
  isTangentFraming_iff_continuous.2 (isFraming_euclidean_refl_standard n).1

/-- Example on a compact manifold with several charts. The coordinate vector fields of the flat
torus `ℝᵈ / ℤᵈ` form a framing. -/
theorem isTangentFraming_flatTorus (d : ℕ) :
    IsTangentFraming (I := 𝓡 d)
      (fun _ : FlatTorus d => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) :=
  isTangentFraming_iff_continuous.2 (isFraming_flatTorus d).1

/-- Example on a closed manifold charted over the half-line. The rotation field of the unit
circle is a framing. -/
theorem isTangentFraming_circleTangentFraming :
    IsTangentFraming (I := 𝓡∂ 1) HigherBord.circleTangentFraming :=
  isTangentFraming_iff_continuous.2 HigherBord.continuous_circleTangentFraming

/-- Example on a closed manifold of dimension three. The 3-sphere of unit quaternions has a
framing whose three vector fields are `x ↦ x i`, `x j`, `x k`: seen in `ℝ⁴`, the tangent vector
`F x a` at the point `x = x₀ + x₁ i + x₂ j + x₃ k` is the quaternion product
`x (a₀ i + a₁ j + a₂ k)`. -/
theorem exists_isTangentFraming_sphere_quaternion :
    ∃ F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ (x : EuclideanSpace ℝ (Fin 4))
          (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (a : EuclideanSpace ℝ (Fin 3)),
        mvfderiv (𝓡 3) (Subtype.val :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
            ⟨x, hx⟩ (F ⟨x, hx⟩ a) =
          !₂[-x 1 * a 0 - x 2 * a 1 - x 3 * a 2, x 0 * a 0 - x 3 * a 1 + x 2 * a 2,
            x 3 * a 0 + x 0 * a 1 - x 1 * a 2, -x 2 * a 0 + x 1 * a 1 + x 0 * a 2]) ∧
      IsTangentFraming F := by
  obtain ⟨F, hF, h⟩ := exists_isFraming_sphere_quaternion
  exact ⟨F, hF, isTangentFraming_iff_continuous.2 h.1⟩

/-- Non-example. The trivialisation of `ℝ³` which is the identity on the half-space `x₀ ≤ 0`
and twice the identity elsewhere is not a framing: it is not continuous, although each of its
members is a linear isomorphism, continuous in the vector. -/
theorem not_isTangentFraming_euclidean_ite :
    ¬ IsTangentFraming (I := 𝓡 3)
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        if p 0 ≤ 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero) := by
  intro hc
  replace hc := hc.1
  rw [← continuousOn_univ] at hc
  have hc2 := continuousOn_univ.1 ((continuousOn_tangent_modelSpace_iff (I := 𝓡 3)).1 hc).2
  have hg : Continuous fun t : ℝ =>
      ((if (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 ≤ 0
        then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero)
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    have h1 : Continuous fun t : ℝ =>
        ((t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := by fun_prop
    exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hc2.comp h1)
  have hval : ∀ t : ℝ,
      ((if (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 ≤ 0
        then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero)
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 = if t ≤ 0 then 1 else 2 := by
    intro t
    by_cases ht : t ≤ 0 <;> simp [ht]
  simp only [hval] at hg
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : ℝ) 1 hg
    (show (3 / 2 : ℝ) ∈ Set.Icc _ _ by simp; norm_num)
  by_cases h : t ≤ 0 <;> simp [h] at ht <;> norm_num at ht

/-- Example of a frame that is not orthonormal: twice the coordinate vector fields of `ℝⁿ`. -/
theorem isTangentFraming_euclidean_two_smul (n : ℕ) :
    IsTangentFraming (I := 𝓡 n) (fun _ : EuclideanSpace ℝ (Fin n) =>
      LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) 2 two_ne_zero) :=
  isTangentFraming_iff_continuous.2 ((isTangentFraming_euclidean_refl n).1.comp
    (continuous_fst.prodMk (continuous_snd.const_smul (2 : ℝ))))

/-- Non-example by orthogonal maps. The trivialisation of `ℝ²` which is the identity where
`x₀ ≤ 0` and the reflection in the first axis elsewhere is not a framing.  Its first vector
field is constant; the second changes sign across the line `x₀ = 0`. -/
theorem not_isTangentFraming_euclidean_reflection_ite :
    ¬ IsTangentFraming (I := 𝓡 2)
      (fun p : EuclideanSpace ℝ (Fin 2) =>
        if p 0 ≤ 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
        else (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).reflection.toLinearEquiv) := by
  intro hc
  replace hc := hc.1
  rw [← continuousOn_univ] at hc
  have hc2 := continuousOn_univ.1 ((continuousOn_tangent_modelSpace_iff (I := 𝓡 2)).1 hc).2
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with he₀
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with he₁
  have horth : (ℝ ∙ e₀).reflection e₁ = -e₁ := by
    refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [he₀, he₁, EuclideanSpace.inner_single_left]
  have hg : Continuous fun t : ℝ =>
      ((if (t • e₀) 0 ≤ 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
        else (ℝ ∙ e₀).reflection.toLinearEquiv) e₁) 1 := by
    have h1 : Continuous fun t : ℝ =>
        ((t • e₀, e₁) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := by fun_prop
    exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp (hc2.comp h1)
  have hval : ∀ t : ℝ, ((if (t • e₀) 0 ≤ 0 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
      else (ℝ ∙ e₀).reflection.toLinearEquiv) e₁) 1 = if t ≤ 0 then 1 else -1 := by
    intro t
    by_cases ht : t ≤ 0
    · simp [ht, he₀, he₁]
    · rw [if_neg (by simpa [he₀] using ht), if_neg ht]
      show ((ℝ ∙ e₀).reflection e₁) 1 = -1
      rw [horth, he₁]
      simp
  simp only [hval] at hg
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : ℝ) 0 hg
    (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  by_cases h : t ≤ 0 <;> simp [h] at ht

/-- Non-example on a closed manifold. On the flat torus `ℝᵈ / ℤᵈ`, `d ≥ 1`, take the identity
trivialisation at the points whose first coordinate lies in `[0, 1/2)` modulo `1` and twice
the identity at the other points.  This family is not a framing: it jumps across the two
subtori where the first coordinate is `0` or `1/2`. -/
theorem not_isTangentFraming_flatTorus_ite (d : ℕ) [NeZero d] :
    ¬ IsTangentFraming (I := 𝓡 d)
      (fun p : FlatTorus d =>
        if FlatTorus.lift p 0 < 1 / 2 then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 two_ne_zero) := by
  intro hc
  replace hc := hc.1
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ) with he
  have hg : Continuous fun t : ℝ =>
      ((if FlatTorus.lift (FlatTorus.proj (t • e)) 0 < 1 / 2
        then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 two_ne_zero) e) 0 := by
    have h1 : Continuous fun t : ℝ =>
        ((FlatTorus.proj (t • e), e) : FlatTorus d × EuclideanSpace ℝ (Fin d)) :=
      (FlatTorus.continuous_proj.comp (by fun_prop)).prodMk continuous_const
    exact (EuclideanSpace.proj (0 : Fin d)).continuous.comp
      (FlatTorus.continuous_tangentBundle_snd.comp (hc.comp h1))
  have hlift : ∀ t : ℝ, FlatTorus.lift (FlatTorus.proj (t • e)) 0 = Int.fract t := by
    intro t
    have h1 : FlatTorus.lift (FlatTorus.proj (t • e)) 0 =
        (AddCircle.equivIco (1 : ℝ) 0 (((t • e) 0 : ℝ) : AddCircle (1 : ℝ)) : ℝ) := rfl
    rw [h1, AddCircle.coe_equivIco_mk_apply]
    simp [he]
  have hval : ∀ t : ℝ,
      ((if FlatTorus.lift (FlatTorus.proj (t • e)) 0 < 1 / 2
        then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
        else LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) 2 two_ne_zero) e) 0 =
        if Int.fract t < 1 / 2 then 1 else 2 := by
    intro t
    rw [hlift t]
    by_cases ht : Int.fract t < 1 / 2
    · rw [if_pos ht, if_pos ht]
      simp [he]
    · rw [if_neg ht, if_neg ht]
      simp [he]
  simp only [hval] at hg
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : ℝ) (1 / 2) hg
    (show (3 / 2 : ℝ) ∈ Set.Icc _ _ by
      rw [Int.fract_zero, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
      norm_num)
  have ht' : (if Int.fract t < 1 / 2 then (1 : ℝ) else 2) = 3 / 2 := ht
  by_cases h : Int.fract t < 1 / 2
  · rw [if_pos h] at ht'
    norm_num at ht'
  · rw [if_neg h] at ht'
    norm_num at ht'

end Examples

section Segment

open Set

variable (x y : ℝ) [h : Fact (x < y)]

/-- Example on a manifold with boundary and two charts. The coordinate vector field of the
segment `[x, y]` is a framing.  Mathlib reads the tangent space at a point other than `y` in
the chart `s ↦ s - x` and the tangent space at `y` in the chart `s ↦ y - s`, so in these
coordinates the field is `1` at the points other than `y` and `-1` at `y`. -/
theorem isTangentFraming_Icc_coordinateField :
    IsTangentFraming (I := 𝓡∂ 1)
      (fun z : Icc x y => if (z : ℝ) < y then LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))
        else LinearEquiv.neg ℝ) := by
  refine isTangentFraming_iff_continuous.2 (continuous_iff_continuousAt.2 fun q₀ => ?_)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  by_cases hq₀ : (q₀.1 : ℝ) < y
  · refine continuous_snd.continuousAt.congr ?_
    have hopen : IsOpen {q : Icc x y × EuclideanSpace ℝ (Fin 1) | (q.1 : ℝ) < y} :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds hq₀] with q hq
    have hq' : (q.1 : ℝ) < y := hq
    simp only [hq']
    exact (tangentCoordChange_Icc_of_lt x y hq' hq₀ q.2).symm
  · refine continuous_snd.neg.continuousAt.congr ?_
    have hopen : IsOpen {q : Icc x y × EuclideanSpace ℝ (Fin 1) | x < (q.1 : ℝ)} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    have hmem : q₀ ∈ {q : Icc x y × EuclideanSpace ℝ (Fin 1) | x < (q.1 : ℝ)} :=
      lt_of_lt_of_le h.out (not_lt.1 hq₀)
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have hq' : x < (q.1 : ℝ) := hq
    by_cases hqy : (q.1 : ℝ) < y
    · simp only [hqy]
      exact (tangentCoordChange_Icc_of_lt_of_top x y hqy hq' (not_lt.1 hq₀) q.2).symm
    · simp only [hqy]
      have heq : q.1 = q₀.1 :=
        Subtype.ext (le_antisymm (le_trans q.1.2.2 (not_lt.1 hq₀))
          (le_trans q₀.1.2.2 (not_lt.1 hqy)))
      have h1 : tangentCoordChange (𝓡∂ 1) q.1 q₀.1 q.1 (-q.2) = -q.2 := by
        rw [← heq]
        exact tangentCoordChange_self (mem_extChartAt_source q.1)
      exact h1.symm

/-- Non-example on the segment `[x, y]`. The family whose member at every point is the identity
of `ℝ`, the tangent space being read in the preferred chart at that point, is not a framing,
although it is continuous as a map to `ℝ`: it is the coordinate vector field on `[x, y)` and
its opposite at `y`, where the preferred chart reverses the parameter.  A framing is continuous
for the topology of the tangent bundle, not in the coordinates of the preferred charts. -/
theorem not_isTangentFraming_Icc_refl :
    ¬ IsTangentFraming (I := 𝓡∂ 1)
      (fun _ : Icc x y => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) := by
  intro hc
  replace hc := hc.1
  set top : Icc x y := ⟨y, right_mem_Icc.2 h.out.le⟩ with htop
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he
  have hcat := hc.continuousAt (x := ((top, e) : Icc x y × EuclideanSpace ℝ (Fin 1)))
  rw [FiberBundle.continuousAt_totalSpace] at hcat
  obtain ⟨-, h2⟩ := hcat
  have hpath : Continuous fun t : ℝ =>
      ((projIcc x y h.out.le t, e) : Icc x y × EuclideanSpace ℝ (Fin 1)) :=
    continuous_projIcc.prodMk continuous_const
  have hpy : ((projIcc x y h.out.le y, e) : Icc x y × EuclideanSpace ℝ (Fin 1)) = (top, e) := by
    rw [projIcc_right]
  have h3 := h2.comp_of_eq hpath.continuousAt hpy
  have h4 : ContinuousAt (fun t : ℝ => tangentCoordChange (𝓡∂ 1) (projIcc x y h.out.le t) top
      (projIcc x y h.out.le t) e 0) y :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp h3
  have h5 : Filter.Tendsto (fun t : ℝ => tangentCoordChange (𝓡∂ 1) (projIcc x y h.out.le t) top
      (projIcc x y h.out.le t) e 0) (𝓝[<] y) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h.out] with t ht
    have hz : ((projIcc x y h.out.le t : Icc x y) : ℝ) = t := by
      rw [projIcc_of_mem h.out.le (Ioo_subset_Icc_self ht)]
    rw [tangentCoordChange_Icc_of_lt_of_top x y (by rw [hz]; exact ht.2) (by rw [hz]; exact ht.1)
      le_rfl e]
    simp [he]
  have h6 : Filter.Tendsto (fun t : ℝ => tangentCoordChange (𝓡∂ 1) (projIcc x y h.out.le t) top
      (projIcc x y h.out.le t) e 0) (𝓝[<] y) (𝓝 1) := by
    have h7 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio y))
    rw [projIcc_right] at h7
    rw [tangentCoordChange_self (mem_extChartAt_source _)] at h7
    simpa [he] using h7
  have := tendsto_nhds_unique h5 h6
  norm_num at this

end Segment

section Properties

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- A family of linear isomorphisms is a framing exactly when its `n` vector fields
`p ↦ F p eᵢ` are continuous sections of the tangent bundle. -/
theorem isTangentFraming_iff_continuous_vectorFields :
    IsTangentFraming F ↔ ∀ i : Fin n, Continuous fun p : M =>
      (⟨p, F p (EuclideanSpace.single i (1 : ℝ))⟩ : TangentBundle I M) := by
  refine isTangentFraming_iff_continuous.trans
    ⟨fun h i => ?_, continuous_trivialisation_of_vectorFields⟩
  exact h.comp (continuous_id.prodMk continuous_const)

/-- Rescaling a framing by a continuous function without zeros gives a framing. -/
theorem IsTangentFraming.smul (h : IsTangentFraming F) {c : M → ℝ} (hc : Continuous c)
    (hc0 : ∀ p, c p ≠ 0) :
    IsTangentFraming fun p =>
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) (c p) (hc0 p)).trans (F p) :=
  isTangentFraming_iff_continuous.2
    (h.1.comp (continuous_fst.prodMk ((hc.comp continuous_fst).smul continuous_snd)))

/-- The linear automorphisms of `ℝⁿ`, among them the orthogonal ones, act on the framings of a
manifold: a framing composed with a fixed linear automorphism of `ℝⁿ` is a framing. -/
theorem IsTangentFraming.comp_linearEquiv (h : IsTangentFraming F)
    (g : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsTangentFraming fun p => g.trans (F p) :=
  isTangentFraming_iff_continuous.2
    (h.1.comp (continuous_fst.prodMk
      ((LinearMap.continuous_of_finiteDimensional g.toLinearMap).comp continuous_snd)))

/-- A framing of an oriented manifold for its orientation is a framing. -/
theorem IsFraming.isTangentFraming {o : Orientation I M} (h : IsFraming o F) :
    IsTangentFraming F :=
  isTangentFraming_iff_continuous.2 h.1

/-- The framings of an oriented manifold for its orientation are the framings whose members
carry the standard orientation of `ℝⁿ` to the orientation of the manifold. -/
theorem isFraming_iff_isTangentFraming {o : Orientation I M} :
    IsFraming o F ↔ IsTangentFraming F ∧
      ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (F p)
        ((Orientation.euclidean n).toFun 0) = o.toFun p :=
  and_congr_left' isTangentFraming_iff_continuous.symm

end Properties

section Smooth

open Set Bundle

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- A diffeomorphism of `M × ℝⁿ` onto the tangent bundle over the identity of `M` which is
linear on every fibre, a smooth isomorphism of vector bundles, is a framing. -/
theorem isTangentFraming_of_diffeomorph
    (Φ : (M × EuclideanSpace ℝ (Fin n)) ≃ₘ^∞⟮I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      I.tangent⟯ TangentBundle I M)
    (hΦ : ∀ p v, Φ (p, v) = ⟨p, F p v⟩) : IsTangentFraming F :=
  isTangentFraming_iff_continuous.2 (Φ.continuous.congr fun q => hΦ q.1 q.2)

/-- Next to each vector field of a framing there is a smooth one, as close as one likes in the
coordinates of the framing. -/
theorem IsTangentFraming.exists_contMDiff_vectorField_near [SigmaCompactSpace M] [T2Space M]
    (h : IsTangentFraming F) (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : (p : M) → TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, s p⟩ : TangentBundle I M)) ∧
      ∀ p, ‖(F p).symm (s p) - EuclideanSpace.single i (1 : ℝ)‖ < ε := by
  suffices hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (p : M) → TangentSpace I p,
      ContMDiffOn I I.tangent ∞ (fun p => (⟨p, s p⟩ : TangentBundle I M)) U ∧
      ∀ p ∈ U, s p ∈ (F p).symm.toLinearMap ⁻¹'
        Metric.ball (EuclideanSpace.single i (1 : ℝ)) ε by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
      (F_fiber := EuclideanSpace ℝ (Fin n)) (TangentSpace I (M := M)) _
      (fun p => (convex_ball _ _).linear_preimage _) hloc
    exact ⟨s, s.contMDiff, fun p => mem_ball_iff_norm.1 (hs p)⟩
  intro x₀
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀ with he
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : EuclideanSpace ℝ (Fin n),
      w₀ = (e ⟨x₀, F x₀ (EuclideanSpace.single i (1 : ℝ))⟩).2 := ⟨_, rfl⟩
  have hsm : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, e.symm y w₀⟩ : TangentBundle I M)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    have hc : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun _ : M => w₀) e.baseSet :=
      contMDiffOn_const
    exact hc.congr fun y hy => congrArg Prod.snd (e.apply_mk_symm hy w₀)
  have hcont : ContinuousAt (fun y => (F y).symm (e.symm y w₀)) x₀ :=
    ((continuous_snd.comp h.2).comp_continuousOn hsm.continuousOn).continuousAt
      (e.open_baseSet.mem_nhds hmem)
  have hval : (F x₀).symm (e.symm x₀ w₀) = EuclideanSpace.single i (1 : ℝ) := by
    rw [hw₀, e.symm_apply_apply_mk hmem, LinearEquiv.symm_apply_apply]
  have hball : Metric.ball (EuclideanSpace.single i (1 : ℝ)) ε ∈
      𝓝 ((F x₀).symm (e.symm x₀ w₀)) := by
    rw [hval]
    exact Metric.ball_mem_nhds _ hε
  exact ⟨e.baseSet ∩ (fun y => (F y).symm (e.symm y w₀)) ⁻¹'
      Metric.ball (EuclideanSpace.single i (1 : ℝ)) ε,
    Filter.inter_mem (e.open_baseSet.mem_nhds hmem) (hcont.preimage_mem_nhds hball),
    fun y => e.symm y w₀, hsm.mono inter_subset_left, fun y hy => hy.2⟩

/-- On a σ-compact Hausdorff smooth manifold every framing is joined by a continuous path of
framings to a smooth one. -/
theorem IsTangentFraming.exists_contMDiff_homotopic [SigmaCompactSpace M] [T2Space M]
    (h : IsTangentFraming F) :
    ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) ∧
      (∀ t, IsTangentFraming (G t)) ∧ G 0 = F ∧
      ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
        fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, G 1 q.1 q.2⟩ : TangentBundle I M) := by
  choose s hs hnear using fun i : Fin n =>
    h.exists_contMDiff_vectorField_near i (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let K : unitInterval → M → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun t p => (1 - (t : ℝ)) • LinearMap.id + (t : ℝ) • Basis.constr
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ℝ fun i => (F p).symm (s i p)
  have hK : ∀ t p, Function.Injective (K t p) := fun t p =>
    injective_segment_of_norm_sub_single_lt (fun i => hnear i p) t.2
  have hK_apply : ∀ t p v, K t p v =
      (1 - (t : ℝ)) • v + (t : ℝ) • ∑ i, v i • (F p).symm (s i p) := by
    intro t p v
    simp [K, Basis.constr_apply_fintype]
  let G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p :=
    fun t p => (LinearEquiv.ofInjectiveEndo (K t p) (hK t p)).trans (F p)
  have hcoord : ∀ i, Continuous fun p => (F p).symm (s i p) := fun i =>
    (continuous_snd.comp h.2).comp (hs i).continuous
  have hKc : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
      K q.1.1 q.1.2 q.2 := by
    simp only [hK_apply]
    have ht : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
        (q.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    refine ((continuous_const.sub ht).smul continuous_snd).add (ht.smul ?_)
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((EuclideanSpace.proj i).continuous.comp continuous_snd).smul
      ((hcoord i).comp (continuous_snd.comp continuous_fst))
  have hGc : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle I M) :=
    h.1.comp ((continuous_snd.comp continuous_fst).prodMk hKc)
  refine ⟨G, hGc, fun t => isTangentFraming_iff_continuous.2
    (hGc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)), ?_, ?_⟩
  · funext p
    ext v
    show F p (K 0 p v) = F p v
    simp [hK_apply]
  · refine contMDiff_trivialisation_of_vectorFields fun i => (hs i).congr fun p => ?_
    show (⟨p, F p (K 1 p (EuclideanSpace.single i 1))⟩ : TangentBundle I M) = ⟨p, s i p⟩
    have : K 1 p (EuclideanSpace.single i 1) = (F p).symm (s i p) := by
      rw [hK_apply]
      simp
    rw [this, LinearEquiv.apply_symm_apply]

/-- The source's notion is recovered. A σ-compact Hausdorff smooth manifold has a framing exactly
when its tangent bundle is smoothly isomorphic to the trivial bundle with fibre `ℝⁿ`: when there
is a diffeomorphism of `M × ℝⁿ` onto `TM` over the identity of `M`, linear on every fibre. -/
theorem exists_isTangentFraming_iff_exists_diffeomorph [SigmaCompactSpace M] [T2Space M] :
    (∃ F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p, IsTangentFraming F) ↔
      ∃ (Φ : (M × EuclideanSpace ℝ (Fin n)) ≃ₘ^∞⟮I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
          I.tangent⟯ TangentBundle I M)
        (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p),
        ∀ p v, Φ (p, v) = ⟨p, F p v⟩ := by
  refine ⟨fun ⟨F, hF⟩ => ?_, fun ⟨Φ, F, hΦ⟩ => ⟨F, isTangentFraming_of_diffeomorph Φ hΦ⟩⟩
  obtain ⟨G, -, -, -, h1⟩ := hF.exists_contMDiff_homotopic
  exact ⟨{
    toFun := fun q => ⟨q.1, G 1 q.1 q.2⟩
    invFun := fun x => (x.proj, (G 1 x.proj).symm x.2)
    left_inv := fun q => Prod.ext rfl ((G 1 q.1).symm_apply_apply q.2)
    right_inv := fun x => by
      cases x
      exact congrArg _ ((G 1 _).apply_symm_apply _)
    contMDiff_toFun := h1
    contMDiff_invFun := contMDiff_trivialisation_symm h1 }, G 1, fun p v => rfl⟩

end Smooth

section Orientable

open Set Bundle

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- Relative to a framing, the framings are exactly the continuous maps from the manifold to
the linear automorphisms of `ℝⁿ`. -/
theorem IsTangentFraming.iff_continuous_transition (h : IsTangentFraming F)
    (G : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) :
    IsTangentFraming G ↔
      Continuous fun q : M × EuclideanSpace ℝ (Fin n) => (F q.1).symm (G q.1 q.2) := by
  refine ⟨fun hG => continuous_snd.comp (h.2.comp hG.1),
    fun hG => isTangentFraming_iff_continuous.2 ?_⟩
  refine (h.1.comp (continuous_fst.prodMk hG)).congr fun q => ?_
  show (⟨q.1, F q.1 ((F q.1).symm (G q.1 q.2))⟩ : TangentBundle I M) = _
  rw [LinearEquiv.apply_symm_apply]

/-- A framing orients the manifold, by the images of the standard orientation of `ℝⁿ`. -/
theorem IsTangentFraming.exists_orientation (h : IsTangentFraming F) :
    ∃ o : Orientation I M, IsFraming o F := by
  refine ⟨⟨fun p => _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (F p)
    ((Orientation.euclidean n).toFun 0), fun x₀ => ?_⟩, h.1, fun p => rfl⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀ with he
  have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let F₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := F x₀
  let B : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun p =>
    LinearMap.toContinuousLinearMap
      (F₀.symm.toLinearMap ∘ₗ e.linearMapAt ℝ p ∘ₗ (F p).toLinearMap)
  have hB : ∀ p (hp : p ∈ e.baseSet) v, B p v = F₀.symm (e ⟨p, F p v⟩).2 := by
    intro p hp v
    show F₀.symm (e.linearMapAt ℝ p (F p v)) = _
    rw [e.coe_linearMapAt_of_mem hp]
  have hBc : ContinuousOn B e.baseSet := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h2 : Continuous fun p : M => (⟨p, F p v⟩ : TangentBundle I M) :=
      h.1.comp (continuous_id.prodMk continuous_const)
    have h1 : ContinuousOn (fun p : M => F₀.symm (e ⟨p, F p v⟩).2) e.baseSet :=
      (LinearMap.continuous_of_finiteDimensional F₀.symm.toLinearMap).comp_continuousOn
        (continuous_snd.comp_continuousOn
          (e.continuousOn.comp h2.continuousOn fun p hp => e.mem_source.2 hp))
    exact h1.congr fun p hp => hB p hp v
  have hd : ContinuousAt (fun p => LinearMap.det (B p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))) x₀ :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hBc).continuousAt
      (e.open_baseSet.mem_nhds hmem)
  have hself : ∀ w : TangentSpace I x₀, e.linearEquivAt ℝ x₀ hmem w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source x₀)
  have hd0 : LinearMap.det (B x₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) = 1 := by
    have : (B x₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      show B x₀ v = v
      rw [hB x₀ hmem]
      show F₀.symm (e.linearEquivAt ℝ x₀ hmem (F x₀ v)) = v
      rw [hself]
      exact F₀.symm_apply_apply v
    rw [this, LinearMap.det_id]
  filter_upwards [hd.preimage_mem_nhds (Ioi_mem_nhds (by rw [hd0]; exact one_pos)),
    e.open_baseSet.mem_nhds hmem] with p hp hpe
  refine ⟨e.linearEquivAt ℝ p hpe, fun v => rfl, ?_⟩
  set A := e.linearEquivAt ℝ p hpe
  set C : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((F p).trans A).trans F₀.symm with hC
  have hCdet : 0 < LinearMap.det
      (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    have : (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (B p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
      LinearMap.ext fun v => (hB p hpe v).symm
    rw [this]
    exact hp
  have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) C
      ((Orientation.euclidean n).toFun 0) = (Orientation.euclidean n).toFun 0 :=
    (_root_.Orientation.map_eq_iff_det_pos _ C (Fintype.card_fin _)).2 hCdet
  have key' : ∀ (ι : Type) (f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p)
      (g : TangentSpace I p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (k : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) ι),
      _root_.Orientation.map ι ((f.trans g).trans k.symm) w = w →
        _root_.Orientation.map ι g (_root_.Orientation.map ι f w) =
          _root_.Orientation.map ι k w := by
    intro ι f g k w hw
    rw [Orientation.map_trans_apply, Orientation.map_trans_apply, ← _root_.Orientation.map_symm,
      Equiv.symm_apply_eq] at hw
    exact hw
  exact key' _ (F p) A F₀ _ key

/-- A manifold with a framing is orientable. -/
theorem IsTangentFraming.isOrientableB (h : IsTangentFraming F) : IsOrientableB I M :=
  let ⟨o, _⟩ := h.exists_orientation
  ⟨o⟩

/-- Non-example: the Klein bottle, a closed surface, has no framing at all, since a framing
orients the manifold. -/
theorem not_isTangentFraming_kleinBottle
    (F : (p : KleinBottle) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) p) :
    ¬ IsTangentFraming F := fun h => KleinBottle.not_isOrientable h.isOrientableB

end Orientable

section One

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An orientation of a manifold of dimension one trivialises its tangent bundle: there is a
framing for it, with a smooth vector field positive at every point. -/
theorem Orientation.exists_isFraming_one [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    (o : Orientation I M) :
    ∃ F : (p : M) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace I p,
      IsTangentFraming F ∧ IsFraming o F ∧ ContMDiff I I.tangent ∞
        fun p => (⟨p, F p (EuclideanSpace.single 0 1)⟩ : TangentBundle I M) := by
  obtain ⟨v, hv, hpos⟩ :=
    o.exists_contMDiff_positive_vectorField (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
  choose b hb hbo using hpos
  let F : (p : M) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace I p := fun p =>
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.equiv (b p) (Equiv.refl _)
  have hF : ∀ p, ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map (F p)) = b p := fun p => by
    apply Basis.eq_of_apply_eq
    intro i
    simp [F]
  have hFv : ∀ (p : M) (i : Fin 1), F p (EuclideanSpace.single i (1 : ℝ)) = v p := fun p i => by
    have := congrArg (fun B : Basis (Fin 1) ℝ (TangentSpace I p) => B i) (hF p)
    rw [← hb p, ← Fin.fin_one_eq_zero i]
    simpa using this
  have hc : IsTangentFraming F := isTangentFraming_iff_continuous_vectorFields.2 fun i =>
    hv.continuous.congr fun p => by rw [hFv p i]
  refine ⟨F, hc, ⟨hc.1, fun p => ?_⟩, hv.congr fun p => by rw [hFv p 0]⟩
  rw [orientation_map_euclidean_eq, hF p]
  exact (hbo p).symm

/-- In dimension one the choice of the trivialisation does not matter: two framings with the
same orientation are homotopic. -/
theorem IsFraming.framingHomotopic_one [IsManifold I 1 M] {o : Orientation I M}
    {F F' : (p : M) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace I p}
    (h : IsFraming o F) (h' : IsFraming o F') : FramingHomotopic o F F' := by
  have hB : Continuous fun q : M × EuclideanSpace ℝ (Fin 1) => (F q.1).symm (F' q.1 q.2) :=
    (h.isTangentFraming.iff_continuous_transition F').1 h'.isTangentFraming
  have hscal : ∀ p, ∃ c : ℝ, 0 < c ∧ ∀ v, (F p).symm (F' p v) = c • v := by
    intro p
    set B : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (F' p).trans (F p).symm with hBp
    have hB1 : (B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (B (EuclideanSpace.single 0 (1 : ℝ)) 0) • LinearMap.id := by
      refine (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.ext fun i => ?_
      ext j
      obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      simp
    refine ⟨B (EuclideanSpace.single 0 (1 : ℝ)) 0, ?_,
      fun v => LinearMap.congr_fun hB1 v⟩
    have := h.det_trans_symm_pos h' p
    rw [← hBp, hB1, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin] at this
    simpa using this
  choose c hc0 hc using hscal
  have hcc : Continuous c := by
    have h2 := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (hB.comp (continuous_id.prodMk (continuous_const (y := EuclideanSpace.single 0 (1 : ℝ)))))
    refine h2.congr fun p => ?_
    simp [hc p]
  have hpos : ∀ (t : unitInterval) (p : M), 0 < 1 - (t : ℝ) + (t : ℝ) * c p := fun t p => by
    rcases t.2.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · have := mul_pos h0 (hc0 p); have := t.2.2; linarith
  have key := framingHomotopic_of_family h
    (fun t p => LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1))
      (1 - (t : ℝ) + (t : ℝ) * c p) (hpos t p).ne')
    (by
      have ht : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 1) =>
          (q.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      exact (((continuous_const.sub ht).add (ht.mul (hcc.comp
        (continuous_snd.comp continuous_fst)))).smul continuous_snd))
    (fun t p => by
      have e : ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1))
          (1 - (t : ℝ) + (t : ℝ) * c p) (hpos t p).ne' :) :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
          (1 - (t : ℝ) + (t : ℝ) * c p) • LinearMap.id := by
        ext v
        simp
      rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
      simpa using hpos t p)
  convert key using 1
  · funext p
    ext v
    simp
  · funext p
    refine LinearEquiv.ext fun v => ?_
    simp [← hc p v]

end One

section Zero

/-- The degenerate case. In dimension zero the tangent spaces are zero: a manifold has exactly
one framing. -/
theorem isTangentFraming_zero {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 0)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (F : (p : M) → EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] TangentSpace I p) :
    IsTangentFraming F ∧ ∀ G : (p : M) → EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] TangentSpace I p, G = F := by
  have : ∀ p : M, Subsingleton (TangentSpace I p) := fun p => (F p).symm.injective.subsingleton
  exact ⟨isTangentFraming_iff_continuous_vectorFields.2 fun i => i.elim0,
    fun G => funext fun p => LinearEquiv.ext fun v => Subsingleton.elim _ _⟩

end Zero

section BordismB

open CategoryTheory Opposite HigherBord
open scoped Simplicial

/-- The framing of a closed framed manifold that is embedded as a framed bordism is a
framing. -/
theorem isTangentFraming_of_isClosedFramedManifold {n : ℕ} [NeZero n]
    {K : Fin n → SimplexCategory}
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) : IsTangentFraming F :=
  isTangentFraming_iff_continuous.2 h.2.1

end BordismB

end Manifold
