/-
The tangent bundle of a Lie group is trivial.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The tangent bundle of a Lie group is trivial

Let `G` be a Lie group of class `C¹`.  Left translation by `g⁻¹` carries the tangent space of `G`
at `g` to the tangent space at `1`, and `(g, w) ↦ (g, d(L_{g⁻¹})_g w)` is a homeomorphism of the
tangent bundle of `G` onto `G × E`, linear on the fibres, where `E` is the model space: a Lie
group is parallelizable.  The two maps are continuous because the derivative of the
multiplication `G × G → G` is a continuous map of tangent bundles.

## Main results

* `LieGroup.continuous_mfderiv_mul_left_inv`, `LieGroup.continuous_mk_mfderiv_mul_left`: the map
  `(g, w) ↦ d(L_{g⁻¹})_g w` on the tangent bundle and the map `(g, v) ↦ (g, d(L_g)_1 v)` into it
  are continuous.
* `LieGroup.exists_trivialization_tangentBundle`: the tangent bundle of a Lie group has a
  trivialization over the whole group that is linear on the fibres, `(g, w) ↦ (g, d(L_{g⁻¹})_g w)`.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

omit [Group G] in
/-- In the trivialization of the tangent bundle at a point `x`, a tangent vector at `x` has
itself as coordinate. -/
theorem trivializationAt_tangentBundle_mk_snd [IsManifold I 1 G] (x : G) (w : E) :
    (trivializationAt E (TangentSpace I) x (⟨x, w⟩ : TangentBundle I G)).2 = w := by
  rw [TangentBundle.trivializationAt_apply]
  exact tangentCoordChange_self (mem_extChartAt_source x)

variable [LieGroup I 1 G]

/-- The derivative of the multiplication `G × G → G`, as a map of tangent bundles, sends the pair
of the zero vector at `a` and a vector `w` at `b` to the image of `w` under the derivative of
left translation by `a`. -/
theorem tangentMap_mul_zero_left (a b : G) (w : TangentSpace I b) :
    tangentMap (I.prod I) I (fun q : G × G ↦ q.1 * q.2)
      ((equivTangentBundleProd I G I G).symm
        ((⟨a, 0⟩ : TangentBundle I G), (⟨b, w⟩ : TangentBundle I G))) =
    (⟨a * b, mfderiv I I (fun x : G ↦ a * x) b w⟩ : TangentBundle I G) := by
  have h := mfderiv_prod_eq_add_apply (I := I) (I' := I) (I'' := I)
    (f := fun q : G × G ↦ q.1 * q.2) (p := (a, b))
    (v := ((equivTangentBundleProd I G I G).symm
      ((⟨a, 0⟩ : TangentBundle I G), (⟨b, w⟩ : TangentBundle I G))).2)
    ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero)
  have h0 : mfderiv I I (fun z : G ↦ z * b) a (0 : TangentSpace I a) = 0 := map_zero _
  exact congrArg (TotalSpace.mk (a * b))
    (h.trans ((congrArg (· + mfderiv I I (fun x : G ↦ a * x) b w) h0).trans (zero_add _)))

/-- Left translation by `a'` undoes left translation by `a` when `a' * a = 1`, and so do their
derivatives. -/
theorem mfderiv_mul_left_mfderiv_mul_left {a a' b c : G} (ha : a' * a = 1) (h : b = a * c)
    (w : E) :
    (mfderiv I I (fun x : G ↦ a' * x) b (mfderiv I I (fun x : G ↦ a * x) c w : E) : E) = w := by
  subst h
  have h1 := mfderiv_comp_apply (I := I) (I' := I) (I'' := I) (g := fun x : G ↦ a' * x)
    (f := fun x : G ↦ a * x) (x := c)
    ((contMDiff_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero) w
  have h2 : ((fun x : G ↦ a' * x) ∘ fun x : G ↦ a * x) = id := funext fun x ↦ by
    show a' * (a * x) = x
    rw [← mul_assoc, ha, one_mul]
  rw [h2, mfderiv_id] at h1
  exact h1.symm

/-- The map `(g, v) ↦ (g, d(L_g)_1 v)` from `G × E` to the tangent bundle of `G`, which spreads a
vector of the Lie algebra to a left-invariant vector field, is continuous. -/
theorem continuous_mk_mfderiv_mul_left :
    Continuous fun q : G × E ↦
      (⟨q.1, mfderiv I I (fun x : G ↦ q.1 * x) 1 q.2⟩ : TangentBundle I G) := by
  have h1 : Continuous (tangentMap (I.prod I) I fun q : G × G ↦ q.1 * q.2) :=
    (contMDiff_mul I 1).continuous_tangentMap le_rfl
  have h2 : Continuous (equivTangentBundleProd I G I G).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have h3 : Continuous fun q : G × E ↦
      ((⟨q.1, 0⟩ : TangentBundle I G), (⟨1, q.2⟩ : TangentBundle I G)) :=
    ((Trivialization.continuous_zeroSection ℝ :
      Continuous (zeroSection E (TangentSpace I : G → Type _))).comp
      continuous_fst).prodMk
      ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I : G → Type _) (1 : G)).comp
        continuous_snd)
  refine (h1.comp (h2.comp h3)).congr fun q ↦ ?_
  exact (tangentMap_mul_zero_left q.1 1 q.2).trans (congrArg (fun h : G ↦
    (⟨h, (mfderiv I I (fun x : G ↦ q.1 * x) 1 q.2 : E)⟩ : TangentBundle I G)) (mul_one q.1))

/-- The map `(g, w) ↦ d(L_{g⁻¹})_g w` from the tangent bundle of `G` to the model space, which
translates a tangent vector at `g` back to the identity, is continuous. -/
theorem continuous_mfderiv_mul_left_inv :
    Continuous fun p : TangentBundle I G ↦
      (mfderiv I I (fun x : G ↦ p.proj⁻¹ * x) p.proj p.2 : E) := by
  have h1 : Continuous (tangentMap (I.prod I) I fun q : G × G ↦ q.1 * q.2) :=
    (contMDiff_mul I 1).continuous_tangentMap le_rfl
  have h2 : Continuous (equivTangentBundleProd I G I G).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have h3 : Continuous fun p : TangentBundle I G ↦ ((⟨p.proj⁻¹, 0⟩ : TangentBundle I G), p) :=
    ((Trivialization.continuous_zeroSection ℝ :
      Continuous (zeroSection E (TangentSpace I : G → Type _))).comp
      ((_root_.contMDiff_inv I 1).continuous.comp
        (FiberBundle.continuous_proj E (TangentSpace I : G → Type _)))).prodMk continuous_id
  have h4 := h1.comp (h2.comp h3)
  have h5 : ∀ p : TangentBundle I G,
      (tangentMap (I.prod I) I (fun q : G × G ↦ q.1 * q.2)
        ((equivTangentBundleProd I G I G).symm ((⟨p.proj⁻¹, 0⟩ : TangentBundle I G), p))) =
      (⟨p.proj⁻¹ * p.proj, mfderiv I I (fun x : G ↦ p.proj⁻¹ * x) p.proj p.2⟩ :
        TangentBundle I G) := fun p ↦ tangentMap_mul_zero_left p.proj⁻¹ p.proj p.2
  have h6 : ∀ (x : G) (_ : x = 1) (u : E),
      (trivializationAt E (TangentSpace I) (1 : G) (⟨x, u⟩ : TangentBundle I G)).2 = u := by
    rintro x rfl u
    exact trivializationAt_tangentBundle_mk_snd 1 u
  have h7 : ∀ p : TangentBundle I G,
      (tangentMap (I.prod I) I (fun q : G × G ↦ q.1 * q.2)
        ((equivTangentBundleProd I G I G).symm ((⟨p.proj⁻¹, 0⟩ : TangentBundle I G), p))) ∈
      (trivializationAt E (TangentSpace I) (1 : G)).source := fun p ↦ by
    rw [h5 p, Trivialization.mem_source]
    show p.proj⁻¹ * p.proj ∈ _
    rw [inv_mul_cancel]
    exact FiberBundle.mem_baseSet_trivializationAt' (1 : G)
  refine (continuous_snd.comp
    ((trivializationAt E (TangentSpace I) (1 : G)).continuousOn.comp_continuous h4 h7)).congr
      fun p ↦ ?_
  exact (congrArg (fun z : TangentBundle I G ↦ (trivializationAt E (TangentSpace I) (1 : G) z).2)
    (h5 p)).trans (h6 _ (inv_mul_cancel p.proj) _)

/-- The tangent bundle of a Lie group is trivial: `(g, w) ↦ (g, d(L_{g⁻¹})_g w)` is a
trivialization over the whole group that is linear on the fibres. -/
theorem exists_trivialization_tangentBundle :
    ∃ e : Trivialization E (π E (TangentSpace I : G → Type _)), e.baseSet = univ ∧
      e.IsLinear ℝ ∧ ∀ p : TangentBundle I G,
        e p = (p.proj, (mfderiv I I (fun x : G ↦ p.proj⁻¹ * x) p.proj p.2 : E)) := by
  let φ : TangentBundle I G ≃ₜ G × E :=
    { toFun := fun p ↦ (p.proj, (mfderiv I I (fun x : G ↦ p.proj⁻¹ * x) p.proj p.2 : E))
      invFun := fun q ↦ ⟨q.1, mfderiv I I (fun x : G ↦ q.1 * x) 1 q.2⟩
      left_inv := fun p ↦ congrArg (fun u : E ↦ (⟨p.proj, u⟩ : TangentBundle I G))
        (mfderiv_mul_left_mfderiv_mul_left (I := I) (mul_inv_cancel p.proj)
          (inv_mul_cancel p.proj).symm p.2)
      right_inv := fun q ↦ Prod.ext rfl
        (mfderiv_mul_left_mfderiv_mul_left (I := I) (inv_mul_cancel q.1) (mul_one q.1).symm q.2)
      continuous_toFun := (FiberBundle.continuous_proj E (TangentSpace I : G → Type _)).prodMk
        continuous_mfderiv_mul_left_inv
      continuous_invFun := continuous_mk_mfderiv_mul_left }
  exact ⟨{ toOpenPartialHomeomorph := φ.toOpenPartialHomeomorph
           baseSet := univ
           open_baseSet := isOpen_univ
           source_eq := rfl
           target_eq := by simp
           proj_toFun := fun _ _ ↦ rfl }, rfl,
    ⟨fun b _ ↦ (mfderiv I I (fun x : G ↦ b⁻¹ * x) b).toLinearMap.isLinear⟩, fun _ ↦ rfl⟩

end LieGroup
