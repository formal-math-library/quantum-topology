/-
The spin structure of a surface immersed in the plane.
-/
import Canon.Lemmas.Manifold.SpinHalfPlane
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The spin structure given by an immersion into the plane

Let `M` be an oriented manifold of dimension two and `f : M → ℝ²` a map of class `C¹` whose
differential is injective at every point.  The differential of `f` carries the first vector of
a frame of `M` to a non-zero vector of the plane, and its direction is a map from the oriented
frame bundle of `M` to the circle.  Along a rotation loop the first vector turns once around,
so the parity of the winding number of this direction is a spin structure of `M`.

## Main definitions and results

* `Manifold.OrientedFrameBundle.immersionDirection o f hf hinj`: the direction of the image of
  the first vector of a frame.
* `Manifold.OrientedFrameBundle.immersionSpin o f hf hinj p₀`: the spin structure.
* `Manifold.OrientedFrameBundle.immersionSpinHom_apply_eq_neg_one`: the value of the underlying
  homomorphism is `-1` on every loop of frames along which the direction takes every value at
  most once.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace OrientedFrameBundle

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The image in the plane of the first vector of the frame `p` under the differential of
`f`. -/
def firstImage (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (p : OrientedFrameBundle o) : EuclideanSpace ℝ (Fin 2) :=
  mvfderiv I f p.1.1 (vec p (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2)))

/-- The vectors of a frame are the vectors of a basis of the tangent space at its base
point. -/
theorem exists_basis_forall_vec_eq {o : Orientation I M} (p : OrientedFrameBundle o) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace I p.1.1),
      ∀ i, vec p i = b i := by
  obtain ⟨b, -, hv⟩ := p.2
  refine ⟨b, fun i => ?_⟩
  change (p.1.2 i).2 = b i
  rw [hv i]

/-- Each entry of a frame is its vector at the base point of the frame. -/
theorem mk_vec {o : Orientation I M} (p : OrientedFrameBundle o)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    (⟨p.1.1, vec p i⟩ : TangentBundle I M) = p.1.2 i := by
  obtain ⟨b, -, hv⟩ := p.2
  change (⟨p.1.1, (p.1.2 i).2⟩ : TangentBundle I M) = p.1.2 i
  rw [hv i]

/-- The image of the first vector of a frame under the differential of a map of class `C¹`
depends continuously on the frame. -/
theorem continuous_firstImage (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f) : Continuous (firstImage o f) := by
  have h1 : Continuous fun p : OrientedFrameBundle o =>
      p.1.2 (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2)) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
  have h2 : Continuous fun p : OrientedFrameBundle o =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (tangentMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f
          (p.1.2 (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2))))).2 :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph _).continuous.comp
      ((hf.continuous_tangentMap le_rfl).comp h1))
  refine h2.congr fun p => ?_
  rw [← mk_vec p]
  rfl

/-- The image of the first vector of a frame under an injective differential is not zero. -/
theorem firstImage_ne_zero (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (p : OrientedFrameBundle o) :
    firstImage o f p ≠ 0 := by
  obtain ⟨b, hv⟩ := exists_basis_forall_vec_eq p
  unfold firstImage
  rw [hv]
  exact (map_ne_zero_iff _ (hinj p.1.1)).2 (b.ne_zero _)

/-- The direction of the image of the first vector of a frame under the differential of the
immersion `f`, as a point of the unit circle: the plane is identified with the complex numbers
by `(a, b) ↦ a + b i`. -/
def immersionDirection (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) : C(OrientedFrameBundle o, Circle) :=
  Circle.unitDirection
    ⟨fun p => Complex.orthonormalBasisOneI.repr.symm (firstImage o f p),
      Complex.orthonormalBasisOneI.repr.symm.continuous.comp (continuous_firstImage o f hf)⟩
    (fun p => by
      change Complex.orthonormalBasisOneI.repr.symm (firstImage o f p) ≠ 0
      rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
      exact firstImage_ne_zero o f hinj p)

/-- Two frames have the same direction exactly when the images of their first vectors are
positive multiples of each other. -/
theorem immersionDirection_eq_iff (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (p q : OrientedFrameBundle o) :
    immersionDirection o f hf hinj p = immersionDirection o f hf hinj q ↔
      ∃ c : ℝ, 0 < c ∧ firstImage o f p = c • firstImage o f q := by
  set v : EuclideanSpace ℝ (Fin 2) := firstImage o f p with hv
  set w : EuclideanSpace ℝ (Fin 2) := firstImage o f q with hw
  have hnv : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 (firstImage_ne_zero o f hinj p)
  have hnw : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 (firstImage_ne_zero o f hinj q)
  have hnv' : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnv.ne'
  have hnw' : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnw.ne'
  have key : immersionDirection o f hf hinj p = immersionDirection o f hf hinj q ↔
      (Complex.orthonormalBasisOneI.repr.symm v : ℂ) / ‖v‖ =
        (Complex.orthonormalBasisOneI.repr.symm w : ℂ) / ‖w‖ := by
    rw [← Circle.coe_inj]
    change (Complex.orthonormalBasisOneI.repr.symm v : ℂ) /
        ‖Complex.orthonormalBasisOneI.repr.symm v‖ =
      (Complex.orthonormalBasisOneI.repr.symm w : ℂ) /
        ‖Complex.orthonormalBasisOneI.repr.symm w‖ ↔ _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  rw [key]
  constructor
  · intro h1
    refine ⟨‖v‖ / ‖w‖, div_pos hnv hnw, ?_⟩
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    rw [map_smul]
    rw [div_eq_div_iff hnv' hnw'] at h1
    rw [Complex.real_smul, Complex.ofReal_div]
    field_simp
    linear_combination h1
  · rintro ⟨c, hc, hcv⟩
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    rw [hcv, map_smul, norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul,
      Complex.ofReal_mul]
    field_simp

/-- The image of the first vector of a frame of a rotation loop is the image of the rotated
first vector. -/
theorem firstImage_rotationLoop (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h : i ≠ j)
    (z : Circle) :
    firstImage o f (rotationLoop p i j h z) =
      mvfderiv I f p.1.1
        (rotatedVec p i j z (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2))) := rfl

/-- Along a rotation loop the direction of the image of the first vector under the differential
of an immersion takes every value once. -/
theorem injective_immersionDirection_comp_rotationLoop (o : Orientation I M)
    (f : M → EuclideanSpace ℝ (Fin 2)) (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h : i ≠ j) :
    Function.Injective ((immersionDirection o f hf hinj).comp (rotationLoop p i j h)) := by
  intro z z' hzz
  obtain ⟨c, hc, hcz⟩ := (immersionDirection_eq_iff o f hf hinj _ _).1 hzz
  rw [firstImage_rotationLoop, firstImage_rotationLoop, ← map_smul] at hcz
  have hcz := hinj p.1.1 hcz
  obtain ⟨b, hb⟩ := exists_basis_forall_vec_eq p
  unfold rotatedVec at hcz
  rw [hb i, hb j] at hcz
  have hij : b.repr (b i) j = 0 := by rw [b.repr_self, Finsupp.single_apply, if_neg h]
  have hji : b.repr (b j) i = 0 := by
    rw [b.repr_self, Finsupp.single_apply, if_neg (Ne.symm h)]
  have hii : b.repr (b i) i = 1 := by rw [b.repr_self, Finsupp.single_apply, if_pos rfl]
  have hjj : b.repr (b j) j = 1 := by rw [b.repr_self, Finsupp.single_apply, if_pos rfl]
  have hz : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
  have hz' : Complex.normSq (z' : ℂ) = 1 := Circle.normSq_coe z'
  rw [Complex.normSq_apply] at hz hz'
  have h01 : finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2) = i ∨
      finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2) = j := eq_or_eq_of_ne_plane h
  have key : (z : ℂ).re = c * (z' : ℂ).re ∧ (z : ℂ).im = c * (z' : ℂ).im := by
    rcases h01 with h0 | h0
    · rw [h0, if_pos rfl, if_pos rfl] at hcz
      have e1 := congrArg (fun v => b.repr v i) hcz
      have e2 := congrArg (fun v => b.repr v j) hcz
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hii, hij,
        hji, hjj, mul_one, mul_zero, add_zero, zero_add] at e1 e2
      exact ⟨e1, e2⟩
    · have hne : j ≠ i := Ne.symm h
      rw [h0, if_neg hne, if_pos rfl, if_neg hne, if_pos rfl] at hcz
      have e1 := congrArg (fun v => b.repr v i) hcz
      have e2 := congrArg (fun v => b.repr v j) hcz
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hii, hij,
        hji, hjj, mul_one, mul_zero, add_zero, zero_add] at e1 e2
      exact ⟨e2, by linarith⟩
  have hc1 : c = 1 := by
    have : c ^ 2 = 1 := by
      rw [key.1, key.2] at hz
      nlinarith
    nlinarith
  rw [hc1, one_mul, one_mul] at key
  exact Circle.ext (Complex.ext key.1 key.2)

/-- The homomorphism from the fundamental group of the frame bundle of a surface immersed in the
plane to `{1, -1}` that sends a loop of frames to `-1` to the power of the winding number of the
direction of the image of the first vector. -/
def immersionSpinHom (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (p₀ : OrientedFrameBundle o) :
    FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp
    ((Circle.fundamentalGroupEquiv (immersionDirection o f hf hinj p₀)).toMonoidHom.comp
      (FundamentalGroup.map (immersionDirection o f hf hinj) p₀))

/-- On an element of the fundamental group that represents the loop of frames `γ`, the
homomorphism of an immersion is `-1` to the power of the degree of the direction of the image
of the first vector along `γ`. -/
theorem immersionSpinHom_apply (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) {p₀ : OrientedFrameBundle o}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} {γ : C(Circle, OrientedFrameBundle o)}
    (hg : FundamentalGroup.RepresentsLoop g γ) :
    immersionSpinHom o f hf hinj p₀ g =
      (-1 : ℤˣ) ^ Circle.degree ((immersionDirection o f hf hinj).comp γ) := by
  have h1 := (Circle.representsLoop_iff _ _).1 (hg.map (immersionDirection o f hf hinj))
  change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv (immersionDirection o f hf hinj p₀)
    (FundamentalGroup.map (immersionDirection o f hf hinj) p₀ g)) = _
  rw [h1]
  rfl

/-- The homomorphism of an immersion takes the value `-1` on every element of the fundamental
group that represents a loop of frames along which the direction of the image of the first
vector takes every value at most once. -/
theorem immersionSpinHom_apply_eq_neg_one (o : Orientation I M)
    (f : M → EuclideanSpace ℝ (Fin 2)) (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) {p₀ : OrientedFrameBundle o}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} {γ : C(Circle, OrientedFrameBundle o)}
    (hg : FundamentalGroup.RepresentsLoop g γ)
    (hγ : Function.Injective ((immersionDirection o f hf hinj).comp γ)) :
    immersionSpinHom o f hf hinj p₀ g = -1 := by
  rw [immersionSpinHom_apply o f hf hinj hg]
  rcases Circle.degree_eq_one_or_neg_one_of_injective _ hγ with h3 | h3
  · rw [h3, zpow_one]
  · rw [h3, zpow_neg_one]
    rfl

/-- The parity of the winding number of the image of the first vector is a spin class: along a
rotation loop the first vector turns once around, and so does its image under an injective
linear map. -/
theorem isSpinClass_immersionSpinHom (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (p₀ : OrientedFrameBundle o) :
    IsSpinClass (immersionSpinHom o f hf hinj p₀) :=
  fun p i j h _ hg => immersionSpinHom_apply_eq_neg_one o f hf hinj hg
    (injective_immersionDirection_comp_rotationLoop o f hf hinj p i j h)

/-- The spin structure of the surface `M` given by the immersion `f` into the plane: the parity
of the winding number of the direction of the image of the first vector of a frame. -/
def immersionSpin [ConnectedSpace M] (o : Orientation I M) (f : M → EuclideanSpace ℝ (Fin 2))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (p₀ : OrientedFrameBundle o) :
    SpinStructureB o p₀ :=
  ⟨immersionSpinHom o f hf hinj p₀, isSpinClass_immersionSpinHom o f hf hinj p₀⟩

end OrientedFrameBundle

end Manifold
