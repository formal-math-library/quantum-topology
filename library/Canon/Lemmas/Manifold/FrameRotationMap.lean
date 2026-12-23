/-
Turning a plane of the frames of a manifold, as a continuous map of the angle and the frame.
-/
import Canon.Manifold.RotationLoop
import Canon.Lemmas.Manifold.FrameVectorHomotopy

/-!
# The rotation of frames as a continuous map

The rotation loop of a frame turns the plane of two of its vectors.  Here the rotated frame is
shown to depend continuously on the angle and on the frame together, which gives a map from the
circle times the oriented frame bundle to the oriented frame bundle.  It moves loops of frames:
turning every frame of a loop by a fixed angle gives a homotopic loop, and turning the frame at
`z` by the angle of `z` gives the loop with one more full twist.

## Main definitions and results

* `Manifold.OrientedFrameBundle.rotationMap i j h`: the map `(z, p) ↦` the frame `p` with the
  plane of its `i`-th and `j`-th vectors turned by `z`.
* `Manifold.OrientedFrameBundle.rotationMap_exp_pi_snd_left`, `rotationMap_exp_pi_snd_right`,
  `rotationMap_snd_of_ne`: the half turn negates the two vectors of the plane and keeps the
  others.
* `Manifold.OrientedFrameBundle.totalSpace_smul_add_smul_congr`: combinations of equal tangent
  vectors are equal tangent vectors.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The frame `p` with the plane of its `i`-th and `j`-th vectors turned by the point `z` of the
circle, as a continuous map of the pair `(z, p)`. -/
def rotationMap (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    C(Circle × OrientedFrameBundle o, OrientedFrameBundle o) where
  toFun x := rotationLoop x.2 i j h x.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hbase : Continuous fun x : Circle × OrientedFrameBundle o => x.2.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    refine hbase.prodMk (continuous_pi fun k => ?_)
    have hvec : ∀ l, Continuous fun x : Circle × OrientedFrameBundle o =>
        (⟨x.2.1.1, vec x.2 l⟩ : TangentBundle I M) := fun l => by
      have hl : (fun x : Circle × OrientedFrameBundle o =>
          (⟨x.2.1.1, vec x.2 l⟩ : TangentBundle I M)) = fun x => x.2.1.2 l :=
        funext fun x => totalSpaceMk_vec x.2 l
      rw [hl]
      exact (continuous_apply l).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have h1 : Continuous fun x : Circle × OrientedFrameBundle o => ((x.1 : Circle) : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun x : Circle × OrientedFrameBundle o => ((x.1 : Circle) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    change Continuous fun x : Circle × OrientedFrameBundle o =>
      (⟨x.2.1.1, rotatedVec x.2 i j x.1 k⟩ : TangentBundle I M)
    unfold rotatedVec
    split_ifs
    · exact Bundle.continuous_totalSpace_smul_add_smul hbase h1 h2 (hvec i) (hvec j)
    · exact Bundle.continuous_totalSpace_smul_add_smul hbase h2.neg h1 (hvec i) (hvec j)
    · exact hvec k

/-- The rotation map at the angle `z` and the frame `p` is the value at `z` of the rotation loop
of `p`. -/
theorem rotationMap_apply (i j : Fin (finrank ℝ E)) (h : i ≠ j) (z : Circle)
    (p : OrientedFrameBundle o) : rotationMap i j h (z, p) = rotationLoop p i j h z :=
  rfl

/-- Turning by the angle zero does not change the frame. -/
theorem rotationMap_one (i j : Fin (finrank ℝ E)) (h : i ≠ j) (p : OrientedFrameBundle o) :
    rotationMap i j h (1, p) = p :=
  rotationLoop_one p i j h

/-- The entries of a turned frame. -/
theorem rotationMap_snd (i j : Fin (finrank ℝ E)) (h : i ≠ j) (z : Circle)
    (p : OrientedFrameBundle o) (k : Fin (finrank ℝ E)) :
    (rotationMap i j h (z, p)).1.2 k = ⟨p.1.1, rotatedVec p i j z k⟩ :=
  rfl

/-- Turning a plane does not change the entries of the frame outside this plane. -/
theorem rotationMap_snd_of_ne (i j : Fin (finrank ℝ E)) (h : i ≠ j) (z : Circle)
    (p : OrientedFrameBundle o) {k : Fin (finrank ℝ E)} (hki : k ≠ i) (hkj : k ≠ j) :
    (rotationMap i j h (z, p)).1.2 k = p.1.2 k := by
  rw [rotationMap_snd]
  unfold rotatedVec
  rw [if_neg hki, if_neg hkj]
  exact totalSpaceMk_vec p k

/-- The point `exp (π i)` of the circle is `-1`. -/
theorem coe_circle_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The half turn of the plane of the `i`-th and `j`-th vectors negates the `i`-th vector. -/
theorem rotationMap_exp_pi_snd_left (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (p : OrientedFrameBundle o) :
    (rotationMap i j h (Circle.exp Real.pi, p)).1.2 i = ⟨p.1.1, -vec p i⟩ := by
  rw [rotationMap_snd]
  unfold rotatedVec
  rw [if_pos rfl, coe_circle_exp_pi]
  congr 1
  simp

/-- The half turn of the plane of the `i`-th and `j`-th vectors negates the `j`-th vector. -/
theorem rotationMap_exp_pi_snd_right (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (p : OrientedFrameBundle o) :
    (rotationMap i j h (Circle.exp Real.pi, p)).1.2 j = ⟨p.1.1, -vec p j⟩ := by
  rw [rotationMap_snd]
  unfold rotatedVec
  rw [if_neg h.symm, if_pos rfl, coe_circle_exp_pi]
  congr 1
  simp

omit [IsManifold I 1 M] in
/-- Opposite vectors of equal tangent vectors are equal tangent vectors. -/
theorem totalSpace_neg_congr {x x' : M} {v : TangentSpace I x} {v' : TangentSpace I x'}
    (hv : (⟨x, v⟩ : TangentBundle I M) = ⟨x', v'⟩) :
    (⟨x, -v⟩ : TangentBundle I M) = ⟨x', -v'⟩ := by
  obtain rfl : x = x' := congrArg Bundle.TotalSpace.proj hv
  rw [eq_of_heq (Bundle.TotalSpace.mk.inj hv).2]

omit [IsManifold I 1 M] in
/-- Combinations with the same coefficients of two pairs of equal tangent vectors are equal
tangent vectors. -/
theorem totalSpace_smul_add_smul_congr {x x' : M} {v w : TangentSpace I x}
    {v' w' : TangentSpace I x'} (hv : (⟨x, v⟩ : TangentBundle I M) = ⟨x', v'⟩)
    (hw : (⟨x, w⟩ : TangentBundle I M) = ⟨x', w'⟩) (a c : ℝ) :
    (⟨x, a • v + c • w⟩ : TangentBundle I M) = ⟨x', a • v' + c • w'⟩ := by
  obtain rfl : x = x' := congrArg Bundle.TotalSpace.proj hv
  have h1 : v = v' := eq_of_heq (Bundle.TotalSpace.mk.inj hv).2
  have h2 : w = w' := eq_of_heq (Bundle.TotalSpace.mk.inj hw).2
  rw [h1, h2]

end OrientedFrameBundle

end Manifold
