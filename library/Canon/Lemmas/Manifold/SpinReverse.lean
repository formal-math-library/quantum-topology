/-
Reversing the orientation of a manifold with a spin structure.
-/
import Canon.Manifold.SpinBoundary
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Spin structures and the opposite orientation

Negating one vector of a positively oriented frame gives a positively oriented frame for the
opposite orientation, so the oriented frame bundles of a manifold for an orientation and for its
opposite are homeomorphic.  The homeomorphism sends the rotation loops to rotation loops, hence a
spin structure for one orientation gives a spin structure for the other.  If a spin manifold is
the spin boundary of a spin manifold `W`, then with the orientations reversed and the spin
structures carried over it is the spin boundary of `W` again.

## Main definitions and statements

* `Manifold.OrientedFrameBundle.negSingle ho k`: the map of oriented frame bundles that negates
  the `k`-th vector of every frame, for two orientations that are opposite to each other, and
  `Manifold.OrientedFrameBundle.negVec k`, the same map from the frames of `o` to those of `-o`.
* `Manifold.OrientedFrameBundle.exists_negSingle_comp_rotationLoop`: the map sends rotation
  loops to rotation loops.
* `Manifold.SpinStructureB.pullNeg`, `Manifold.SpinStructureB.pushNeg`: a spin structure for one
  orientation carried to the opposite orientation, backwards and forwards along the map.
* `Manifold.SpinStructureB.reverse k σ`: the spin structure for the orientation `o` whose value on
  a loop of frames is the value of the spin structure `σ` for `-o` on the loop of frames with
  `k`-th vector negated.
* `Manifold.SpinStructureB.IsBoundaryOf.pullNeg`,
  `Manifold.SpinStructureB.IsBoundaryOf.exists_reverse`: a spin boundary stays a spin boundary
  when both orientations are reversed.
-/

open scoped Manifold
open Module

noncomputable section

namespace Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Negation in the fibres of a real vector bundle is continuous on the total space. -/
theorem continuous_totalSpace_neg :
    Continuous (fun v : TotalSpace F E => (⟨v.1, -v.2⟩ : TotalSpace F E)) := by
  have h := continuous_totalSpace_smul_add_smul (F := F) (E := E)
    (f := fun v : TotalSpace F E => v.1) (FiberBundle.continuous_proj F E)
    (c₁ := fun _ => (-1 : ℝ)) (c₂ := fun _ => (0 : ℝ)) (v₁ := fun v => v.2) (v₂ := fun v => v.2)
    continuous_const continuous_const continuous_id continuous_id
  refine h.congr fun v => ?_
  simp

end Bundle

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace OrientedFrameBundle

variable {o o' : Orientation I M}

/-- Negating the `k`-th vector of a positively oriented frame gives a positively oriented frame
for an opposite orientation. -/
theorem isOrientedFrame_neg_single (ho : ∀ x, o'.toFun x = -o.toFun x)
    (p : OrientedFrameBundle o) (k : Fin (finrank ℝ E)) :
    IsOrientedFrame o' (p.1.1, fun i =>
      if i = k then (⟨(p.1.2 i).1, -(p.1.2 i).2⟩ : TangentBundle I M) else p.1.2 i) := by
  obtain ⟨b, hb, hv⟩ := p.2
  refine ⟨b.unitsSMul (Function.update 1 k (-1)), ?_, fun i => ?_⟩
  · rw [Basis.orientation_neg_single, hb, ho]
  · change (if i = k then (⟨(p.1.2 i).1, -(p.1.2 i).2⟩ : TangentBundle I M) else p.1.2 i) =
      ⟨p.1.1, b.unitsSMul (Function.update 1 k (-1)) i⟩
    rw [hv i, Basis.unitsSMul_apply]
    by_cases h : i = k
    · subst h
      rw [if_pos rfl, Function.update_self, Units.smul_def, Units.val_neg, Units.val_one,
        neg_smul, one_smul]
    · rw [if_neg h, Function.update_of_ne h, Pi.one_apply, one_smul]

/-- The map of oriented frame bundles that negates the `k`-th vector of every frame, from the
frames of an orientation `o` to the frames of an orientation `o'` opposite to it. -/
def negSingle (ho : ∀ x, o'.toFun x = -o.toFun x) (k : Fin (finrank ℝ E)) :
    C(OrientedFrameBundle o, OrientedFrameBundle o') where
  toFun p := ⟨(p.1.1, fun i =>
    if i = k then (⟨(p.1.2 i).1, -(p.1.2 i).2⟩ : TangentBundle I M) else p.1.2 i),
    isOrientedFrame_neg_single ho p k⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun i => ?_)
    have hi : Continuous fun p : OrientedFrameBundle o => p.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    by_cases h : i = k
    · simp only [if_pos h]
      exact (Bundle.continuous_totalSpace_neg (F := E) (E := (TangentSpace I : M → Type _))).comp hi
    · simp only [if_neg h]
      exact hi

/-- The `i`-th entry of the frame with `k`-th vector negated. -/
theorem negSingle_entry (ho : ∀ x, o'.toFun x = -o.toFun x) (k : Fin (finrank ℝ E))
    (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    (negSingle ho k p).1.2 i =
      if i = k then (⟨(p.1.2 i).1, -(p.1.2 i).2⟩ : TangentBundle I M) else p.1.2 i :=
  rfl

/-- The vectors of the frame with `k`-th vector negated. -/
theorem vec_negSingle (ho : ∀ x, o'.toFun x = -o.toFun x) (k : Fin (finrank ℝ E))
    (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    vec (negSingle ho k p) i = if i = k then -vec p i else vec p i := by
  by_cases h : i = k
  · rw [if_pos h]
    exact congrArg (fun X : TangentBundle I M => (show E from X.2))
      ((negSingle_entry ho k p i).trans (if_pos h))
  · rw [if_neg h]
    exact congrArg (fun X : TangentBundle I M => (show E from X.2))
      ((negSingle_entry ho k p i).trans (if_neg h))

/-- Negating the `k`-th vector twice gives the frame back. -/
theorem negSingle_negSingle (ho : ∀ x, o'.toFun x = -o.toFun x)
    (ho' : ∀ x, o.toFun x = -o'.toFun x) (k : Fin (finrank ℝ E)) (p : OrientedFrameBundle o) :
    negSingle ho' k (negSingle ho k p) = p := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change (negSingle ho' k (negSingle ho k p)).1.2 i = p.1.2 i
  rw [negSingle_entry, negSingle_entry]
  by_cases h : i = k
  · rw [if_pos h, if_pos h]
    change (⟨(p.1.2 i).1, - -(p.1.2 i).2⟩ : TangentBundle I M) = p.1.2 i
    rw [neg_neg]
  · rw [if_neg h, if_neg h]

/-- Negating the `k`-th vector, as a homeomorphism between the oriented frame bundles of two
opposite orientations. -/
def negSingleHomeomorph (ho : ∀ x, o'.toFun x = -o.toFun x) (ho' : ∀ x, o.toFun x = -o'.toFun x)
    (k : Fin (finrank ℝ E)) : OrientedFrameBundle o ≃ₜ OrientedFrameBundle o' where
  toFun := negSingle ho k
  invFun := negSingle ho' k
  left_inv := negSingle_negSingle ho ho' k
  right_inv := negSingle_negSingle ho' ho k
  continuous_toFun := (negSingle ho k).continuous
  continuous_invFun := (negSingle ho' k).continuous

/-- The vectors of a rotated frame. -/
theorem vec_rotationLoop (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (z : Circle) (m : Fin (finrank ℝ E)) :
    vec (rotationLoop p i j h z) m = rotatedVec p i j z m :=
  rfl

/-- Two frames at the same point with the same vectors are equal. -/
theorem ext_vec {p q : OrientedFrameBundle o} (hx : p.1.1 = q.1.1)
    (hv : ∀ m, (show E from vec p m) = (show E from vec q m)) : p = q := by
  apply Subtype.ext
  refine Prod.ext hx (funext fun m => ?_)
  rw [← totalSpaceMk_vec p m, ← totalSpaceMk_vec q m]
  exact Bundle.TotalSpace.ext hx (heq_of_eq (hv m))

/-- The `k`-th vector of the frame with `k`-th vector negated. -/
theorem vec_negSingle_self (ho : ∀ x, o'.toFun x = -o.toFun x) (k : Fin (finrank ℝ E))
    (p : OrientedFrameBundle o) : vec (negSingle ho k p) k = -vec p k :=
  (vec_negSingle ho k p k).trans (if_pos rfl)

/-- The other vectors of the frame with `k`-th vector negated. -/
theorem vec_negSingle_of_ne (ho : ∀ x, o'.toFun x = -o.toFun x) {i k : Fin (finrank ℝ E)}
    (h : i ≠ k) (p : OrientedFrameBundle o) : vec (negSingle ho k p) i = vec p i :=
  (vec_negSingle ho k p i).trans (if_neg h)

/-- The first turned vector of a rotated frame. -/
theorem rotatedVec_left (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (z : Circle) :
    rotatedVec p i j z i = (z : ℂ).re • vec p i + (z : ℂ).im • vec p j :=
  if_pos rfl

/-- The second turned vector of a rotated frame. -/
theorem rotatedVec_right (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)} (h : i ≠ j)
    (z : Circle) : rotatedVec p i j z j = -(z : ℂ).im • vec p i + (z : ℂ).re • vec p j :=
  (if_neg h.symm).trans (if_pos rfl)

/-- The vectors of a rotated frame that are not turned. -/
theorem rotatedVec_of_ne (p : OrientedFrameBundle o) {i j m : Fin (finrank ℝ E)} (hmi : m ≠ i)
    (hmj : m ≠ j) (z : Circle) : rotatedVec p i j z m = vec p m :=
  (if_neg hmi).trans (if_neg hmj)

/-- Negating a vector that is not turned commutes with a rotation loop. -/
theorem negSingle_comp_rotationLoop_of_ne (ho : ∀ x, o'.toFun x = -o.toFun x)
    (p : OrientedFrameBundle o) {i j k : Fin (finrank ℝ E)} (h : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) :
    (negSingle ho k).comp (rotationLoop p i j h) = rotationLoop (negSingle ho k p) i j h := by
  refine ContinuousMap.ext fun z => ext_vec rfl fun m => ?_
  change vec (negSingle ho k (rotationLoop p i j h z)) m =
    rotatedVec (negSingle ho k p) i j z m
  by_cases hmi : m = i
  · subst hmi
    rw [vec_negSingle_of_ne ho hki.symm, vec_rotationLoop, rotatedVec_left, rotatedVec_left,
      vec_negSingle_of_ne ho hki.symm, vec_negSingle_of_ne ho hkj.symm]
    rfl
  by_cases hmj : m = j
  · subst hmj
    rw [vec_negSingle_of_ne ho hkj.symm, vec_rotationLoop, rotatedVec_right _ h,
      rotatedVec_right _ h, vec_negSingle_of_ne ho hki.symm, vec_negSingle_of_ne ho hkj.symm]
    rfl
  rw [rotatedVec_of_ne _ hmi hmj]
  by_cases hmk : m = k
  · subst hmk
    rw [vec_negSingle_self, vec_negSingle_self, vec_rotationLoop, rotatedVec_of_ne _ hmi hmj]
    rfl
  · rw [vec_negSingle_of_ne ho hmk, vec_negSingle_of_ne ho hmk, vec_rotationLoop,
      rotatedVec_of_ne _ hmi hmj]

/-- Negating the first of the two vectors that are turned changes a rotation loop into the
rotation loop with the two indices exchanged. -/
theorem negSingle_comp_rotationLoop_left (ho : ∀ x, o'.toFun x = -o.toFun x)
    (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    (negSingle ho i).comp (rotationLoop p i j h) =
      rotationLoop (negSingle ho i p) j i h.symm := by
  refine ContinuousMap.ext fun z => ext_vec rfl fun m => ?_
  change vec (negSingle ho i (rotationLoop p i j h z)) m =
    rotatedVec (negSingle ho i p) j i z m
  by_cases hmi : m = i
  · subst hmi
    rw [vec_negSingle_self, vec_rotationLoop, rotatedVec_left, rotatedVec_right _ h.symm,
      vec_negSingle_self, vec_negSingle_of_ne ho h.symm]
    have key : ∀ (a b : ℝ) (x y : E), -(a • x + b • y) = -b • y + a • -x := fun a b x y => by
      module
    exact key _ _ _ _
  by_cases hmj : m = j
  · subst hmj
    rw [vec_negSingle_of_ne ho hmi, vec_rotationLoop, rotatedVec_right _ h, rotatedVec_left,
      vec_negSingle_self, vec_negSingle_of_ne ho hmi]
    have key : ∀ (a b : ℝ) (x y : E), -b • x + a • y = a • y + b • -x := fun a b x y => by
      module
    exact key _ _ _ _
  rw [vec_negSingle_of_ne ho hmi, vec_rotationLoop, rotatedVec_of_ne _ hmi hmj,
    rotatedVec_of_ne _ hmj hmi, vec_negSingle_of_ne ho hmi]

/-- Negating the second of the two vectors that are turned changes a rotation loop into the
rotation loop with the two indices exchanged. -/
theorem negSingle_comp_rotationLoop_right (ho : ∀ x, o'.toFun x = -o.toFun x)
    (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    (negSingle ho j).comp (rotationLoop p i j h) =
      rotationLoop (negSingle ho j p) j i h.symm := by
  refine ContinuousMap.ext fun z => ext_vec rfl fun m => ?_
  change vec (negSingle ho j (rotationLoop p i j h z)) m =
    rotatedVec (negSingle ho j p) j i z m
  by_cases hmi : m = i
  · subst hmi
    rw [vec_negSingle_of_ne ho h, vec_rotationLoop, rotatedVec_left, rotatedVec_right _ h.symm,
      vec_negSingle_self, vec_negSingle_of_ne ho h]
    have key : ∀ (a b : ℝ) (x y : E), a • x + b • y = -b • -y + a • x := fun a b x y => by
      module
    exact key _ _ _ _
  by_cases hmj : m = j
  · subst hmj
    rw [vec_negSingle_self, vec_rotationLoop, rotatedVec_right _ h, rotatedVec_left,
      vec_negSingle_self, vec_negSingle_of_ne ho h]
    have key : ∀ (a b : ℝ) (x y : E), -(-b • x + a • y) = a • -y + b • x := fun a b x y => by
      module
    exact key _ _ _ _
  rw [vec_negSingle_of_ne ho hmj, vec_rotationLoop, rotatedVec_of_ne _ hmi hmj,
    rotatedVec_of_ne _ hmj hmi, vec_negSingle_of_ne ho hmj]

/-- The image of a rotation loop under the negation of one vector is a rotation loop of the
image frame. -/
theorem exists_negSingle_comp_rotationLoop (ho : ∀ x, o'.toFun x = -o.toFun x)
    (k : Fin (finrank ℝ E)) (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    ∃ (a b : Fin (finrank ℝ E)) (hab : a ≠ b),
      (negSingle ho k).comp (rotationLoop p i j h) = rotationLoop (negSingle ho k p) a b hab := by
  by_cases hki : k = i
  · subst hki
    exact ⟨j, k, h.symm, negSingle_comp_rotationLoop_left ho p h⟩
  · by_cases hkj : k = j
    · subst hkj
      exact ⟨k, i, h.symm, negSingle_comp_rotationLoop_right ho p h⟩
    · exact ⟨i, j, h, negSingle_comp_rotationLoop_of_ne ho p h hki hkj⟩

/-- A rotation loop of a frame with one vector negated is the image of a rotation loop of the
frame. -/
theorem exists_rotationLoop_negSingle (ho : ∀ x, o'.toFun x = -o.toFun x)
    (k : Fin (finrank ℝ E)) (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)} (h : i ≠ j) :
    ∃ (a b : Fin (finrank ℝ E)) (hab : a ≠ b),
      rotationLoop (negSingle ho k p) i j h = (negSingle ho k).comp (rotationLoop p a b hab) := by
  by_cases hki : k = i
  · subst hki
    exact ⟨j, k, h.symm, (negSingle_comp_rotationLoop_right ho p h.symm).symm⟩
  · by_cases hkj : k = j
    · subst hkj
      exact ⟨k, i, h.symm, (negSingle_comp_rotationLoop_left ho p h.symm).symm⟩
    · exact ⟨i, j, h, (negSingle_comp_rotationLoop_of_ne ho p h hki hkj).symm⟩

end OrientedFrameBundle

namespace SpinStructureB

open OrientedFrameBundle

section Reverse

variable [ConnectedSpace M] {o o' : Orientation I M}

/-- The spin structure for the orientation `o` obtained from a spin structure `σ` for an
opposite orientation `o'` by negating the `k`-th vector of the frames: its value on the class of
a loop of frames is the value of `σ` on the class of the loop of frames with `k`-th vector
negated. -/
def pullNeg (ho : ∀ x, o'.toFun x = -o.toFun x) (k : Fin (finrank ℝ E))
    {p₀ : OrientedFrameBundle o} (σ : SpinStructureB o' (negSingle ho k p₀)) :
    SpinStructureB o p₀ :=
  ⟨σ.1.comp (FundamentalGroup.map (negSingle ho k) p₀), fun p i j h g hg => by
    obtain ⟨a, b, hab, hE⟩ := exists_negSingle_comp_rotationLoop ho k p h
    have h1 := hg.map (negSingle ho k)
    rw [hE] at h1
    exact σ.2 _ a b hab _ h1⟩

/-- The value of the spin structure obtained by negating the `k`-th vector of the frames. -/
theorem pullNeg_apply (ho : ∀ x, o'.toFun x = -o.toFun x) (k : Fin (finrank ℝ E))
    {p₀ : OrientedFrameBundle o} (σ : SpinStructureB o' (negSingle ho k p₀))
    (g : FundamentalGroup (OrientedFrameBundle o) p₀) :
    (pullNeg ho k σ).1 g = σ.1 (FundamentalGroup.map (negSingle ho k) p₀ g) :=
  rfl

/-- The spin structure for an opposite orientation `o'` obtained from a spin structure `τ` for
the orientation `o` by negating the `k`-th vector of the frames: its value on the class of the
image of a loop of frames is the value of `τ` on the class of the loop. -/
def pushNeg (ho : ∀ x, o'.toFun x = -o.toFun x) (ho' : ∀ x, o.toFun x = -o'.toFun x)
    (k : Fin (finrank ℝ E)) {q₀ : OrientedFrameBundle o} (τ : SpinStructureB o q₀) :
    SpinStructureB o' (negSingle ho k q₀) :=
  ⟨τ.1.comp (MulEquiv.ofBijective (FundamentalGroup.map (negSingle ho k) q₀)
      (FundamentalGroup.map_homeomorph_bijective
        (negSingleHomeomorph ho ho' k) q₀)).symm.toMonoidHom,
    fun q i j h g' hg' => by
      obtain ⟨p, rfl⟩ : ∃ p, negSingle ho k p = q :=
        ⟨negSingle ho' k q, negSingle_negSingle ho' ho k q⟩
      obtain ⟨a, b, hab, hE⟩ := exists_rotationLoop_negSingle ho k p h
      rw [hE] at hg'
      obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective
        (negSingleHomeomorph ho ho' k) q₀).2 g'
      have h2 := (FundamentalGroup.representsLoop_map_homeomorph_iff
        (negSingleHomeomorph ho ho' k)).1 hg'
      have h3 : (MulEquiv.ofBijective (FundamentalGroup.map (negSingle ho k) q₀)
          (FundamentalGroup.map_homeomorph_bijective (negSingleHomeomorph ho ho' k) q₀)).symm
          (FundamentalGroup.map (negSingle ho k) q₀ g) = g :=
        MulEquiv.symm_apply_apply _ g
      change τ.1 ((MulEquiv.ofBijective (FundamentalGroup.map (negSingle ho k) q₀)
          (FundamentalGroup.map_homeomorph_bijective (negSingleHomeomorph ho ho' k) q₀)).symm
          (FundamentalGroup.map (negSingle ho k) q₀ g)) = -1
      rw [h3]
      exact τ.2 p a b hab g h2⟩

/-- The value of the spin structure pushed forward by negating the `k`-th vector of the frames,
on the image of a class. -/
theorem pushNeg_apply_map (ho : ∀ x, o'.toFun x = -o.toFun x)
    (ho' : ∀ x, o.toFun x = -o'.toFun x) (k : Fin (finrank ℝ E)) {q₀ : OrientedFrameBundle o}
    (τ : SpinStructureB o q₀) (g : FundamentalGroup (OrientedFrameBundle o) q₀) :
    (pushNeg ho ho' k τ).1 (FundamentalGroup.map (negSingle ho k) q₀ g) = τ.1 g :=
  congrArg τ.1 (MulEquiv.symm_apply_apply (MulEquiv.ofBijective
    (FundamentalGroup.map (negSingle ho k) q₀)
    (FundamentalGroup.map_homeomorph_bijective (negSingleHomeomorph ho ho' k) q₀)) g)

end Reverse

section Boundary

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  [ConnectedSpace M] [ConnectedSpace W]
  {oM oM' : Orientation I M} {oW oW' : Orientation J W}

/-- A spin boundary stays a spin boundary when both orientations are reversed: if `M`, with an
orientation `oM'` and a spin structure `σ`, is the spin boundary of `W`, with an orientation
`oW` and a spin structure `τ`, then `M` with an opposite orientation `oM` is the spin boundary
of `W` with an opposite orientation `oW'`, for the spin structures obtained by negating the
`k`-th vector of the frames of `M` and the corresponding vector of the frames of `W`. -/
theorem IsBoundaryOf.pullNeg (hM : ∀ x, oM'.toFun x = -oM.toFun x)
    (hM' : ∀ x, oM.toFun x = -oM'.toFun x) (hW : ∀ x, oW'.toFun x = -oW.toFun x)
    (hW' : ∀ x, oW.toFun x = -oW'.toFun x) (k : Fin (finrank ℝ E))
    (hd : finrank ℝ E + 1 = finrank ℝ E') {p₀ : OrientedFrameBundle oM}
    {σ : SpinStructureB oM' (negSingle hM k p₀)} {j : M → W}
    {F : C(OrientedFrameBundle oM', OrientedFrameBundle oW)}
    {τ : SpinStructureB oW (F (negSingle hM k p₀))} (h : σ.IsBoundaryOf j F τ) :
    (pullNeg hM k σ).IsBoundaryOf j
      ((negSingle hW (Fin.cast hd k.succ)).comp (F.comp (negSingle hM k)))
      (pushNeg hW hW' (Fin.cast hd k.succ) τ) := by
  obtain ⟨h1, h2, h3, ⟨hd', hF, hex⟩, h5⟩ := h
  have hk0 : Fin.cast hd (0 : Fin (finrank ℝ E + 1)) ≠ Fin.cast hd k.succ := fun h0 =>
    absurd (Fin.cast_injective hd h0) (Fin.succ_ne_zero k).symm
  refine ⟨h1, h2, h3, ⟨hd, fun p => ⟨(hF (negSingle hM k p)).1, ?_, fun i => ?_⟩,
    fun x q hq hout => ?_⟩, fun g => ?_⟩
  · change IsOutwardPointing J (F (negSingle hM k p)).1.1
      (vec (negSingle hW (Fin.cast hd k.succ) (F (negSingle hM k p))) (Fin.cast hd 0))
    rw [vec_negSingle_of_ne hW hk0]
    exact (hF (negSingle hM k p)).2.1
  · change (negSingle hW (Fin.cast hd k.succ) (F (negSingle hM k p))).1.2 (Fin.cast hd i.succ) =
      ⟨j p.1.1, mfderiv I J j p.1.1 (vec p i)⟩
    have hQ := (hF (negSingle hM k p)).2.2 i
    rw [negSingle_entry]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl, hQ, vec_negSingle_self]
      have hneg : -(mfderiv I J j p.1.1 (-vec p i)) = mfderiv I J j p.1.1 (vec p i) := by
        rw [map_neg, neg_neg]
      exact congrArg (fun w : TangentSpace J (j p.1.1) => (⟨j p.1.1, w⟩ : TangentBundle J W)) hneg
    · rw [if_neg fun h0 => hik (Fin.succ_injective _ (Fin.cast_injective hd h0)), hQ,
        vec_negSingle_of_ne hM hik]
      rfl
  · have hout' : IsOutwardPointing J (negSingle hW' (Fin.cast hd k.succ) q).1.1
        (vec (negSingle hW' (Fin.cast hd k.succ) q) (Fin.cast hd' 0)) := by
      change IsOutwardPointing J q.1.1
        (vec (negSingle hW' (Fin.cast hd k.succ) q) (Fin.cast hd 0))
      rw [vec_negSingle_of_ne hW' hk0]
      exact hout
    obtain ⟨p', hp'⟩ := hex x (negSingle hW' (Fin.cast hd k.succ) q) hq hout'
    exact ⟨negSingle hM' k p', hp'⟩
  · rw [pullNeg_apply, h5, FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
    exact (pushNeg_apply_map hW hW' _ τ _).symm

end Boundary

end SpinStructureB

namespace OrientedFrameBundle

variable {o : Orientation I M}

/-- The map from the oriented frame bundle of the orientation `o` to that of the opposite
orientation `-o` that negates the `k`-th vector of every frame. -/
def negVec (k : Fin (finrank ℝ E)) : C(OrientedFrameBundle o, OrientedFrameBundle (-o)) :=
  negSingle (fun _ => rfl) k

/-- Every frame for the opposite orientation is obtained from a frame by negating its `k`-th
vector. -/
theorem negVec_surjective (k : Fin (finrank ℝ E)) :
    Function.Surjective (negVec (o := o) k) := fun q =>
  ⟨negSingle (fun x => (neg_neg (o.toFun x)).symm) k q,
    negSingle_negSingle (fun x => (neg_neg (o.toFun x)).symm) (fun _ => rfl) k q⟩

end OrientedFrameBundle

namespace SpinStructureB

open OrientedFrameBundle

variable [ConnectedSpace M] {o : Orientation I M}

/-- The spin structure for the orientation `o` that corresponds to the spin structure `σ` for
the opposite orientation `-o`: its value on the class of a loop of frames is the value of `σ` on
the class of the loop of frames with `k`-th vector negated. -/
def reverse (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB (-o) (negVec k p₀)) : SpinStructureB o p₀ :=
  pullNeg (fun _ => rfl) k σ

/-- The value of the spin structure that corresponds to `σ` for the opposite orientation. -/
theorem reverse_apply (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB (-o) (negVec k p₀)) (g : FundamentalGroup (OrientedFrameBundle o) p₀) :
    (reverse k σ).1 g = σ.1 (FundamentalGroup.map (negVec k) p₀ g) :=
  rfl

/-- A manifold has a spin structure for the orientation `-o`, at the frame obtained from `p₀` by
negating its `k`-th vector, exactly when it has one for the orientation `o` at `p₀`. -/
theorem nonempty_neg_iff (k : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o) :
    Nonempty (SpinStructureB (-o) (negVec k p₀)) ↔ Nonempty (SpinStructureB o p₀) :=
  ⟨fun ⟨σ⟩ => ⟨reverse k σ⟩, fun ⟨τ⟩ =>
    ⟨pushNeg (fun _ => rfl) (fun x => (neg_neg (o.toFun x)).symm) k τ⟩⟩

section Boundary

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W] [ConnectedSpace W]
  {oW : Orientation J W}

/-- A spin boundary with both orientations reversed: if `M`, with the orientation `-o` and the
spin structure `σ`, is the spin boundary of `W` with the orientation `oW`, then `M`, with the
orientation `o` and the corresponding spin structure, is the spin boundary of `W` with the
orientation `-oW` and some spin structure. -/
theorem IsBoundaryOf.exists_reverse (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle o}
    {σ : SpinStructureB (-o) (negVec k p₀)} {j : M → W}
    {F : C(OrientedFrameBundle (-o), OrientedFrameBundle oW)}
    {τ : SpinStructureB oW (F (negVec k p₀))} (h : σ.IsBoundaryOf j F τ) :
    ∃ (F' : C(OrientedFrameBundle o, OrientedFrameBundle (-oW)))
      (τ' : SpinStructureB (-oW) (F' p₀)), (reverse k σ).IsBoundaryOf j F' τ' :=
  ⟨_, _, IsBoundaryOf.pullNeg (fun _ => rfl) (fun x => (neg_neg (o.toFun x)).symm)
    (fun _ => rfl) (fun x => (neg_neg (oW.toFun x)).symm) k h.2.2.2.1.1 h⟩

end Boundary

end SpinStructureB

end Manifold
