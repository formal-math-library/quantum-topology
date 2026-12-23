/-
Existence of oriented Dehn surgery: the surgered manifold is built by regluing the tubes.
-/
import Canon.Lemmas.Manifold.Regluing
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeBoundary

/-!
# Existence of oriented Dehn surgery

Let `T` be a tube around a link `L` in a Hausdorff 3-manifold `Y` and let `a`, `b`, `c`, `d` be
families of integers with `a i * d i - b i * c i = 1`.  The surgery map `Manifold3.surgeryMap`
changes the angular coordinates of the punctured solid tori of the tube by these matrices: it
sends the point `T i (t, exp (u + θ i))` to `T i (b θ + a t, exp (u + (d θ + c t) i))` and fixes
all other points of `Y`.  It is a bijection of `Y`, smooth on the punctured tubes, which is not
continuous at the link unless the matrices are triangular.

Regluing the complement of the link and the union of the tubes along the surgery map
(`Manifold3.surgeryRegluing`) gives a manifold with the same points as `Y` in which the tubes sit
in a new way: this is the result of the surgery.

## Main results

* `Manifold3.exists_surgery`: for every tube which preserves orientation and all integers with
  `s i * p i - q i * r i = 1` there is a Hausdorff oriented smooth 3-manifold, compact if `Y`
  is, with an open embedding of the complement of the link and parametrized solid tori glued by
  the rule of the surgery with coefficients `p i / q i`.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A change of angular coordinates of determinant one is undone by the change with the inverse
matrix. -/
theorem angleChange_inv_apply {a b c d : ℝ} (h : a * d - b * c = 1) (x : ℝ × ℂ) :
    angleChange d (-b) (-c) a (angleChange a b c d x) = x := by
  rw [angleChange_apply, angleChange_apply]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    linear_combination x.1 * h
  · simp
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    linear_combination x.2.im * h

/-- A change of angular coordinates does not change the real part of the second coordinate. -/
theorem angleChange_snd_re (a b c d : ℝ) (x : ℝ × ℂ) :
    (angleChange a b c d x).2.re = x.2.re := by
  rw [angleChange_apply]
  simp

/-- A change of angular coordinates does not change the distance from the core. -/
theorem norm_expCoord_angleChange (a b c d : ℝ) (x : ℝ × ℂ) :
    ‖(expCoord (angleChange a b c d x)).2‖ = ‖(expCoord x).2‖ := by
  simp only [expCoord, Complex.norm_exp, angleChange_snd_re]

/-- The exponential coordinates are smooth. -/
theorem contDiff_expCoord : ContDiff ℝ ∞ expCoord :=
  contDiff_fst.prodMk ((Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_snd)

/-- The derivative of the exponential coordinates is bijective. -/
theorem bijective_expCoordDeriv (x : ℝ × ℂ) : Bijective (expCoordDeriv x) := by
  have h : ∀ v : ℝ × ℂ, expCoordDeriv x v = (v.1, Complex.exp x.2 * v.2) := fun v => by
    simp [expCoordDeriv]
  constructor
  · intro v w hvw
    rw [h, h] at hvw
    exact Prod.ext (Prod.mk.inj hvw).1
      (mul_left_cancel₀ (Complex.exp_ne_zero _) (Prod.mk.inj hvw).2)
  · intro v
    refine ⟨(v.1, (Complex.exp x.2)⁻¹ * v.2), ?_⟩
    rw [h]
    refine Prod.ext rfl ?_
    simp [Complex.exp_ne_zero]

section Tube

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n}

/-- Two points of the plane of exponential coordinates with the same image in a solid torus of a
tube differ by a period in each of the two angular coordinates. -/
theorem exists_int_of_apply_expCoord_eq (T : Knot.Tube L) {i : Fin n} {x x' : ℝ × ℂ}
    (h : T i (expCoord x) = T i (expCoord x')) :
    ∃ k m : ℤ, x.1 = x'.1 + k * (2 * Real.pi) ∧ x.2 = x'.2 + m * (2 * Real.pi * Complex.I) := by
  obtain ⟨-, h2, k, hk⟩ := T.injective h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  exact ⟨k, m, by linarith, hm⟩

/-- A change of the angular coordinates by an integral matrix is compatible with the
identifications made by a solid torus of a tube. -/
theorem apply_expCoord_angleChange_congr (T : Knot.Tube L) (a b c d : ℤ) {i : Fin n}
    {x x' : ℝ × ℂ} (h : T i (expCoord x) = T i (expCoord x')) :
    T i (expCoord (angleChange a b c d x)) = T i (expCoord (angleChange a b c d x')) := by
  obtain ⟨k, m, h1, h2⟩ := exists_int_of_apply_expCoord_eq T h
  have him : x.2.im = x'.2.im + m * (2 * Real.pi) := by
    rw [h2]
    simp
  have hre : x.2.re = x'.2.re := by
    rw [h2]
    simp
  rw [expCoord, expCoord, T.apply_eq_iff]
  refine ⟨rfl, ?_, b * m + a * k, ?_⟩
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨d * m + c * k, ?_⟩
    rw [angleChange_apply, angleChange_apply, hre, him, h1]
    push_cast
    ring
  · rw [angleChange_apply, angleChange_apply, him, h1]
    push_cast
    ring

open Classical in
/-- The surgery map of a tube for the integral matrices with entries `a i`, `b i`, `c i`, `d i`:
it sends the point `T i (t, exp (u + θ i))` of the `i`-th punctured solid torus to the point
`T i (b θ + a t, exp (u + (d θ + c t) i))` and fixes all points which are not of this form. -/
def surgeryMap (T : Knot.Tube L) (a b c d : Fin n → ℤ) (y : Y) : Y :=
  if h : ∃ i x, y = T i (expCoord x) then
    T h.choose (expCoord (angleChange (a h.choose) (b h.choose) (c h.choose) (d h.choose)
      h.choose_spec.choose))
  else y

/-- The surgery map on the points of the punctured solid tori. -/
theorem surgeryMap_apply (T : Knot.Tube L) (a b c d : Fin n → ℤ) (i : Fin n) (x : ℝ × ℂ) :
    surgeryMap T a b c d (T i (expCoord x)) =
      T i (expCoord (angleChange (a i) (b i) (c i) (d i) x)) := by
  have h : ∃ j x', T i (expCoord x) = T j (expCoord x') := ⟨i, x, rfl⟩
  rw [surgeryMap, dif_pos h]
  have h1 := h.choose_spec.choose_spec
  have h2 : i = h.choose := (T.injective h1).1
  have key : ∀ (j : Fin n) (x' : ℝ × ℂ), i = j → T i (expCoord x) = T j (expCoord x') →
      T j (expCoord (angleChange (a j) (b j) (c j) (d j) x')) =
        T i (expCoord (angleChange (a i) (b i) (c i) (d i) x)) := by
    rintro j x' rfl hx
    exact (apply_expCoord_angleChange_congr T (a i) (b i) (c i) (d i) hx).symm
  exact key _ _ h2 h1

/-- The surgery map fixes the points outside the punctured solid tori. -/
theorem surgeryMap_of_forall_ne (T : Knot.Tube L) (a b c d : Fin n → ℤ) {y : Y}
    (h : ∀ i x, y ≠ T i (expCoord x)) : surgeryMap T a b c d y = y := by
  rw [surgeryMap, dif_neg]
  rintro ⟨i, x, hx⟩
  exact h i x hx

/-- The surgery map for matrices of determinant one is undone by the surgery map for the inverse
matrices. -/
theorem surgeryMap_surgeryMap (T : Knot.Tube L) {a b c d : Fin n → ℤ}
    (h : ∀ i, a i * d i - b i * c i = 1) (y : Y) :
    surgeryMap T d (-b) (-c) a (surgeryMap T a b c d y) = y := by
  by_cases hy : ∃ i x, y = T i (expCoord x)
  · obtain ⟨i, x, rfl⟩ := hy
    rw [surgeryMap_apply, surgeryMap_apply]
    have h1 : (a i : ℝ) * d i - b i * c i = 1 := by exact_mod_cast h i
    simp only [Pi.neg_apply, Int.cast_neg]
    rw [angleChange_inv_apply h1]
  · have hy' : ∀ i x, y ≠ T i (expCoord x) := fun i x hx => hy ⟨i, x, hx⟩
    rw [surgeryMap_of_forall_ne T a b c d hy', surgeryMap_of_forall_ne T _ _ _ _ hy']

/-- The surgery map moves a point of a solid torus of the tube inside this solid torus, at the
same distance from the core. -/
theorem exists_surgeryMap_apply_eq (T : Knot.Tube L) (a b c d : Fin n → ℤ) (i : Fin n) (t : ℝ)
    (w : ℂ) : ∃ t' w', surgeryMap T a b c d (T i (t, w)) = T i (t', w') ∧ ‖w'‖ = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨t, 0, surgeryMap_of_forall_ne T a b c d fun j x hx => ?_, rfl⟩
    exact Complex.exp_ne_zero _ (T.injective hx).2.1.symm
  · obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
    refine ⟨_, _, surgeryMap_apply T a b c d i (t, (u : ℂ) + (θ : ℂ) * Complex.I), ?_⟩
    exact norm_expCoord_angleChange _ _ _ _ _

/-- The composite of a solid torus of a tube with the exponential coordinates is smooth. -/
theorem contMDiff_tube_comp_expCoord (T : Knot.Tube L) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ expCoord) :=
  (T.contMDiff_self i).comp contDiff_expCoord.contMDiff

/-- The composite of a solid torus of a tube with the exponential coordinates has bijective
differential. -/
theorem bijective_mfderiv_tube_comp_expCoord (T : Knot.Tube L) (i : Fin n) (x : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ expCoord) x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord x :=
    (hasFDerivAt_expCoord x).differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (expCoord x) :=
    (T.contMDiff_self i).mdifferentiableAt (by simp)
  rw [mfderiv_comp x h2 h1, mfderiv_eq_fderiv, (hasFDerivAt_expCoord x).fderiv]
  exact (T.mfderiv_self_bijective i (expCoord x)).comp (bijective_expCoordDeriv x)

/-- The surgery map is smooth at the points of the punctured solid tori. -/
theorem contMDiffAt_surgeryMap (T : Knot.Tube L) (a b c d : Fin n → ℤ) (i : Fin n)
    (x : ℝ × ℂ) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (surgeryMap T a b c d) (T i (expCoord x)) := by
  refine Manifold.contMDiffAt_of_comp_eventuallyEq (f := T i ∘ expCoord)
    (f' := (T i ∘ expCoord) ∘ angleChange (a i) (b i) (c i) (d i)) (by simp)
    (contMDiff_tube_comp_expCoord T i x) (bijective_mfderiv_tube_comp_expCoord T i x) ?_
    (Eventually.of_forall fun z => surgeryMap_apply T a b c d i z)
  exact (contMDiff_tube_comp_expCoord T i).contMDiffAt.comp x
    (angleChange (a i) (b i) (c i) (d i) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)).contDiff.contMDiff.contMDiffAt

end Tube

section Orientation

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {L : Knot.Link (𝓡 3) Y n}

/-- The surgery map for matrices of positive determinant preserves, at the points of the
punctured solid tori, every orientation which the tube preserves. -/
theorem preservesAt_surgeryMap (T : Knot.Tube L) {a b c d : Fin n → ℤ}
    {oY : Manifold.Orientation (𝓡 3) Y}
    (hT : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oY (T i))
    (h : ∀ i, 0 < a i * d i - b i * c i) (i : Fin n) (x : ℝ × ℂ) :
    oY.PreservesAt oY (surgeryMap T a b c d) (T i (expCoord x)) := by
  have hdE : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord z := fun z =>
    (hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
  have hdT : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) z := fun z =>
    (T.contMDiff_self i).mdifferentiableAt (by simp)
  have hdA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (angleChange (a i) (b i) (c i) (d i)) x :=
    (angleChange (a i) (b i) (c i) (d i)).differentiableAt.mdifferentiableAt
  have hf : ∀ z, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      oY (T i ∘ expCoord) z := fun z =>
    Manifold.Orientation.PreservesAt.comp (hT i _) (preservesAt_expCoord z) (hdT _) (hdE z)
  have hdet : (0 : ℝ) < a i * d i - b i * c i := by exact_mod_cast h i
  have hf' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      oY ((T i ∘ expCoord) ∘ angleChange (a i) (b i) (c i) (d i)) x :=
    Manifold.Orientation.PreservesAt.comp (hf _) (preservesAt_angleChange hdet x)
      ((hdT _).comp _ (hdE _)) hdA
  have hσf : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      oY (surgeryMap T a b c d ∘ (T i ∘ expCoord)) x := by
    have h1 : surgeryMap T a b c d ∘ (T i ∘ expCoord) =
        (T i ∘ expCoord) ∘ angleChange (a i) (b i) (c i) (d i) :=
      funext fun z => surgeryMap_apply T a b c d i z
    rw [h1]
    exact hf'
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := T i ∘ expCoord) (hf x) hσf
    ((contMDiffAt_surgeryMap T a b c d i x).mdifferentiableAt (by simp)) ((hdT _).comp x (hdE x))

end Orientation

section Regluing

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {L : Knot.Link (𝓡 3) Y n}

/-- The union of the solid tori of a tube, with their collars, as an open subset. -/
def tubeOpens (T : Knot.Tube L) : TopologicalSpace.Opens Y :=
  ⟨⋃ i, range (T i), isOpen_iUnion fun i => (T.isOpenMap i).isOpen_range⟩

omit [T2Space Y] in
/-- A point lies in the union of the solid tori of a tube exactly when it is a value of one of
the parametrizations. -/
theorem mem_tubeOpens (T : Knot.Tube L) {y : Y} : y ∈ tubeOpens T ↔ ∃ i x, T i x = y := by
  change y ∈ ⋃ i, range (T i) ↔ _
  simp

/-- The points of the solid tori of a tube which do not lie on the link are the points with
exponential coordinates. -/
theorem mem_complement_and_mem_tubeOpens_iff (T : Knot.Tube L) {y : Y} :
    y ∈ L.complement ∧ y ∈ tubeOpens T ↔ ∃ i x, y = T i (expCoord x) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, ⟨t, w⟩, rfl⟩ := (mem_tubeOpens T).1 h2
    have hw : w ≠ 0 := by
      rintro rfl
      exact (L.mem_complement _).1 h1 i t (T.core i t).symm
    obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
    exact ⟨i, (t, (u : ℂ) + (θ : ℂ) * Complex.I), rfl⟩
  · rintro ⟨i, x, rfl⟩
    exact ⟨T.mem_complement i _ (Complex.exp_ne_zero _), (mem_tubeOpens T).2 ⟨i, _, rfl⟩⟩

/-- The regluing of the complement of a link and of the solid tori of a tube along the surgery
map with the matrices of determinant one with entries `s i`, `q i`, `r i`, `p i`: the result of
the surgery with coefficients `p i / q i`. -/
def surgeryRegluing (T : Knot.Tube L) (p q r s : Fin n → ℤ)
    (hdet : ∀ i, s i * p i - q i * r i = 1) : Manifold.Regluing Y where
  U := L.complement
  Z := tubeOpens T
  σ := surgeryMap T s q r p
  τ := surgeryMap T p (-q) (-r) s
  cover y := by
    by_cases h : y ∈ L.complement
    · exact Or.inl h
    · right
      rw [L.mem_complement] at h
      simp only [not_forall, not_not] at h
      obtain ⟨i, t, hit⟩ := h
      exact (mem_tubeOpens T).2 ⟨i, (t, 0), (T.core i t).trans hit⟩
  τ_σ y := surgeryMap_surgeryMap T hdet y
  σ_τ y := by
    have h := surgeryMap_surgeryMap T (a := p) (b := -q) (c := -r) (d := s) (fun i => by
      simp only [Pi.neg_apply]
      linear_combination hdet i) y
    rwa [neg_neg, neg_neg] at h
  σ_mem y hU hZ := by
    obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff T).1 ⟨hU, hZ⟩
    rw [surgeryMap_apply]
    exact (mem_complement_and_mem_tubeOpens_iff T).2 ⟨i, _, rfl⟩
  σ_of_notMem y h := surgeryMap_of_forall_ne T _ _ _ _ fun i x hx =>
    h ((mem_complement_and_mem_tubeOpens_iff T).2 ⟨i, x, hx⟩)
  continuousOn_σ := by
    intro y hy
    obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff T).1 hy
    exact (contMDiffAt_surgeryMap T _ _ _ _ i x).continuousAt.continuousWithinAt
  continuousOn_τ := by
    intro y hy
    obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff T).1 hy
    exact (contMDiffAt_surgeryMap T _ _ _ _ i x).continuousAt.continuousWithinAt

variable (T : Knot.Tube L) (p q r s : Fin n → ℤ) (hdet : ∀ i, s i * p i - q i * r i = 1)

/-- The surgery map and its inverse are smooth on the punctured solid tori. -/
theorem isSmooth_surgeryRegluing : (surgeryRegluing T p q r s hdet).IsSmooth (𝓡 3) ∞ := by
  constructor
  · intro y hU hZ
    obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff T).1 ⟨hU, hZ⟩
    exact contMDiffAt_surgeryMap T _ _ _ _ i x
  · intro y hU hZ
    obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff T).1 ⟨hU, hZ⟩
    exact contMDiffAt_surgeryMap T _ _ _ _ i x

/-- The result of the surgery is a smooth manifold. -/
instance [IsManifold (𝓡 3) ∞ Y] : IsManifold (𝓡 3) ∞ (surgeryRegluing T p q r s hdet).Space :=
  Manifold.Regluing.isManifold (isSmooth_surgeryRegluing T p q r s hdet)

/-- The result of the surgery is Hausdorff: a point outside the solid tori and a point of the
link are separated by the complement of the closed tubular neighbourhood and the open one. -/
instance : T2Space (surgeryRegluing T p q r s hdet).Space := by
  refine Manifold.Regluing.t2Space _ ?_
  intro a b _ haZ hbZ hbU
  refine ⟨T.closedTubeᶜ, T.openTube, T.isClosed_closedTube.isOpen_compl, T.isOpen_openTube,
    ?_, ?_, ?_⟩
  · intro ha
    apply haZ
    obtain ⟨i, x, -, rfl⟩ := mem_iUnion.1 ha
    exact (mem_tubeOpens T).2 ⟨i, x, rfl⟩
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := (mem_tubeOpens T).1 hbZ
    have hw : w = 0 := by
      by_contra hw
      exact hbU (T.mem_complement i t hw)
    subst hw
    exact T.apply_mem_openTube_iff.2 (by simp)
  · intro b' hb' _ _
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hb'
    obtain ⟨t', w', h1, h2⟩ := exists_surgeryMap_apply_eq T s q r p i t w
    change surgeryMap T s q r p (T i (t, w)) ∉ T.closedTubeᶜ
    rw [h1, notMem_compl_iff, T.apply_mem_closedTube_iff, h2]
    exact (mem_ball_zero_iff.1 hw).le

/-- The result of a surgery on a compact manifold is compact: it is covered by the exterior of
the link and the closed tubular neighbourhood. -/
instance [CompactSpace Y] : CompactSpace (surgeryRegluing T p q r s hdet).Space := by
  refine Manifold.Regluing.compactSpace _ (K₁ := T.exterior) (K₂ := T.closedTube)
    T.isClosed_exterior.isCompact T.isCompact_closedTube ?_ ?_ ?_
  · intro x hx
    change x ∈ L.complement
    rw [L.mem_complement]
    intro i t hit
    apply hx
    rw [← hit, ← T.core i t, T.apply_mem_openTube_iff]
    simp
  · intro x hx
    obtain ⟨i, y, -, rfl⟩ := mem_iUnion.1 hx
    exact (mem_tubeOpens T).2 ⟨i, y, rfl⟩
  · intro y
    by_cases hy : y ∈ T.exterior
    · exact Or.inl hy
    · right
      have hy' : y ∈ T.openTube := not_not.1 hy
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy'
      obtain ⟨t', w', h1, h2⟩ := exists_surgeryMap_apply_eq T p (-q) (-r) s i t w
      change surgeryMap T p (-q) (-r) s (T i (t, w)) ∈ T.closedTube
      rw [h1, T.apply_mem_closedTube_iff, h2]
      exact (mem_ball_zero_iff.1 hw).le

/-- The `i`-th solid torus of a tube as a map into the union of the solid tori. -/
def tubeMap (i : Fin n) (x : ℝ × ℂ) : tubeOpens T := ⟨T i x, (mem_tubeOpens T).2 ⟨i, x, rfl⟩⟩

omit [T2Space Y] in
/-- Each solid torus of a tube is smooth as a map into the union of the solid tori. -/
theorem contMDiff_tubeMap (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (tubeMap T i) :=
  (IsLocalDiffeomorph.contMDiff_comp_iff_left
    (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) (tubeOpens T))
    ((T.continuous i).subtype_mk _)).1 (T.contMDiff_self i)

/-- **Existence of oriented Dehn surgery.**  Let `T` be a tube around a link in an oriented
Hausdorff 3-manifold `(Y, oY)` which preserves orientation, and let `p`, `q`, `r`, `s` be
integers with `s i * p i - q i * r i = 1`.  The reglued manifold carries an orientation, an
open embedding `e` of the complement of the link and parametrized solid tori `h i`, smooth and
orientation preserving, which cover it and satisfy the gluing rule of the surgery with
coefficients `p i / q i`: the point `T i (q θ + s t, exp (u + (p θ + r t) i))` of the complement
is sent by `e` to `h i (t, exp (u + θ i))`. -/
theorem exists_surgery_data [IsManifold (𝓡 3) ∞ Y] (oY : Manifold.Orientation (𝓡 3) Y)
    (hT : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oY (T i)) :
    ∃ (oM : Manifold.Orientation (𝓡 3) (surgeryRegluing T p q r s hdet).Space)
      (e : L.complement → (surgeryRegluing T p q r s hdet).Space)
      (h : Fin n → ℝ × ℂ → (surgeryRegluing T p q r s hdet).Space),
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
      (∃ oU : Manifold.Orientation (𝓡 3) L.complement,
        oU.Preserves oY Subtype.val ∧ oU.Preserves oM e) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i)) ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
        oM (h i)) ∧
      (Set.range e ∪ ⋃ i, Set.range (h i)) = Set.univ ∧
      ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
        (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
          Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  set D := surgeryRegluing T p q r s hdet with hDdef
  have hD : D.IsSmooth (𝓡 3) ∞ := isSmooth_surgeryRegluing T p q r s hdet
  have hD1 : D.IsSmooth (𝓡 3) 1 :=
    ⟨fun y hU hZ => (hD.1 y hU hZ).of_le (by simp), fun y hU hZ => (hD.2 y hU hZ).of_le (by simp)⟩
  have hσ : ∀ y, y ∈ D.U → y ∈ D.Z → oY.PreservesAt oY D.σ y := by
    intro y hU hZ
    obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff T).1 ⟨hU, hZ⟩
    exact preservesAt_surgeryMap T hT (fun i => by rw [hdet i]; exact one_pos) i x
  obtain ⟨oM, hoU, hoZ⟩ := Manifold.Regluing.exists_orientation hD1 oY hσ
  have hTZ : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (oY.restrictOpens (tubeOpens T)) (tubeMap T i) := by
    intro i x
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'' := oY)
      (oY.restrictOpens_preserves (tubeOpens T) _) (hT i x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((contMDiff_tubeMap T i).mdifferentiableAt (by simp))
  refine ⟨oM, D.inU, fun i => D.inZ ∘ tubeMap T i, D.isOpenEmbedding_inU,
    Manifold.Regluing.contMDiff_inU hD, ⟨oY.restrictOpens L.complement,
      oY.restrictOpens_preserves L.complement, hoU⟩,
    fun i => (Manifold.Regluing.contMDiff_inZ hD).comp (contMDiff_tubeMap T i), ?_, ?_, ?_⟩
  · intro i x
    exact Manifold.Orientation.PreservesAt.comp (hoZ _) (hTZ i x)
      ((Manifold.Regluing.contMDiff_inZ hD).mdifferentiableAt (by simp))
      ((contMDiff_tubeMap T i).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨(a | b), rfl⟩ := D.surjective_proj z
    · exact Or.inl ⟨a, rfl⟩
    · obtain ⟨i, x, hx⟩ := (mem_tubeOpens T).1 b.2
      exact Or.inr (mem_iUnion.2 ⟨i, x, congrArg D.inZ (Subtype.ext hx)⟩)
  · intro i y t u θ hy
    refine congrArg Manifold.Regluing.Space.mk ?_
    change (y : Y) = surgeryMap T s q r p (T i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    have h1 := surgeryMap_apply T s q r p i (t, (u : ℂ) + (θ : ℂ) * Complex.I)
    rw [expCoord_angleChange] at h1
    rw [hy]
    exact h1.symm

end Regluing

end Manifold3
