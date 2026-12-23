/-
Regular data of pieces pulled back along diffeomorphisms which carry the ends.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Degree

/-!
# Regular data along a diffeomorphism of pieces

An identification `F : E → M` along the ends whose changes of coordinates of the tori are linear
with integral coefficients pulls a regular datum of `M` back to one of `E`, in the basis of
homology which corresponds.

## Main definitions

* `SeibergWitten.TorsionSide.EndMatching.IsLinear`: linear changes of coordinates.
* `SeibergWitten.TorsionSide.TorusManifold.Data.pullback`: the datum pulled back.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

namespace EndMatching

variable {E M : TorusManifold}

/-- The changes of coordinates of the tori are the linear maps `L`, which keep the coordinate
along the ends and the integral periods. -/
structure IsLinear (F : EndMatching E M)
    (L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : Prop where
  /-- The coordinate along the ends is kept. -/
  two_eq : ∀ i y, L i y 2 = y 2
  /-- Periods go to periods. -/
  exists_period : ∀ i (k : ℤ × ℤ), ∃ k' : ℤ × ℤ,
    L i ![(k.1 : ℝ), k.2, 0] = ![(k'.1 : ℝ), k'.2, 0]
  /-- In exponential coordinates the change is the linear map. -/
  torusMap_exp : ∀ i (y : Fin 3 → ℝ),
    F.torusMap i (torusCover y).1 = (torusCover (L i y)).1

variable {F : EndMatching E M} {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- Coordinates of an end composed with the change are carried to the coordinates. -/
theorem IsLinear.map_endMap_trans (h : F.IsLinear L) (i : Fin M.numEnds)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {y : Fin 3 → ℝ} (hy : 0 ≤ A y 2) :
    F.diffeo (E.endMap (F.ends i) (A.trans (L i)) y) = M.endMap i A y := by
  show F.diffeo (E.torusEnd (F.ends i) (torusCover (L i (A y)))) = M.torusEnd i (torusCover (A y))
  rw [show torusCover (L i (A y)) = (F.torusMap i (torusCover (A y)).1, A y 2) from
    Prod.ext (h.torusMap_exp i (A y)).symm (h.two_eq i (A y))]
  exact F.diffeo_torusEnd i _ _ hy

/-- The outer halves correspond. -/
theorem exists_torusEnd_iff (F : EndMatching E M) (x : E.carrier) :
    (∃ i p, 0 < p.2 ∧ M.torusEnd i p = F.diffeo x) ↔
      ∃ i p, 0 < p.2 ∧ E.torusEnd i p = x := by
  constructor
  · rintro ⟨i, p, hp, hx⟩
    exact ⟨F.ends i, (F.torusMap i p.1, p.2), hp,
      F.diffeo.injective ((F.diffeo_torusEnd i p.1 p.2 (le_of_lt hp)).trans hx)⟩
  · rintro ⟨j, p, hp, rfl⟩
    obtain ⟨i, rfl⟩ := F.ends.surjective j
    refine ⟨i, ((F.torusMap i).symm p.1, p.2), hp, ?_⟩
    rw [← F.diffeo_torusEnd i ((F.torusMap i).symm p.1) p.2 (le_of_lt hp),
      (F.torusMap i).apply_symm_apply]

end EndMatching

namespace TorusManifold

open Cylinder

variable {E M : TorusManifold}

namespace Data

variable {F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier} {n : ℕ} {b : Basis (Fin n) ℤ M.H}
  (d : M.Data b)

/-- The outer part of the datum. -/
theorem contMDiffAt_flatField (k : Fin 3) {y : M.carrier} (hy : 0 < d.exhaustion y) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun z => (⟨z, flatField d.isFrame d.endField k z⟩ : TangentBundle (𝓡 3) M.carrier)) y := by
  have hd := (d.isRotatedFlatRegion.contMDiffOn_direction).contMDiffAt
    (d.isRotatedFlatRegion.isOpen.mem_nhds hy)
  have hc : ∀ l : Fin 3, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞
      (fun z => axisTurn (direction d.isFrame d.endField z) k l) y := fun l => by
    have h0 := contMDiffAt_pi_space.1 hd 0
    have h1 := contMDiffAt_pi_space.1 hd 1
    fin_cases k <;> fin_cases l <;> simp [axisTurn] <;>
      first | exact h0 | exact h1 | exact h1.neg | exact contMDiffAt_const
  exact ContMDiffAt.sum_section fun l _ =>
    (hc l).smul_section (d.isFrame.contMDiffAt isOpen_univ (mem_univ y) l)

variable (F)

/-- The frame pulled back. -/
def pullFrame : Fin 3 → E.Field := fun i => pushField F.symm (d.frame i)

theorem mfderiv_pullFrame (x : E.carrier) (i : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) F x (d.pullFrame F i x) = d.frame i (F x) :=
  mfderiv_pushField_symm _ x

theorem isLocalFrameOn_pullFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (d.pullFrame F) univ :=
  isLocalFrameOn_pushFrame F.symm d.isFrame

/-- The perturbations pulled back. -/
def pullForm (u : E.Field) : E.TwoForm :=
  Manifold.pullback (𝓡 3) (𝓡 3) F (d.form (pushField F u))

theorem pullForm_apply (u : E.Field) (x : E.carrier) (i j : Fin 3) :
    d.pullForm F u x ![d.pullFrame F i x, d.pullFrame F j x] =
      d.form (pushField F u) (F x) ![d.frame i (F x), d.frame j (F x)] := by
  rw [pullForm, pullback_apply]
  refine congrArg (d.form _ (F x)) (funext fun m => ?_)
  fin_cases m <;> exact d.mfderiv_pullFrame F x _

theorem pullForm_pushField_symm (v : M.Field) :
    d.pullForm F (pushField F.symm v) = Manifold.pullback (𝓡 3) (𝓡 3) F (d.form v) := by
  rw [pullForm, pushField_pushField_symm]

/-- Derivatives along the frames correspond. -/
theorem frameDeriv_pullFrame_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M.carrier → V} {x : E.carrier} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (F x))
    (i : Fin 3) : frameDeriv (d.pullFrame F) i (f ∘ F) x = frameDeriv d.frame i f (F x) :=
  frameDeriv_comp_diffeomorph (d.mfderiv_pullFrame F) hf i

/-- The turned fields correspond. -/
theorem mfderiv_flatField_pullFrame (k : Fin 3) (x : E.carrier) :
    mfderiv (𝓡 3) (𝓡 3) F x
        (flatField (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField) k x) =
      flatField d.isFrame d.endField k (F x) := by
  simp only [flatField, map_sum, map_smul,
    direction_pushField_symm (he := d.isFrame) (d.mfderiv_pullFrame F)]
  exact Finset.sum_congr rfl fun l _ => by rw [d.mfderiv_pullFrame F x l]

/-- The outer part of the piece pulled back is flat up to rotation. -/
theorem isRotatedFlatRegion_pullFrame :
    IsRotatedFlatRegion (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField)
      {x | 0 < d.exhaustion (F x)} := by
  have hdir : direction (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField) =
      direction d.isFrame d.endField ∘ F :=
    funext (direction_pushField_symm (d.mfderiv_pullFrame F) _)
  have h := d.isRotatedFlatRegion
  refine ⟨isOpen_lt continuous_const (d.contMDiff_exhaustion.continuous.comp F.continuous),
    ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx i j => ?_⟩
  · rw [hdir]
    exact h.contMDiffOn_direction.comp F.contMDiff.contMDiffOn fun x hx => hx
  · rw [hdir]
    exact h.direction_two _ hx
  · rw [hdir]
    exact h.sum_direction_sq _ hx
  · rw [hdir, d.frameDeriv_pullFrame_comp F ((h.contMDiffOn_direction.contMDiffAt
      (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact h.frameDeriv_direction _ hx
  · have hj := isFrameIdentification_of_diffeomorph (d.mfderiv_pullFrame F)
    have hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) F y).IsInvertible := fun y =>
      hj.isInvertible_mfderiv (mem_univ y)
    have hpull : ∀ k, VectorField.mpullback (𝓡 3) (𝓡 3) F (flatField d.isFrame d.endField k) =
        flatField (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField) k := fun k =>
      funext fun y => by
        rw [VectorField.mpullback_apply, ← d.mfderiv_flatField_pullFrame F k y,
          (hinv y).inverse_apply_self]
    have : IsManifold (𝓡 3) (minSmoothness ℝ 2) E.carrier := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have : IsManifold (𝓡 3) (minSmoothness ℝ 2) M.carrier := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    rw [← hpull i, ← hpull j, ← VectorField.mpullback_mlieBracket
      ((d.contMDiffAt_flatField i hx).mdifferentiableAt (by simp))
      ((d.contMDiffAt_flatField j hx).mdifferentiableAt (by simp)) F.contMDiff.contMDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top),
      VectorField.mpullback_apply, h.mlieBracket_flatField _ hx, map_zero]

variable {F}

/-- An orientation-preserving diffeomorphism pulls the frame back to a positive one. -/
theorem orientation_pullFrame (ho : E.orientation.Preserves M.orientation F) (x : E.carrier) :
    (((d.isLocalFrameOn_pullFrame F).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E.orientation.toFun x :=
  orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin F.symm
    ho.diffeomorph_symm d.isFrame (d.isLocalFrameOn_pullFrame F) d.orientation_eq x

/-- The coordinate fields of the ends pulled back are the turned fields. -/
theorem mfderiv_endMap_pullFrame (G : EndMatching E M)
    {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL : G.IsLinear L) (i : Fin M.numEnds)
    (y : Fin 3 → ℝ) (hy : 0 < y 2) (k : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (E.endMap (G.ends i) ((d.endCoord i).trans (L i))) y
        (Pi.single k 1) =
      flatField (d.isLocalFrameOn_pullFrame G.diffeo) (pushField G.diffeo.symm d.endField) k
        (E.endMap (G.ends i) ((d.endCoord i).trans (L i)) y) := by
  set A := d.endCoord i
  set F := G.diffeo
  have hA : ∀ z, A z 2 = z 2 := d.endCoord_two i
  have hev : E.endMap (G.ends i) (A.trans (L i)) =ᶠ[𝓝 y] F.symm ∘ M.endMap i A := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz
    rw [Function.comp_apply, ← hL.map_endMap_trans i A ((hA z).symm ▸ le_of_lt hz),
      F.symm_apply_apply]
  have hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (M.endMap i A) y := by
    by_contra h
    have h2 := d.mfderiv_endMap i y hy 2
    rw [mfderiv_zero_of_not_mdifferentiableAt h, flatField_two] at h2
    exact (d.isFrame.linearIndependent (mem_univ _)).ne_zero 2 h2.symm
  have hder := hev.mfderiv_eq.trans (mfderiv_comp y (F.symm.mdifferentiable (by simp) _) hΦ)
  set x := E.endMap (G.ends i) (A.trans (L i)) y with hxdef
  have hx : M.endMap i A y = F x := (hL.map_endMap_trans i A ((hA y).symm ▸ le_of_lt hy)).symm
  set S : M.carrier → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun z =>
    mfderiv (𝓡 3) (𝓡 3) F.symm z
  refine (DFunLike.congr_fun hder (Pi.single k (1 : ℝ))).trans ?_
  refine (congrArg (S (M.endMap i A y)) (d.mfderiv_endMap i y hy k)).trans ?_
  refine (congrArg (fun z => S z (flatField d.isFrame d.endField k z)) hx).trans ?_
  exact (congrArg (S (F x)) (d.mfderiv_flatField_pullFrame F k x).symm).trans
    ((isFrameIdentification_of_diffeomorph (d.mfderiv_pullFrame F)).mfderiv_symm_mfderiv
      (mem_univ x) _)

/-- The basis of the first homology which corresponds. -/
theorem basis_coord_classMap (j : E.H ≃+ M.H) (hj : j.toAddMonoidHom = mapH ⟨F, F.continuous⟩)
    (i : Fin n) :
    (((b.map j.symm.toIntLinearEquiv).coord i).toAddMonoidHom.comp E.classMap) =
      ((b.coord i).toAddMonoidHom.comp M.classMap).comp
        (SingularHomology.integralH1.map (⟨F, F.continuous⟩ : C(E.carrier, M.carrier))
          ).toAddMonoidHom :=
  AddMonoidHom.ext fun c => by
    have h := DFunLike.congr_fun hj (E.classMap c)
    rw [mapH_classMap] at h
    show b.coord i (j (E.classMap c)) = b.coord i (M.classMap _)
    exact congrArg (b.coord i) h

variable (ho : E.orientation.Preserves M.orientation F)

/-- Fields of the datum pulled back are carried to fields of the datum. -/
theorem isEndField_pushField {u : E.Field}
    (hu : IsEndField (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField) u) :
    IsEndField d.isFrame d.endField (pushField F u) := by
  have h := isEndField_pushField_symm (F := F.symm) (he' := d.isFrame)
    (mfderiv_symm_of_diffeomorph (d.mfderiv_pullFrame F)) hu
  rwa [show F.symm.symm = F from rfl, pushField_pushField_symm] at h

include ho in
/-- The degrees of the datum pulled back. -/
theorem degree_pullFrame {u : E.Field}
    (hu : IsEndField (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField) u) (i : Fin n) :
    IsTuraevClass.degree E.orientation (d.isLocalFrameOn_pullFrame F) (d.circleMap i ∘ F) u =
      IsTuraevClass.degree M.orientation d.isFrame (d.circleMap i) (pushField F u) := by
  rw [← degree_pushField_symm d (d.mfderiv_pullFrame F) (d.orientation_pullFrame ho)
    (d.isEndField_pushField hu) (d.contMDiff_circleMap i), pushField_symm_pushField]

/-- Monopoles of the datum pulled back are carried to monopoles of the datum. -/
theorem isEndMonopole_pushField {u : E.Field}
    (hu : IsEndField (d.isLocalFrameOn_pullFrame F) (pushField F.symm d.endField) u)
    {f : E.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (h : IsEndMonopole (d.isLocalFrameOn_pullFrame F) u (d.pullForm F u) (d.reference ∘ F) f) :
    IsEndMonopole d.isFrame (pushField F u) (d.form (pushField F u)) d.reference (f ∘ F.symm) := by
  have h' := isEndMonopole_pushField_symm (F := F.symm) (he' := d.isFrame)
    (mfderiv_symm_of_diffeomorph (d.mfderiv_pullFrame F)) ⟨_, hu⟩
    (form_symm_of_diffeomorph (d.pullForm_apply F u))
    (d.contMDiff_reference.comp F.contMDiff) h
  rwa [show (d.reference ∘ F) ∘ F.symm = d.reference from
    funext fun y => congrArg d.reference (F.apply_symm_apply y)] at h'

/-- **The datum pulled back** along an identification of the ends with linear changes of
coordinates. -/
def pullback (G : EndMatching E M) {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hL : G.IsLinear L) : E.Data (b.map G.homologyEquiv.symm.toIntLinearEquiv) where
  frame := d.pullFrame G.diffeo
  isFrame := d.isLocalFrameOn_pullFrame G.diffeo
  orientation_eq := d.orientation_pullFrame G.preserves
  exhaustion := d.exhaustion ∘ G.diffeo
  contMDiff_exhaustion := d.contMDiff_exhaustion.comp G.diffeo.contMDiff
  exhaustion_pos_iff x := (d.exhaustion_pos_iff _).trans (G.exists_torusEnd_iff x)
  exhaustion_torusEnd j p hp := by
    obtain ⟨i, rfl⟩ := G.ends.surjective j
    rw [Function.comp_apply, show p = (G.torusMap i ((G.torusMap i).symm p.1), p.2) from
      Prod.ext ((G.torusMap i).apply_symm_apply p.1).symm rfl,
      G.diffeo_torusEnd i _ _ (le_of_lt hp)]
    exact d.exhaustion_torusEnd i _ hp
  endField := pushField G.diffeo.symm d.endField
  isEndField := isEndField_pushField_symm (d.mfderiv_pullFrame G.diffeo) d.isEndField
  isRotatedFlatRegion := d.isRotatedFlatRegion_pullFrame G.diffeo
  endCoord j := (d.endCoord (G.ends.symm j)).trans (L (G.ends.symm j))
  endCoord_two j y := by
    rw [ContinuousLinearEquiv.trans_apply, hL.two_eq, d.endCoord_two]
  mfderiv_endMap j := by
    obtain ⟨i, rfl⟩ := G.ends.surjective j
    rw [Equiv.symm_apply_apply]
    exact d.mfderiv_endMap_pullFrame G hL i
  dense_periods j := by
    obtain ⟨i, rfl⟩ := G.ends.surjective j
    rw [Equiv.symm_apply_apply]
    refine (d.dense_periods i).mono ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := hL.exists_period i k
    refine ⟨k', congrFun ?_ 1⟩
    show (d.endCoord i).symm ((L i).symm _) = _
    rw [← hk', ContinuousLinearEquiv.symm_apply_apply]
  circleMap i := d.circleMap i ∘ G.diffeo
  contMDiff_circleMap i := (d.contMDiff_circleMap i).comp G.diffeo.contMDiff
  isWindingHom_circleMap i := by
    rw [basis_coord_classMap G.homologyEquiv G.toAddMonoidHom_homologyEquiv i]
    exact (d.isWindingHom_circleMap i).comp_continuousMap ⟨G.diffeo, G.diffeo.continuous⟩
  periods := d.periods
  angularForm_eq x hx i := by
    rw [direction_pushField_symm (he := d.isFrame) (d.mfderiv_pullFrame G.diffeo),
      ← d.angularForm_eq (G.diffeo x) hx i]
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    rw [Manifold.angularForm_apply_frame, Manifold.angularForm_apply_frame,
      d.frameDeriv_pullFrame_comp G.diffeo ((d.contMDiff_circleMap l).mdifferentiableAt (by simp))]
    rfl
  exists_angularForm_eq j l := by
    obtain ⟨i, rfl⟩ := G.ends.surjective j
    rw [Equiv.symm_apply_apply]
    obtain ⟨a, ha2, ha⟩ := d.exists_angularForm_eq i l
    refine ⟨a, ha2, fun y hy k => ?_⟩
    set A := d.endCoord i
    set x := E.endMap (G.ends i) (A.trans (L i)) y
    have hx : M.endMap i A y = G.diffeo x :=
      (hL.map_endMap_trans i A ((d.endCoord_two i y).symm ▸ le_of_lt hy)).symm
    have hk := ha y hy k
    rw [hx] at hk
    rw [SeibergWitten.angularForm_comp_eq_pullback (G.diffeo.mdifferentiable (by simp))
      ((d.contMDiff_circleMap l).mdifferentiable (by simp)), pullback_apply]
    refine Eq.trans (congrArg (angularForm (𝓡 3) (d.circleMap l) (G.diffeo x)) (funext fun _ => ?_)) hk
    exact d.mfderiv_flatField_pullFrame G.diffeo k x
  strength := d.strength
  strength_pos := d.strength_pos
  form := d.pullForm G.diffeo
  form_conjugate p q h := by
    have h' := isConjugate_pushField_symm (F := G.diffeo.symm) (he' := d.isFrame)
      (mfderiv_symm_of_diffeomorph (d.mfderiv_pullFrame G.diffeo)) h
    exact congrArg (Manifold.pullback (𝓡 3) (𝓡 3) G.diffeo) (d.form_conjugate _ _ h')
  form_eq hne u := by
    have hM : M.numEnds ≠ 0 := fun h0 => hne (Fin.equiv_iff_eq.1 ⟨G.ends⟩ ▸ h0)
    rw [pullForm, d.pullForm_pushField_symm G.diffeo, d.form_eq hM]
  isSmoothForm_form u := (d.isSmoothForm_form _).pullback G.diffeo.contMDiff
  integral_form u w hw hc := by
    have hus : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (w ∘ G.diffeo.symm) := hw.comp G.diffeo.symm.contMDiff
    have h2 := d.integral_form (pushField G.diffeo u) _ hus (hc.comp_homeomorph G.diffeo.symm.toHomeomorph)
    have hmp := measurePreserving_of_diffeomorph (d.mfderiv_pullFrame G.diffeo)
    rw [← hmp.integral_comp G.diffeo.toHomeomorph.measurableEmbedding] at h2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d.pullForm_apply, ← d.frameDeriv_pullFrame_comp G.diffeo (hus.mdifferentiableAt (by simp))]
    have hw' : (w ∘ G.diffeo.symm) ∘ G.diffeo = w := funext fun y => congrArg w (G.diffeo.symm_apply_apply y)
    rw [hw']
  chamber h0 u hu := by
    have hM : M.numEnds = 0 := (Fin.equiv_iff_eq.1 ⟨G.ends⟩).trans h0
    have : CompactSpace M.carrier := M.compactSpace_of_numEnds_eq_zero hM
    have : CompactSpace E.carrier := E.compactSpace_of_numEnds_eq_zero h0
    have h := d.chamber hM _ (d.isEndField_pushField hu)
    simp only [d.degree_pullFrame G.preserves hu]
    refine h.trans_eq (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
    rw [SeibergWitten.angularForm_comp_eq_pullback (G.diffeo.mdifferentiable (by simp))
      ((d.contMDiff_circleMap l).mdifferentiable (by simp)), pullForm, ← pullback_wedgeOne]
    exact (integral_pullback_of_preserves (by simp) G.diffeo G.preserves
      ((CircleLattice.smooth_closed_angularForm (d.contMDiff_circleMap l)
        (d.isWindingHom_circleMap l).2.1).1.wedgeOne _ (d.isSmoothForm_form _))).symm
  finite_form c := by
    refine ((d.finite_form c).image (Manifold.pullback (𝓡 3) (𝓡 3) G.diffeo)).subset ?_
    rintro _ ⟨u, ⟨hu, hc⟩, rfl⟩
    simp only [d.degree_pullFrame G.preserves hu] at hc
    exact ⟨_, ⟨pushField G.diffeo u, ⟨d.isEndField_pushField hu, hc⟩, rfl⟩, rfl⟩
  reference := d.reference ∘ G.diffeo
  contMDiff_reference := d.contMDiff_reference.comp G.diffeo.contMDiff
  reference_spinor x hx := d.reference_spinor (G.diffeo x) hx
  reference_equation x hx := by
    rw [seibergWittenAt_of_diffeomorph (he := d.isFrame) (d.mfderiv_pullFrame G.diffeo)
        (mfderiv_pushField_symm d.endField) ⟨d.isEndField.contMDiff, d.isEndField.ne_zero⟩
        (η := d.form d.endField)
        (fun y i l => by rw [d.pullForm_apply, pushField_pushField_symm]),
      funext fun i => d.frameDeriv_pullFrame_comp G.diffeo
        (d.contMDiff_reference.mdifferentiableAt (by simp)) i]
    exact d.reference_equation (G.diffeo x) hx
  regular u f hu hf J hJ := by
    obtain ⟨R, hR⟩ := exists_sobolevJetsEquiv_of_diffeomorph (he := d.isFrame)
      (he' := d.isLocalFrameOn_pullFrame G.diffeo) (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (d.mfderiv_pullFrame G.diffeo)
    have hv := d.isEndField_pushField hu
    have hdir : ∀ x, direction (d.isLocalFrameOn_pullFrame G.diffeo) u x =
        direction d.isFrame (pushField G.diffeo u) (G.diffeo x) := fun x => by
      conv_lhs => rw [← pushField_symm_pushField (F := G.diffeo) u]
      exact direction_pushField_symm (d.mfderiv_pullFrame G.diffeo) _ x
    have h := d.regular _ _ hv (d.isEndMonopole_pushField hu hf) (R.symm J) ?_
    · exact R.symm.injective (h.trans (map_zero R.symm).symm)
    refine (ae_comp_diffeomorph_iff (d.mfderiv_pullFrame G.diffeo)).1 ?_
    have hRJ := hR (R.symm J)
    rw [LinearEquiv.apply_symm_apply] at hRJ
    filter_upwards [hRJ, hJ] with x hx hx'
    rw [← hx, Function.comp_apply, G.diffeo.symm_apply_apply,
      ← hx', linearizationSymbol_of_identification
        (isFrameIdentification_of_diffeomorph (d.mfderiv_pullFrame G.diffeo))
        ⟨hv.contMDiff, hv.ne_zero⟩ (fun y _ => hdir y) (mem_univ x)]
    rfl

end Data

end TorusManifold

end SeibergWitten.TorsionSide

end
