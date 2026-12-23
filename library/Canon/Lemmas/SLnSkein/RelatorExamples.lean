/-
Two small webs that occur in relations: a trivial arc at a wall and a trivial circle.
-/
import Canon.Skein.SLn.Pictures
import Canon.Lemmas.SLnSkein.WebCurve
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.SurfaceChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A trivial arc and a trivial circle as webs

* In the thickened half-plane the picture `Skein.WebPicture.capAtWall` is a web, an edge whose
  two ends on the wall carry any two states.
* In the thickened plane the image of the picture `Skein.WebPicture.unknot` is a closed web.

Both lie inside the standard (half-)ball.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.WebPicture

/-! ### The arc -/

/-- The trivial arc at the wall, parametrised by `[0, 1]`. -/
def capEdge : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  halfCurve (fun s => s - s ^ 2) (fun s => s - 1 / 2) fun s => s - 1 / 2

/-- The point of the trivial arc at the time `s`. -/
theorem capEdge_proj (s : ℝ) :
    (capEdge s).proj = (halfPoint (s - s ^ 2) (s - 1 / 2), s - 1 / 2) :=
  rfl

/-- The trivial arc runs through the picture at unit speed. -/
theorem capEdge_eq (s : ℝ) :
    capEdge s = halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) (fun t => t)
      (affineTime (-1 / 2) (1 / 2) s) := by
  have e1 : 1 / 4 - affineTime (-1 / 2) (1 / 2) s ^ 2 = s - s ^ 2 := by
    unfold affineTime; ring
  have e2 : affineTime (-1 / 2) (1 / 2) s = s - 1 / 2 := by unfold affineTime; ring
  exact congrArg (fun p : EuclideanHalfSpace 2 × ℝ =>
    (⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) (by dsimp only; rw [e1, e2])

/-- The ends of the trivial arc are the two end points at the heights `∓ 1/2`. -/
theorem endFrame_capEdge (b : Bool) :
    (endFrame (fun _ : Fin 1 => capEdge) ((0 : Fin 1), b)).proj =
      wallPoint (strandPos 2 (bif b then 1 else 0)) := by
  cases b <;> simp [endFrame, endTime, capEdge_proj, wallPoint, strandPos] <;> norm_num

/-- The trivial arc is a web for every `n`. -/
theorem isWebParam_capEdge (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ →
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      (fun _ : Fin 1 => capEdge) := by
  have hx : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ s - s ^ 2 := fun s hs => by nlinarith [hs.1, hs.2]
  have hb : ∀ x : Fin 1 × Bool, (endFrame (fun _ : Fin 1 => capEdge) x).proj.1 ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun ⟨j, b⟩ => by
    obtain rfl := Subsingleton.elim (0 : Fin 1) j
    rw [endFrame_capEdge, mem_boundary_halfPlane, wallPoint, coe_halfPoint le_rfl]
    simp
  have hh : ∀ s : ℝ, (capEdge s).proj.2 = s - 1 / 2 := fun s => by rw [capEdge_proj]
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' s hs s' hs' h => Or.inl ?_,
    fun x _ => ⟨1, one_pos, rfl⟩, fun x y _ _ _ h => ?_, fun x hx' => ?_⟩
  · exact contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop) hx
  · exact continuousOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
  · have hv := curveVelocity_halfCurve (x := fun s : ℝ => s - s ^ 2)
      (y := fun s : ℝ => s - 1 / 2) (h := fun s : ℝ => s - 1 / 2)
      ((uniqueDiffOn_Icc zero_lt_one) s hs) hs
      ((hasDerivAt_id' s).fun_sub (hasDerivAt_pow 2 s)).hasDerivWithinAt
      ((hasDerivAt_id' s).sub_const (1 / 2)).hasDerivWithinAt
      ((hasDerivAt_id' s).sub_const (1 / 2)).hasDerivWithinAt hx
    change LinearIndependent ℝ ![(curveVelocity capEdge (Icc 0 1) s :
      EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))]
    rw [capEdge, hv]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hab' : a • ((!₂[1 - ↑2 * s ^ (2 - 1), 1] : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) +
        b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 0 := hab
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) hab'
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) hab'
    simp at h₁ h₂
    subst h₁
    simpa using h₂
  · show (capEdge s).proj.1 ∈ _
    rw [capEdge_proj, mem_interior_halfPlane, coe_halfPoint (hx s (Ioo_subset_Icc_self hs))]
    simp
    nlinarith [hs.1, hs.2]
  · have := congrArg Prod.snd h
    rw [hh, hh] at this
    exact ⟨Subsingleton.elim _ _, by linarith⟩
  · obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    obtain rfl := Subsingleton.elim i i'
    simp only [endFrame, hh] at h
    cases b <;> cases b' <;> simp_all [endTime]
    all_goals linarith
  · exact absurd (hb x) (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])

/-- The trivial arc as a web, with the state `i` at its lower end and `j` at its higher end. -/
def capWeb {n : ℕ} (i j : Fin n) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => capEdge)
  vertices := webVertices (fun _ : Fin 1 => capEdge)
  states := webStates (fun _ : Fin 1 => capEdge) fun _ b => bif b then j else i
  exists_param := ⟨_, _, _, _, _, isWebParam_capEdge n, rfl, rfl, rfl⟩

/-- The oriented framed points of the trivial arc are those of its picture. -/
theorem frames_capWeb {n : ℕ} (i j : Fin n) : (capWeb i j).frames = capAtWall true := by
  show (⋃ i : Fin 0, _) ∪ (⋃ _ : Fin 1, framedPoints capEdge (Icc 0 1)) = _
  rw [iUnion_of_empty, empty_union, iUnion_const, funext capEdge_eq]
  refine (framedPoints_comp_affine (F := halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) fun t => t)
    (s := Icc (-1 / 2) (1 / 2)) (by norm_num) subset_rfl fun t ht => ?_).trans ?_
  · exact (contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
      (fun u hu => by nlinarith [hu.1, hu.2]) t ht).mdifferentiableWithinAt (by simp)
  · rfl

/-- The trivial arc has no vertex. -/
theorem vertices_capWeb {n : ℕ} (i j : Fin n) : (capWeb i j).vertices = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, ⟨k, b⟩, hx⟩ => ?_
  obtain rfl := Subsingleton.elim (0 : Fin 1) k
  rw [endFrame_capEdge] at hx
  rw [← hx, mem_interior_halfPlane, wallPoint, coe_halfPoint le_rfl] at hp
  simp at hp

/-- The states of the trivial arc are those of the picture. -/
theorem states_capWeb {n : ℕ} (i j : Fin n) : (capWeb i j).states = wallStates ![i, j] := by
  funext k
  ext p
  constructor
  · rintro ⟨-, ⟨l, b⟩, hx, hs⟩
    obtain rfl := Subsingleton.elim (0 : Fin 1) l
    rw [endFrame_capEdge] at hx
    refine ⟨bif b then 1 else 0, ?_, hx.symm⟩
    cases b <;> simpa using hs
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, ((0 : Fin 1), decide (m = 1)), ?_, ?_⟩
    · rw [mem_boundary_halfPlane, wallPoint, coe_halfPoint le_rfl]
      simp
    · rw [endFrame_capEdge]
      fin_cases m <;> simp
    · fin_cases m <;> simpa using hm

/-- The trivial arc lies in the standard half-ball. -/
theorem capAtWall_subset : capAtWall true ⊆ pairsOver standardHalfBall := by
  rintro x ⟨t, ht, a, b, c, -, -, rfl⟩
  have h0 : (0 : ℝ) ≤ 1 / 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨fun k => ?_, by show (-3 : ℝ) ≤ t ∧ t ≤ 3; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  show |(halfPoint (1 / 4 - t ^ 2) t).1 k| ≤ 3
  rw [coe_halfPoint h0]
  fin_cases k <;> simp [abs_le] <;> constructor <;> nlinarith [ht.1, ht.2]

/-! ### The circle -/

/-- The splitting of `ℝ³` into the plane of the first two coordinates and the height. -/
def planeSplit (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)

/-- The splitting has injective differentials. -/
theorem injective_mfderiv_planeSplit (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit p) := by
  have h1 : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit p :=
    contMDiff_splitEuclidean.mdifferentiable (by simp) p
  have h2 : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) joinEuclidean (planeSplit p) :=
    contMDiff_joinEuclidean.mdifferentiable (by simp) _
  have h := mfderiv_comp p h2 h1
  rw [show joinEuclidean ∘ planeSplit = id from funext joinEuclidean_split, mfderiv_id] at h
  intro v w hvw
  have := congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) joinEuclidean (planeSplit p)) hvw
  have hv := congr($h v)
  have hw := congr($h w)
  exact hv.trans (this.trans hw.symm)

/-- The trivial circle in `ℝ³` with vertical framing. -/
def circleSpaceCurve : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  spaceCurve fun t => !₂[cos (2 * π * t), sin (2 * π * t), 0]

/-- The trivial circle in the thickened plane. -/
def unknotCircle : ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  fun t => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (circleSpaceCurve t)

/-- The base curve of the circle in `ℝ³` is smooth. -/
theorem contMDiff_circleSpaceCurve :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (circleSpaceCurve t).proj := by
  refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp [circleSpaceCurve, spaceCurve] <;> fun_prop

/-- The velocity of the image circle is the image of the velocity. -/
theorem curveVelocity_unknotCircle (t : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity unknotCircle univ t)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (circleSpaceCurve t).proj
        (curveVelocity circleSpaceCurve univ t)) :=
  curveVelocity_comp_map (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
    uniqueDiffWithinAt_univ (mem_univ t)
    ((contMDiff_circleSpaceCurve t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    fun _ _ => rfl

/-- The trivial circle is a web for every `n`. -/
theorem isWebParam_unknotCircle (n : ℕ) :
    IsWebParam n (fun _ : Fin 1 => unknotCircle)
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  have hper : ∀ t, circleSpaceCurve (t + 1) = circleSpaceCurve t := fun t => by
    refine tangentBundle_ext ?_ rfl
    have e : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [circleSpaceCurve, spaceCurve, e, cos_add_two_pi, sin_add_two_pi]
  refine ⟨fun i => ⟨⟨?_, ?_, fun t _ => ?_⟩, fun t => ?_, fun _ => BoundarylessManifold.isInteriorPoint⟩,
    fun j => j.elim0, fun i i' t t' h => ⟨Subsingleton.elim _ _, ?_⟩, fun i j => j.elim0,
    fun j => j.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  · exact (contMDiff_splitEuclidean.comp contMDiff_circleSpaceCurve).contMDiffOn
  · refine ((contMDiff_splitEuclidean.continuous_tangentMap (by simp)).comp ?_).continuousOn
    exact (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (contMDiff_circleSpaceCurve.continuous.prodMk
        (continuous_const (y := (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)))))
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    set v : EuclideanSpace ℝ (Fin 3) := curveVelocity circleSpaceCurve univ t with hv
    have hlin : a • v + b • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = 0 := by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
        mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (circleSpaceCurve t).proj
      refine injective_mfderiv_planeSplit (circleSpaceCurve t).proj ?_
      show L (a • v + b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = L 0
      rw [map_zero]
      refine ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).trans ?_
      exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + b • y)
        (curveVelocity_unknotCircle t).symm rfl).trans hab
    have hd : HasDerivAt (fun u : ℝ => (!₂[cos (2 * π * u), sin (2 * π * u), 0] :
        EuclideanSpace ℝ (Fin 3))) v t := by
      have h1 : DifferentiableAt ℝ (fun u : ℝ => (!₂[cos (2 * π * u), sin (2 * π * u), 0] :
          EuclideanSpace ℝ (Fin 3))) t :=
        ((contMDiff_circleSpaceCurve).contDiff.differentiable (by simp)) t
      have h2 : v = deriv (fun u : ℝ => (!₂[cos (2 * π * u), sin (2 * π * u), 0] :
          EuclideanSpace ℝ (Fin 3))) t := by
        rw [hv, ← fderiv_apply_one_eq_deriv]
        show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) _ univ t (1 : ℝ) = _
        rw [mfderivWithin_univ, mfderiv_eq_fderiv]
        rfl
      rw [h2]
      exact h1.hasDerivAt
    have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    have h0 : v 0 = -sin (2 * π * t) * (2 * π) :=
      ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
        (hl.cos.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp))
    have h1 : v 1 = cos (2 * π * t) * (2 * π) :=
      ((EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
        (hl.sin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp))
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hlin
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hlin
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hlin
    simp [h0, h1] at e0 e1 e2
    have ha : a = 0 := by
      rcases e0 with rfl | e0
      · rfl
      rcases e1 with rfl | e1
      · rfl
      exact absurd (sin_sq_add_cos_sq (2 * π * t)) (by simp [e0, e1])
    subst ha
    exact ⟨rfl, by simpa using e2⟩
  · simp only [unknotCircle, hper]
  · have h3 : (circleSpaceCurve t).proj = (circleSpaceCurve t').proj :=
      injective_splitEuclidean h
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h3
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h3
    simp [circleSpaceCurve, spaceCurve] at h₁ h₂
    have he : Real.Angle.toReal (2 * π * t' : ℝ) = Real.Angle.toReal (2 * π * t : ℝ) :=
      congrArg _ (Real.Angle.cos_sin_inj h₁.symm h₂.symm)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.toReal_inj.1 he)
    refine ⟨k, ?_⟩
    have h4 : 2 * π * (t' - t) = 2 * π * k := by linear_combination hk
    have := mul_left_cancel₀ (by positivity) h4
    linarith

/-- The trivial circle as a web of the thickened plane. -/
def unknotWeb (n : ℕ) : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n where
  frames := webFrames (fun _ : Fin 1 => unknotCircle) (Fin.elim0 : Fin 0 → _)
  vertices := ∅
  states := fun _ => ∅
  exists_param := ⟨_, _, _, _, Fin.elim0, isWebParam_unknotCircle n, rfl,
    (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm,
    funext fun _ => (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm⟩

/-- The oriented framed points of the trivial circle are the image of its picture. -/
theorem frames_unknotWeb (n : ℕ) :
    (unknotWeb n).frames = tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' unknot := by
  show (⋃ _ : Fin 1, framedPoints unknotCircle univ) ∪ (⋃ i : Fin 0, _) = _
  rw [iUnion_const, iUnion_of_empty, union_empty]
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩,
      tangentPairMap_framed rfl (curveVelocity_unknotCircle t) a b c⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb,
      tangentPairMap_framed rfl (curveVelocity_unknotCircle t) a b c⟩

/-- The trivial circle lies in the standard ball. -/
theorem unknot_subset : unknot ⊆ pairsOver standardBall := by
  rintro x ⟨t, -, a, b, c, -, -, rfl⟩ k
  show |(!₂[cos (2 * π * t), sin (2 * π * t), 0] : EuclideanSpace ℝ (Fin 3)) k| ≤ 3
  fin_cases k
  · simpa using (abs_cos_le_one _).trans (by norm_num : (1 : ℝ) ≤ 3)
  · simpa using (abs_sin_le_one _).trans (by norm_num : (1 : ℝ) ≤ 3)
  · simp

/-- Inside the standard half-ball the trivial arc is its picture, and outside it is empty. -/
theorem capWeb_picture {n : ℕ} (i j : Fin n) :
    (capWeb i j).frames ∩ pairsOver (Prod.map id id '' standardHalfBall) =
        tangentPairMap (Prod.map id id) '' (capAtWall true ∩ pairsOver standardHalfBall) ∧
      (∀ k, (capWeb i j).states k ∩ (Prod.map id id '' standardHalfBall) =
        Prod.map id id '' (wallStates ![i, j] k ∩ standardHalfBall)) ∧
      (capWeb i j).frames ⊆ pairsOver (Prod.map id id '' standardHalfBall) ∧
      ∀ k, (capWeb i j).states k ⊆ Prod.map id id '' standardHalfBall := by
  have himg : (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) '' standardHalfBall =
      standardHalfBall := by rw [Prod.map_id, image_id]
  have hmap : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) = id := by
    funext x
    rw [Prod.map_id]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [tangentPairMap, mfderiv_id]
    rfl
  have hst : ∀ k, (capWeb i j).states k ⊆ standardHalfBall := by
    intro k p hp
    rw [states_capWeb] at hp
    obtain ⟨m, -, rfl⟩ := hp
    refine ⟨fun l => ?_, ?_⟩
    · show |(halfPoint 0 (strandPos 2 m)).1 l| ≤ 3
      rw [coe_halfPoint le_rfl]
      fin_cases l <;> fin_cases m <;> simp [strandPos] <;> norm_num
    · fin_cases m <;> simp [strandPos, wallPoint] <;> norm_num
  rw [himg, hmap, image_id, frames_capWeb]
  exact ⟨rfl, fun k => by rw [states_capWeb, Prod.map_id, image_id], capAtWall_subset, hst⟩

/-- Inside the standard ball the trivial circle is its picture, and outside it is empty. -/
theorem unknotWeb_picture (n : ℕ) :
    (unknotWeb n).frames ∩ pairsOver (planeSplit '' standardBall) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
          (unknot ∩ pairsOver standardBall) ∧
      (unknotWeb n).frames ⊆ pairsOver (planeSplit '' standardBall) := by
  have hsub : (unknotWeb n).frames ⊆ pairsOver (planeSplit '' standardBall) := by
    rw [frames_unknotWeb]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ (unknot_subset hx)
  refine ⟨?_, hsub⟩
  rw [inter_eq_left.2 hsub, inter_eq_left.2 unknot_subset, frames_unknotWeb]

end Skein.WebPicture

end
