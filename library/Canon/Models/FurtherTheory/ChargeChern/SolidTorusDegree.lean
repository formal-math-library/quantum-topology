/-
The degree of the vector fields of the solid torus on its meridian disc.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.WindingShift
import Canon.Models.FurtherTheory.ChargeChern.SolidTorusEmbedding

/-!
# The degree of a vector field of the solid torus

In the coordinates of the 3-sphere a field without zeros that is directed outwards on the boundary
has a degree on a meridian disc.

## Main definitions

* `FurtherTheory.SolidTorusModel.HasDegree u n`: the field `u` has the degree `n`.

## Main results

* `FurtherTheory.SolidTorusModel.HasDegree.congr`: homologous fields have the same degree.
* `FurtherTheory.SolidTorusModel.HasDegree.add_winding`: a twist along a knot raises the degree by
  the winding of the knot.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold PoleDegree

noncomputable section

namespace FurtherTheory.SolidTorusModel

open Manifold3.ChargeDetermined Manifold3.UnknotSurgery Knot.SphereTube ChargeChern
  IsEulerChernClass

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {u v : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}

/-- The field `u` has the degree `n` on the meridian disc over `1`. -/
def HasDegree (u : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x) (n : ℤ) :
    Prop :=
  HasPoleDegree (fun ζ => reading u (1, cap ζ)) n

theorem norm_cap_rim (θ : ℝ) : ‖(cap (rim θ)).val‖ = 1 :=
  (norm_cap (norm_rim θ).le).trans (norm_rim θ)

theorem mem_boundary_rim (c : Circle) (θ : ℝ) :
    (c, cap (rim θ)) ∈ ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × ClosedBall 2) :=
  mem_boundary_iff.2 (norm_cap_rim θ)

theorem continuous_reading (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u) :
    Continuous (reading u) :=
  continuousOn_univ.1 (continuousOn_reading (γ := id) (F := fun _ => u) hu.1.continuousOn)

theorem reading_ne_zero (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (x : Circle × ClosedBall 2) : reading u x ≠ 0 := fun h => hu.2.1 x (reading_eq_zero_iff.1 h)

theorem reading_rim_snd_ne_zero (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u) (c : Circle)
    (θ : ℝ) : (reading u (c, cap (rim θ))).2 ≠ 0 :=
  reading_snd_ne_zero (mem_boundary_iff.1 (mem_boundary_rim c θ)) (hu.2.2 _ (mem_boundary_rim c θ))

theorem exists_hasDegree (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u) :
    ∃ n, HasDegree u n :=
  exists_hasPoleDegree ((continuous_reading hu).comp
    (continuous_const.prodMk continuous_cap)).continuousOn (fun _ _ => reading_ne_zero hu _)
    (reading_rim_snd_ne_zero hu 1)

theorem HasDegree.unique (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u) {n m : ℤ}
    (h : HasDegree u n) (h' : HasDegree u m) : n = m :=
  HasPoleDegree.unique (fun _ _ => reading_ne_zero hu _) h h'

/-- **Homologous fields have the same degree.** -/
theorem HasDegree.congr (huv : Homologous ((𝓡 1).prod (𝓡∂ 2)) u v) {n : ℤ} (h : HasDegree u n) :
    HasDegree v n := by
  obtain ⟨F, hF, hF0, hF01⟩ := huv (Circle.exp Real.pi, cap 0)
  have hmem : ∀ ζ : ℂ, ((1 : Circle), cap ζ) ∈
      connectedComponent (Circle.exp Real.pi, cap 0) \ {(Circle.exp Real.pi, cap 0)} := fun ζ => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    refine ⟨mem_univ _, fun e => ?_⟩
    have h1 := congrArg (fun x : Circle × ClosedBall 2 => ((x.1 : Circle) : ℂ)) e
    simp at h1
    norm_num at h1
  refine hasPoleDegree_homotopy (F := fun p : ℝ × ℂ => reading (F p.1) (1, cap p.2)) ?_
    (fun p hp e => (hF0 p.1 hp.1 _ (hmem p.2)).1 (reading_eq_zero_iff.1 e))
    (fun t ht θ => reading_snd_ne_zero (mem_boundary_iff.1 (mem_boundary_rim 1 θ))
      ((hF0 t ht _ (hmem _)).2 (mem_boundary_rim 1 θ)))
    (fun ζ _ => by simp only [reading, (hF01 _ (hmem ζ)).1])
    (fun ζ _ => by simp only [reading, (hF01 _ (hmem ζ)).2]) h
  exact continuousOn_reading (γ := fun p : ℝ × ℂ => ((1 : Circle), cap p.2))
    (F := fun p : ℝ × ℂ => F p.1) (hF.comp (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_cap.comp continuous_snd))).continuousOn fun p hp => ⟨hp.1, hmem _⟩)

/-! ### Twists -/

/-- The embedding is an immersion. -/
theorem mfderiv_toSphere_injective (x : Circle × ClosedBall 2) :
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 2)) (𝓡 3) toSphere x) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  classical
  let u : ∀ y : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) y := fun _ => w
  refine reading_eq_zero_iff (u := u) (x := x) |>.1 ?_
  exact (congrArg _ hw).trans (map_zero _)

/-- The reflected disc coordinate gives the same twist. -/
theorem isTwist_conj {V : ℝ × ℂ → Circle × ClosedBall 2} (h : IsTwist V u v) :
    IsTwist (fun p => V (p.1, conj p.2)) u v := by
  let L : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
  have hd : ∀ p a : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2))
      (fun p : ℝ × ℂ => V (p.1, conj p.2)) p a =
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2)) V (p.1, conj p.2) (a.1, conj a.2) := fun p a =>
    congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) => T a)
      (((h.1.contMDiff (p.1, conj p.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ).hasMFDerivAt).mfderiv
  refine ⟨⟨fun p => (L.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (h.1.1 (L p)), fun p q => ?_⟩,
    fun θ w hw => ?_, fun x hx => h.2.2 x fun p hp e => hx (p.1, conj p.2) ?_ ?_⟩
  · rw [h.1.2]
    exact and_congr_left' (star_injective.eq_iff)
  · obtain ⟨e1, e2⟩ := h.2.1 θ (conj w) (by rwa [Complex.norm_conj])
    rw [Complex.norm_conj] at e2
    refine ⟨e1.trans ((congrArg _ ?_).trans (hd (θ, w) _).symm),
      e2.trans ((congrArg _ ?_).trans (hd (θ, w) _).symm)⟩
    · exact Prod.ext rfl (map_zero _).symm
    · exact Prod.ext rfl (by rw [map_mul, Complex.conj_ofReal])
  · rwa [Complex.norm_conj]
  · simpa using e

/-- The interior of the solid torus is the interior of the exterior. -/
theorem norm_wCoord_toSphere {x : Circle × ClosedBall 2}
    (hx : x ∉ ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × ClosedBall 2)) :
    1 / Real.sqrt (1 + 1 ^ 2) < ‖wCoord (toSphere x : EuclideanSpace ℝ (Fin 4))‖ := by
  obtain ⟨c, hc, h1, h2⟩ := exists_coord_toSphere x
  have h3 := norm_sq_coords (toSphere x)
  have hn : ‖wCoord (toSphere x : EuclideanSpace ℝ (Fin 4))‖ = c := by
    rw [h2, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hlt : ‖x.2.val‖ < 1 := lt_of_le_of_ne x.2.norm_val_le fun h => hx (mem_boundary_iff.2 h)
  rw [hn, h1, norm_mul, plane.symm.norm_map, Complex.norm_real, Real.norm_of_nonneg hc.le] at h3
  rw [hn, div_lt_iff₀ (by positivity), ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (by positivity),
    Real.lt_sqrt (by norm_num)]
  have hlt2 : 0 < 1 - ‖x.2.val‖ ^ 2 := by nlinarith [norm_nonneg x.2.val]
  nlinarith [mul_pos (mul_pos hc hc) hlt2]

/-- The coordinates of a vector of a tube. -/
theorem reading_tube {W : ℝ × ℂ → Circle × ClosedBall 2} {l : Knot.Link (𝓡 3) S3 1}
    {VS : Knot.Tube l} (hW : IsSolidTorus ((𝓡 1).prod (𝓡∂ 2)) W)
    (hVS : ∀ p, VS 0 p = toSphere (W p)) {p a : ℝ × ℂ}
    (h : u (W p) = mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod (𝓡∂ 2)) W p a) :
    reading u (W p) = tubeCoord VS p a := by
  have hf : VS 0 = toSphere ∘ W := funext hVS
  rw [tubeCoord, hf, mfderiv_comp p (contMDiff_toSphere.mdifferentiableAt (by simp))
    ((hW.contMDiff p).mdifferentiableAt (by simp)), reading, h]
  rfl

/-- A tube of the 3-sphere for a twist of the solid torus. -/
theorem exists_tube {V : ℝ × ℂ → Circle × ClosedBall 2} (h : IsTwist V u v) :
    ∃ (W : ℝ × ℂ → Circle × ClosedBall 2) (l : Knot.Link (𝓡 3) S3 1) (VS : Knot.Tube l),
      IsTwist W u v ∧ (∀ p, VS 0 p = toSphere (W p)) ∧
      VS.PreservesOrientation (Manifold.sphereOrientation 3) ∧ ∀ t, W (t, 0) = V (t, 0) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (toSphere ∘ V) := contMDiff_toSphere.comp h.1.contMDiff
  obtain ⟨l, T, hT⟩ := Knot.Tube.exists_of_family (fun _ : Fin 1 => toSphere ∘ V)
    (fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hsm)
    (fun _ t w => congrArg toSphere (h.1.apply_add t w))
    (fun _ p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        mfderiv_comp p (contMDiff_toSphere.mdifferentiableAt (by simp))
          ((h.1.contMDiff p).mdifferentiableAt (by simp))]
      exact (mfderiv_toSphere_injective _).comp (h.1.mfderiv_injective p))
    fun i j s t w w' e => by
      have e' := congrArg ofSphere e
      simp only [Function.comp_apply, ofSphere_toSphere] at e'
      exact ⟨Subsingleton.elim i j, (h.1.2 _ _).1 e'⟩
  rcases T.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
    Manifold3.stdOrientationRealComplex with h' | h'
  · exact ⟨V, l, T, h, fun p => congrFun (hT 0) p, fun i => by rwa [Subsingleton.elim i 0],
      fun _ => rfl⟩
  · refine ⟨_, l, T.conj, isTwist_conj h, fun p => congrFun (hT 0) (p.1, conj p.2), fun i => ?_,
      fun t => by simp⟩
    rw [Subsingleton.elim i 0]
    have := Knot.Tube.conj_preserves_neg h'
    rwa [Manifold.Orientation.neg_neg] at this

/-- The meridian disc in the parametrization of the exterior. -/
theorem ofSphere_deepPoint {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ofSphere (deepPoint 1 (1, ((Real.sqrt 2 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) * ζ)) =
      (1, cap ζ) := by
  rw [deepPoint_one, ← Manifold3.ZeroSurgery.dualCoreTube_disc hζ, dualCoreTube_eq 0 hζ,
    Circle.exp_zero, ofSphere_toSphere]

/-- The boundary circle of the disc. -/
theorem deepPoint_rim (θ : ℝ) : ofSphere (deepPoint 1 (1, rim θ)) = (1, cap (rim θ)) := by
  rw [← ofSphere_deepPoint (norm_rim θ).le, norm_rim]
  norm_num

/-- Spinors of a field on the exterior turn as often as its degree says. -/
theorem HasDegree.winds_of_lift (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u) {d : ℤ}
    (hd : HasDegree u d) {S : Circle × ℂ → ℂ × ℂ} (hS : Continuous S)
    (hSx : ∀ p, IsSpinor (reading u (ofSphere (deepPoint 1 p))) (S p) ∧ S p ≠ 0) :
    Winds (fun θ => (S (1, rim θ)).1) d := by
  have hc : Continuous fun ζ : ℂ =>
      ((Real.sqrt 2 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) * ζ :=
    (Complex.continuous_ofReal.comp (continuous_const.div (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_norm.pow 2)))
        fun ζ => (Real.sqrt_pos.2 (by positivity : 0 < 1 + ‖ζ‖ ^ 2)).ne')).mul continuous_id
  have h := HasPoleDegree.winds_of_lift (fun _ _ => reading_ne_zero hu _) hd
    (s' := fun ζ => S (1, ((Real.sqrt 2 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) * ζ))
    (hS.comp (continuous_const.prodMk hc)).continuousOn fun ζ hζ => by
      have h1 := hSx (1, ((Real.sqrt 2 / Real.sqrt (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) * ζ)
      rwa [ofSphere_deepPoint (mem_closedBall_zero_iff.1 hζ)] at h1
  refine (congrArg (fun g => Winds g d) (funext fun θ => ?_)).mp h
  rw [norm_rim]
  norm_num

/-- The circle coordinate is the phase of the second coordinate. -/
theorem coe_fst_eq (x : Circle × ClosedBall 2) : (x.1 : ℂ) =
    wCoord (toSphere x : EuclideanSpace ℝ (Fin 4)) *
      ((‖wCoord (toSphere x : EuclideanSpace ℝ (Fin 4))‖⁻¹ : ℝ) : ℂ) := by
  rw [Complex.ofReal_inv, ← div_eq_mul_inv]
  conv_lhs => rw [← ofSphere_toSphere x]
  exact circleExp_arg (wCoord_toSphere_ne_zero x)

/-- **A twist along a knot raises the degree by the winding of the knot.** -/
theorem HasDegree.add_winding
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Circle × ClosedBall 2))) →+ ℤ}
    (hα : IsWindingHom (fun x : Circle × ClosedBall 2 => (x.1 : ℂ)) α)
    {V : ℝ × ℂ → Circle × ClosedBall 2} {γ : C(stdSimplex ℝ (Fin 2), Circle × ClosedBall 2)}
    (hγ : ∀ s, γ s = V (2 * Real.pi * (s : Fin 2 → ℝ) 1, 0))
    (hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u)
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v) (h : IsTwist V u v) {d : ℤ}
    (hd : HasDegree u d) :
    HasDegree v (d + α (cycleClass ℤ (singularChainComplexB ℤ (Circle × ClosedBall 2)) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ))) := by
  obtain ⟨W, l, VS, hW, hVS, hor, hcore⟩ := exists_tube h
  have hfar : ∀ x ∈ VS.closedTube,
      1 / Real.sqrt (1 + 1 ^ 2) < ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ := by
    intro x hx
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    rw [hVS]
    exact norm_wCoord_toSphere (hW.1.notMem_boundary p)
  -- the spinors on the exterior
  have hext : ∀ p, deepPoint 1 p ∈ (Knot.SphereTube.tube 0).exterior := fun p => by
    rw [deepPoint_one]
    exact exteriorPoint_mem p
  have hcf : ∀ {G : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x},
      IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) G →
      Continuous fun p => reading G (ofSphere (deepPoint 1 p)) := fun {G} hG => by
    refine (continuous_reading hG).comp (continuousOn_ofSphere.comp_continuous ?_
      fun p => wCoord_ne_zero_of_mem (hext p))
    rw [deepPoint_one]
    exact continuous_exteriorPoint
  obtain ⟨So, hSo, hSox⟩ := exists_exterior_spinor _ (hcf hu) (fun _ => reading_ne_zero hu _)
    fun c ζ => by rw [deepPoint_retract]
  obtain ⟨St, hSt, hStx⟩ := exists_exterior_spinor _ (hcf hv) (fun _ => reading_ne_zero hv _)
    fun c ζ => by rw [deepPoint_retract]
  obtain ⟨d', hd'⟩ := exists_hasDegree hv
  have hmem : ∀ p, VS 0 p ∈ greatCircle.complement := fun p => by
    rw [hVS]
    exact (mem_complement_greatCircle _).2 (wCoord_toSphere_ne_zero _)
  obtain ⟨P, hP0, hP1⟩ := exists_linkPair l greatCircle fun s t e => by
    have hsm := hmem (s, 0)
    rw [VS.core, Knot.Link.mem_complement] at hsm
    exact hsm 0 t e.symm
  -- the pairing vanishes on the knot alone and turns once around it
  have hnear : ∀ w ∈ closedBall (0 : ℂ) 1,
      deepPoint 1 (deepNear 1 (VS 0 (0, w))) = VS 0 (0, w) := fun w hw =>
    deepPoint_deepNear one_pos (hfar _ (mem_iUnion.2 ⟨0, (0, w), ⟨mem_univ _, hw⟩, rfl⟩)).le
  have hlink : Winds (fun a => pairing (So (1, rim a)) (St (1, rim a)))
      (P.sphereLinkingNumber 0 1) := by
    refine winds_rim_eq_linking hor one_pos hfar hP0 hP1
      (h := fun p => pairing (So p) (St p)) ?_ (fun p hp => ?_) ?_
    · exact ((Complex.continuous_conj.comp hSo.fst).mul hSt.fst).add
        ((Complex.continuous_conj.comp hSo.snd).mul hSt.snd)
    · obtain ⟨hso, hso0⟩ := hSox p
      obtain ⟨hst, hst0⟩ := hStx p
      by_cases hx : ∃ q : ℝ × ℂ, ‖q.2‖ ≤ 1 ∧ W q = ofSphere (deepPoint 1 p)
      · obtain ⟨⟨t, w⟩, hw, hq⟩ := hx
        have hw0 : w ≠ 0 := by
          rintro rfl
          refine hp t ?_
          rw [← VS.core, hVS, hq, toSphere_ofSphere (hext p)]
        rw [← hq, reading_tube hW.1 hVS (hW.2.1 t w hw).1] at hso
        rw [← hq, reading_tube hW.1 hVS (hW.2.1 t w hw).2] at hst
        exact pairing_twist_ne_zero VS hw hw0 hso hso0 hst hst0
      · have e : reading v (ofSphere (deepPoint 1 p)) = reading u (ofSphere (deepPoint 1 p)) := by
          rw [reading, hW.2.2 _ fun q hq e => hx ⟨q, hq, e⟩]
          rfl
        rw [e] at hst
        have hfac := exists_factor (reading_ne_zero hu _) hso hso0 hst
        set c := (conj (So p).1 * (St p).1 + conj (So p).2 * (St p).2) /
          ((So p).1 * conj (So p).1 + (So p).2 * conj (So p).2)
        have hc : c ≠ 0 := fun e => hst0 (by rw [hfac, e]; simp)
        have hval : pairing (So p) (St p) = c * pairing (So p) (So p) := by
          rw [hfac]
          unfold pairing
          ring
        rw [hval]
        exact mul_ne_zero hc (pairing_self_ne_zero hso0)
    · have hVc : Continuous fun w : ℂ => VS 0 (0, w) :=
        (VS.continuous 0).comp (continuous_const.prodMk continuous_id)
      have hco : ContinuousOn (fun w => deepNear 1 (VS 0 (0, w))) (closedBall 0 1) :=
        (continuousOn_deepNear 1).comp hVc.continuousOn
          fun w _ => (mem_complement_greatCircle _).1 (hmem _)
      have hW0 : ∀ w ∈ closedBall (0 : ℂ) 1,
          ofSphere (deepPoint 1 (deepNear 1 (VS 0 (0, w)))) = W (0, w) := fun w hw => by
        rw [hnear w hw, hVS, ofSphere_toSphere]
      exact winds_pairing_twist VS hor (b := fun w => reading v (W (0, w)))
        (hSo.comp_continuousOn hco) (hSt.comp_continuousOn hco)
        ((continuous_reading hv).comp (hW.1.continuous.comp
          (continuous_const.prodMk continuous_id))).continuousOn
        (fun w hw => reading_tube hW.1 hVS (hW.2.1 0 w (mem_closedBall_zero_iff.1 hw)).2)
        (fun w hw => by
          have h := hSox (deepNear 1 (VS 0 (0, w)))
          rwa [hW0 w hw, reading_tube hW.1 hVS (hW.2.1 0 w (mem_closedBall_zero_iff.1 hw)).1] at h)
        (fun w hw => by
          have h := hStx (deepNear 1 (VS 0 (0, w)))
          rwa [hW0 w hw] at h)
        ⟨inv_pos.2 (Real.sqrt_pos.2 two_pos),
          inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)⟩
  -- on the boundary the two fields agree
  have hdeg : Winds (fun a => pairing (So (1, rim a)) (St (1, rim a))) (d' - d) := by
    have h1 := hd.winds_of_lift hu hSo hSox
    have h2 := hd'.winds_of_lift hv hSt hStx
    have hSr : Continuous fun a => So (1, rim a) :=
      hSo.comp (continuous_const.prodMk continuous_rim)
    have hne : ∀ a, (So (1, rim a)).1 ≠ 0 := fun a => by
      obtain ⟨hso, hso0⟩ := hSox (1, rim a)
      refine hso.fst_ne_zero hso0 ?_
      rw [deepPoint_rim]
      exact reading_rim_snd_ne_zero hu 1 a
    have h3 := winds_of_pos (g := fun a =>
        1 + Complex.normSq (So (1, rim a)).2 / Complex.normSq (So (1, rim a)).1)
      (continuous_const.add ((Complex.continuous_normSq.comp hSr.snd).div
        (Complex.continuous_normSq.comp hSr.fst) fun a => Complex.normSq_eq_zero.not.2 (hne a)))
      (fun a => add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
      (by rw [rim_two_pi])
    have h4 := (h2.mul h1.conj).mul h3
    rw [add_zero, ← sub_eq_add_neg] at h4
    refine (congrArg (fun g => Winds g (d' - d)) (funext fun a => ?_)).mp h4
    obtain ⟨hso, hso0⟩ := hSox (1, rim a)
    have hst := (hStx (1, rim a)).1
    have e : reading v (ofSphere (deepPoint 1 (1, rim a))) =
        reading u (ofSphere (deepPoint 1 (1, rim a))) := by
      rw [deepPoint_rim, reading, h.2.2 _ fun q _ e => h.1.notMem_boundary q (e ▸
        mem_boundary_rim 1 a)]
      rfl
    rw [e] at hst
    have hfac := exists_factor (reading_ne_zero hu _) hso hso0 hst
    have hn : (Complex.normSq (So (1, rim a)).1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Complex.normSq_eq_zero.not.2 (hne a))
    generalize (conj (So (1, rim a)).1 * (St (1, rim a)).1 + conj (So (1, rim a)).2 *
      (St (1, rim a)).2) / ((So (1, rim a)).1 * conj (So (1, rim a)).1 + (So (1, rim a)).2 *
        conj (So (1, rim a)).2) = c at hfac
    rw [hfac]
    have k1 := Complex.mul_conj (So (1, rim a)).1
    have k2 := Complex.mul_conj (So (1, rim a)).2
    unfold pairing
    push_cast
    rw [mul_assoc c, k1, mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hn]
    linear_combination -c * k1 - c * k2
  -- the winding of the knot
  have hval : α (cycleClass ℤ (singularChainComplexB ℤ (Circle × ClosedBall 2)) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ)) = P.sphereLinkingNumber 0 1 := by
    refine windingHom_eq_of_winds hα (g := fun θ => V (θ, 0)) hγ (by
      have := h.1.apply_add 0 0
      rwa [zero_add] at this) ?_
    have hwc : Continuous fun θ : ℝ => wCoord (VS 0 (θ, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) : S3) :=
      (contDiff_wCoord.continuous.comp continuous_subtype_val).comp
        ((VS.continuous 0).comp (continuous_id.prodMk continuous_const))
    have hw0 : ∀ p, wCoord (VS 0 p : S3) ≠ 0 := fun p =>
      (mem_complement_greatCircle _).1 (hmem p)
    have h1 := (winds_wCoord_eq_linking hor one_pos hfar hP0 hP1).mul (winds_of_pos
      (g := fun θ => ‖wCoord (VS 0 (θ, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) : S3)‖⁻¹)
      (hwc.norm.inv₀ fun θ => norm_ne_zero_iff.2 (hw0 _))
      (fun θ => inv_pos.2 (norm_pos_iff.2 (hw0 _))) (by
        have := VS.periodic 0 0 (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        rw [zero_add] at this
        simp only [this]))
    rw [add_zero] at h1
    have hG : Continuous (Function.uncurry fun τ θ : ℝ =>
        ((W (θ, (1 - τ) • (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))).1 : ℂ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (hW.1.continuous.comp
        (continuous_snd.prodMk ((continuous_const.sub continuous_fst).smul continuous_const))))
    have h2 := FloerAnalysis.SpinClass.winds_of_homotopy hG.continuousOn
      (fun τ _ θ => Circle.coe_ne_zero _) (fun τ _ θ => by simp only [hW.1.apply_add])
      (n := P.sphereLinkingNumber 0 1)
      (by
        refine (congrArg (fun g => Winds g _) (funext fun θ => ?_)).mp h1
        rw [sub_zero, one_smul, hVS, coe_fst_eq])
    refine (congrArg (fun g => Winds g _) (funext fun θ => ?_)).mp h2
    rw [sub_self, zero_smul, hcore]
  rw [hval, ← hdeg.unique hlink, add_sub_cancel]
  exact hd'

end FurtherTheory.SolidTorusModel
