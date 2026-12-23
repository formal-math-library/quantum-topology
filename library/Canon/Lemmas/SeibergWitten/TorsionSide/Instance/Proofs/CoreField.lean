/-
Fields of a solid torus which run along its core.
-/
import Canon.Lemmas.Manifold.Orientation.GlobalFrame
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.FrameChange
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.RelativeDegree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusDatum
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusMatch
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.AdaptedExtension

/-!
# The field of the core

On the solid torus of a filling let a field turn with the constant rate `γ₀` near the core, which
it runs along forwards, be tangent to every torus about the core and be the field of a datum on
the end.  Its degree is one half of the class of the core: up to a homotopy through fields
tangent to the tori which nowhere turn back it is the field along the core, the model field of
the solid torus.

## Main definitions

* `SeibergWitten.TorsionSide.TorusFilling.coreTube`: the solid torus read on `ℝ × ℂ`.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_coreField`: the field and its class.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold MeasureTheory AlgebraicTopology SingularHomology
  CircleLattice Manifold.FrameHodge SeibergWitten.SolidTorus SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

attribute [local instance] finrank_real_complex_fact'

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Three-space as a line and a plane, the radius of the plane halved. -/
private def diskLine (τ : ℂ ≃L[ℝ] ℂ) : (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℂ :=
  (planeSplit τ).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2⁻¹ : ℝ) (by norm_num))))

private theorem diskLine_apply (τ : ℂ ≃L[ℝ] ℂ) (y : Fin 3 → ℝ) :
    diskLine τ y = (y 0, (2⁻¹ : ℝ) • τ ⟨y 1, y 2⟩) :=
  rfl

/-- A smooth function of the plane which is one near the centre and zero outside the unit disc. -/
private def coreCutoff (z : ℂ) : ℝ :=
  1 - Real.smoothTransition ((Complex.normSq z - 1 / 4) / (3 / 4))

/-- The point of an end over its coordinates, in the tube. -/
private def endLift (v : Fin 3 → ℝ) : ℝ × ℂ :=
  (2 * Real.pi * v 0, Complex.exp ((v 2 : ℂ) - (2 * Real.pi * v 1 : ℝ) * Complex.I))

private theorem hasFDerivAt_endLift_apply (v a : Fin 3 → ℝ) :
    fderiv ℝ endLift v a = (2 * Real.pi * a 0,
      ((a 2 : ℂ) - (2 * Real.pi * a 1 : ℝ) * Complex.I) * (endLift v).2) := by
  have h0 : HasFDerivAt (fun w : Fin 3 → ℝ => 2 * Real.pi * w 0)
      ((2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) v :=
    (hasFDerivAt_apply 0 v).const_mul _
  have h2 : HasFDerivAt (fun w : Fin 3 → ℝ => (w 2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2)) v :=
    Complex.ofRealCLM.hasFDerivAt.comp v (hasFDerivAt_apply 2 v)
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ => ((2 * Real.pi * w 1 : ℝ) : ℂ) * Complex.I)
      ((Complex.ofRealCLM.comp ((2 * Real.pi) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)).smulRight Complex.I) v := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp v
      ((hasFDerivAt_apply 1 v).const_mul (2 * Real.pi))).mul_const Complex.I).congr_fderiv ?_
    ext w
    simp [mul_comm]
  have h : HasFDerivAt endLift _ v := h0.prodMk (h2.sub h1).cexp
  rw [h.fderiv]
  refine Prod.ext (by simp) ?_
  simp [endLift]
  ring

variable {E N : TorusManifold} (f : TorusFilling E N)

/-- The solid torus read on the line and the plane, the line wound round the core. -/
def coreTube (p : ℝ × ℂ) : f.solidPiece.carrier :=
  f.solidPieceMap (Circle.exp p.1, p.2)

/-- The cover of the piece by three-space. -/
private def coreCover (τ : ℂ ≃L[ℝ] ℂ) (y : Fin 3 → ℝ) : f.solidPiece.carrier :=
  f.solidPieceMap (radialCover 1 0 τ y)

private theorem coreTube_diskLine (τ : ℂ ≃L[ℝ] ℂ) (y : Fin 3 → ℝ) :
    f.coreTube (diskLine τ y) = f.coreCover τ y := by
  simp [coreTube, coreCover, radialCover, discStretch, diskLine_apply, Complex.real_smul]

private theorem isSolidTorusCover_coreCover (τ : ℂ ≃L[ℝ] ℂ) :
    IsSolidTorusCover (𝓡 3) (2 * Real.pi / |(1 : ℝ)|) (f.coreCover τ) :=
  (isSolidTorusCover_radialCover one_ne_zero (by norm_num) τ).comp
    f.isLocalDiffeomorph_solidPieceMap f.bijective_solidPieceMap

/-- The tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coreTube :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f.coreTube := fun p => by
  have h := IsLocalDiffeomorphAt.comp (𝓡 3) f.solidPiece.carrier
    ((diskLine (ContinuousLinearEquiv.refl ℝ ℂ)).symm.toDiffeomorph.isLocalDiffeomorph p)
    ((f.isSolidTorusCover_coreCover (ContinuousLinearEquiv.refl ℝ ℂ)).isLocalDiffeomorph _)
  have heq : f.coreTube = f.coreCover (ContinuousLinearEquiv.refl ℝ ℂ) ∘
      (diskLine (ContinuousLinearEquiv.refl ℝ ℂ)).symm := funext fun q => by
    rw [comp_apply, ← f.coreTube_diskLine, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact h

theorem surjective_coreTube : Surjective f.coreTube := fun x => by
  obtain ⟨⟨c, z⟩, rfl⟩ := f.bijective_solidPieceMap.2 x
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  exact ⟨(t, z), rfl⟩

private theorem mfderiv_coreCover (τ : ℂ ≃L[ℝ] ℂ) (y v : Fin 3 → ℝ) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.coreCover τ) y v : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube (diskLine τ y) (diskLine τ v) := by
  rw [show f.coreCover τ = f.coreTube ∘ diskLine τ from
      funext fun z => (f.coreTube_diskLine τ z).symm,
    mfderiv_comp y (f.isLocalDiffeomorph_coreTube.mdifferentiable (by simp) _)
      (diskLine τ).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    (diskLine τ).fderiv]
  rfl

private theorem injective_mfderiv_coreTube (p : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube p) :=
  ((f.isLocalDiffeomorph_coreTube p).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The field of the rates `γ`. -/
private def tubeField (γ : ℂ → ℂ) : f.solidPiece.Field :=
  coverField (𝓡 3) (f.coreCover (ContinuousLinearEquiv.refl ℝ ℂ)) fun y =>
    (diskLine (ContinuousLinearEquiv.refl ℝ ℂ)).symm
      (tubeVector (γ (diskLine (ContinuousLinearEquiv.refl ℝ ℂ) y).2)
        (diskLine (ContinuousLinearEquiv.refl ℝ ℂ) y).2)

private theorem periodic_tubeField (γ : ℂ → ℂ) (t : ℝ) :
    Periodic (fun y => ((diskLine (ContinuousLinearEquiv.refl ℝ ℂ)).symm
      (tubeVector (γ (diskLine (ContinuousLinearEquiv.refl ℝ ℂ) y).2)
        (diskLine (ContinuousLinearEquiv.refl ℝ ℂ) y).2) : Fin 3 → ℝ)) (Pi.single 0 t) :=
  fun y => by
    simp [diskLine_apply]

private theorem tubeField_coreTube (γ : ℂ → ℂ) (p : ℝ × ℂ) :
    (f.tubeField γ (f.coreTube p) : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube p (tubeVector (γ p.2) p.2) := by
  obtain ⟨y, rfl⟩ := (diskLine (ContinuousLinearEquiv.refl ℝ ℂ)).surjective p
  rw [f.coreTube_diskLine]
  refine ((f.isSolidTorusCover_coreCover _).coverField_apply (periodic_tubeField γ _) y).trans
    ((f.mfderiv_coreCover _ y _).trans (congrArg _ ?_))
  exact ContinuousLinearEquiv.apply_symm_apply _ _

private theorem contMDiff_tubeField {γ : ℂ → ℂ} (hγ : ContDiff ℝ ∞ γ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, f.tubeField γ x⟩ : TangentBundle (𝓡 3) f.solidPiece.carrier) := by
  refine (f.isSolidTorusCover_coreCover _).contMDiff_coverField (periodic_tubeField γ _)
    fun y => contMDiffAt_section_modelSpace_iff.2 ?_
  set L := diskLine (ContinuousLinearEquiv.refl ℝ ℂ)
  have hL : ContDiff ℝ ∞ fun z => (L z).2 := contDiff_snd.comp L.contDiff
  have hg := hγ.comp hL
  exact (L.symm.contDiff.comp ((Complex.reCLM.contDiff.comp hg).prodMk
    ((Complex.imCLM.contDiff.comp hg).smul (contDiff_const.mul hL)))).contDiffAt

private theorem tubeField_ne_zero {γ : ℂ → ℂ} (hγ : ∀ z, γ z ≠ 0) (h0 : (γ 0).re ≠ 0)
    (x : f.solidPiece.carrier) : f.tubeField γ x ≠ 0 := fun hx => by
  obtain ⟨p, rfl⟩ := f.surjective_coreTube x
  refine tubeVector_ne_zero (hγ p.2) ?_ (f.injective_mfderiv_coreTube p
    ((f.tubeField_coreTube γ p).symm.trans (hx.trans (map_zero _).symm)))
  rcases eq_or_ne p.2 0 with hp | hp
  · exact Or.inr (hp ▸ h0)
  · exact Or.inl hp

/-! ### The end -/

variable {n : ℕ} {b : Basis (Fin n) ℤ f.solidPiece.H} (d : f.solidPiece.Data b)

private theorem endMap_eq_coreTube (i : Fin f.solidPiece.numEnds) (y : Fin 3 → ℝ) :
    f.solidPiece.endMap i (d.endCoord i) y = f.coreTube (endLift (d.endCoord i y)) := by
  show f.solidPieceMap (awayCoordinates (torusCover (d.endCoord i y))) = f.solidPieceMap _
  set v := d.endCoord i y
  refine congrArg f.solidPieceMap (Prod.ext rfl ?_)
  show Real.exp (- -(v 2)) • (((Circle.exp (2 * Real.pi * v 1))⁻¹ : Circle) : ℂ) = _
  rw [neg_neg, ← Circle.exp_neg, Circle.coe_exp, Complex.real_smul, Complex.ofReal_exp,
    ← Complex.exp_add]
  simp [endLift, sub_eq_add_neg]

private theorem mfderiv_endMap_eq_coreTube (i : Fin f.solidPiece.numEnds) (y v : Fin 3 → ℝ)
    (hv : v 2 = 0) {γ : ℂ}
    (hγ : γ = ⟨2 * Real.pi * d.endCoord i v 0, -(2 * Real.pi * d.endCoord i v 1)⟩) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i (d.endCoord i)) y v : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube (endLift (d.endCoord i y))
        (tubeVector γ (endLift (d.endCoord i y)).2) := by
  have hl : DifferentiableAt ℝ endLift (d.endCoord i y) := by
    unfold endLift
    fun_prop
  rw [show f.solidPiece.endMap i (d.endCoord i) = f.coreTube ∘ (endLift ∘ d.endCoord i) from
      funext (f.endMap_eq_coreTube d i),
    mfderiv_comp y (f.isLocalDiffeomorph_coreTube.mdifferentiable (by simp) _)
      (hl.comp y (d.endCoord i).differentiableAt).mdifferentiableAt, mfderiv_eq_fderiv,
    fderiv_comp y hl (d.endCoord i).differentiableAt, (d.endCoord i).fderiv]
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube (endLift (d.endCoord i y))) ?_
  refine (hasFDerivAt_endLift_apply _ _).trans ?_
  rw [hγ]
  refine Prod.ext rfl ?_
  show (((d.endCoord i v 2 : ℝ) : ℂ) - ((2 * Real.pi * d.endCoord i v 1 : ℝ) : ℂ) * Complex.I) *
    (endLift (d.endCoord i y)).2 = _
  rw [d.endCoord_two, hv]
  simp [tubeVector, Complex.real_smul]
  ring

private theorem norm_snd_endLift (v : Fin 3 → ℝ) : ‖(endLift v).2‖ = Real.exp (v 2) := by
  simp [endLift, Complex.norm_exp]

/-- The exhaustion is positive outside the unit discs, the logarithm of the radius there. -/
private theorem exhaustion_coreTube {p : ℝ × ℂ} :
    (0 < d.exhaustion (f.coreTube p) ↔ 1 < ‖p.2‖) ∧
      (1 < ‖p.2‖ → d.exhaustion (f.coreTube p) = Real.log ‖p.2‖) := by
  have hout : ∀ q : ℝ × ℂ, 1 < ‖q.2‖ → 0 < d.exhaustion (f.coreTube q) ∧
      d.exhaustion (f.coreTube q) = Real.log ‖q.2‖ := fun q hq => by
    have hmem : (Circle.exp q.1, q.2) ∈ awayCoordinates '' {p | 0 < p.2} := by
      rw [image_awayCoordinates_pos]
      exact hq
    obtain ⟨t, ht, htq⟩ := hmem
    have hnorm : ‖q.2‖ = Real.exp t.2 := by
      rw [← norm_snd_awayCoordinates t, htq]
    let i : Fin f.solidPiece.numEnds := ⟨0, Nat.one_pos⟩
    have hx : f.solidPiece.torusEnd i t = f.coreTube q := congrArg f.solidPieceMap htq
    rw [← hx, d.exhaustion_torusEnd i t ht, hnorm, Real.log_exp]
    exact ⟨ht, rfl⟩
  refine ⟨⟨fun h => ?_, fun h => (hout p h).1⟩, fun h => (hout p h).2⟩
  obtain ⟨i, t, ht, htx⟩ := (d.exhaustion_pos_iff _).1 h
  have h' : awayCoordinates t = (Circle.exp p.1, p.2) := f.bijective_solidPieceMap.1 htx
  have := image_awayCoordinates_pos ▸ mem_image_of_mem awayCoordinates
    (show t ∈ {p : Torus × ℝ | 0 < p.2} from ht)
  rw [h'] at this
  exact this

/-- Where the exhaustion is positive the last coordinate of a vector is its derivative. -/
private theorem coeff_two_eq_mfderiv {x : f.solidPiece.carrier} (hx : 0 < d.exhaustion x)
    (X : TangentSpace (𝓡 3) x) :
    d.isFrame.coeff 2 x X = mfderiv (𝓡 3) 𝓘(ℝ) d.exhaustion x X := by
  set D : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) d.exhaustion x
  let X' : f.solidPiece.Field := fun _ => (X : E3)
  have hsum : (X : E3) = ∑ l, d.isFrame.coeff l x X • (d.frame l x : E3) :=
    d.isFrame.coeff_sum_eq X' (mem_univ x)
  have hD : ∀ l, D (d.frame l x) = (Pi.single 2 1 : Fin 3 → ℝ) l := d.frameDeriv_exhaustion hx
  conv_rhs => rw [show (X : E3) = _ from hsum]
  refine Eq.trans ?_ ((map_sum D _ _).trans (Finset.sum_congr rfl fun l _ =>
    (map_smul D _ _).trans (smul_eq_mul _ _))).symm
  simp [hD, Fin.sum_univ_three]

/-- The constant rates are tangent to the tori. -/
private theorem coeff_two_tubeVector {p : ℝ × ℂ} (hp : 1 < ‖p.2‖) (γ : ℂ) :
    d.isFrame.coeff 2 (f.coreTube p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube p (tubeVector γ p.2)) = 0 := by
  rw [f.coeff_two_eq_mfderiv d ((f.exhaustion_coreTube d).1.2 hp)]
  have hev : d.exhaustion ∘ f.coreTube =ᶠ[𝓝 p] fun q => -(0 - Real.log ‖q.2‖) := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_snd.norm)).mem_nhds hp] with q hq
    rw [comp_apply, (f.exhaustion_coreTube d).2 hq, zero_sub, neg_neg]
  obtain ⟨hd, h0, -⟩ := fderiv_neg_log_norm (z := p.2)
    (norm_pos_iff.1 (zero_lt_one.trans hp)) p.1 0
  refine (DFunLike.congr_fun (mfderiv_comp p (d.contMDiff_exhaustion.mdifferentiableAt (by simp))
    (f.isLocalDiffeomorph_coreTube.mdifferentiable (by simp) p)).symm (tubeVector γ p.2)).trans ?_
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, fderiv_fun_neg]
  exact neg_eq_zero.2 (h0 γ)

private theorem direction_two_tubeField (γ : ℂ → ℂ) {x : f.solidPiece.carrier}
    (hx : 0 < d.exhaustion x) : direction d.isFrame (f.tubeField γ) x 2 = 0 := by
  obtain ⟨p, rfl⟩ := f.surjective_coreTube x
  show (Real.sqrt _)⁻¹ * d.isFrame.coeff 2 _ (f.tubeField γ _) = 0
  rw [show d.isFrame.coeff 2 (f.coreTube p) (f.tubeField γ (f.coreTube p)) = 0 by
    rw [show (f.tubeField γ (f.coreTube p) : E3) = _ from f.tubeField_coreTube γ p]
    exact f.coeff_two_tubeVector d ((f.exhaustion_coreTube d).1.1 hx) _, mul_zero]

/-- Rates which nowhere turn back have the same degree. -/
private theorem degree_tubeField_eq {θ : f.solidPiece.carrier → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {γ γ' : ℂ → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (hγ' : ContDiff ℝ ∞ γ') (h0 : ∀ z, γ z ≠ 0) (h0' : ∀ z, γ' z ≠ 0)
    (hre : 0 < (γ 0).re) (hre' : 0 < (γ' 0).re)
    (hne : ∀ z c, 0 < c → γ' z ≠ -((c : ℝ) : ℂ) * γ z) :
    IsTuraevClass.degree f.solidPiece.orientation d.isFrame θ (f.tubeField γ) =
      IsTuraevClass.degree f.solidPiece.orientation d.isFrame θ (f.tubeField γ') := by
  have hu := f.contMDiff_tubeField hγ
  have hu' := f.contMDiff_tubeField hγ'
  have hu0 := f.tubeField_ne_zero h0 hre.ne'
  have hu0' := f.tubeField_ne_zero h0' hre'.ne'
  have hh : ∀ g : ℂ → ℂ, ∀ x ∉ {x | d.exhaustion x ≤ 0},
      direction d.isFrame (f.tubeField g) x 2 = 0 :=
    fun g x hx => f.direction_two_tubeField d g (not_le.1 hx)
  rw [degree_eq_integral_of_horizontal _ d.isFrame d.orientation_eq d.isFrame hθ hu hu0
      (d.isCompact_le 0) (hh γ),
    degree_eq_integral_of_horizontal _ d.isFrame d.orientation_eq d.isFrame hθ hu' hu0'
      (d.isCompact_le 0) (hh γ')]
  refine congrArg _ (integral_sum_mul_areaComponent_eq_of_ne_antipodal d.isFrame
    (fun l => contMDiff_angularForm_frame d.isFrame hθ l)
    (fun k x => frameCurl_angularForm_eq_zero d.isFrame hθ hθ1 k x)
    (contMDiff_direction d.isFrame _ hu hu0) (contMDiff_direction d.isFrame _ hu' hu0')
    (fun x => dotProduct_direction_self _ _ (hu0 x))
    (fun x => dotProduct_direction_self _ _ (hu0' x)) (fun x hx => ?_) (d.isCompact_le 0)
    (hh γ) (hh γ'))
  set a := direction d.isFrame (f.tubeField γ) x
  set a' := direction d.isFrame (f.tubeField γ') x
  have ha : ∀ k, a' k = -a k := by
    have h1 : a ⬝ᵥ a = 1 := dotProduct_direction_self _ _ (hu0 x)
    have h1' : a' ⬝ᵥ a' = 1 := dotProduct_direction_self _ _ (hu0' x)
    have hs : (a + a') ⬝ᵥ (a + a') = 0 := by
      simp [add_dotProduct, dotProduct_add, dotProduct_comm a' a, h1, h1']
      linarith
    exact fun k => eq_neg_of_add_eq_zero_right (congrFun (dotProduct_self_eq_zero.1 hs) k)
  obtain ⟨c, hc, hca⟩ := exists_direction_eq_smul d.isFrame (f.tubeField γ) (hu0 x)
  obtain ⟨c', hc', hca'⟩ := exists_direction_eq_smul d.isFrame (f.tubeField γ') (hu0' x)
  have hv : (f.tubeField γ' x : E3) = -(c / c') • (f.tubeField γ x : E3) := by
    refine (frameCoords d.isFrame x).injective (funext fun k => ?_)
    have := ha k
    rw [show a = _ from hca, show a' = _ from hca', Pi.smul_apply, Pi.smul_apply] at this
    rw [smul_eq_mul, smul_eq_mul] at this
    rw [show frameCoords d.isFrame x (-(c / c') • f.tubeField γ x) =
      -(c / c') • frameCoords d.isFrame x (f.tubeField γ x) from map_smul _ _ _, Pi.smul_apply,
      smul_eq_mul]
    field_simp
    linarith
  obtain ⟨p, rfl⟩ := f.surjective_coreTube x
  set k := c / c' with hk
  have hk0 : 0 < k := div_pos hc hc'
  have hX : tubeVector (γ' p.2) p.2 = -k • tubeVector (γ p.2) p.2 :=
    f.injective_mfderiv_coreTube p ((f.tubeField_coreTube γ' p).symm.trans (hv.trans
      ((congrArg (fun X : E3 => -k • X) (f.tubeField_coreTube γ p)).trans
        (map_smul _ _ _).symm)))
  have h1 : (γ' p.2).re = -k * (γ p.2).re := congrArg Prod.fst hX
  rcases eq_or_ne p.2 0 with hp | hp
  · rw [hp] at h1
    nlinarith [mul_pos hk0 hre]
  · refine hne p.2 k hk0 (Complex.ext (by simpa using h1) ?_)
    have h2 : (γ' p.2).im • (Complex.I * p.2) = (-k * (γ p.2).im) • (Complex.I * p.2) :=
      (congrArg Prod.snd hX).trans (smul_smul _ _ _)
    simpa using smul_left_injective ℝ (mul_ne_zero Complex.I_ne_zero hp) h2

/-! ### The model -/

/-- The field along the core is the model field. -/
private theorem pieceField_coreCover (τ : ℂ ≃L[ℝ] ℂ) (q : ℝ → ℝ) :
    pieceField (𝓡 3) (f.coreCover τ) q 0 = f.tubeField 1 := funext fun x => by
  obtain ⟨y, rfl⟩ := (f.isSolidTorusCover_coreCover τ).surjective x
  refine ((f.isSolidTorusCover_coreCover τ).coverField_apply periodic_torusFrame_zero y).trans
    ((f.mfderiv_coreCover τ y _).trans ?_)
  rw [← f.coreTube_diskLine, f.tubeField_coreTube]
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube (diskLine τ y)) ?_
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  simp [torusFrame, frameField, diskLine_apply, tubeVector, h0]
  rfl

/-- The model frame at a point of the core. -/
private theorem pieceFrame_coreTube_zero (τ : ℂ ≃L[ℝ] ℂ) (q : ℝ → ℝ) (k : Fin 3) :
    (pieceFrame (𝓡 3) (f.coreCover τ) q 0 k (f.coreTube 0) : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube 0 (diskLine τ (frameField q 0 k 0)) := by
  have h0 : f.coreTube 0 = f.coreCover τ 0 := by rw [← f.coreTube_diskLine, map_zero]
  rw [h0]
  refine ((f.isSolidTorusCover_coreCover τ).coverField_apply (periodic_endFrame k) 0).trans
    ((f.mfderiv_coreCover τ 0 _).trans ?_)
  rw [map_zero]
  refine congrArg (fun v => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube 0 (diskLine τ v)) ?_
  show ∑ l, endFrameMatrix 0 k l • frameField q 0 l 0 = _
  simp [endFrameMatrix, coreDistSq, Matrix.one_apply, ite_smul]

private theorem conjCLE_diskLine_frameField (q : ℝ → ℝ) (k : Fin 3) :
    diskLine (Complex.conjCLE : ℂ ≃L[ℝ] ℂ) (frameField q 0 k 0) =
      (![1, 1, -1] : Fin 3 → ℝ) k •
        diskLine (ContinuousLinearEquiv.refl ℝ ℂ) (frameField q 0 k 0) := by
  fin_cases k <;> simp only [diskLine_apply, Prod.smul_mk] <;> refine Prod.ext ?_ ?_
  all_goals first
    | (apply Complex.ext <;> simp [frameField])
    | simp [frameField]

/-- Of two bases which differ by a reflection one has a given orientation. -/
private theorem orientation_eq_of_reflection {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B B' : Basis (Fin 3) ℝ V} (e : Fin 3 ≃ ι) {s : Fin 3 → ℝ}
    (hs : ∏ k, s k = -1) (h : ∀ k, B' k = s k • B k) {o : Orientation ℝ V ι}
    (ho : (B.reindex e).orientation ≠ o) : (B'.reindex e).orientation = o := by
  have h1 : (B'.reindex e).orientation ≠ (B.reindex e).orientation := fun heq => by
    have h2 := (Basis.orientation_eq_iff_det_pos _ _).1 heq.symm
    rw [Basis.det_reindex, show (⇑(B'.reindex e)) ∘ e = fun k => s k • B k from
      funext fun k => by simp [h], AlternatingMap.map_smul_univ B.det s, B.det_self, hs] at h2
    simp at h2
    linarith
  exact ((B.reindex e).orientation_ne_iff_eq_neg _).1 h1 |>.trans
    (((B.reindex e).orientation_ne_iff_eq_neg _).1 (Ne.symm ho)).symm

/-- In one of the two orientations of the plane the model frame is positive. -/
private theorem exists_orientation_coreCover {q : ℝ → ℝ} (hqs : ContDiff ℝ ∞ q)
    (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    ∃ τ : ℂ ≃L[ℝ] ℂ, (∀ z, ‖τ z‖ = ‖z‖) ∧
      ∀ x, ((((f.isSolidTorusCover_coreCover τ).isLocalFrameOn_pieceFrame
      (s := 0) hqs hq).toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          f.solidPiece.orientation.toFun x := by
  have := f.preconnectedSpace_solidPiece
  have hfr := fun τ => (f.isSolidTorusCover_coreCover τ).isLocalFrameOn_pieceFrame (s := 0) hqs hq
  have hrel : ∀ k, (hfr Complex.conjCLE).toBasisAt (mem_univ (f.coreTube 0)) k =
      (![1, 1, -1] : Fin 3 → ℝ) k •
        (hfr (ContinuousLinearEquiv.refl ℝ ℂ)).toBasisAt (mem_univ (f.coreTube 0)) k := fun k => by
    rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe]
    refine (f.pieceFrame_coreTube_zero _ q k).trans ?_
    rw [conjCLE_diskLine_frameField]
    exact (map_smul _ _ _).trans
      (congrArg (fun X : E3 => (![1, 1, -1] : Fin 3 → ℝ) k • X)
        (f.pieceFrame_coreTube_zero _ q k).symm)
  by_cases h : (((hfr (ContinuousLinearEquiv.refl ℝ ℂ)).toBasisAt
      (mem_univ (f.coreTube 0))).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      f.solidPiece.orientation.toFun (f.coreTube 0)
  · exact ⟨_, fun z => rfl,
      orientation_toBasisAt_eq_of_exists (hfr _) finrank_euclideanSpace_fin _ h⟩
  · exact ⟨_, fun z => Complex.norm_conj z,
      orientation_toBasisAt_eq_of_exists (hfr _) finrank_euclideanSpace_fin _
        (orientation_eq_of_reflection _ (by simp [Fin.prod_univ_three]) hrel h)⟩

/-- The degree of the field along the core against the class of the core. -/
private theorem exists_degree_tubeField_one :
    ∃ (θ : f.solidPiece.carrier → ℂ) (α : f.solidPiece.H →+ ℤ), α f.solidPieceCore = 1 ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ IsWindingHom θ (α.comp f.solidPiece.classMap) ∧
      IsTuraevClass.degree f.solidPiece.orientation d.isFrame θ (f.tubeField 1) = 1 / 2 := by
  obtain ⟨b₀, hb₀⟩ := f.exists_basis_solidPieceCore
  obtain ⟨τ, hτn, ho⟩ := f.exists_orientation_coreCover contDiff_cigar cigar_pos
  have hΦ := f.isSolidTorusCover_coreCover τ
  have he := hΦ.isLocalFrameOn_pieceFrame (s := 0) contDiff_cigar cigar_pos
  set a : ℝ := (2 * Real.pi)⁻¹
  have hper : Periodic (fun w : Fin 3 → ℝ => turn (a * w 0))
      (Pi.single 0 (2 * Real.pi / |(1 : ℝ)|)) :=
    fun w => turn_eq_turn_iff.2 ⟨1, by simp [a]; field_simp; ring⟩
  set θ := coverMap (f.coreCover τ) fun w : Fin 3 → ℝ => turn (a * w 0)
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ := hΦ.contMDiff_coverMap hper
    (contDiff_turn.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0)))
  have hθΦ : ∀ y, θ (f.coreCover τ y) = turn (a * y 0) := hΦ.coverMap_apply hper
  let e : (Circle × ℂ) ≃ₜ f.solidPiece.carrier :=
    (f.tubes.isOpenEmbedding_solidLift 0).isEmbedding.toHomeomorphOfSurjective
      (f.tubes.surjective_solidLift 0)
  let g : C(f.solidPiece.carrier, Circle × ℂ) := ⟨e.symm, e.symm.continuous⟩
  have hge : ∀ z, g (f.solidPieceMap z) = z := e.symm_apply_apply
  have hθg : θ = fun x => ((ContinuousMap.fst.comp g x : Circle) : ℂ) := funext fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    show _ = ((g (f.solidPieceMap _)).1 : ℂ)
    rw [hge, hθΦ, turn]
    show _ = ((Circle.exp (1 * y 0) : Circle) : ℂ)
    rw [Circle.coe_exp]
    congr 1
    simp [a]
    field_simp
  obtain ⟨wnd, hwnd⟩ := exists_addEquiv_isWindingHom_circle
  have hclass : (b₀.coord 0).toAddMonoidHom.comp f.solidPiece.classMap =
      wnd.toAddMonoidHom.comp (integralH1.map (ContinuousMap.fst.comp g)).toAddMonoidHom := by
    refine AddMonoidHom.ext fun c => ?_
    show b₀.coord 0 (f.solidPiece.classMap c) = wnd (integralH1.map (ContinuousMap.fst.comp g) c)
    obtain ⟨m, hm⟩ := integralH1.exists_zsmul_circleGenerator
      (integralH1.map (ContinuousMap.fst.comp g) c)
    have hid : f.solidPieceMap.comp g = ContinuousMap.id f.solidPiece.carrier :=
      ContinuousMap.ext e.apply_symm_apply
    have hc : f.solidPiece.classMap c = m • f.solidPieceCore := by
      conv_lhs => rw [show c = integralH1.map (f.solidPieceMap.comp g) c by
        rw [hid, integralH1.map_id]
        rfl]
      rw [integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl f.solidPieceMap).comp
        (homotopic_zeroSection g)), ← ContinuousMap.comp_assoc,
        integralH1.map_comp_apply, hm, map_zsmul, map_zsmul]
      rfl
    have hgen : wnd integralH1.circleGenerator = 1 := hwnd.apply_circleGenerator
    rw [hc, map_zsmul, ← hb₀, hm, map_zsmul, hgen]
    simp
  have hwind : IsWindingHom θ ((b₀.coord 0).toAddMonoidHom.comp f.solidPiece.classMap) := by
    rw [hclass, hθg]
    exact hwnd.comp_continuousMap (ContinuousMap.fst.comp g)
  refine ⟨θ, (b₀.coord 0).toAddMonoidHom, by simp [← hb₀], hθ, hwind, ?_⟩
  obtain ⟨hF, hF0⟩ := hΦ.pieceField_isSmooth (s := 0) contDiff_cigar cigar_pos
  set K₁ := {x | pieceExhaustion (f.coreCover τ) x ≤ 0}
  have hend : ∀ x ∉ K₁, ∃ u : Fin 3 → ℝ, Real.log 2 < u 2 ∧ 2 < Real.exp (2 * u 2) ∧
      f.coreCover τ (SolidTorus.endMap 0 u) = x := fun x hx => by
    obtain ⟨u, hu, hu', hux⟩ := hΦ.exists_endMap_eq_of_lt (s := 0) le_rfl (not_le.1 hx)
    exact ⟨u, by linarith, hu', hux⟩
  have hF2 : ∀ x ∉ K₁, direction he (pieceField (𝓡 3) (f.coreCover τ) cigar 0) x 2 = 0 :=
    fun x hx => by
      obtain ⟨u, -, hu, rfl⟩ := hend x hx
      rw [hΦ.direction_pieceField contDiff_cigar cigar_pos,
        direction_endFrame_endMap contDiff_cigar cigar_pos hu.le]
      rfl
  have hplane : ∀ x ∉ K₁, ∀ i : Fin 3, i ≠ 2 →
      d.isFrame.coeff 2 x (pieceFrame (𝓡 3) (f.coreCover τ) cigar 0 i x) = 0 := by
    intro x hx i hi
    obtain ⟨u, hu, hu', rfl⟩ := hend x hx
    set Ψ := f.coreCover τ ∘ SolidTorus.endMap 0
    have hlift : ∀ w : Fin 3 → ℝ,
        Ψ w = f.coreTube (w 0, (2⁻¹ : ℝ) • τ ⟨SolidTorus.endMap 0 w 1, SolidTorus.endMap 0 w 2⟩) :=
      fun w => by
        rw [show Ψ w = f.coreCover τ (SolidTorus.endMap 0 w) from rfl, ← f.coreTube_diskLine,
          diskLine_apply]
        rfl
    have hnorm : ∀ w : Fin 3 → ℝ, ‖(2⁻¹ : ℝ) • τ ⟨SolidTorus.endMap 0 w 1,
        SolidTorus.endMap 0 w 2⟩‖ = Real.exp (w 2 - Real.log 2) := fun w => by
      rw [norm_smul, hτn, Complex.norm_eq_sqrt_sq_add_sq, Real.exp_sub, Real.exp_log two_pos]
      have := coreDistSq_endMap 0 w
      simp [coreDistSq] at this
      simp [this, two_mul, Real.exp_add, div_eq_inv_mul, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hρ : d.exhaustion ∘ Ψ =ᶠ[𝓝 u] fun w => w 2 - Real.log 2 := by
      filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hu] with w hw
      rw [comp_apply, hlift, (f.exhaustion_coreTube d).2 ?_]
      · rw [show ‖((w 0, _) : ℝ × ℂ).2‖ = _ from hnorm w, Real.log_exp]
      · show 1 < ‖_‖
        rw [hnorm, Real.one_lt_exp_iff]
        linarith [show Real.log 2 < w 2 from hw]
    have hpos : 0 < d.exhaustion (Ψ u) := by
      rw [show d.exhaustion (Ψ u) = _ from hρ.eq_of_nhds]
      linarith
    rw [show f.coreCover τ (SolidTorus.endMap 0 u) = Ψ u from rfl] at *
    rw [f.coeff_two_eq_mfderiv d hpos]
    set v : Fin 3 → ℝ := fun k => normalTurn 0 u i k
    have hv2 : v 2 = 0 := by
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    have hsm : ContDiff ℝ ∞ (SolidTorus.endMap (0 : ℝ)) := contDiff_endMap
    have hX : (pieceFrame (𝓡 3) (f.coreCover τ) cigar 0 i (Ψ u) : E3) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Ψ u v := by
      rw [mfderiv_comp u (hΦ.mdifferentiableAt _)
        (hsm.differentiable (by simp) u).mdifferentiableAt, mfderiv_eq_fderiv]
      refine (hΦ.coverField_apply (periodic_endFrame i) _).trans ?_
      refine congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.coreCover τ) (SolidTorus.endMap 0 u)) ?_
      refine (endFrame_endMap hu'.le (cigar_eq_inv _ hu'.le) i).trans ?_
      conv_rhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin 3 → ℝ) by
        funext j; fin_cases j <;> simp [Fin.sum_univ_three]]
      exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)).symm
    rw [hX]
    refine (DFunLike.congr_fun (mfderiv_comp u (d.contMDiff_exhaustion.mdifferentiableAt (by simp))
      ((hΦ.mdifferentiableAt _).comp u (hsm.differentiable (by simp) u).mdifferentiableAt)).symm
        v).trans ?_
    rw [hρ.mfderiv_eq, mfderiv_eq_fderiv, ((hasFDerivAt_apply 2 u).sub_const _).fderiv]
    exact hv2
  rw [← f.pieceField_coreCover τ cigar, degree_eq_of_plane _ d.isFrame d.orientation_eq he ho hθ
      (fun x => hwind.2.1 x) hF hF0 (hΦ.isCompact_pieceExhaustion_le 0) hF2
      (fun x hx => hplane x hx 0 (by decide)) (fun x hx => hplane x hx 1 (by decide)),
    degree_eq_integral_of_horizontal _ he ho he hθ hF hF0 (hΦ.isCompact_pieceExhaustion_le 0) hF2,
    hΦ.integral_pieceField contDiff_cigar cigar_pos cigar_eq_inv he hθ hθΦ]
  simp [a]
  field_simp
  ring

/-- **The field of the core.**  A field which runs along the core at a rate of positive real
part, is tangent to every torus and is that of the datum on the end has class zero against the
core. -/
theorem exists_coreField {γ₀ : ℂ} (hγ₀ : 0 < γ₀.re) :
    ∃ W : f.solidPiece.Field, IsEndField d.isFrame d.endField W ∧
      (∀ x, 0 < d.exhaustion x →
        direction d.isFrame W x = direction d.isFrame d.endField x) ∧
      d.fieldClass f.solidPieceCore W = 0 ∧
      (∀ i y, ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ (W (f.solidPiece.endMap i (d.endCoord i) y) : E3) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i (d.endCoord i)) y v) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 / 2 → (W (f.coreTube p) : E3) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f.coreTube p (tubeVector γ₀ p.2) := by
  let i₀ : Fin f.solidPiece.numEnds := ⟨0, Nat.one_pos⟩
  set A := d.endCoord i₀
  set e₀ : Fin 3 → ℝ := Pi.single 0 1
  set γw : ℂ := ⟨2 * Real.pi * A e₀ 0, -(2 * Real.pi * A e₀ 1)⟩ with hγwdef
  have hγw : γw ≠ 0 := fun h => by
    have h0 : A e₀ = 0 := by
      funext k
      fin_cases k
      · simpa [γw, Real.pi_ne_zero] using congrArg Complex.re h
      · simpa [γw, Real.pi_ne_zero] using congrArg Complex.im h
      · simpa [e₀] using d.endCoord_two i₀ e₀
    simpa [e₀] using congrFun (A.map_eq_zero_iff.1 h0) 0
  have hγ₀' : γ₀ ≠ 0 := fun h => by simp [h] at hγ₀
  set l : ℂ → ℂ := fun z =>
    (coreCutoff z : ℂ) * Complex.log γ₀ + ((1 - coreCutoff z : ℝ) : ℂ) * Complex.log γw
  have hS : ContDiff ℝ ∞ coreCutoff := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_normSq.sub contDiff_const).div_const _))
  have hS01 : ∀ z, coreCutoff z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hSin : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → coreCutoff z = 1 := fun z hz => by
    rw [coreCutoff, Real.smoothTransition.zero_of_nonpos, sub_zero]
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hSout : ∀ z : ℂ, 1 < ‖z‖ → coreCutoff z = 0 := fun z hz => by
    rw [coreCutoff, Real.smoothTransition.one_of_one_le, sub_self]
    rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by norm_num)]
    nlinarith [norm_nonneg z]
  have hl : ContDiff ℝ ∞ l := ((Complex.ofRealCLM.contDiff.comp hS).mul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hS)).mul contDiff_const)
  set γ : ℂ → ℂ := fun z => Complex.exp (l z)
  set γ' : ℂ → ℂ := fun z => Complex.exp (l z / 2)
  have hl0 : l 0 = Complex.log γ₀ := by simp [l, hSin 0 (by norm_num)]
  have him : ∀ z, |(l z).im| ≤ Real.pi := fun z => by
    have h1 := abs_le.1 (Complex.abs_arg_le_pi γ₀)
    have h2 := abs_le.1 (Complex.abs_arg_le_pi γw)
    obtain ⟨hs0, hs1⟩ := hS01 z
    simp only [l, Complex.add_im, Complex.im_ofReal_mul, Complex.log_im]
    rw [abs_le]
    constructor <;> nlinarith
  have harg : |Complex.arg γ₀| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hγ₀)
  have hhalf : 0 < (γ' 0).re := by
    simp only [γ', hl0, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    rw [show (Complex.log γ₀ / 2).im = Complex.arg γ₀ / 2 by simp [Complex.log_im]]
    constructor <;> linarith [abs_lt.1 harg, Real.pi_pos]
  have hγ0 : γ 0 = γ₀ := by simp [γ, hl0, Complex.exp_log hγ₀']
  have hne : ∀ (w : ℂ) (c : ℝ), |w.im| ≤ Real.pi / 2 → 0 < c → Complex.exp w ≠ -(c : ℂ) :=
    fun w c hw hc h => by
      have h1 := congrArg Complex.re h
      simp only [Complex.exp_re, Complex.neg_re, Complex.ofReal_re] at h1
      nlinarith [Real.exp_pos w.re, Real.cos_nonneg_of_mem_Icc
        (show w.im ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from abs_le.1 hw)]
  have him2 : ∀ z, |(l z / 2).im| ≤ Real.pi / 2 := fun z => by
    rw [show (l z / 2).im = (l z).im / 2 by simp, abs_div, abs_two]
    linarith [him z]
  set W := f.tubeField γ
  have hWs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) f.solidPiece.carrier) :=
    f.contMDiff_tubeField (Complex.contDiff_exp.comp hl)
  have hW0 : ∀ x, W x ≠ 0 :=
    f.tubeField_ne_zero (fun z => Complex.exp_ne_zero _) (by rw [hγ0]; exact hγ₀.ne')
  have hdir : ∀ x, 0 < d.exhaustion x →
      direction d.isFrame W x = direction d.isFrame d.endField x := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq hx
    obtain rfl : i = i₀ := Fin.ext (Nat.lt_one_iff.1 i.2)
    have hx2 : 1 < ‖(endLift (A y)).2‖ := by
      rw [norm_snd_endLift, Real.one_lt_exp_iff, d.endCoord_two]
      exact hy
    set x₀ := f.solidPiece.endMap i₀ (d.endCoord i₀) y
    set n := direction d.isFrame d.endField x₀
    have hW : (W x₀ : E3) = flatField d.isFrame d.endField 0 x₀ := by
      rw [show (W x₀ : E3) = W (f.coreTube (endLift (A y))) by
          rw [← f.endMap_eq_coreTube d i₀ y],
        show W (f.coreTube (endLift (A y))) = _ from f.tubeField_coreTube γ _]
      simp only [γ, l, hSout _ hx2, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one,
        one_mul, zero_add, Complex.exp_log hγw]
      exact (f.mfderiv_endMap_eq_coreTube d i₀ y e₀ (by simp [e₀]) hγwdef).symm.trans
        (d.mfderiv_endMap i₀ y hy 0)
    have hc : ∀ k, d.isFrame.coeff k x₀ (W x₀) = n k := fun k => by
      rw [show W x₀ = flatField d.isFrame d.endField 0 x₀ from hW, flatField,
        d.isFrame.coeff_sum_smul (mem_univ _)]
      fin_cases k <;> simp [axisTurn, n, x₀, d.direction_two _ hx]
    obtain ⟨c, hc0, hcn⟩ := exists_direction_eq_smul d.isFrame d.endField (d.isEndField.ne_zero x₀)
    refine direction_eq_of_coeff_eq_mul d.isFrame d.isFrame hc0 fun k => ?_
    rw [hc, show n = _ from hcn, Pi.smul_apply, smul_eq_mul, frameCoords_apply]
  have hWe : IsEndField d.isFrame d.endField W :=
    ⟨hWs, hW0, _, d.isCompact_le 0, fun x hx => hdir x (not_le.1 hx)⟩
  refine ⟨W, hWe, hdir, ?_, fun i y => ?_, fun p hp => ?_⟩
  · obtain ⟨θ, α, hα1, hθ, hwind, hdeg⟩ := f.exists_degree_tubeField_one d
    have hθ1 : ∀ x, ‖θ x‖ = 1 := hwind.2.1
    have hW : IsTuraevClass.degree f.solidPiece.orientation d.isFrame θ W = 1 / 2 := by
      refine Eq.trans ?_ hdeg
      rw [f.degree_tubeField_eq d hθ hθ1 (γ := γ) (γ' := γ') (Complex.contDiff_exp.comp hl)
        (Complex.contDiff_exp.comp (hl.div_const 2)) (fun z => Complex.exp_ne_zero _)
        (fun z => Complex.exp_ne_zero _) (by rw [hγ0]; exact hγ₀) hhalf fun z c hc h => ?_]
      · refine f.degree_tubeField_eq d hθ hθ1 (Complex.contDiff_exp.comp (hl.div_const 2))
          contDiff_const (fun z => Complex.exp_ne_zero _) (fun z => one_ne_zero) hhalf one_pos
          fun z c hc h => ?_
        refine hne (l z / 2) c⁻¹ (him2 z) (inv_pos.2 hc) ?_
        have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
        rw [Complex.ofReal_inv, neg_inv]
        exact eq_inv_of_mul_eq_one_right h.symm
      · refine hne (-(l z / 2)) c (by rw [Complex.neg_im, abs_neg]; exact him2 z) hc ?_
        have h' : Complex.exp (l z / 2) = -(c : ℂ) * Complex.exp (l z) := h
        rw [show -(l z / 2) = l z / 2 - l z by ring, Complex.exp_sub, h',
          mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
    have := f.preconnectedSpace_solidPiece
    have : ConnectedSpace f.solidPiece.carrier := ⟨⟨f.coreTube 0⟩⟩
    have := ChartedSpace.locallyPathConnectedSpace E3 f.solidPiece.carrier
    have : PathConnectedSpace f.solidPiece.carrier :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hdeg : ∀ j, d.degree W j = (b.coord j f.solidPieceCore : ℝ) / 2 := fun j => by
      have hh : ∑ _l : Unit, b.coord j f.solidPieceCore • α.comp f.solidPiece.classMap =
          (b.coord j).toAddMonoidHom.comp f.solidPiece.classMap := by
        refine AddMonoidHom.ext fun y => ?_
        obtain ⟨k, hk, -⟩ := f.existsUnique_zsmul_solidPieceCore (f.solidPiece.classMap y)
        simp [← hk, map_zsmul, hα1, mul_comm]
      show IsTuraevClass.degree _ d.isFrame (d.circleMap j) W = _
      rw [degree_eq_sum (ι := Unit) f.solidPiece.orientation d.isFrame d.orientation_eq d.isFrame
        hWs hW0 (d.isCompact_le 0) (fun x hx => f.direction_two_tubeField d γ (not_le.1 hx))
        (fun _ => hθ) (fun _ => hwind) (d.contMDiff_circleMap j)
        (fun _ => b.coord j f.solidPieceCore) (hh ▸ d.isWindingHom_circleMap j)]
      simp only [Finset.univ_unique, Finset.sum_singleton, hW]
      ring
    simp [TorusManifold.Data.fieldClass, hdeg]
  · set Ai := d.endCoord i
    set z := (endLift (Ai y)).2
    set w : Fin 3 → ℝ := ![(γ z).re / (2 * Real.pi), -((γ z).im / (2 * Real.pi)), 0]
    have hv : Ai.symm w 2 = 0 := by
      rw [← d.endCoord_two i (Ai.symm w), ContinuousLinearEquiv.apply_symm_apply]
      rfl
    refine ⟨Ai.symm w, hv, ?_⟩
    rw [f.mfderiv_endMap_eq_coreTube d i y (Ai.symm w) hv (γ := γ z) ?_,
      show W (f.solidPiece.endMap i Ai y) = W (f.coreTube (endLift (Ai y))) by
        rw [← f.endMap_eq_coreTube d i y]]
    · exact f.tubeField_coreTube γ _
    · rw [ContinuousLinearEquiv.apply_symm_apply]
      apply Complex.ext <;> simp [w] <;> field_simp
  · rw [show (W (f.coreTube p) : E3) = _ from f.tubeField_coreTube γ p]
    simp [γ, l, hSin _ hp, Complex.exp_log hγ₀']

end SeibergWitten.TorsionSide.TorusFilling

end
