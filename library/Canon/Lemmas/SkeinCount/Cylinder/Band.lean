/-
The framed boundaries of the discs of the standing cylinder.
-/
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.SkeinCount.Cylinder.Discs
import Canon.Lemmas.SkeinCount.DiscBoundary
import Canon.Skein.FramedSkeinModule

/-!
# The boundaries of the discs

The boundary of each disc of the standing cylinder, framed by the vector field, is a band about a
circle, and these bands are isotopic to each other.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- The stretching of the plane by `exp a`, followed by the move along the third axis by `b`. -/
def moved (q : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.exp q.1 * x 0, Real.exp q.1 * x 1, x 2 + q.2]

theorem contDiff_moved : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
    moved p.1 p.2 := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => p.2 k :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have he : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => Real.exp p.1.1 :=
    Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · exact he.mul (hk 0)
  · exact he.mul (hk 1)
  · exact (hk 2).add (contDiff_snd.comp contDiff_fst)

theorem moved_moved (q : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : moved (-q) (moved q x) = x := by
  have h : Real.exp (-q.1) * Real.exp q.1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ext k
  fin_cases k <;> simp [moved, ← mul_assoc, h]

theorem planar_moved (q : ℝ × ℝ) (i : Fin 1) (p : ℝ × ℝ) :
    planar (moved q (Disc.band i p)) =
      (Real.exp q.1 : ℂ) * Complex.exp ((2 * Real.pi * p.1 : ℝ) * Complex.I) := by
  rw [planar_apply]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The band about the boundary of the disc `z ↦ (z, a, b)`. -/
def bandAt (q : ℝ × ℝ) (i : Fin 1) (p : ℝ × ℝ) : space :=
  ⟨moved q (Disc.band i p), by
    rw [mem_space, planar_moved]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Complex.exp_ne_zero _)⟩

theorem isBandFamily_bandAt (q : ℝ × ℝ) : Skein.IsBandFamily (𝓡 3) (bandAt q) := by
  have h : ∀ q, ContDiff ℝ ∞ (moved q) := fun q =>
    contDiff_moved.comp (contDiff_const.prodMk contDiff_id)
  refine .of_subtype_val (Disc.isBandFamily.comp_of_injOn (h q).contMDiff
    (Function.LeftInverse.injective (moved_moved q)).injOn (fun x _ => ?_)
    fun x _ => BoundarylessManifold.isInteriorPoint)
  exact Skein.injective_mfderiv_of_leftInverse ((h q).contMDiff.mdifferentiableAt (by simp))
    ((h (-q)).contMDiff.mdifferentiableAt (by simp)) (moved_moved q)

theorem mfderiv_bandAt (q : ℝ × ℝ) (i : Fin 1) (θ : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (bandAt q i) (θ, 0) (0, 1)) =
      Flat.field := by
  have h := mfderiv_comp (θ, (0 : ℝ)) (g := Subtype.val) (f := bandAt q i) (I := 𝓘(ℝ, ℝ × ℝ))
    (I' := 𝓡 3) (I'' := 𝓡 3) (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      (((isBandFamily_bandAt q).1 i).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  refine (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).symm.trans ?_
  have h' : HasFDerivAt (fun p => ((bandAt q i p : space) : EuclideanSpace ℝ (Fin 3)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Subtype.val ∘ bandAt q i) (θ, 0)) (θ, 0) :=
    (((isBandFamily_bandAt q).subtype_val.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.hasFDerivAt
  have hline := h'.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ)))
  refine hline.unique ((((hasDerivAt_id (0 : ℝ)).smul_const Flat.field).const_add
    (moved q (Disc.band i (θ, 0)))).congr_deriv (one_smul _ _) |>.congr_of_eventuallyEq
      (.of_forall fun t => ?_))
  ext k
  fin_cases k <;> simp [bandAt, moved, Disc.band, Flat.field, add_comm]

/-- The band is the boundary of the disc, framed by the vector field. -/
theorem isBoundaryBand_bandAt (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).IsBoundaryBand standing.toBraneFamily s (bandAt q) := by
  obtain ⟨-, γ, h1, h2, h3⟩ := Disc.isBoundaryBand
  refine ⟨isBandFamily_bandAt q, γ, h1, h2, fun k θ => ⟨?_, 1, 0, one_pos, ?_⟩⟩
  · have h := (h3 k θ).1
    have h' : Flat.real (Disc.band k (θ, 0)) = Disc.discMap (γ k θ) := h
    rw [Disc.discMap_boundary ((h1 k).2 θ).2.1] at h'
    have h4 := Flat.real_injective h'
    refine Eq.trans ?_ (discAt_apply q (γ k θ)).symm
    have hv : val (γ k θ) = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := by
      refine Complex.ext ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re]
        exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h4).symm
      · rw [Complex.exp_ofReal_mul_I_im]
        exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h4).symm
    have hn : ‖planar (bandAt q k (θ, 0)).1‖ = Real.exp q.1 := by
      refine (congrArg _ (planar_moved q k (θ, 0))).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hv]
    show cylinderFun 1 _ = _
    rw [cylinderFun, hn, Real.log_exp]
    have hp : planar (bandAt q k (θ, 0)).1 = _ := planar_moved q k (θ, 0)
    rw [hp, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel (Real.exp_pos _).ne',
      Complex.ofReal_one, one_mul]
    simp [bandAt, moved, Disc.band]
  · rw [mfderiv_bandAt, one_smul, zero_smul, add_zero]
    rfl

/-- The boundary of the discs, up to isotopy. -/
def core : Skein.OrientedLinkClass (𝓡 3) space :=
  .mk (bandAt 0) (isBandFamily_bandAt 0)

/-- All the bands are isotopic. -/
theorem mk_bandAt (q : ℝ × ℝ) :
    Skein.OrientedLinkClass.mk (bandAt q) (isBandFamily_bandAt q) = core := by
  refine Quotient.sound (.rel _ _ ⟨fun u => bandAt ((1 - u) • q), Equiv.refl _, fun _ => 1,
    fun i => ?_, fun u _ => isBandFamily_bandAt _, fun _ => abs_one, ?_, fun i s t => ?_⟩)
  · refine (ContMDiff.subtypeVal_comp_iff space _).1 (ContDiff.contMDiff ?_)
    exact contDiff_moved.comp (((contDiff_const.sub contDiff_fst).smul contDiff_const).prodMk
      ((Disc.contDiff_band i).comp contDiff_snd))
  · simp
  · simp

end SkeinsOnBranes.Cylinder
