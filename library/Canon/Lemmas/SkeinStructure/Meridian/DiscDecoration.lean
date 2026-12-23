/-
Decorated meridians on the empty solid torus.
-/
import Canon.Lemmas.SkeinStructure.Interface.TorusMaps
import Canon.Lemmas.SkeinStructure.Meridian.EmptyLink
import Canon.Lemmas.SkeinStructure.SolidTorus.CollarAction

/-!
# Decorated meridians on the empty solid torus

A link decorating a curve of slope `(0, ± 1)` of the boundary, glued into the collar, lies in an
open half of the solid torus around a meridian disc, an image of space.  So when the skein of
space is spanned by the empty link, it acts on the empty link by a scalar.

## Main results

* `SkeinStructure.exists_smul_collarAction_decorate_meridian`: the decorated meridian on the empty
  link is a multiple of the empty link.
-/

open scoped Manifold ContDiff
open Set Function Real Skein Homfly Homfly.TorusPlacement Matrix

noncomputable section

namespace SkeinStructure

/-- The squeeze of space into the slab `|z| < π / 2`. -/
def squeezeSlab (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, Real.arctan (p 2)]

/-- The squeeze into the slab is smooth. -/
theorem contDiff_squeezeSlab : ContDiff ℝ ∞ squeezeSlab := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp only [squeezeSlab, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | fun_prop
      | exact Real.contDiff_arctan.comp (by fun_prop)

/-- The squeeze into the slab keeps the orientation. -/
theorem preserves_squeezeSlab :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      squeezeSlab := fun p => by
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toLpLin 2 2
      !![(1 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1 / (1 + p 2 ^ 2)]).toContinuousLinearMap with hD
  have hf : HasFDerivAt squeezeSlab D p := by
    refine (hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i => ?_))
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact (PiLp.hasFDerivAt_apply 2 p 0).congr_fderiv (ContinuousLinearMap.ext fun u => by
        simp [hD, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [squeezeSlab])
    · exact (PiLp.hasFDerivAt_apply 2 p 1).congr_fderiv (ContinuousLinearMap.ext fun u => by
        simp [hD, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [squeezeSlab])
    · exact (PiLp.hasFDerivAt_apply 2 p 2).arctan.congr_fderiv (ContinuousLinearMap.ext fun u => by
        simp [hD, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => by simp [squeezeSlab])
  have hdet : 0 < (fderiv ℝ squeezeSlab p).det := by
    have h : (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Matrix.toLpLin 2 2 !![(1 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1 / (1 + p 2 ^ 2)] := rfl
    rw [hf.fderiv, ContinuousLinearMap.det, h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
      Matrix.det_fin_three]
    simp
    positivity
  exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet

/-- Space as an open neighbourhood of a meridian disc of the solid torus. -/
def discSpace (p : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  meridianBall (squeezeSlab p)

/-- The neighbourhood in coordinates. -/
theorem discSpace_apply (p : EuclideanSpace ℝ (Fin 3)) :
    discSpace p = ((Circle.exp (-Real.arctan (p 2)), p 0), -p 1) := by
  simp [discSpace, squeezeSlab, meridianBall_apply]

/-- The neighbourhood is smooth. -/
theorem contMDiff_discSpace :
    ContMDiff (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ discSpace :=
  contMDiff_meridianBall.comp contDiff_squeezeSlab.contMDiff

/-- The neighbourhood is embedded. -/
theorem injective_discSpace : Injective discSpace := by
  intro p q h
  simp only [discSpace_apply, Prod.mk.injEq, neg_inj] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.1.1
  have hp := Real.neg_pi_div_two_lt_arctan (p 2)
  have hp' := Real.arctan_lt_pi_div_two (p 2)
  have hq := Real.neg_pi_div_two_lt_arctan (q 2)
  have hq' := Real.arctan_lt_pi_div_two (q 2)
  obtain rfl : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rcases le_abs.1 h1 with h1 | h1 <;> nlinarith [Real.pi_pos]
  have h2 : p 2 = q 2 := Real.arctan_injective (by simpa using hm)
  ext i
  fin_cases i
  · exact h.1.2
  · exact h.2
  · exact h2

/-- The neighbourhood keeps the orientation. -/
theorem preserves_discSpace :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation annulusOrientation)
      discSpace := fun p =>
  Manifold.Orientation.PreservesAt.comp (preserves_meridianBall (squeezeSlab p))
    (preserves_squeezeSlab p) (contMDiff_meridianBall.mdifferentiableAt (by simp))
    (contDiff_squeezeSlab.contMDiff.mdifferentiableAt (by simp))

/-- The lift to space of the decoration of the curve of slope `(0, σ)`: the angle of the link
becomes the angle around the meridian and the coordinate across it the height. -/
def discLift (σ : ℤ) (x : (Circle × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (Collar.lift x.2) * ((x.1.1 ^ σ : Circle) : ℂ).re,
    Real.exp (Collar.lift x.2) * ((x.1.1 ^ σ : Circle) : ℂ).im, (σ : ℝ) * x.1.2]

/-- The lift to space is smooth. -/
theorem contMDiff_discLift {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (discLift σ) := by
  have hz : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ σ := by
    rcases hσ with rfl | rfl
    · simp only [zpow_one]
      exact contMDiff_id
    · simp only [_root_.zpow_neg, zpow_one]
      exact contMDiff_inv (𝓡 1) ∞
  have := finrank_real_complex_fact'
  have hw : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun x : (Circle × ℝ) × ℝ => ((x.1.1 ^ σ : Circle) : ℂ) :=
    (contMDiff_coe_sphere (n := 1) (E := ℂ) (m := ∞)).comp
      (hz.comp (contMDiff_fst.comp contMDiff_fst))
  have hR : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun x : (Circle × ℝ) × ℝ => Real.exp (Collar.lift x.2) :=
    (Real.contDiff_exp.comp Collar.contDiff_lift).contMDiff.comp contMDiff_snd
  have hy : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun x : (Circle × ℝ) × ℝ => x.1.2 := contMDiff_snd.comp contMDiff_fst
  have hF : ContDiff ℝ ∞ fun q : (ℂ × ℝ) × ℝ =>
      (!₂[q.1.2 * q.1.1.re, q.1.2 * q.1.1.im, (σ : ℝ) * q.2] : EuclideanSpace ℝ (Fin 3)) := by
    have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · simpa using (contDiff_snd.comp contDiff_fst).mul (hre.comp (contDiff_fst.comp contDiff_fst))
    · simpa using (contDiff_snd.comp contDiff_fst).mul (him.comp (contDiff_fst.comp contDiff_fst))
    · simpa using contDiff_const.mul contDiff_snd
  exact hF.contMDiff.comp ((hw.prodMk_space hR).prodMk_space hy)

/-- A decorated meridian in the collar is the neighbourhood of a disc after the lift. -/
theorem outer_slopeEmbedding_meridian {γ : SpecialLinearGroup (Fin 2) ℤ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (h00 : γ 0 0 = 0) (h01 : γ 0 1 = -σ) (h10 : γ 1 0 = σ)
    (h11 : γ 1 1 = 0) (x : (Circle × ℝ) × ℝ) :
    Collar.outer Lens.shell (slopeEmbedding γ x) = discSpace (discLift σ x) := by
  have he : slopeEmbedding γ x =
      ((Circle.exp (-Real.arctan ((σ : ℝ) * x.1.2)), x.1.1 ^ σ), x.2) := by
    rcases hσ with rfl | rfl <;>
      simp [slopeEmbedding, thickMatrix, axisAnnulus, h00, h01, h10, h11, Circle.exp_neg,
        Real.arctan_neg]
  simp [Collar.outer, he, Lens.shell, discSpace_apply, discLift]

/-- The lift of a family of bands is a family of bands. -/
theorem isBandFamily_discLift {γ : SpecialLinearGroup (Fin 2) ℤ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (h00 : γ 0 0 = 0) (h01 : γ 0 1 = -σ) (h10 : γ 1 0 = σ)
    (h11 : γ 1 1 = 0) {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    IsBandFamily (𝓡 3) fun i p => discLift σ (b i p) := by
  obtain ⟨hl, hinj, ho, -⟩ := Lens.isCollarOfEnd_shell
  have hg := outer_slopeEmbedding_meridian hσ h00 h01 h10 h11
  have houter : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation annulusOrientation) (Collar.outer Lens.shell) :=
    Collar.preserves_level hl.contMDiff ho Collar.contDiff_lift Collar.deriv_lift_pos
  have houtersm : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (Collar.outer Lens.shell) :=
    Collar.contMDiff_level hl.contMDiff Collar.contDiff_lift
  have hgpres : (thickenedOrientation annulusOrientation).Preserves
      (thickenedOrientation annulusOrientation) (Collar.outer Lens.shell ∘ slopeEmbedding γ) :=
    fun x => Manifold.Orientation.PreservesAt.comp (houter (slopeEmbedding γ x))
      (preserves_slopeEmbedding γ x) (houtersm.mdifferentiableAt (by simp))
      ((contMDiff_slopeEmbedding γ).mdifferentiableAt (by simp))
  have houterinj : Injective (Collar.outer Lens.shell) :=
    Collar.injective_level hinj Collar.deriv_lift_pos
  have hginj : Injective (Collar.outer Lens.shell ∘ slopeEmbedding γ) :=
    houterinj.comp (injective_slopeEmbedding γ)
  refine hb.comp_of_injOn (contMDiff_discLift hσ) (fun x _ y _ e => hginj ?_) (fun x _ => ?_)
    fun x _ => BoundarylessManifold.isInteriorPoint
  · simp only [Function.comp_apply, hg, e]
  · have hi := injective_mfderiv_of_preserves hgpres x
    rw [show Collar.outer Lens.shell ∘ slopeEmbedding γ = discSpace ∘ discLift σ from
      funext hg, mfderiv_comp x (contMDiff_discSpace.mdifferentiableAt (by simp))
        ((contMDiff_discLift hσ).mdifferentiableAt (by simp))] at hi
    exact Injective.of_comp hi

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A decorated meridian acts on the empty link of the solid torus by a scalar, provided the skein
of space is spanned by the empty link. -/
theorem exists_smul_collarAction_decorate_meridian
    (hspace : ∀ y : FramedSkein (Manifold.Orientation.euclidean 3) a z δ, ∃ c : R,
      y = c • FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _))
    {γ : SpecialLinearGroup (Fin 2) ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (h00 : γ 0 0 = 0)
    (h01 : γ 0 1 = -σ) (h10 : γ 1 0 = σ) (h11 : γ 1 1 = 0)
    (x : FramedSkeinAlgebra annulusOrientation a z δ) :
    ∃ c : R, FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell
        (TorusAlgebra.decorate a z δ γ x) (1 : FramedSkeinAlgebra annulusOrientation a z δ) =
      c • (1 : FramedSkeinAlgebra annulusOrientation a z δ) := by
  set L : FramedSkeinAlgebra annulusOrientation a z δ →ₗ[R]
      FramedSkeinAlgebra annulusOrientation a z δ :=
    ((FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell).flip
      (1 : FramedSkeinAlgebra annulusOrientation a z δ)).comp (TorusAlgebra.decorate a z δ γ)
  suffices h : (Submodule.span R {(1 : FramedSkeinAlgebra annulusOrientation a z δ)}).mkQ.comp L =
      0 by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h x))
    exact ⟨c, hc.symm⟩
  refine FramedSkein.hom_ext fun n b hb => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  have hb' := isBandFamily_discLift hσ h00 h01 h10 h11 hb
  obtain ⟨c, hc⟩ := hspace (FramedSkein.mk _ a z δ _ hb')
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  have hmap := congrArg (FramedSkein.map a z δ contMDiff_discSpace injective_discSpace
    preserves_discSpace) hc
  rw [map_smul, FramedSkein.map_mk, FramedSkein.map_mk] at hmap
  have hempty : FramedSkein.mk (thickenedOrientation annulusOrientation) a z δ
      (fun i p => discSpace ((Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) i p))
      ((IsBandFamily.of_fin_zero _).comp_of_preserves contMDiff_discSpace injective_discSpace
        preserves_discSpace) = (1 : FramedSkeinAlgebra annulusOrientation a z δ) :=
    FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _)
      fun i => i.elim0)
  rw [hempty] at hmap
  refine hmap.symm.trans ?_
  obtain ⟨hbc, he⟩ := collarAction_mk a z δ Lens.isCollarOfEnd_shell
    (hb.comp_of_preserves (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
      (preserves_slopeEmbedding γ)) (IsBandFamily.of_fin_zero Fin.elim0)
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  · exact FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _
      (finCongr (Nat.add_zero n).symm) fun i => by
        have hi : finCongr (Nat.add_zero n).symm i = Fin.castAdd 0 i := Fin.ext rfl
        rw [hi, Fin.append_left]
        exact funext fun p => (outer_slopeEmbedding_meridian hσ h00 h01 h10 h11 (b i p)).symm)
  · simp only [L, LinearMap.comp_apply, LinearMap.flip_apply]
    rw [decorate_mk]
    rfl

end SkeinStructure

end
