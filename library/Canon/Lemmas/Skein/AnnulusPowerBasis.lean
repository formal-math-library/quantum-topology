/-
The powers of the core are a basis of the skein algebra of the annulus.
-/
import Canon.Surface.Annulus
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.UnknotComplement.ThickAnnulus
import Canon.Lemmas.Skein.UnknotComplement.MeridianCore
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The skein algebra of the annulus

The thickened annulus `(S¹ × ℝ) × ℝ` is a solid torus, and its Kauffman bracket skein module is
an algebra, the skein algebra of the annulus, one link placed above the other.  The powers of
the class `α` of the core circle `S¹ × 0` of the annulus, which are the classes of its parallel
copies at different heights, form a basis of this algebra over the ring of coefficients: the
skein algebra of the annulus is the algebra of polynomials in `α`.

The proof carries the basis of the skein module of the complement of the great circle of the
3-sphere (`Skein.UnknotComplement.exists_basis_collarAction_pow_empty`) along a diffeomorphism
of this complement onto the thickened annulus
(`Skein.UnknotComplement.exists_diffeomorph_thickAnnulus`), which takes the parallel copies of
the core to parallel copies of the core.

## Main definitions and results

* `Skein.exists_map_collarAction_pow_empty_eq_annulus_core_pow`: the diffeomorphism of the solid
  torus onto the thickened annulus carries the parallel copies of the longitude to the powers of
  the class of the core.
* `Skein.exists_basis_annulus_core_pow`: the powers of the class of the core are a basis.
* `Skein.bijective_aeval_annulus_core`: the polynomials in the class of the core.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein

/-- The image of `Skein.annulusCoreParam` is the core circle `S¹ × 0`. -/
theorem range_annulusCoreParam :
    range annulusCoreParam = range fun a : Circle => (a, (0 : ℝ)) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * π * t), rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective a
    refine ⟨s / (2 * π), ?_⟩
    have h : 2 * π * (s / (2 * π)) = s := by
      field_simp
    rw [annulusCoreParam, h]

/-- `Skein.annulusCoreParam` has period `1`. -/
theorem periodic_annulusCoreParam : Periodic annulusCoreParam 1 := by
  intro t
  have h : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  rw [annulusCoreParam, annulusCoreParam, h]

/-- `Skein.annulusCoreParam` is smooth. -/
theorem contMDiff_annulusCoreParam :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ annulusCoreParam :=
  (contMDiff_circleExp.comp
    ((contDiff_const.mul contDiff_id).contMDiff (f := fun t : ℝ => 2 * π * t))).prodMk
    contMDiff_const

/-- `Skein.annulusCoreParam` is an immersion: its differential vanishes at no time. -/
theorem mfderiv_annulusCoreParam_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusCoreParam t ≠ 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t :=
    ((contMDiff_circleExp (m := 1)).comp
      ((contDiff_const.mul contDiff_id).contMDiff (f := fun t : ℝ => 2 * π * t))).mdifferentiableAt
        one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) t :=
    mdifferentiableAt_const
  intro h0
  have hprod : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) annulusCoreParam t =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t).prod
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) t) :=
    mfderiv_prodMk hd hc
  have h1 : ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t).prod
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) t)) (1 : ℝ) = 0 := by
    rw [← hprod, h0]
    rfl
  have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) = 0 := congrArg Prod.fst h1
  rw [Torus.mfderiv_circleExp_comp_mul] at h2
  exact smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Manifold.circleExpVelocity_ne_zero _) h2

/-- Two parameters give the same point of the core circle only if they differ by an integer. -/
theorem annulusCoreParam_eq {t t' : ℝ} (h : annulusCoreParam t = annulusCoreParam t') :
    ∃ k : ℤ, t' = t + k := by
  have h1 : Circle.exp (2 * π * t) = Circle.exp (2 * π * t') := congrArg Prod.fst h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨-m, ?_⟩
  have hpi : (2 * π) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2 : 2 * π * t = 2 * π * (t' + m) := by rw [hm]; ring
  have h3 : t = t' + m := mul_left_cancel₀ hpi h2
  rw [h3]
  push_cast
  ring

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The `k`-th power of the class of the core circle of the annulus is the class of its `k`
parallel copies: of any framed link of the thickened annulus whose underlying set is the product
of the core circle with the `k` parallel strips of heights. -/
theorem curveClass_annulus_core_pow (k : ℕ)
    {L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)}
    (hL : (L : Set ((Circle × ℝ) × ℝ)) = range annulusCoreParam ×ˢ parallelStrip k) :
    curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ k =
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A L := by
  have hγ := contMDiff_annulusCoreParam
  have hγp := periodic_annulusCoreParam
  have himm := mfderiv_annulusCoreParam_ne_zero
  have hinjγ : ∀ t t', annulusCoreParam t = annulusCoreParam t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => annulusCoreParam_eq e
  have hint : ∀ t, ((𝓡 1).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (annulusCoreParam t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  obtain ⟨K, hK⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinjγ hint 1
  have hK' : (K : Set ((Circle × ℝ) × ℝ)) = range annulusCoreParam ×ˢ Icc (-1) 1 := by
    rw [hK, parallelStrip_one]
    congr 1
    ext t
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
  rw [curveClass_eq_mk_of_coe_eq annulusOrientation R A
      (by rw [hK', range_annulusCoreParam] : (K : Set ((Circle × ℝ) × ℝ)) = _),
    ← mk_prod_parallelStrip_eq_pow annulusOrientation R A hγ hγp himm hinjγ hint hK' k L hL]

open Knot.SphereTube in
/-- **The solid torus is the thickened annulus.**  Let the thickened torus be the collar
`Skein.tubeCollar (Knot.SphereTube.tube 0)` of the end of the solid torus, the complement of
the great circle of the 3-sphere, through which the skein algebra of the torus acts on the skein
module of the solid torus.  There is a diffeomorphism `Ξ` of the solid torus onto the thickened
annulus `(S¹ × ℝ) × ℝ` which preserves the orientations, induces a bijection of the skein
modules, and takes the class of `k` parallel copies of the longitude `(1, 0)` of the torus
pushed into the solid torus, the image `(1, 0)ᵏ · ∅` of `(1, 0)ᵏ`, to the `k`-th power of the
class of the core circle of the annulus, for every `k ≥ 0`. -/
theorem exists_map_collarAction_pow_empty_eq_annulus_core_pow
    {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0))) :
    ∃ Ξ : greatCircle.complement → (Circle × ℝ) × ℝ,
      ContMDiff (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ Ξ ∧ Bijective Ξ ∧
      o.Preserves (thickenedOrientation annulusOrientation) Ξ ∧
      Bijective (SkeinModule.map o (thickenedOrientation annulusOrientation) R A Ξ) ∧
      ∀ k : ℕ, SkeinModule.map o (thickenedOrientation annulusOrientation) R A Ξ
          ((collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅)) =
        curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ k := by
  obtain ⟨Ξ, hloc, hbij, hpres, hval⟩ := UnknotComplement.exists_diffeomorph_thickAnnulus o
  change o.Preserves (thickenedOrientation annulusOrientation) Ξ at hpres
  -- the homomorphism of skein modules induced by the diffeomorphism is onto
  have hsurj : Surjective (SkeinModule.map o (thickenedOrientation annulusOrientation) R A Ξ) :=
    SkeinModule.surjective_map_of_forall_exists_family hloc.contMDiff hbij.1 hpres
      (fun K _ => ⟨fun _ => id, fun _ => id, contMDiff_snd, fun _ _ => contMDiff_id,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun x _ => hbij.2 x⟩) R A
  -- it is injective, the inverse diffeomorphism inducing a left inverse
  set D := hloc.diffeomorphOfBijective hbij with hD
  have hDΞ : ∀ x, D.symm (Ξ x) = x := fun x => D.symm_apply_apply x
  have hΞD : ∀ y, Ξ (D.symm y) = y := fun y => D.apply_symm_apply y
  have hΘpres : (thickenedOrientation annulusOrientation).Preserves o D.symm := by
    intro y
    have h1 : o.PreservesAt (thickenedOrientation annulusOrientation) Ξ (D.symm y) :=
      hpres (D.symm y)
    have h2 : o.PreservesAt o (D.symm ∘ Ξ) (D.symm y) := by
      have : (D.symm ∘ Ξ) = id := funext hDΞ
      rw [this]
      exact Manifold.Orientation.preservesAt_id o _
    have h3 := Manifold.Orientation.PreservesAt.of_comp_right h1 h2
      (by
        rw [hΞD]
        exact (D.symm.contMDiff.mdifferentiable (by simp)) y)
      ((hloc.contMDiff.mdifferentiable (by simp)) _)
    rwa [hΞD] at h3
  have hleft : ∀ y, SkeinModule.map (thickenedOrientation annulusOrientation) o R A D.symm
      (SkeinModule.map o (thickenedOrientation annulusOrientation) R A Ξ y) = y := by
    intro y
    have hy : y ∈ Submodule.span R (range (SkeinModule.mk o R A)) := by
      rw [SkeinModule.span_range_mk]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, rfl⟩ := hy
      rw [SkeinModule.map_mk hloc.contMDiff hbij.1 hpres,
        SkeinModule.map_mk D.symm.contMDiff D.symm.injective hΘpres]
      refine congrArg _ (FramedLink.ext ?_)
      rw [FramedLink.coe_map D.symm.contMDiff D.symm.injective hΘpres,
        FramedLink.coe_map hloc.contMDiff hbij.1 hpres, image_image]
      simp only [hDΞ, image_id']
    | zero => rw [map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | smul r y _ hy => rw [map_smul, map_smul, hy]
  refine ⟨Ξ, hloc.contMDiff, hbij, hpres, ⟨LeftInverse.injective hleft, hsurj⟩, fun k => ?_⟩
  -- the `k` parallel copies of the core in the torus and in the annulus
  have hγ := Torus.contMDiff_slopeParam 1 0
  have hγp := Torus.periodic_slopeParam 1 0
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (Torus.slopeParam 1 0) t ≠ 0 :=
    fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t
  have hinjγ : ∀ t t', Torus.slopeParam 1 0 t = Torus.slopeParam 1 0 t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e
  have hint : ∀ t, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint (Torus.slopeParam 1 0 t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinjγ hint k
  obtain ⟨L', hL'⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
    periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero
    (fun t t' e => annulusCoreParam_eq e) (fun t => BoundarylessManifold.isInteriorPoint) k
  rw [UnknotComplement.collarAction_pow_empty h R A k hL, curveClass_annulus_core_pow R A k hL',
    SkeinModule.map_mk hloc.contMDiff hbij.1 hpres]
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_up ?_))
  rw [FramedLink.coe_map hloc.contMDiff hbij.1 hpres,
    FramedLink.coe_map h.1.contMDiff h.2.1 h.2.2.1, hL, hL', image_image]
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ⟨⟨s, rfl⟩, ht⟩, rfl⟩
    refine ⟨(annulusCoreParam s, t), ⟨⟨s, rfl⟩, ht⟩, ?_⟩
    have hs : Torus.slopeParam 1 0 s = (Circle.exp (2 * π * s), 1) := by
      unfold Torus.slopeParam
      simp
    rw [hs]
    exact (hval _ t).symm
  · rintro ⟨⟨y, t⟩, ⟨⟨s, rfl⟩, ht⟩, rfl⟩
    refine ⟨(Torus.slopeParam 1 0 s, t), ⟨⟨s, rfl⟩, ht⟩, ?_⟩
    have hs : Torus.slopeParam 1 0 s = (Circle.exp (2 * π * s), 1) := by
      unfold Torus.slopeParam
      simp
    rw [hs]
    exact hval _ t

/-- **The powers of the core are a basis of the skein algebra of the annulus.**  The powers
`αᵏ`, `k ≥ 0`, of the class `α` of the core circle `S¹ × 0` of the annulus `S¹ × ℝ` form a
basis of the Kauffman bracket skein algebra of the annulus, the skein module of the thickened
annulus, over every commutative ring and for every unit `A`. -/
theorem exists_basis_annulus_core_pow :
    ∃ b : Module.Basis ℕ R (SkeinAlgebra annulusOrientation R A), ∀ k : ℕ,
      b k = curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ k := by
  obtain ⟨o, h⟩ := UnknotComplement.exists_isCollarOfEnd_tubeCollar
  obtain ⟨Ξ, -, -, -, hbij, hpow⟩ :=
    exists_map_collarAction_pow_empty_eq_annulus_core_pow R A h
  -- the basis of the skein module of the complement of the great circle is carried over
  obtain ⟨b, hb⟩ := UnknotComplement.exists_basis_collarAction_pow_empty h R A
  refine ⟨b.map (LinearEquiv.ofBijective _ hbij), fun k => ?_⟩
  rw [Module.Basis.map_apply]
  change SkeinModule.map o (thickenedOrientation annulusOrientation) R A Ξ (b k) = _
  rw [hb, hpow]

open Polynomial in
/-- **The skein algebra of the annulus is the algebra of polynomials in its core.**  The
homomorphism of algebras from the polynomials in one variable to the skein algebra of the
annulus which sends the variable to the class `α` of the core circle is bijective. -/
theorem bijective_aeval_annulus_core :
    Bijective (aeval (R := R)
      (curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))))) := by
  obtain ⟨b, hb⟩ := exists_basis_annulus_core_pow R A
  have h1 : ((Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ)).toLinearMap =
      (aeval (R := R) (curveClass annulusOrientation R A
        (range fun a : Circle => (a, (0 : ℝ))))).toLinearMap := by
    refine (Polynomial.basisMonomials R).ext fun k => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb,
      AlgHom.toLinearMap_apply, Polynomial.coe_basisMonomials]
    beta_reduce
    rw [← Polynomial.X_pow_eq_monomial, aeval_X_pow]
  have h2 : ⇑(aeval (R := R)
      (curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))))) =
      ⇑((Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ)) := by
    funext p
    exact (LinearMap.congr_fun h1 p).symm
  rw [h2]
  exact LinearEquiv.bijective _

end Skein
