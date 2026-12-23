import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot
import Canon.Lemmas.Links3.Proofs.Skein.CoreUnion
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Other.Proofs.Lemmas.Knot.Tube.Space
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.TorusAction

/-!
# The torus acting on the skein module of a knot complement

`Canon.Knot.torusAction` lets the skeins of the torus act on the skein module of the complement of
a knot through a tube in space. The official `Skein.peripheralAction` lets the symmetric part of
the quantum torus act along the collar of a tube in the 3-sphere, and
`Skein.IsKnotPeripheralAction` selects the tubes that are zero-framed. The two actions agree: links
are thickened along their framings, and the torus is turned by a quarter, since it is read as
(longitude, meridian) in the first and as (meridian, longitude) in the second.

## Main result

* `Published3.Links.TorusAction.exists_torusAction_eq_peripheralAction`
-/

open Set Function Skein Metric QuantumTorus
open Skein.OtherBridge (thickeningClass linkClass)
open Canon.SolidTorus (coreComplement coreUnion)
open Canon.Knot (torusAction complementInclusion complementSkeinEquiv)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Published3.Links.TorusAction

/-- A matrix of determinant one carries the threaded curve `(p, q)_T` of the torus to that of the
image of `(p, q)`. -/
theorem mapAlgEquiv_torusThreaded {R : Type*} [CommRing R] {A : Rˣ} {a b c d : ℤ}
    (h : a * d - b * c = 1)
    (hΦ : Surface.torusOrientation.Preserves Surface.torusOrientation (Torus.linDiffeomorph h))
    (p q : ℤ) :
    SkeinAlgebra.mapAlgEquiv (Torus.linDiffeomorph h) hΦ (torusThreaded R A (p, q)) =
      torusThreaded R A (a * p + b * q, c * p + d * q) := by
  obtain ⟨k, u, hu, huv⟩ := TorusProductToSum.exists_eq_smul_primitive (p, q)
  have hp : p = k * u.1 := congrArg Prod.fst huv
  have hq : q = k * u.2 := congrArg Prod.snd huv
  have hu' : IsCoprime (a * u.1 + b * u.2) (c * u.1 + d * u.2) := by
    obtain ⟨s, t, hst⟩ := hu
    exact ⟨s * d - t * c, t * a - s * b, by linear_combination hst + (s * u.1 + t * u.2) * h⟩
  have e : ((a * p + b * q, c * p + d * q) : ℤ × ℤ) =
      (k : ℤ) • ((a * u.1 + b * u.2, c * u.1 + d * u.2) : ℤ × ℤ) := by
    rw [hp, hq]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      ring
  rw [huv, e, torusThreaded_zsmul R A hu, torusThreaded_zsmul R A (u := (_, _)) hu',
    ← Polynomial.aeval_algHom_apply,
    SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint _ _
      (fun _ => BoundarylessManifold.isInteriorPoint)]
  exact congrArg (fun S => Polynomial.aeval (curveClass Surface.torusOrientation R A S)
    (Polynomial.Chebyshev.C R k)) (Torus.linMap_image_range_slopeMap a b c d u.1 u.2)

/-- A smooth tube of a knot in the sphere, with the circle read at an angle, is an official tube of
a knot with the same image. -/
theorem exists_tube {K : Canon.Knot} {f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : K.IsSmoothTube f) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube L),
      L.carrier = K.1.sphereImage ∧ ∀ t w, T 0 (t, w) = f (Circle.exp t, w) := by
  obtain ⟨ho, hs, hi, hK⟩ := hf
  have hE : ∀ p : ℝ × ℂ, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp (id : ℂ → ℂ)) p := fun p =>
    (Knot.isLocalDiffeomorphAt_circleExp p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)
  obtain ⟨F, hF⟩ : ∃ F, F = f ∘ Prod.map Circle.exp (id : ℂ → ℂ) := ⟨_, rfl⟩
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F := fun p =>
    hF ▸ (hs _).comp p (hE p).contMDiffAt
  have hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) F p) := fun p => by
    rw [hF, mfderiv_comp p (hs.mdifferentiableAt (by simp)) ((hE p).mdifferentiableAt (by simp))]
    exact (hi _).comp ((hE p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hinj : ∀ s t w w', F (s, w) = F (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun s t w w' e => by
      have e' := Prod.ext_iff.1 (ho.injective (hF ▸ e))
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e'.1
      exact ⟨e'.2, k, by linarith⟩
  have hper : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w) := fun t w => by simp [hF, Circle.exp_add]
  let L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    { toFun := fun _ t => F (t, 0)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve hFs contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hFs (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd _)
      injective' := fun _ _ s t e => ⟨Subsingleton.elim _ _, (hinj s t 0 0 e).2⟩ }
  refine ⟨L, { toFun := fun _ => F
               contMDiff' := fun _ => hFs
               periodic' := fun _ => hper
               mfderiv_injective' := fun _ => hd
               injective' := fun _ _ s t w w' e => ⟨Subsingleton.elim _ _, hinj s t w w' e⟩
               core' := fun _ _ => rfl }, ?_, fun t w => congrFun hF (t, w)⟩
  rw [← hK, ← Knot.Tube.range_eq_carrier, ← Circle.exp_surjective.range_comp]
  exact congrArg range (funext fun t => congrFun hF (t, 0))

variable {K : Canon.Knot} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : Canon.IsOrientationPreserving Canon.SolidTorus.orientation (Canon.standardOrientation 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image) {R : Type*} [CommRing R] (A : Rˣ)

/-- The action on a skein of the complement of the knot in space. -/
theorem torusAction_complementSkeinEquiv (y : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A)
    (x : Canon.SkeinModule ((Canon.standardOrientation 3).restrict (coreComplement τ)) R A) :
    torusAction hτ hi ho hcore A y (complementSkeinEquiv hτ hcore A x) =
      complementSkeinEquiv hτ hcore A (coreUnion hτ hi ho R A y x) := by
  rw [torusAction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- If a collar of the complement of the knot in the sphere is given by the tube, the action through
the tube is the action along the collar, for every map of skeins of the torus that thickens
links. -/
theorem exists_skeinEquiv_collarAction
    {Q : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hQ : Q = K.sphereComplement) {e : (Circle × Circle) × ℝ → Q}
    (he : IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens Q) e ∨
      IsCollarOfEnd Surface.torusOrientation (-(Manifold.sphereOrientation 3).restrictOpens Q) e)
    (hval : ∀ p, (e p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Canon.toSphereThree (τ (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ)))) :
    ∃ (h : IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens Q) e)
      (Φ : Canon.SkeinModule K.complementOrientation R A ≃ₗ[R]
        SkeinModule ((Manifold.sphereOrientation 3).restrictOpens Q) R A),
      (∀ F U, linkClass F = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K.sphereComplement) U →
        ∃ V : FramedLink (𝓡 3) Q, Subtype.val '' (V : Set Q) =
            Subtype.val '' (U : Set K.sphereComplement) ∧
          Φ (Canon.SkeinModule.mk _ R A F) = SkeinModule.mk _ R A V) ∧
      ∀ θ : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A →ₗ[R]
          SkeinAlgebra Surface.torusOrientation R A,
        (∀ N N', thickeningClass N = Quotient.mk _ N' →
          θ (Canon.SkeinAlgebra.mk _ R A N) = SkeinModule.mk _ R A N') →
        ∀ y x, Φ (torusAction hτ hi ho hcore A y x) = collarAction h R A (θ y) (Φ x) := by
  subst hQ
  have hoP : ((Manifold.sphereOrientation 3).restrictOpens K.sphereComplement).toOther =
      K.complementOrientation := by
    rw [Manifold.Orientation.toOther_restrictOpens, Manifold.toOther_sphereOrientation]
    rfl
  have hι := Canon.Knot.contMDiff_complementInclusion hτ hcore
  have hιi := Canon.Knot.complementInclusion_injective hτ hcore
  have hιo := Canon.Knot.isOrientationPreserving_complementInclusion hτ hcore
  have hval' : ∀ (p : (Circle × Circle) × ℝ) (x : coreComplement τ),
      (x : EuclideanSpace ℝ (Fin 3)) = τ (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ)) →
        complementInclusion hτ hcore x = e p := fun p x hx =>
    Subtype.ext ((congrArg Canon.toSphereThree hx).trans (hval p).symm)
  have h := CoreUnion.isCollarOfEnd_of_or hτ hi ho hoP hι hιo hval' he
  obtain ⟨Φ, hΦ⟩ := OtherBridge.exists_complementSkeinEquiv K A
  refine ⟨h, Φ, fun F U hU => ⟨U, rfl, hΦ F U hU⟩, fun θ hθ y x => ?_⟩
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r N =>
    obtain ⟨N', hN⟩ := Quotient.exists_rep (thickeningClass N)
    obtain ⟨x, rfl⟩ := (complementSkeinEquiv hτ hcore A).surjective x
    simp only [map_smul, LinearMap.smul_apply, hθ N N' hN.symm, torusAction_complementSkeinEquiv]
    exact congrArg (r • ·)
      (CoreUnion.hom_map_coreUnion_mk hτ hi ho hoP hι hιi hιo h hval' Φ.toLinearMap hΦ hN.symm x)

/-- **The torus acts on the skein module of a knot complement in the same way.**  A tube `τ` in
space about the knot `K`, conjugated and carried to the 3-sphere, is an official tube `T` of an
official knot `L`.  Thickening links gives an isomorphism `Φ` between the skein modules of the two
complements, and an isomorphism `Θ` which turns the curves by a quarter identifies the skeins of the
torus with the symmetric part of the quantum torus.  Under `Φ` and `Θ` the action through `τ` is the
official action along the collar of `T`; if `τ` is Seifert framed, it is the official peripheral
action of the knot. -/
theorem exists_torusAction_eq_peripheralAction :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube L)
      (h : IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens L.complement) (tubeCollar T))
      (Φ : Canon.SkeinModule K.complementOrientation R A ≃ₗ[R] KnotSkeinModule L R A)
      (Θ : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A ≃ₐ[R]
        symmetricSubalgebra A detForm),
      (∀ t w, T 0 (t, w) = Canon.toSphereThree (τ (Circle.exp t, conj w))) ∧
      (∀ F U, linkClass F = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K.sphereComplement) U →
        ∃ V : FramedLink (𝓡 3) L.complement, Subtype.val '' (V : Set L.complement) =
            Subtype.val '' (U : Set K.sphereComplement) ∧
          Φ (Canon.SkeinModule.mk _ R A F) = SkeinModule.mk _ R A V) ∧
      (∀ p q : ℤ, Θ (Canon.Skein.Torus.threaded A p q) = threaded A detForm (-q, p)) ∧
      (∀ y x, Φ (torusAction hτ hi ho hcore A y x) = peripheralAction h R A (Θ y) (Φ x)) ∧
      (Canon.IsSeifertFramed (Canon.spaceTube τ) →
        IsKnotPeripheralAction L A (peripheralAction h R A)) := by
  obtain ⟨L, T, hL, hT⟩ := exists_tube (Canon.Knot.isSmoothTube_toSphereThree hτ hi ho hcore)
  set o := (Manifold.sphereOrientation 3).restrictOpens L.complement
  -- the quarter turn of the torus
  have hdet : (0 : ℤ) * 0 - -1 * 1 = 1 := by norm_num
  have hD : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph hdet) := Surface.preserves_torusOrientation_linMap (by norm_num)
  have hor := isCollarOfEnd_tubeCollar_or_neg T.conj o
  obtain ⟨h', Φ, hΦ, hact⟩ := exists_skeinEquiv_collarAction hτ hi ho hcore A
    (Q := L.complement) (TopologicalSpace.Opens.ext (congrArg compl hL))
    (e := tubeCollar T.conj ∘ Prod.map (Torus.linDiffeomorph hdet) (id : ℝ → ℝ))
    (hor.imp (·.comp_prodMap _ hD) (·.comp_prodMap _ hD)) (fun p => by
      have e1 : (Torus.linDiffeomorph hdet p.1).1 = p.1.2⁻¹ := by
        show p.1.1 ^ (0 : ℤ) * p.1.2 ^ (-1 : ℤ) = _
        rw [zpow_zero, one_mul, zpow_neg_one]
      have e2 : (Torus.linDiffeomorph hdet p.1).2 = p.1.1 := by
        show p.1.1 ^ (1 : ℤ) * p.1.2 ^ (0 : ℤ) = _
        rw [zpow_zero, mul_one, zpow_one]
      rw [comp_apply, coe_tubeCollar, Knot.Tube.conj_apply, hT, Prod.map_fst, Prod.map_snd, e1, e2,
        Circle.exp_arg, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, inv_inv, id,
        ← Complex.real_smul]
      rfl)
  have h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T.conj) :=
    hor.resolve_right fun hn => (h'.2.2.1 ((1, 1), 0)).not_neg
      ((hn.comp_prodMap _ hD).2.2.1 ((1, 1), 0))
  obtain ⟨e, he, het⟩ := TorusThreaded.exists_algEquiv_threaded R A
  refine ⟨L, T.conj, h, Φ, e.trans ((SkeinAlgebra.mapAlgEquiv _ hD).trans
    (torusIdentification R A)), fun t w => ?_, hΦ, fun p q => ?_, fun y x => ?_, fun hs => ?_⟩
  · rw [Knot.Tube.conj_apply, hT]
    rfl
  · rw [AlgEquiv.trans_apply, het, AlgEquiv.trans_apply, mapAlgEquiv_torusThreaded,
      torusIdentification_torusThreaded]
    simp
  · show _ = collarAction h R A ((torusIdentification R A).symm (torusIdentification R A
      (SkeinAlgebra.mapAlgEquiv _ hD (e y)))) (Φ x)
    rw [AlgEquiv.symm_apply_apply, ← h.collarAction_comp_prodMap R A _ hD]
    exact hact e.toLinearMap he y x
  · refine ⟨T.conj, (Knot.Tube.isZeroFramed_conj_iff T).2
      (SharedLemmasB.isZeroFramed_of_isSeifertFramed ?_), h, rfl⟩
    rwa [show T.solidTorus = Canon.spaceTube τ from funext fun p => by
      show T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) = _
      rw [hT, Circle.exp_arg]
      rfl]

end Published3.Links.TorusAction
