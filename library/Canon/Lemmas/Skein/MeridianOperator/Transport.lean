/-
Finite generation over the meridian and diffeomorphisms of the sphere.
-/
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.MeridianOperator.Existence

/-!
# Finite generation over the meridian under a change of orientation or of the sphere

Finite generation of the skein module of a knot complement over the polynomials in the operator
that adds a meridian does not depend on the orientation of the complement, once it holds at `A`
and at `A⁻¹`, and is carried by a diffeomorphism of the sphere, which may reverse the orientation.

## Main results

* `Skein.finite_aeval_meridian_of_orientation`
* `Skein.finite_aeval_meridian_of_diffeomorph`
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Module.AEval'

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N']
  [Module R N']

/-- An equivalence that intertwines two endomorphisms carries finite generation over their
polynomials. -/
theorem finite_of_linearEquiv {f : Module.End R N} {f' : Module.End R N'} (Ψ : N ≃ₗ[R] N')
    (h : ∀ z, Ψ (f z) = f' (Ψ z)) [Module.Finite (Polynomial R) (Module.AEval' f)] :
    Module.Finite (Polynomial R) (Module.AEval' f') := by
  let g : Module.AEval' f →ₗ[Polynomial R] Module.AEval' f' :=
    LinearMap.ofAEval f (Ψ.trans (Module.AEval'.of f')).toLinearMap fun z => by
      show Module.AEval'.of f' (Ψ (f z)) = _
      rw [h, ← Module.AEval'.X_smul_of]
      rfl
  refine Module.Finite.of_surjective g fun w =>
    ⟨Module.AEval'.of f (Ψ.symm ((Module.AEval'.of f').symm w)), ?_⟩
  show Module.AEval'.of f' (Ψ _) = w
  simp

end Module.AEval'

namespace Skein

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {R : Type*}
  [CommRing R]

/-- Finite generation over the meridian for one orientation of the complement, at every `A`,
gives it for every orientation. -/
theorem finite_aeval_meridian_of_orientation (o : Manifold.Orientation (𝓡 3) K.complement)
    (hfin : ∀ (A : Rˣ) (μ : Module.End R (SkeinModule o R A)), IsMeridianOperator K o A μ →
      Module.Finite (Polynomial R) (Module.AEval' μ))
    {o' : Manifold.Orientation (𝓡 3) K.complement} {A : Rˣ}
    {μ' : Module.End R (SkeinModule o' R A)} (h' : IsMeridianOperator K o' A μ') :
    Module.Finite (Polynomial R) (Module.AEval' μ') := by
  have := K.pathConnectedSpace_complement_knot
  rcases Manifold.Orientation.eq_or_eq_neg o' o with rfl | rfl
  · exact hfin A μ' h'
  · have h := isMeridianOperator_meridianOperator (K := K) o R A⁻¹
    have := hfin A⁻¹ _ h
    exact Module.AEval'.finite_of_linearEquiv (SkeinModule.negEquiv o R A).symm
      (h.map_apply h' (SkeinModule.negEquiv o R A).symm.toLinearMap
        fun L => SkeinModule.negEquiv_symm_mk o R A L)

/-- **Finite generation over the meridian is carried by diffeomorphisms of the sphere.** -/
theorem finite_aeval_meridian_of_diffeomorph
    (D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hD : ∀ i t, K' i t = D (K i t)) {A : Rˣ}
    (hfin : ∀ (o : Manifold.Orientation (𝓡 3) K.complement) (μ : Module.End R (SkeinModule o R A)),
      IsMeridianOperator K o A μ → Module.Finite (Polynomial R) (Module.AEval' μ))
    {o' : Manifold.Orientation (𝓡 3) K'.complement} {μ' : Module.End R (SkeinModule o' R A)}
    (h' : IsMeridianOperator K' o' A μ') :
    Module.Finite (Polynomial R) (Module.AEval' μ') := by
  have hcar : ∀ x, D x ∈ K'.carrier ↔ x ∈ K.carrier := fun x => by
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, hD]
    exact exists_congr fun i => exists_congr fun t => D.injective.eq_iff
  let φ : K.complement ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ K'.complement :=
    { toFun := fun x => ⟨D x, fun h => x.2 ((hcar _).1 h)⟩
      invFun := fun y => ⟨D.symm y, fun h => y.2 (by
        have := (hcar _).2 h
        rwa [D.apply_symm_apply] at this)⟩
      left_inv := fun x => Subtype.ext (D.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (D.apply_symm_apply _)
      contMDiff_toFun := by
        rw [← ContMDiff.subtypeVal_comp_iff]
        exact D.contMDiff.comp contMDiff_subtype_val
      contMDiff_invFun := by
        rw [← ContMDiff.subtypeVal_comp_iff]
        exact D.symm.contMDiff.comp contMDiff_subtype_val }
  set o := o'.comap φ (φ.contMDiff.of_le (by simp))
    fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have ho : o.Preserves o' φ := Manifold.Orientation.preserves_comap _ _ _ _
  have hμ := isMeridianOperator_meridianOperator (K := K) o R A
  have := hfin o _ hμ
  refine Module.AEval'.finite_of_linearEquiv (f := meridianOperator K o R A)
    (SkeinModule.mapEquiv φ ho) fun z => ?_
  induction z using SkeinModule.induction_on with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hmk L =>
    obtain ⟨T, hT⟩ := FramedLink.exists_tube_disjoint L
    have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    obtain ⟨L', hL', -⟩ := FramedLink.exists_union_meridianBand T 0 one_pos hπ L hT
    let T' : Knot.Tube K' := (T.map D D.contMDiff D.injective fun x =>
      (D.mfderivToContinuousLinearEquiv (by simp) x).injective).copy K' hD
    have hcl : T'.closedTube = D '' T.closedTube :=
      (Knot.Tube.closedTube_copy _ _ _).trans (Knot.Tube.closedTube_map _ _ _ _ _)
    have hval : ∀ S : Set K.complement, Subtype.val '' (φ '' S) = D '' (Subtype.val '' S) :=
      fun S => by rw [image_image, image_image]; rfl
    have hcoe : ∀ V : FramedLink (𝓡 3) K.complement,
        ((V.map φ : FramedLink (𝓡 3) K'.complement) : Set K'.complement) = φ '' (V : Set K.complement) :=
      fun V => FramedLink.coe_map φ.contMDiff φ.injective ho V
    have hmk : ∀ V : FramedLink (𝓡 3) K.complement, SkeinModule.mapEquiv φ ho
        (SkeinModule.mk o R A V) = SkeinModule.mk o' R A (V.map φ) := fun V =>
      SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective ho (hcoe V)
    rw [hμ T 1 L L' one_pos hπ hT hL', hmk, hmk]
    refine (h' T' 1 _ _ one_pos hπ ?_ ?_).symm
    · rw [hcoe, hval, hcl]
      exact disjoint_image_of_injective D.injective hT
    · rw [hcoe, hcoe, hval, hval, hL', image_union, image_image D (T 0)]
      rfl

end Skein
