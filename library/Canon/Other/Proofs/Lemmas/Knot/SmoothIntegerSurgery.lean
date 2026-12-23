import Canon.Other.Proofs.Lemmas.Knot.GroupAbelianization
import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists

/-!
# Smooth surgeries on a knot and their first homology

Every coprime pair of integers, among them every integer `m / 1`, is the coefficient of a surgery
on every knot. The first homology of the result is cyclic of order `|p|`, infinite for `p = 0`.

## Main results

* `Canon.Knot.exists_isSmoothRationalSurgery`
* `Canon.IsRationalSurgery.nonempty_abelianization_mulEquiv`
-/

noncomputable section

open Topology Module Set
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open UnknotTube (V)

/-- Every knot has a smooth surgery with each coefficient `p / q` in lowest terms. -/
theorem Knot.exists_isSmoothRationalSurgery (K : Knot) {p q : ℤ} (hpq : IsCoprime p q) :
    ∃ N : ClosedOrientedManifold 3,
      IsSmoothRationalSurgery N.orientation K.1.sphereImage p q := by
  obtain ⟨e, b, heb⟩ := hpq
  have hef : e * p - q * -b = 1 := by linear_combination heb
  obtain ⟨τ, hS⟩ : ∃ τ : Circle × ℂ → SphereThree,
      IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage τ :=
    Knot.exists_isSeifertFramedTube K
  obtain ⟨hτ, -⟩ := id hS
  have hsm : ∀ (e f p q : ℤ) (x : Circle × ℂ), x.2 ≠ 0 →
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (linearExchange e f p q) x :=
    fun e f p q x hx => (contMDiffOn_linearExchange e f p q).contMDiffAt
      (offCore.isOpen.mem_nhds hx)
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  obtain ⟨N, _, _, _, o, σ, ψ, _, _, hσ, hσd, hψ, hi, him, ho, hglue⟩ :=
    hτ.exists_gluing (g := linearExchange e (-b) p q) (g' := linearExchange p b e (-q))
      (hsm e (-b) p q) (hsm p b e (-q)) (fun x _ => norm_linearExchange_snd _ _ _ _ x)
      (fun x _ => norm_linearExchange_snd _ _ _ _ x)
      (fun x hx => by
        simpa using linearExchange_linearExchange (e := p) (f := b) (p := e) (q := -q)
          (by linear_combination hef) hx)
      (fun x hx => by simpa using linearExchange_linearExchange hef hx)
  refine ⟨{ carrier := N, orientation := o },
    τ, σ, ψ, hS, hσ, hσd, hψ, hi, him, ho, e, -b, hef, fun z u r hr => ?_⟩
  rw [hglue _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)),
    linearExchange_mul_coe _ _ _ _ _ _ hr]

/-- The first homology of a surgery with coefficient `p / q` is cyclic of order `|p|`. -/
theorem IsRationalSurgery.nonempty_abelianization_mulEquiv {K : Knot} {p q : ℤ}
    (hpq : IsCoprime p q) {N : Type*} [TopologicalSpace N] [T2Space N]
    [LocallyPathConnectedSpace N]
    (hN : IsRationalSurgery K.1.sphereImage
      (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N)
    (x : N) :
    Nonempty (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod p.natAbs)) := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace V SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨τ, -, hS, hK, hfam, j, h, hf⟩ := hN
  have hτ : IsTube τ := hfam.isTube ()
  obtain ⟨Φ, hΦ, hkill, hker⟩ :=
    hτ.exists_hom_surgery_ker (s := Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ) else
      (((p : ℚ) / q : ℚ) : OnePoint ℚ))) (p := p) (q := q) (hpq := hpq) hf
      (Slope.ofRat_ite_eq_ofCoprime hpq) V
  let μ : Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1))) :=
    Abelianization.of (hτ.slopeLoopClass 1 0)
  have hgen : ∀ a, a ∈ Subgroup.zpowers μ := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun (hτ.eq_one_of_meridian V
      ((QuotientGroup.mk' (Subgroup.zpowers μ)).comp Abelianization.of)
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))) g)
  have hx : ∀ y : ↥(tubeCore τ)ᶜ,
      Nonempty (Abelianization (FundamentalGroup ↥(tubeCore τ)ᶜ y) ≃* Multiplicative ℤ) := by
    rw [hK]
    exact K.nonempty_abelianization_mulEquiv
  obtain ⟨b⟩ := hx (hτ.torusInCompl (1, 1))
  have hμ : (b μ).toAdd = 1 ∨ (b μ).toAdd = -1 := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen (b.symm (Multiplicative.ofAdd 1)))
    have h1 : i * (b μ).toAdd = 1 := by
      simpa [toAdd_zpow] using congrArg (fun y => (b y).toAdd) hi
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  have hl : Abelianization.of (hτ.slopeLoopClass 0 1) = 1 := by
    rw [show hτ.slopeLoopClass 0 1 = hτ.longitudeClass from
      mapOfEq_torusBaseClass _ hτ.longitudeLoop 0 1
        (fun z => by simp [IsTube.longitudeLoop, torusCurve]; rfl) rfl]
    obtain ⟨_, hl'⟩ := hS
    exact hl'
  have hslope : Abelianization.of (hτ.slopeLoopClass p q) = μ ^ p := by
    rw [hτ.slopeLoopClass_zpow, map_mul, map_zpow, map_zpow, hl, one_zpow, mul_one]
  let n := p.natAbs
  let χ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →*
      Multiplicative (ZMod n) :=
    ((Int.castRingHom (ZMod n)).toAddMonoidHom.toMultiplicative.comp b.toMonoidHom).comp
      Abelianization.of
  have hp : ((p : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
  have hχ : χ (hτ.slopeLoopClass p q) = 1 := by
    show Multiplicative.ofAdd ((b (Abelianization.of (hτ.slopeLoopClass p q))).toAdd : ZMod n) = 1
    rw [hslope, map_zpow, toAdd_zpow, smul_eq_mul, Int.cast_mul, hp, zero_mul, ofAdd_zero]
  have hχker : Φ.ker ≤ χ.ker :=
    hker.trans (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hχ))
  let χN := Abelianization.lift (Φ.liftOfSurjective hΦ ⟨χ, hχker⟩)
  have hχN : ∀ g, χN (Abelianization.of (Φ g)) = χ g := fun g => by
    rw [Abelianization.lift_apply_of]
    exact Φ.liftOfRightInverse_comp_apply _ _ _ g
  have hbij : Function.Bijective χN := by
    constructor
    · refine (injective_iff_map_eq_one χN).2 fun a ha => ?_
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨g, rfl⟩ := hΦ c
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen (Abelianization.of g))
      change χN (Abelianization.of (Φ g)) = 1 at ha
      change Abelianization.of (Φ g) = 1
      rw [hχN] at ha
      have hi' : ((i : ℤ) : ZMod n) = 0 := by
        have h1 : ((b (Abelianization.of g)).toAdd : ZMod n) = 0 := ha
        rw [← hi, map_zpow, toAdd_zpow, smul_eq_mul, Int.cast_mul] at h1
        rcases hμ with e | e <;> simpa [e] using h1
      obtain ⟨k, rfl⟩ := Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hi')
      have hΦ' : Abelianization.map Φ (Abelianization.of g) = Abelianization.of (Φ g) :=
        Abelianization.map_of Φ g
      rw [← hΦ', ← hi, zpow_mul, map_zpow, ← hslope, Abelianization.map_of, hkill, map_one,
        one_zpow]
    · intro c
      obtain ⟨i, hi⟩ := ZMod.intCast_surjective c.toAdd
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (b.symm (Multiplicative.ofAdd i))
      refine ⟨Abelianization.of (Φ g), (hχN g).trans ?_⟩
      show Multiplicative.ofAdd ((b (Abelianization.of g)).toAdd : ZMod n) = c
      rw [show Abelianization.of g = _ from hg, b.apply_symm_apply, toAdd_ofAdd, hi, ofAdd_toAdd]
  have := hτ.pathConnectedSpace_knotExterior
  have := IsDehnFillingBy.pathConnectedSpace (e := hτ.isTubeFamily.boundaryTorus ())
    (s := Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ) else
      (((p : ℚ) / q : ℚ) : OnePoint ℚ))) hf
  exact ⟨((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x
    (j (hτ.isTubeFamily.boundaryTorus () (1, 1)))).abelianizationCongr).trans
      (MulEquiv.ofBijective χN hbij)⟩

end Canon

end
