import Canon.Other.Proofs.Lemmas.Knot.Tube.Space
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.KnotExterior
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.MonicAnnihilator
import Canon.Other.Proofs.Lemmas.Skein.Torus.TraceValue
import Canon.Other.Proofs.Lemmas.Skein.Localized.TwoBridgeFibre

/-!
# The traces of the collar of a knot

A representation of the knot group with meridian trace `M + M⁻¹` gives a trace on the localised
skein module. On the shell about the knot it takes the threaded element `(a, b)` to the trace of
`λ ^ a μ ^ b` up to the sign `(-1) ^ (a + b + a b)`, for the meridian and preferred longitude of
any tube about the knot.

## Main results

* `Canon.Knot.linkTrace_shell`
* `Canon.Knot.exists_peripheralEquiv`
* `Canon.Knot.exists_peripheralTrace`
* `Canon.IsTube.commute_meridianClass_longitudeClass`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff MatrixGroups TensorProduct
open Canon.Skein Canon.Skein.Torus
open Canon.SolidTorus (coreComplement coreShift isRadialProfile_id shellRadius)
open Canon.KnotPolynomial (coreSkein skeinClass tUnit)
open LaurentPolynomial

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon

/-- In the complement of the core of a tube the boundary torus gives the products of powers of the
longitude and the meridian. -/
theorem IsTube.mapOfEq_torusBaseClass_torusToCompl {τ : SolidTorus → SphereThree} (hT : IsTube τ)
    (a b : ℤ) : FundamentalGroup.mapOfEq hT.torusToCompl rfl (torusBaseClass b a) =
      hT.longitudeClass ^ a * hT.meridianClass ^ b := by
  have hm : FundamentalGroup.mapOfEq hT.torusToCompl rfl (torusBaseClass 1 0) = hT.meridianClass :=
    mapOfEq_torusBaseClass _ hT.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl
  have hl : FundamentalGroup.mapOfEq hT.torusToCompl rfl (torusBaseClass 0 1) = hT.longitudeClass :=
    mapOfEq_torusBaseClass _ hT.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl
  rw [← hl, ← hm, ← map_zpow, ← map_zpow, ← map_mul, torusBaseClass_zpow, torusBaseClass_zpow,
    torusBaseClass_mul]
  congr 2 <;> ring

/-- The meridian and the longitude of a tube commute. -/
theorem IsTube.commute_meridianClass_longitudeClass {τ : SolidTorus → SphereThree}
    (hT : IsTube τ) : Commute hT.meridianClass hT.longitudeClass := by
  have hm := hT.mapOfEq_torusBaseClass_torusToCompl 0 1
  have hl := hT.mapOfEq_torusBaseClass_torusToCompl 1 0
  simp only [zpow_zero, zpow_one, one_mul, mul_one] at hm hl
  rw [← hm, ← hl, commute_iff_eq, ← map_mul, ← map_mul, torusBaseClass_mul, torusBaseClass_mul]
  congr 2

namespace Knot

variable {K : Knot} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)

/-- A link of the thickened torus on the shell about the knot. -/
def shellLink (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    FramedLink (𝓡 3) K.sphereComplement :=
  (L.map (SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id)
      (SolidTorus.coreShift_injective hτ hi isRadialProfile_id)
      (SolidTorus.isOrientationPreserving_coreShift hτ hi ho isRadialProfile_id).injective_mfderiv
    ).map (contMDiff_complementInclusion hτ hcore) (complementInclusion_injective hτ hcore)
      (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv

/-- The shell takes the class of a link to that of its image. -/
theorem shellSkein_mk {R : Type*} [CommRing R] (A : Rˣ)
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    shellSkein hτ hi ho hcore A (SkeinAlgebra.mk Skein.Torus.orientation R A L) =
      SkeinModule.mk _ R A (shellLink hτ hi ho hcore L) := by
  show complementSkeinEquiv hτ hcore A
    (coreSkein hτ hi ho (SkeinAlgebra.mk Skein.Torus.orientation R A L)) = _
  rw [coreSkein, SkeinAlgebra.mk]
  erw [SkeinModule.map_mk]
  exact SkeinModule.map_mk (contMDiff_complementInclusion hτ hcore)
    (complementInclusion_injective hτ hcore)
    (isOrientationPreserving_complementInclusion hτ hcore) _

/-- For a representation of the knot group a link on the shell has the trace that it has in the
thickened torus for the representation of the boundary torus of the tube. -/
theorem linkTrace_shell [PathConnectedSpace K.sphereComplement] {x₀ : K.sphereComplement}
    {R : Type*} [CommRing R] (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R))
    (j : C(Torus, K.sphereComplement)) (hj : j 1 = x₀)
    (hval : ∀ z : Torus, (j z : SphereThree) = toSphereThree (τ (z.1, (z.2 : ℂ))))
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    linkTrace ρ (shellLink hτ hi ho hcore L) =
      linkTrace (thickenedRepresentation (ρ.comp (FundamentalGroup.mapOfEq j hj))) L := by
  rw [thickenedRepresentation, linkTrace_comp]
  refine Finset.prod_congr rfl fun i _ => congrArg Neg.neg ?_
  rw [loopTrace_map ρ j hj (c := (thickeningProjection Torus).comp (curveMap L i))
    fun t => congrArg (thickeningProjection Torus) ((isCircuit_curveMap L i).periodic t)]
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hσ : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let c := curveMap L i
  let F : Torus × openUnitInterval → K.sphereComplement :=
    complementInclusion hτ hcore ∘ coreShift hτ hi isRadialProfile_id
  have hF : Continuous F := (contMDiff_complementInclusion hτ hcore).continuous.comp
    (SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id).continuous
  have hmem : ∀ p : ℝ × ℝ, (1 - σ p.1) * ((c p.2).2 : ℝ) + σ p.1 * (1 / 2) ∈ openUnitInterval :=
    fun p => by
      obtain ⟨h0, h1⟩ := (c p.2).2.2
      obtain ⟨s0, s1⟩ := hσ p.1
      constructor <;> nlinarith
  let H : C(ℝ × ℝ, K.sphereComplement) :=
    ⟨fun p => F ((c p.2).1, ⟨_, hmem p⟩),
    hF.comp ((continuous_fst.comp (c.continuous.comp continuous_snd)).prodMk
      (Continuous.subtype_mk (by fun_prop) _))⟩
  refine loopTrace_eq_of_homotopy H (fun s t => ?_) (fun t => ?_) fun t => ?_
  · show F _ = F _
    simp only [show c (t + 1) = c t from (isCircuit_curveMap L i).periodic t]
  · show F (c t) = F _
    refine congrArg F (Prod.ext rfl (Subtype.ext ?_))
    simp [σ]
  · refine Subtype.ext ((hval _).trans ?_)
    show _ = toSphereThree (SolidTorus.radialShell τ id _)
    simp [σ, SolidTorus.radialShell, SolidTorus.shell, SolidTorus.radialShift, shellRadius, c,
      thickeningProjection]
    norm_num

include hτ hi ho hcore in
/-- For a tube in space about the knot whose longitude has linking number zero with it and any
tube about the knot there is an isomorphism of the knot groups under which, for every
representation, the boundary torus of the first has the traces of the peripheral elements of the
second, and every smooth tube has the meridian trace of the second. -/
theorem exists_peripheralEquiv
    (h0 : ∀ i, gaussLinkingIntegral (K.1.curve i)
      (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) = 0)
    {τ' : SolidTorus → SphereThree} (hτ' : IsTube τ') (ho' : IsOrientationPreservingTube τ')
    (hS' : IsSeifertFramed τ') (hK' : tubeCore τ' = K.1.sphereImage)
    [PathConnectedSpace K.sphereComplement] :
    ∃ (x₀ : K.sphereComplement) (E : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusToCompl (1, 1)) ≃*
        FundamentalGroup K.sphereComplement x₀) (j : C(Torus, K.sphereComplement)) (hj : j 1 = x₀),
      (∀ z : Torus, (j z : SphereThree) = toSphereThree (τ (z.1, (z.2 : ℂ)))) ∧
      ∀ {R : Type} [CommRing R] (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R)),
        (∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
          loopTrace ρ hf.meridianCurve = slTrace (ρ (E hτ'.meridianClass))) ∧
        ∀ a b : ℤ, slTrace (ρ (FundamentalGroup.mapOfEq j hj (torusBaseClass b a))) =
          slTrace (ρ (E (hτ'.longitudeClass ^ a * hτ'.meridianClass ^ b))) := by
  obtain ⟨hT, hTo⟩ := isTube_spaceTube hτ hi ho
  have hTK := K.tubeCore_spaceTube hcore
  obtain ⟨e, s, hs, heμ, hel⟩ := exists_mulEquiv_peripheral hT hτ' hTo ho'
    (K.isSeifertFramed_spaceTube hτ hi ho hcore h0) hS' (hK'.trans hTK.symm)
  obtain ⟨b₁, hb₁⟩ := K.exists_exteriorAbelianization hTo hTK
  obtain ⟨e₁, he₁⟩ := exists_exteriorGroupEquiv hTo
  obtain ⟨x₀, e₂, ι, hι, hval, he₂, hmer⟩ := K.exists_loopTrace_meridianCurve_eq hT hTK
    ((b₁.toMonoidHom.comp Abelianization.of).comp e₁.symm.toMonoidHom) (by
      show b₁ (Abelianization.of (e₁.symm hT.meridianClass)) = _
      rw [show hT.meridianClass = e₁ hTo.exteriorMeridianClass from he₁.symm,
        MulEquiv.symm_apply_apply, hb₁])
  refine ⟨x₀, e.symm.trans e₂, ι.comp hT.torusToCompl, hι, fun z => hval _, fun {R} _ ρ => ?_⟩
  have htr : ∀ g, slTrace (ρ (e₂ (g ^ s))) = slTrace (ρ (e₂ g)) := fun g => by
    rcases hs with rfl | rfl
    · rw [zpow_one]
    · rw [zpow_neg_one, map_inv, map_inv, slTrace_inv]
  have hE : ∀ g, (e.symm.trans e₂) (e g) = e₂ g := fun g => by simp
  refine ⟨fun f hf => ?_, fun a b => ?_⟩
  · rw [hmer ρ f hf, ← heμ, hE, htr]
  rw [← mapOfEq_comp ι hT.torusToCompl rfl hι hι, ← he₂]
  have hcomm : Commute (hT.longitudeClass ^ a) (hT.meridianClass ^ b) :=
    hT.commute_meridianClass_longitudeClass.symm.zpow_zpow a b
  rw [hT.mapOfEq_torusBaseClass_torusToCompl, ← htr, hcomm.mul_zpow s, ← zpow_mul, ← zpow_mul,
      mul_comm a, mul_comm b, zpow_mul,
    zpow_mul, ← heμ, ← hel, ← map_zpow, ← map_zpow e, ← map_mul e, hE]

/-- A linear form on the skein module that sends links to their traces is multiplicative on the
shell, and it takes the threaded element `(a, b)` to a signed trace of the boundary torus. -/
theorem apply_shellSkein [PathConnectedSpace K.sphereComplement] {x₀ : K.sphereComplement}
    {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra S R] {A : Sˣ}
    {ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R)}
    {φ : SkeinModule K.complementOrientation S A →ₗ[S] R}
    (hφ : ∀ L, φ (SkeinModule.mk _ S A L) = linkTrace ρ L)
    (j : C(Torus, K.sphereComplement)) (hj : j 1 = x₀)
    (hval : ∀ z : Torus, (j z : SphereThree) = toSphereThree (τ (z.1, (z.2 : ℂ)))) :
    (∀ u v, φ (shellSkein hτ hi ho hcore A (u * v)) =
      φ (shellSkein hτ hi ho hcore A u) * φ (shellSkein hτ hi ho hcore A v)) ∧
    ∀ a b : ℤ, φ (shellSkein hτ hi ho hcore A (threaded A a b)) =
      (((-1) ^ (a + b + a * b) : Rˣ) : R) *
        slTrace (ρ (FundamentalGroup.mapOfEq j hj (torusBaseClass b a))) := by
  have h : ∀ L, (φ ∘ₗ shellSkein hτ hi ho hcore A) (SkeinAlgebra.mk _ _ _ L) =
      linkTrace (thickenedRepresentation (ρ.comp (FundamentalGroup.mapOfEq j hj))) L := fun L => by
    rw [LinearMap.comp_apply, shellSkein_mk, hφ, linkTrace_shell hτ hi ho hcore ρ j hj hval]
  exact ⟨apply_mul _ h, apply_threaded _ h⟩

set_option maxHeartbeats 800000 in
-- unfolding the localised skein module in a long chain of rewrites
/-- For a tube in space about the knot whose longitude has linking number zero with it, and a
representation of the knot group with meridian trace `M + M⁻¹`, the trace on the localised skein
module takes the threaded elements on the shell to the signed traces of the peripheral elements of
any tube about the knot. -/
theorem exists_peripheralTrace
    (h0 : ∀ i, gaussLinkingIntegral (K.1.curve i)
      (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) = 0)
    {τ' : SolidTorus → SphereThree} (hτ' : IsTube τ') (ho' : IsOrientationPreservingTube τ')
    (hS' : IsSeifertFramed τ') (hK' : tubeCore τ' = K.1.sphereImage)
    {R : Type} [CommRing R] [Algebra (RatFunc ℂ) R]
    (ρ : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusToCompl (1, 1)) →* SL(2, R))
    (hμ : slTrace (ρ hτ'.meridianClass) =
      algebraMap (RatFunc ℂ) R (RatFunc.X + RatFunc.X⁻¹)) :
    ∃ ψ : K.LocalizedSkeinModule →+ R,
      (∀ a x, ψ (a • x) =
        algebraMap (RatFunc ℂ) R (LocalizedMeridianRing.residue a) * ψ x) ∧
      ∀ a b : ℤ, ψ (skeinClass (shellSkein hτ hi ho hcore tUnit (threaded tUnit a b))) =
        (((-1) ^ (a + b + a * b) : Rˣ) : R) *
          slTrace (ρ (hτ'.longitudeClass ^ a * hτ'.meridianClass ^ b)) := by
  have : PathConnectedSpace K.sphereComplement := K.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨x₀, E, j, hj, hval, hρ⟩ := exists_peripheralEquiv hτ hi ho hcore h0 hτ' ho' hS' hK'
  set ρ₂ := ρ.comp E.symm.toMonoidHom
  obtain ⟨hmer, hper⟩ := hρ ρ₂
  have hρE : ∀ g, ρ₂ (E g) = ρ g := fun g => congrArg ρ (E.symm_apply_apply g)
  obtain ⟨ψ, hψ, hψL⟩ := exists_localizedTraceForm ρ₂ fun f hf => by rw [hmer f hf, hρE, hμ]
  refine ⟨ψ, hψ, fun a b => ?_⟩
  let _ : Algebra ℂ[T;T⁻¹] R := ((algebraMap (RatFunc ℂ) R).comp
    (LocalizedMeridianRing.residue.comp (algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing))).toAlgebra
  let φ : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] R :=
    { toFun := fun x => ψ (skeinClass x)
      map_add' := fun x y => by
        rw [skeinClass, skeinClass, skeinClass, TensorProduct.tmul_add]
        exact (congrArg ψ (Submodule.Quotient.mk_add _)).trans (map_add ψ _ _)
      map_smul' := fun r x => by
        rw [show skeinClass (r • x) = algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing r •
          skeinClass x from by
            refine (congrArg (Submodule.Quotient.mk (p := K.meridianRelations)) ?_).trans
              (Submodule.Quotient.mk_smul K.meridianRelations _ _)
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one], hψ]
        rfl }
  refine ((apply_shellSkein hτ hi ho hcore (φ := φ) hψL j hj hval).2 a b).trans ?_
  rw [hper, hρE]

end Knot

end Canon

end
