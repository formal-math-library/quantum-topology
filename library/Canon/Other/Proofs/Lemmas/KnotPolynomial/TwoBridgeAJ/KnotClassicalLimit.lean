import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.EigenvalueCurve
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.ClassicalLimit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.PeripheralTrace
import Canon.Other.Proofs.Lemmas.Skein.LocalizedClassicalFibre
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.TorusAction
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Degree

/-!
# Vanishing combinations of curves act nilpotently at `t = -1`

At `t = -1` the skein module of the complement of a knot is the character ring of the knot group,
a link going to the product of minus the traces of its components. A skein of the torus that is
pushed next to the knot multiplies it by the trace of the skein on the shell. If the classical
value of a combination of threaded curves vanishes at all eigenvalue pairs, this trace vanishes at
every representation, so it is nilpotent, and a power of the combination maps the skein module
into `t + 1` times it.

## Main results

* `Canon.Knot.exists_classicalTraceForm`
* `Canon.Knot.apply_torusAction`
* `Canon.Knot.exists_pow_torusAction_eq_smul`
-/

noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff MatrixGroups TensorProduct
open Canon.Skein Canon.Skein.Torus Canon.CharacterVariety
open Canon.SolidTorus (coreComplement coreShift coreMove isRadialProfile_id
  isRadialProfile_tubeProfile tubeProfile radialShift shell blendProfile)
open Canon.KnotPolynomial (tUnit curveCombination classicalValue coreSkein)
open LaurentPolynomial

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon

/-- The image of a disjoint union is that of the parts. -/
theorem FramedLink.IsDisjointUnion.map {E E' H H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N} {L P U : FramedLink I M}
    (h : L.IsDisjointUnion P U) (hf : ContMDiff I J ∞ f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv I J f x)) :
    (L.map hf hi hd).IsDisjointUnion (P.map hf hi hd) (U.map hf hi hd) := by
  refine ⟨?_, ?_⟩
  · rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_image_iff hi).2 h.1
  · rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, h.2,
        Set.image_union]

namespace Skein

/-- Homotopic maps give the components of a link the same traces. -/
theorem prod_loopTrace_eq_of_homotopy {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [PathConnectedSpace N] {x₀ : N}
    {R : Type*} [CommRing R] (ρ : FundamentalGroup N x₀ →* SL(2, R)) (F : C(ℝ × M, N))
    {f g : C(M, N)} (h0 : ∀ x, F (0, x) = f x) (h1 : ∀ x, F (1, x) = g x) (L : FramedLink I M) :
    ∏ i, -loopTrace ρ (f.comp (curveMap L i)) = ∏ i, -loopTrace ρ (g.comp (curveMap L i)) :=
  Finset.prod_congr rfl fun i _ => congrArg Neg.neg (loopTrace_eq_of_homotopy
    ⟨fun p => F (p.1, curveMap L i p.2),
      F.continuous.comp (continuous_fst.prodMk ((curveMap L i).continuous.comp continuous_snd))⟩
    (fun s _ => congrArg (fun x => F (s, x)) ((isCircuit_curveMap L i).periodic _))
    (fun _ => (h0 _).symm) fun _ => (h1 _).symm)

end Skein

/-- In a subalgebra a signed product is the product of the negatives. -/
theorem coe_neg_one_pow_mul_prod {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) {n : ℕ} (t : Fin n → S) :
    (((-1) ^ n * ∏ i, t i : S) : A) = ∏ i, -(t i : A) := by
  simp [Finset.prod_neg]

/-- Where `t + 1` kills a module the scalars act by their values at `t = -1`. -/
theorem evalNegOne_smul_of_forall_smul_eq_zero {Q : Type*} [AddCommGroup Q]
    [Module ℂ[T;T⁻¹] Q] [Module ℂ Q] [IsScalarTower ℂ ℂ[T;T⁻¹] Q]
    (h : ∀ q : Q, (T 1 + 1 : ℂ[T;T⁻¹]) • q = 0) (a : ℂ[T;T⁻¹]) (q : Q) :
    evalNegOne a • q = a • q := by
  obtain ⟨r, hr⟩ := T_one_add_one_dvd (r := a - LaurentPolynomial.C (evalNegOne a))
    (by simp [evalNegOne])
  have h' : (a - LaurentPolynomial.C (evalNegOne a)) • q = 0 := by rw [hr, mul_smul, h]
  rw [sub_smul, sub_eq_zero] at h'
  rw [h', ← algebraMap_smul ℂ[T;T⁻¹] (evalNegOne a) q, ← LaurentPolynomial.C_eq_algebraMap]

namespace SkeinModule

/-- At `t = -1` the skein module over the Laurent polynomials goes to that over `ℂ`, and what goes
to zero is a multiple of `t + 1`. -/
theorem exists_negOneReduction {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M) :
    ∃ red : SkeinModule o ℂ[T;T⁻¹] tUnit →+ SkeinModule o ℂ (-1),
      (∀ a x, red (a • x) = evalNegOne a • red x) ∧
      (∀ L, red (SkeinModule.mk o _ _ L) = SkeinModule.mk o _ _ L) ∧
      ∀ x, red x = 0 → ∃ y, x = (T 1 + 1 : ℂ[T;T⁻¹]) • y := by
  have hT : evalNegOne ((tUnit : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = ((-1 : ℂˣ) : ℂ) ∧
      evalNegOne ((tUnit⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = ((-1 : ℂˣ)⁻¹ : ℂˣ).1 := by
    have h : Units.map evalNegOne.toMonoidHom tUnit = -1 :=
      Units.ext (by simp [evalNegOne, tUnit])
    exact ⟨congrArg Units.val h, (congrArg Units.val (map_inv (Units.map evalNegOne.toMonoidHom)
      tUnit)).trans (by rw [h])⟩
  let _ : Module ℂ[T;T⁻¹] (SkeinModule o ℂ (-1)) := Module.compHom _ evalNegOne
  have hs : ∀ (a : ℂ[T;T⁻¹]) (u : SkeinModule o ℂ (-1)), a • u = evalNegOne a • u :=
    fun _ _ => rfl
  let red : SkeinModule o ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] SkeinModule o ℂ (-1) :=
    lift (mk _ _ _) (fun L L' h => mk_eq_mk_of_isIsotopic (.rel _ _ h))
      (fun L LA LB h => by rw [hs, hs, hT.1, hT.2, mk_kauffmanTriple h])
      (fun L L' h => by
        rw [hs, map_neg, map_add, map_pow, map_pow, hT.1, hT.2, mk_trivialCircleExtension h])
  have hred : ∀ L, red (mk o _ _ L) = mk o _ _ L := fun L => by simp only [red, lift_mk]
  refine ⟨red.toAddMonoidHom, fun a x => red.map_smul a x, hred,
    fun x hx => ?_⟩
  replace hx : red x = 0 := hx
  suffices h : Submodule.Quotient.mk (p := LinearMap.range ((T 1 + 1 : ℂ[T;T⁻¹]) •
      (LinearMap.id : SkeinModule o ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] _))) x = 0 by
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    exact ⟨y, hy.symm⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = LinearMap.range ((T 1 + 1 : ℂ[T;T⁻¹]) •
      (LinearMap.id : SkeinModule o ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] _)) := ⟨_, rfl⟩
  rw [← hNdef]
  have hN := evalNegOne_smul_of_forall_smul_eq_zero (Q := SkeinModule o ℂ[T;T⁻¹] tUnit ⧸ N)
    fun q => by
      obtain ⟨y, rfl⟩ := N.mkQ_surjective q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hNdef]
      exact ⟨y, rfl⟩
  let back : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ[T;T⁻¹] tUnit ⧸ N :=
    lift (fun L => N.mkQ (mk _ _ _ L))
      (fun L L' h => congrArg N.mkQ (mk_eq_mk_of_isIsotopic (.rel _ _ h)))
      (fun L LA LB h => by
        rw [← hT.1, ← hT.2, hN, hN, ← N.mkQ.map_smul, ← N.mkQ.map_smul, ← N.mkQ.map_add,
          ← mk_kauffmanTriple h])
      (fun L L' h => by
        rw [← hT.1, ← hT.2, ← map_pow, ← map_pow, ← map_add, ← map_neg, hN, ← N.mkQ.map_smul,
          ← mk_trivialCircleExtension h])
  have hback : ∀ z, back (red z) = N.mkQ z := fun z => by
    induction z using SkeinModule.induction_on with
    | h0 => rw [map_zero, map_zero, map_zero]
    | hadd u v hu hv => rw [map_add, map_add, hu, hv, map_add]
    | hmk r L =>
      rw [map_smul, hs, map_smul, hred, lift_mk, hN, N.mkQ.map_smul]
  rw [← Submodule.mkQ_apply, ← hback, hx, map_zero]

end SkeinModule

namespace Knot

/-- At `t = -1` the skein module of the complement of a knot is part of the representation ring of
the knot group, a link going to the product of minus the traces of its components, and what goes
to zero is a multiple of `t + 1`. -/
theorem exists_classicalTraceForm (K : Knot) [PathConnectedSpace K.sphereComplement]
    (x₀ : K.sphereComplement) :
    ∃ φ : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →+
        representationRing (FundamentalGroup K.sphereComplement x₀),
      (∀ a x, φ (a • x) = algebraMap ℂ _ (evalNegOne a) * φ x) ∧
      (∀ L, φ (SkeinModule.mk _ _ _ L) = linkTrace (universalRepresentation _) L) ∧
      ∀ x, φ x = 0 → ∃ y, x = (T 1 + 1 : ℂ[T;T⁻¹]) • y := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨μ, -, -, -, -, ψ, -, -, hψ⟩ := exists_characterRingEquiv hE K.complementOrientation x₀
    (mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq _ ℂ hE) (by simp) hE)
    (exists_crossing_relation hE K.complementOrientation ℂ)
  obtain ⟨red, hsmul, hred, hker⟩ := SkeinModule.exists_negOneReduction K.complementOrientation
  refine ⟨AddMonoidHom.mk' (fun x => (ψ (red x) : representationRing _))
    (fun x y => by rw [map_add, map_add]; rfl), fun a x => ?_, fun L => ?_,
    fun x hx => ?_⟩
  · exact (congrArg Subtype.val ((congrArg ψ (hsmul a x)).trans
      (ψ.map_smul (evalNegOne a) (red x)))).trans
        (Algebra.smul_def (evalNegOne a) ((ψ (red x)).1))
  · show Subtype.val (ψ (red (SkeinModule.mk _ _ _ L))) = _
    rw [hred]
    choose g hg using fun i => exists_loopRepresents (curveMap L i)
      (isCircuit_curveMap L i).periodic x₀
    rw [hψ L g hg, linkTrace_eq_prod L g hg, coe_neg_one_pow_mul_prod]
    rfl
  · exact hker x (ψ.map_eq_zero_iff.1 (Subtype.ext hx))

variable {K : Knot} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)

section Operator

variable {R : Type*} [CommRing R] (A : Rˣ)

variable {A}

/-- A linear form that sends links to their traces takes the action of a skein of the torus to
multiplication by its value on the shell. -/
theorem apply_torusAction [PathConnectedSpace K.sphereComplement] {x₀ : K.sphereComplement}
    {S : Type*} [CommRing S] [Algebra R S] {ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, S)}
    {φ : SkeinModule K.complementOrientation R A →ₗ[R] S}
    (hφ : ∀ L, φ (SkeinModule.mk _ R A L) = linkTrace ρ L)
    (y : SkeinAlgebra Skein.Torus.orientation R A)
    (s : SkeinModule K.complementOrientation R A) :
    φ (torusAction hτ hi ho hcore A y s) = φ (shellSkein hτ hi ho hcore A y) * φ s := by
  obtain ⟨s, rfl⟩ := (complementSkeinEquiv hτ hcore A).surjective s
  rw [torusAction, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_mul]
  | hmk r L =>
    simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc]
    congr 1
    induction s using SkeinModule.induction_on with
    | h0 => simp
    | hadd u v hu hv => simp only [map_add, hu, hv, mul_add]
    | hmk r V =>
      simp only [map_smul, mul_smul_comm]
      congr 1
      have hjs := contMDiff_complementInclusion hτ hcore
      have hji := complementInclusion_injective hτ hcore
      have hjd := (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv
      have hcl : ∀ W, φ (complementSkeinEquiv hτ hcore A (SkeinModule.mk _ R A W)) =
          linkTrace ρ (W.map hjs hji hjd) := fun W =>
        (congrArg φ (SkeinModule.map_mk (R := R) (A := A) hjs hji
          (isOrientationPreserving_complementInclusion hτ hcore) W)).trans (hφ _)
      rw [shellSkein_mk, hφ, SkeinAlgebra.mk]
      rw [SolidTorus.coreUnion]
      erw [SkeinModule.union₂_mk]
      rw [hcl, hcl, linkTrace_of_isDisjointUnion ρ
        ((FramedLink.isDisjointUnion_union _ _ _).map hjs hji hjd)]
      unfold shellLink
      refine congrArg₂ (· * ·) ?_ ?_
      · have hb := fun s => isRadialProfile_id.blend isRadialProfile_tubeProfile s
        have hF : Continuous fun q : ℝ × (Torus × openUnitInterval) =>
            coreShift hτ hi (hb q.1) q.2 :=
          ((ContMDiff.subtypeVal_comp_iff (I := (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))))
            _ _).1 fun q =>
            (hτ _).comp q ((SolidTorus.contMDiffAt_radialShift_family (x := (q.1, shell q.2))
              (SolidTorus.shell_snd_ne_zero q.2) (SolidTorus.contDiffAt_blendProfile
                isRadialProfile_id isRadialProfile_tubeProfile
                (norm_pos_iff.2 (SolidTorus.shell_snd_ne_zero q.2)))).comp
              (f := fun q : ℝ × (Torus × openUnitInterval) => (q.1, shell q.2)) q
              ((contMDiff_fst.prodMk (SolidTorus.contMDiff_shell.comp contMDiff_snd))
                  q))).continuous
        exact (prod_loopTrace_eq_of_homotopy ρ
          ⟨fun q => complementInclusion hτ hcore (coreShift hτ hi (hb q.1) q.2),
            hjs.continuous.comp hF⟩
          (f := ⟨fun x => complementInclusion hτ hcore (coreShift hτ hi isRadialProfile_id x),
            hjs.continuous.comp
              (SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_id).continuous⟩)
          (g := ⟨fun x => complementInclusion hτ hcore
              (coreShift hτ hi isRadialProfile_tubeProfile x),
            hjs.continuous.comp
              (SolidTorus.contMDiff_coreShift hτ hi isRadialProfile_tubeProfile).continuous⟩)
          (fun x => congrArg (complementInclusion hτ hcore)
            (Subtype.ext (by simp [coreShift, SolidTorus.blendProfile_zero])))
          (fun x => congrArg (complementInclusion hτ hcore)
            (Subtype.ext (by simp [coreShift, SolidTorus.blendProfile_one]))) L).symm
      · exact (prod_loopTrace_eq_of_homotopy ρ
          ⟨fun q => complementInclusion hτ hcore (coreMove hτ hi q.1 q.2),
            hjs.continuous.comp (SolidTorus.contMDiff_coreMove hτ hi ho).continuous⟩
          (f := ⟨complementInclusion hτ hcore, hjs.continuous⟩)
          (g := ⟨fun x => complementInclusion hτ hcore (coreMove hτ hi 1 x),
            hjs.continuous.comp (SolidTorus.contMDiff_coreMove_member hτ hi ho 1).continuous⟩)
          (fun x => congrArg (complementInclusion hτ hcore)
            (Subtype.ext (SolidTorus.radialMove_zero _)))
          (fun _ => rfl) V).symm

end Operator

include hτ hi ho hcore in
/-- If the classical value of a combination of threaded curves vanishes on the eigenvalue pairs of
the peripheral elements, a power of it maps the skein module into `t + 1` times it. -/
theorem exists_pow_torusAction_eq_smul
    (h0 : ∀ i, gaussLinkingIntegral (K.1.curve i)
      (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) = 0)
    {τ' : SolidTorus → SphereThree} (hτ' : IsTube τ') (ho' : IsOrientationPreservingTube τ')
    (hS' : IsSeifertFramed τ') (hK' : tubeCore τ' = K.1.sphereImage)
    (c : ℤ × ℤ →₀ ℂ[T;T⁻¹])
    (hc : ∀ l m : ℂˣ, ((l : ℂ), (m : ℂ)) ∈
      eigenvalueSet hτ'.meridianClass hτ'.longitudeClass → classicalValue c l m = 0) :
    ∃ e : ℕ, ∀ s, ∃ s', torusAction hτ hi ho hcore tUnit (curveCombination c ^ e) s =
      (T 1 + 1 : ℂ[T;T⁻¹]) • s' := by
  have : PathConnectedSpace K.sphereComplement := K.1.pathConnectedSpace_compl_sphereImage
  obtain ⟨x₀, E, j, hj, hval, hρ⟩ := exists_peripheralEquiv hτ hi ho hcore h0 hτ' ho' hS' hK'
  have := fg_fundamentalGroup_compl_tubeCore hτ' (hτ'.torusToCompl (1, 1))
  have : Group.FG (FundamentalGroup K.sphereComplement x₀) :=
    Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
  obtain ⟨φ, hφs, hφL, hφ0⟩ := K.exists_classicalTraceForm x₀
  set Rep := representationRing (FundamentalGroup K.sphereComplement x₀)
  let _ : Algebra ℂ[T;T⁻¹] Rep := ((algebraMap ℂ Rep).comp evalNegOne).toAlgebra
  let φ' : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] Rep :=
    { φ with map_smul' := hφs }
  obtain ⟨hmul, hthr⟩ := apply_shellSkein hτ hi ho hcore (φ := φ') hφL j hj hval
  have hper := (hρ (universalRepresentation (FundamentalGroup K.sphereComplement x₀))).2
  set f := φ' (shellSkein hτ hi ho hcore tUnit (curveCombination c))
  have hsgn : ∀ (n : ℤ) (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, ℂ)),
      evalRepresentation ρ (((-1) ^ n : Repˣ) : Rep) = (-1 : ℂ) ^ n := fun n ρ => by
    rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]
  have hf : IsNilpotent f := by
    refine isNilpotent_of_forall_evalRepresentation_eq_zero fun ρ => ?_
    obtain ⟨m₀, hm₀⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρ (E hτ'.meridianClass)).1)
    have hinv : ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (ρ (E hτ'.meridianClass)).1) m₀,
        Matrix.toLin' (ρ (E hτ'.longitudeClass)).1 v ∈
          Module.End.eigenspace (Matrix.toLin' (ρ (E hτ'.meridianClass)).1) m₀ := fun v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcm : (ρ (E hτ'.meridianClass)).1 * (ρ (E hτ'.longitudeClass)).1 =
          (ρ (E hτ'.longitudeClass)).1 * (ρ (E hτ'.meridianClass)).1 :=
        congrArg Subtype.val (((hτ'.commute_meridianClass_longitudeClass.map E).map ρ).eq)
      simp only [Matrix.toLin'_apply] at hv ⊢
      rw [mulVec_mulVec, hcm, ← mulVec_mulVec, hv, mulVec_smul]
    have : Nontrivial (Module.End.eigenspace
        (Matrix.toLin' (ρ (E hτ'.meridianClass)).1) m₀) := Submodule.nontrivial_iff_ne_bot.2 hm₀
    obtain ⟨l₀, hl₀⟩ := Module.End.exists_eigenvalue
      ((Matrix.toLin' (ρ (E hτ'.longitudeClass)).1).restrict hinv)
    obtain ⟨⟨v, hvm⟩, hv⟩ := hl₀.exists_hasEigenvector
    have hv0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
    have hlv : (ρ (E hτ'.longitudeClass)).1 *ᵥ v = l₀ • v :=
      congrArg Subtype.val hv.apply_eq_smul
    have hmv : (ρ (E hτ'.meridianClass)).1 *ᵥ v = m₀ • v := Module.End.mem_eigenspace_iff.1 hvm
    obtain ⟨l, rfl⟩ : IsUnit l₀ := (trace_eq_add_inv_of_eigenvector _ hv0 hlv).1.isUnit
    obtain ⟨m, rfl⟩ : IsUnit m₀ := (trace_eq_add_inv_of_eigenvector _ hv0 hmv).1.isUnit
    have hmem : ((l : ℂ), (m : ℂ)) ∈ eigenvalueSet hτ'.meridianClass hτ'.longitudeClass :=
      ⟨ρ.comp E.toMonoidHom, v, hv0, hlv, hmv⟩
    have hz : ∀ (g : SL(2, ℂ)) (z : ℂˣ), g.1 *ᵥ v = (z : ℂ) • v →
        ∀ n : ℤ, (g ^ n).1 *ᵥ v = ((z ^ n : ℂˣ) : ℂ) • v := fun g z hg n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [_root_.zpow_add_one, _root_.zpow_add_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
            hg,
          mulVec_smul, ih, smul_smul, Units.val_mul, mul_comm]
      | pred n ih =>
        have h1 : g⁻¹.1 *ᵥ v = ((z⁻¹ : ℂˣ) : ℂ) • v := by
          have h2 : g⁻¹.1 *ᵥ (g.1 *ᵥ v) = v := by
            rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
              SpecialLinearGroup.coe_one, one_mulVec]
          rw [hg, mulVec_smul] at h2
          rw [← inv_smul_smul₀ z.ne_zero (g⁻¹.1 *ᵥ v), h2, Units.val_inv_eq_inv_val]
        rw [_root_.zpow_sub_one, _root_.zpow_sub_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec,
            h1,
          mulVec_smul, ih, smul_smul, Units.val_mul, mul_comm]
    rw [← hc l m hmem, classicalValue, Finsupp.sum]
    simp only [f, curveCombination, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    have hg : (ρ (E (hτ'.longitudeClass ^ a * hτ'.meridianClass ^ b))).1 *ᵥ v =
        ((l ^ a * m ^ b : ℂˣ) : ℂ) • v := by
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, SpecialLinearGroup.coe_mul,
        ← mulVec_mulVec, hz _ m hmv, mulVec_smul, hz _ l hlv, smul_smul, Units.val_mul, mul_comm]
    have htr : evalRepresentation ρ (slTrace (universalRepresentation _
        (E (hτ'.longitudeClass ^ a * hτ'.meridianClass ^ b)))) =
        ((l ^ a * m ^ b : ℂˣ) : ℂ) + ((l ^ a * m ^ b : ℂˣ) : ℂ)⁻¹ :=
      (evalRepresentation_trace _ _).trans (trace_eq_add_inv_of_eigenvector _ hv0 hg).2
    rw [map_smul, map_smul, show ∀ (r : ℂ[T;T⁻¹]) (x : Rep),
      r • x = algebraMap ℂ Rep (evalNegOne r) * x from fun _ _ => rfl, hthr, hper, map_mul,
      map_mul, AlgHom.commutes, htr, hsgn, ← mul_assoc]
    congr 1
    simp [Units.val_zpow_eq_zpow_val, _root_.zpow_neg, mul_comm]
  obtain ⟨n, hn⟩ := hf
  have hpow : ∀ k, φ' (shellSkein hτ hi ho hcore tUnit (curveCombination c ^ (k + 1))) =
      f ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [f]
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ f (k + 1)]
  refine ⟨n + 1, fun s => hφ0 _ ?_⟩
  show φ' _ = 0
  rw [apply_torusAction hτ hi ho hcore (φ := φ') hφL, hpow, pow_succ, hn, zero_mul, zero_mul]

end Knot

end Canon

end
