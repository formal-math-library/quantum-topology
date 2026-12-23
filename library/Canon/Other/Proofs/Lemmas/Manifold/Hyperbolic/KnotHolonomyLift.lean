import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianTube
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateKnotSlopes
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup

/-!
# Lifting the holonomy of a knot complement to `SL(2, ℂ)`

Every generator of a Wirtinger presentation is a meridian, so its holonomy is parabolic and has one
lift of trace two; these lifts obey the relations. A sign change on all meridians moves the trace of
a given meridian to two.

## Main results

* `Canon.IsTube.exists_holonomyLift`
-/

noncomputable section

open MeasureTheory Matrix
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- Matrices of trace two with one isometry are equal. -/
theorem eq_of_toIsometryEquiv_eq_of_trace {A B : SL(2, ℂ)}
    (h : toIsometryEquiv A = toIsometryEquiv B) (hA : A.1.trace = 2) (hB : B.1.trace = 2) :
    A = B := by
  rcases eq_or_eq_neg_of_toIsometryEquiv_eq h with e | e
  · exact e
  · rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, hB] at hA
    norm_num at hA

/-- A conjugate of a translation has trace two. -/
theorem trace_conj_translationMatrix (g : SL(2, ℂ)) (w : ℂ) :
    (g * translationMatrix w * g⁻¹).1.trace = 2 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, Matrix.trace_fin_two]
  simp [translationMatrix_coe]
  norm_num

end UpperHalfSpace3

namespace LinkDiagram

variable {D : LinkDiagram} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- If the isometries of the generators of a knot diagram are parabolic and those of the free
circles are Poincaré extensions, the group lifts to matrices, the generators to trace two. -/
theorem exists_lift_of_parabolic (Ψ : D.WirtingerGroup →* Γ)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hP : ∀ x, ∃ P : SL(2, ℂ), P.1.trace = 2 ∧ toIsometryEquiv P = (Ψ (D.arcGen x)).1) :
    ∃ σ : D.WirtingerGroup →* SL(2, ℂ), ∀ w, toIsometryEquiv (σ w) = (Ψ w).1 := by
  choose P htr hP using hP
  choose A hA using fun k => hlift (Ψ (D.circleGen k))
  have hconj : ∀ a b, (P a * P b * (P a)⁻¹).1.trace = 2 ∧ ((P a)⁻¹ * P b * P a).1.trace = 2 := by
    refine fun a b => ⟨?_, ?_⟩ <;>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul]
    · rw [inv_mul_cancel_left, htr]
    · rw [mul_inv_cancel_left, htr]
  have hg : D.IsWirtingerLabelling P :=
    { edge := fun x => eq_of_toIsometryEquiv_eq_of_trace
        (by rw [hP, hP, D.isWirtingerLabelling_arcGen.edge]) (htr _) (htr _)
      upper := fun c => eq_of_toIsometryEquiv_eq_of_trace
        (by rw [hP, hP, D.isWirtingerLabelling_arcGen.upper]) (htr _) (htr _)
      lower := fun c => by
        have h := D.isWirtingerLabelling_arcGen.lower c
        cases hc : D.isPositive c <;> simp only [hc, Bool.false_eq_true, if_true, if_false] at h ⊢
        · exact eq_of_toIsometryEquiv_eq_of_trace (by simp [hP, h, map_mul, map_inv]) (htr _)
            (hconj _ _).2
        · exact eq_of_toIsometryEquiv_eq_of_trace (by simp [hP, h, map_mul, map_inv]) (htr _)
            (hconj _ _).1 }
  refine ⟨hg.hom A, DFunLike.congr_fun (WirtingerGroup.hom_ext
    (φ := toIsometryEquiv.comp (hg.hom A)) (ψ := Γ.subtype.comp Ψ)
    (fun x => ?_) fun k => ?_)⟩
  · simp [hP]
  · simp [hA]

/-- A diagram has a character of its group with central values that act trivially on hyperbolic
space and are `-1` on every generator. -/
theorem exists_signHom (D : LinkDiagram) :
    ∃ ε : D.WirtingerGroup →* Subgroup.center SL(2, ℂ),
      (∀ x, (ε (D.arcGen x) : SL(2, ℂ)) = -1) ∧
        ∀ w, toIsometryEquiv (ε w : SL(2, ℂ)) = 1 := by
  let z : Subgroup.center SL(2, ℂ) :=
    ⟨-1, Subgroup.mem_center_iff.2 fun g => by rw [mul_neg_one, neg_one_mul]⟩
  have hg : D.IsWirtingerLabelling fun _ => z :=
    { edge := fun _ => rfl
      upper := fun _ => rfl
      lower := fun c => by split_ifs <;> simp }
  refine ⟨hg.hom fun _ => 1, fun x => by simp [z], DFunLike.congr_fun (WirtingerGroup.hom_ext
    (φ := (toIsometryEquiv.comp (Subgroup.center SL(2, ℂ)).subtype).comp (hg.hom fun _ => 1))
    (ψ := 1) (fun x => ?_) fun k => ?_)⟩
  · simp [z, toIsometryEquiv_neg]
  · simp

end LinkDiagram

/-- The holonomy of the complement of a knot lifts to matrices, with the meridian of any tube
going to the lift of trace two. -/
theorem IsTube.exists_holonomyLift {K : Knot} {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hcore : tubeCore τ = K.1.sphereImage) {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (hΓ : IsUniformizingGroup Γ ↥(tubeCore τ)ᶜ) {S : Set UpperHalfSpace3}
    (hS : IsFundamentalDomain Γ S hyperbolicMeasure) (hSf : hyperbolicMeasure S ≠ ⊤)
    (Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* Γ) {g : SL(2, ℂ)}
    (hμ : (Φ hτ.meridianClass).1 = frameTranslation g 1) :
    ∃ σ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
      (∀ x, toIsometryEquiv (σ x) = (Φ x).1) ∧
        σ hτ.meridianClass = g * translationMatrix 1 * g⁻¹ := by
  obtain ⟨D, hD⟩ := K.1.exists_represents
  have hunknot : ¬ K.1.IsUnknot := fun hu => by
    obtain ⟨φ, -, hφ⟩ := hu.areAmbientIsotopic_sphereImage
    obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image φ
      (hφ.trans (Knot.sphereImage_unknot : (Link.unlink 1).sphereImage = standardCircle))
    have hv : HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ (hyperbolicMeasure S).toReal :=
      ⟨ENNReal.toReal_nonneg, Γ, hΓ.congr (Homeomorph.setCongr (by rw [hcore])), S, hS,
        (ENNReal.ofReal_toReal hSf).symm⟩
    exact not_hasHyperbolicVolume_standardCircle_compl _ (hv.congr e)
  have hknot : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  have hc : 0 < D.numCrossings := hD.numCrossings_pos K.2 hunknot
  obtain ⟨τ', hτ', -, -, hcore', e, hconj⟩ := D.exists_tube_arcGen K.2 hD (⟨0, hc⟩, 0)
  -- the generators are parabolic
  have hΓ' : IsUniformizingGroup Γ ↥(tubeCore τ')ᶜ :=
    hΓ.congr (Homeomorph.setCongr (by rw [hcore, hcore']))
  have hlift := hτ.exists_toIsometryEquiv_eq hΓ
  obtain ⟨Φ', g', h', s', hdata⟩ := hτ'.exists_isCuspData hΓ' hS hSf
  let Ψ : D.WirtingerGroup ≃* Γ := e.symm.trans Φ'
  have hP : ∀ x, ∃ P : SL(2, ℂ), P.1.trace = 2 ∧ toIsometryEquiv P = (Ψ (D.arcGen x)).1 := by
    intro x
    obtain ⟨d, hd⟩ := isConj_iff.1
      (hconj.trans (D.isWirtingerLabelling_arcGen.isConj hknot _ x))
    obtain ⟨B, hB⟩ := hlift (Φ' (e.symm d))
    refine ⟨B * g' * translationMatrix 1 * (B * g')⁻¹, trace_conj_translationMatrix _ _, ?_⟩
    have hm : (Φ' hτ'.meridianClass).1 = frameTranslation g' 1 := IsometryEquiv.ext fun p => by
      obtain ⟨q, rfl⟩ : ∃ q, p = g' • q := ⟨g'⁻¹ • p, (smul_inv_smul g' p).symm⟩
      rw [frameTranslation_smul]
      exact hdata.meridian_smul () q
    show frameTranslation (B * g') 1 = _
    rw [← conj_frameTranslation, hB, ← hm, ← hd]
    show _ = ((e.symm.trans Φ') _).1
    simp only [MulEquiv.trans_apply, map_mul, map_inv, MulEquiv.symm_apply_apply, Subgroup.coe_mul,
      InvMemClass.coe_inv]
  obtain ⟨σ₀, hσ₀⟩ := D.exists_lift_of_parabolic Ψ.toMonoidHom hlift hP
  obtain ⟨ε₀, hε₀, hεtriv⟩ := D.exists_signHom
  let j : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* D.WirtingerGroup :=
    (Φ.trans Ψ.symm).toMonoidHom
  have hσ : ∀ x, toIsometryEquiv (σ₀ (j x)) = (Φ x).1 := fun x => by
    rw [hσ₀]
    simp [j]
  rcases eq_or_eq_neg_of_toIsometryEquiv_eq ((hσ hτ.meridianClass).trans hμ) with h | h
  · exact ⟨σ₀.comp j, hσ, h⟩
  -- otherwise change the sign on the meridians
  let ε := ε₀.comp j
  have hsq : ∀ x, toIsometryEquiv (ε x : SL(2, ℂ)) = 1 := fun x => hεtriv (j x)
  have hεμ : (ε hτ.meridianClass : SL(2, ℂ)) = -1 := by
    by_contra hne
    have h1 : ε hτ.meridianClass = 1 := by
      refine Subtype.ext ?_
      rcases eq_or_eq_neg_of_toIsometryEquiv_eq ((hsq _).trans (map_one _).symm) with h | h
      · exact h
      · exact absurd h hne
    have hm : hτ.slopeLoopClass 1 0 = hτ.meridianClass :=
      mapOfEq_torusBaseClass _ hτ.meridianLoop 1 0
        (fun z => by simp [IsTube.meridianLoop, torusCurve]; rfl) rfl
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    have : LocallyPathConnectedSpace SphereThree :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
    have htriv : ε = 1 :=
      hτ.eq_one_of_meridian (EuclideanSpace ℝ (Fin 3)) ε (hm ▸ h1)
    have h2 := hε₀ (⟨0, hc⟩, 0)
    rw [show ε₀ (D.arcGen (⟨0, hc⟩, 0)) = ε (Φ.symm (Ψ (D.arcGen (⟨0, hc⟩, 0)))) by
      simp [ε, j], htriv] at h2
    have h3 := congrArg (fun A : SL(2, ℂ) => A.1 0 0) h2
    norm_num at h3
  refine ⟨MonoidHom.mk' (fun x => (ε x : SL(2, ℂ)) * σ₀ (j x)) fun a b => ?_, fun x => ?_, ?_⟩
  · simp only [map_mul, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← Subgroup.mem_center_iff.1 (ε b).2 (σ₀ (j a)), mul_assoc]
  · show toIsometryEquiv ((ε x : SL(2, ℂ)) * σ₀ (j x)) = _
    rw [map_mul, hsq, one_mul, hσ]
  · show (ε _ : SL(2, ℂ)) * σ₀ (j _) = _
    rw [hεμ, h]
    simp

end Canon

end
