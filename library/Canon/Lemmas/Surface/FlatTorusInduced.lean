/-
Induced automorphisms over a mapping class of the flat torus.
-/
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.Lemmas.Surface.PuncturedFlatTorus
import Canon.Surface.ExtensionAut

/-!
# Induced automorphisms over a mapping class of the flat torus

Every automorphism of the extension induced by a pointed mapping class of the flat torus acts on
the winding numbers as any map of the torus homotopic to a representative does.

## Main results

* `Surface.PuncturedFlatTorus.winding_apply_of_induces`: the action on winding numbers.
* `Matrix.SpecialUnitaryGroup.exists_conj_inv_of_commute`: commuting elements of `SU(2)` are
  inverted by one conjugation.
-/

open scoped Manifold ContDiff
open FlatConnection Manifold

noncomputable section

namespace Surface.PuncturedFlatTorus

/-- In a commutative target a change of base point along any path is that of any other. -/
theorem map_mulEquivOfPath_eq_mapOfEq {X A : Type*} [TopologicalSpace X] [CommGroup A]
    (f : C(X, X)) {x y : X} (h : f x = y) (ε : Path (f x) y)
    (c : FundamentalGroup X y →* A) (P : FundamentalGroup X x) :
    c (FundamentalGroup.fundamentalGroupMulEquivOfPath ε (FundamentalGroup.map f x P)) =
      c (FundamentalGroup.mapOfEq f h P) := by
  subst h
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul,
    map_inv, mul_inv_cancel_comm, FundamentalGroup.mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- An automorphism induced by `φ` acts on winding numbers as a map fixing the base point and
homotopic on the torus to a representative of `φ`. -/
theorem winding_apply_of_induces
    {μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1}
    {m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
      PresentedGroup {FreeGroup.mk (surfaceWord 1)}}
    (hl : PunctureMarking.LiesOver μ m)
    (f : diffeoGroup flatTorusClosedOriented.orientation ({puncture} : Set (FlatTorus 2)))
    (f₀ : C(FlatTorus 2, FlatTorus 2)) (h₀ : f₀ baseOff.1 = baseOff.1)
    (H : f₀.Homotopy ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)))
    {α : SurfaceGroupExtension.centreAut 1}
    (hα : Mod.InducesExtensionAut flatTorusClosedOriented μ (QuotientGroup.mk f) α)
    (z : SurfaceGroupExtension 1) :
    winding m ((α : MulAut (SurfaceGroupExtension 1)) z) =
      coord (FundamentalGroup.Concat.map f₀ h₀
        (m.symm (SurfaceGroupExtension.toSurfaceGroup 1 z))) := by
  have := (flatTorusClosedOriented.isOfType.compl_of_closed
    (Set.finite_singleton puncture)).pathConnectedSpace
  let γ := PathConnectedSpace.somePath (puncturedHomeo f baseOff) baseOff
  set σ : MulAut (SurfaceGroupExtension 1) :=
    MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ) with hσ
  have hq : (QuotientGroup.mk σ : OuterMulAut (SurfaceGroupExtension 1)) =
      QuotientGroup.mk (α : MulAut (SurfaceGroupExtension 1)) :=
    (diffeoExtensionClass_eq flatTorusClosedOriented μ f γ).symm.trans hα
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 hq
  have hz : (α : MulAut (SurfaceGroupExtension 1)) z = σ (a * z * a⁻¹) := by
    rw [← MulAut.conj_apply, ha, ← MulAut.mul_apply, mul_inv_cancel_left]
  have key : ∀ w, winding m (σ w) = coord (FundamentalGroup.Concat.map f₀ h₀
      (m.symm (SurfaceGroupExtension.toSurfaceGroup 1 w))) := by
    intro w
    obtain ⟨v, rfl⟩ := μ.surjective w
    induction v using QuotientGroup.induction_on with
    | _ y =>
      have h1 : σ (μ (QuotientGroup.mk y)) =
          μ (QuotientGroup.mk ((puncturedHomeo f).mulAutFundamentalGroup γ y)) := by
        simp only [hσ, MulAut.congr]
        exact congrArg μ (congrArg _ (μ.symm_apply_apply _))
      change coord (m.symm (SurfaceGroupExtension.toSurfaceGroup 1 _)) = _
      rw [h1, hl, hl]
      refine (congrArg coord (m.symm_apply_apply _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun u => coord (FundamentalGroup.Concat.map f₀ h₀ u))
        (m.symm_apply_apply _)).symm
      rw [PunctureMarking.concatMap_rfl, PunctureMarking.concatMap_rfl]
      change FlatTorusShear.coord (FundamentalGroup.map (PunctureMarking.inclusion puncture) baseOff
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map
            ((puncturedHomeo f : ({puncture}ᶜ : Set (FlatTorus 2)) ≃ₜ _) :
              C(({puncture}ᶜ : Set (FlatTorus 2)), ({puncture}ᶜ : Set (FlatTorus 2))))
            baseOff y.unop))) =
        FlatTorusShear.coord (FundamentalGroup.mapOfEq f₀ h₀
          (FundamentalGroup.map (PunctureMarking.inclusion puncture) baseOff y.unop))
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      have hc : ((PunctureMarking.inclusion puncture).comp
          ((puncturedHomeo f : ({puncture}ᶜ : Set (FlatTorus 2)) ≃ₜ _) :
            C(({puncture}ᶜ : Set (FlatTorus 2)), ({puncture}ᶜ : Set (FlatTorus 2))))) =
          ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)).comp
            (PunctureMarking.inclusion puncture) := rfl
      erw [← FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply
        (((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)))
        (PunctureMarking.inclusion puncture)]
      erw [FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy H baseOff.1,
        ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      exact map_mulEquivOfPath_eq_mapOfEq f₀ h₀ _ FlatTorusShear.coord _
  rw [hz, key]
  simp only [map_mul, map_inv]
  erw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

end Surface.PuncturedFlatTorus

namespace Matrix.SpecialUnitaryGroup

/-- Two commuting elements of `SU(2)` are inverted by one conjugation: a rotation by a half turn
about an axis perpendicular to theirs. -/
theorem exists_conj_inv_of_commute (A B : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (h : A * B = B * A) :
    ∃ K : Matrix.specialUnitaryGroup (Fin 2) ℂ, K * A * K⁻¹ = A⁻¹ ∧ K * B * K⁻¹ = B⁻¹ := by
  have hrow : ∀ X : Matrix.specialUnitaryGroup (Fin 2) ℂ, X.1 1 0 = -starRingEnd ℂ (X.1 0 1) ∧
      star X.1 = X.1.adjugate := by
    intro X
    obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 X.2
    have h1 : star X.1 = X.1.adjugate := by
      have h2 : X.1 * X.1.adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
      calc star X.1 = star X.1 * (X.1 * X.1.adjugate) := by rw [h2, mul_one]
        _ = X.1.adjugate := by
          rw [← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hu, one_mul]
    refine ⟨?_, h1⟩
    have h3 := congrFun (congrFun h1 1) 0
    simp [Matrix.adjugate_fin_two, Matrix.star_apply] at h3
    linear_combination h3
  obtain ⟨q, hq, hqA, hqB⟩ : ∃ q : ℂ, q * starRingEnd ℂ q = 1 ∧
      q * starRingEnd ℂ (A.1 0 1) + starRingEnd ℂ q * A.1 0 1 = 0 ∧
      q * starRingEnd ℂ (B.1 0 1) + starRingEnd ℂ q * B.1 0 1 = 0 := by
    have hAB : A.1 0 1 * starRingEnd ℂ (B.1 0 1) = B.1 0 1 * starRingEnd ℂ (A.1 0 1) := by
      have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, (hrow A).1, (hrow B).1,
        mul_comm (B.1 0 0)] at h1
      linear_combination -h1
    have hunit : ∀ b : ℂ, b ≠ 0 → (Complex.I * b / ‖b‖) *
        starRingEnd ℂ (Complex.I * b / ‖b‖) = 1 ∧ ∀ c : ℂ,
        b * starRingEnd ℂ c = c * starRingEnd ℂ b →
          Complex.I * b / ‖b‖ * starRingEnd ℂ c + starRingEnd ℂ (Complex.I * b / ‖b‖) * c = 0 := by
      intro b hb
      have hb' : (‖b‖ : ℂ) ≠ 0 := by simpa using hb
      have hn : b * starRingEnd ℂ b = (‖b‖ : ℂ) * ‖b‖ := by
        rw [Complex.mul_conj']
        ring
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
      refine ⟨?_, fun c hc => ?_⟩
      · field_simp
        linear_combination hn - Complex.I_sq * (b * starRingEnd ℂ b)
      · field_simp
        linear_combination Complex.I * hc
    rcases eq_or_ne (A.1 0 1) 0 with ha | ha
    · rcases eq_or_ne (B.1 0 1) 0 with hb | hb
      · exact ⟨1, by simp, by simp [ha], by simp [hb]⟩
      · obtain ⟨h1, h2⟩ := hunit _ hb
        exact ⟨_, h1, by simp [ha], h2 _ rfl⟩
    · obtain ⟨h1, h2⟩ := hunit _ ha
      exact ⟨_, h1, h2 _ rfl, h2 _ hAB⟩
  let K : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨!![0, q; -starRingEnd ℂ q, 0],
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, hq, mul_comm (starRingEnd ℂ q) q]), by
      rw [Matrix.det_fin_two]
      simp
      linear_combination hq⟩⟩
  have hK : ∀ X : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      q * starRingEnd ℂ (X.1 0 1) + starRingEnd ℂ q * X.1 0 1 = 0 → K * X * K⁻¹ = X⁻¹ := by
    intro X hX
    rw [mul_inv_eq_iff_eq_mul]
    refine Subtype.ext ?_
    change K.1 * X.1 = star X.1 * K.1
    rw [(hrow X).2, Matrix.adjugate_fin_two, Matrix.eta_fin_two X.1, (hrow X).1]
    simp only [K, Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    generalize X.1 0 1 = b at hX ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -hX
    · ring
    · ring
    · linear_combination -hX
  exact ⟨K, hK A hqA, hK B hqB⟩

end Matrix.SpecialUnitaryGroup

end
