import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TorusLiftHomology
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# The cusp frame of a tube about the figure-eight knot

Let the figure-eight group uniformize the interior of the exterior of a Seifert-framed tube. Near
the boundary torus of the exterior the tori of the collar lift as high as wished, with periods
plus or minus the meridian `1` and plus or minus the longitude `2 + 4ω`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.eq_zero_of_isSeifertFramed`
* `Canon.UpperHalfSpace3.FigureEight.Surgery.exists_cuspFrame`
-/

noncomputable section

open Set Topology Real
open scoped MatrixGroups unitInterval

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt
open scoped QuadraticAlgebra

/-- An element that conjugates a meridian power to a translation is a translation. -/
theorem isTranslation_of_conj {γ : figureEightGroup} {ε : ℤ} (hε : ε ≠ 0)
    (h : IsTranslation (γ * toGroup (cuspShift ε 0) * γ⁻¹)) : IsTranslation γ := by
  obtain ⟨g, rfl⟩ := toGroup_surjective γ
  have hshift : ∀ (p : UpperHalfSpace3),
      (toGroup g • toGroup (cuspShift ε 0) • p).height = (toGroup g • p).height := fun p => by
    have := h.height_smul (toGroup g • p)
    rwa [mul_smul, mul_smul, inv_smul_smul] at this
  have hf : ∀ p : UpperHalfSpace3, (toGroup (cuspShift ε 0) • p).heightFactor (toSL g.1) =
      p.heightFactor (toSL g.1) := fun p => by
    have h1 := hshift p
    rw [toGroup_smul g, toGroup_smul g] at h1
    change (toGroup (cuspShift ε 0) • p).height / _ = p.height / _ at h1
    rw [toGroup_cuspShift_smul, translationMatrix_smul_height,
      div_eq_div_iff (heightFactor_pos _ _).ne' (heightFactor_pos _ _).ne'] at h1
    rw [toGroup_cuspShift_smul]
    exact (mul_left_cancel₀ p.height_pos.ne' h1).symm
  have hc : g.1 1 0 = 0 := by
    have h0 := hf ⟨0, 1, one_pos⟩
    have h1 := hf ⟨-(ε : ℂ), 1, one_pos⟩
    simp only [heightFactor, toGroup_cuspShift_smul, translationMatrix_smul_base,
      translationMatrix_smul_height, toSL_apply, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im] at h0 h1
    simp at h0 h1
    have hε' : (ε : ℝ) ≠ 0 := Int.cast_ne_zero.2 hε
    have hsum : Complex.normSq (toComplex (g.1 1 0)) * (ε : ℝ) ^ 2 = 0 := by
      rw [Complex.normSq_apply]
      linear_combination (h0 - h1) / 2
    refine toComplex_injective ?_
    rw [map_zero, ← Complex.normSq_eq_zero]
    exact (mul_eq_zero.1 hsum).resolve_right (pow_ne_zero 2 hε')
  have hd : Complex.normSq (toComplex (g.1 1 1)) = 1 := by
    have hdet := g.1.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have h1 : norm (g.1 1 1) = 1 := Int.eq_one_of_mul_eq_one_left (norm_nonneg _)
      (show norm (g.1 0 0) * norm (g.1 1 1) = 1 by rw [← norm_mul, hdet]; decide)
    rw [normSq_toComplex, h1, Int.cast_one]
  refine isOneCuspGroup_figureEightGroup.isTranslation _ ⟨0, 2, two_pos⟩ one_lt_two ?_
  rw [toGroup_smul]
  show 1 < (2 : ℝ) / _
  simp [heightFactor, toSL_apply, hc, hd]

variable {τ : SolidTorus → SphereThree}

/-- In a peripheral pair of a Seifert-framed tube the longitude has no meridian part: it is
null-homologous. -/
theorem eq_zero_of_isSeifertFramed (hτ : IsTube τ) (hS : IsSeifertFramed τ)
    (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ OrbitSpace) {m : figureEightGroup} {n j : ℤ}
    (hp : IsPeripheralPair (fun _ : Unit => ⇑hτ.exteriorTorusMap) φ () m
      (toGroup (cuspShift n j))) : n = 0 := by
  have := isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have hΓ := isOneCuspGroup_figureEightGroup.isUniformizingGroup
  obtain ⟨c, -, hc, hc0, -⟩ := hτ.exists_collar
  have hU := hτ.manifoldInterior_knotExterior
  have hmem : ∀ z, c (z, ⟨1, mem_Ici.2 zero_le_one⟩) ∈ manifoldInterior 3 ↥(knotExterior τ) :=
    fun z => CuspCollar.collar_mem (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU z _
      one_pos
  obtain ⟨w₁, hw₁⟩ := CuspCollar.exists_isTorusLift (e := fun _ : Unit => ⇑hτ.exteriorTorusMap)
    hc hc0 hU hΓ hp hmem
  obtain ⟨P, hP0, hPU, hPc⟩ := CuspCollar.exists_push
    (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU
  obtain ⟨r, hr⟩ := hτ.exists_retraction
  let R : C(↥(tubeCore τ)ᶜ, OrbitSpace) :=
    ⟨fun a => φ ⟨P (1, r a), hPU 1 _ (Or.inl (show (0 : ℝ) < (1 : I) from one_pos))⟩,
      φ.continuous.comp
        ((P.continuous.comp (continuous_const.prodMk r.continuous)).subtype_mk _)⟩
  obtain ⟨hτ', hnull⟩ := hS
  have hγ : R.comp hτ'.longitudeLoop =
      (CuspCollar.torus (φ := φ) hmem).comp ⟨fun z : Circle => (z, 1), by fun_prop⟩ := by
    refine ContinuousMap.ext fun z => congrArg φ (Subtype.ext ?_)
    show P (1, r (knotExteriorToCompl τ (hτ.exteriorTorusMap (z, 1)))) = c ((z, 1), _)
    rw [hr, ← hc0, hPc]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  obtain ⟨χ, hχ⟩ := exists_abelianisation
  have h := hw₁.map_eq_one_of_isNullHomologousCurve hΓ (hγ ▸ hnull.comp R) χ
  rw [hχ] at h
  exact Multiplicative.ofAdd.injective h

/-- Near the torus of the exterior of a Seifert-framed tube the collar lifts as high as
wished, with periods plus or minus the meridian and plus or minus the longitude. -/
theorem exists_cuspFrame (hτ : IsTube τ) (hS : IsSeifertFramed τ)
    {c : C(Torus × Ici (0 : ℝ), knotExterior τ)} (hc : IsOpenEmbedding c)
    (hc0 : ∀ z, c (z, ⟨0, self_mem_Ici⟩) = hτ.exteriorTorusMap z)
    (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ OrbitSpace) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (η : ℝ) (hη : 0 < η) (ε j : ℤ) (w : C(ℝ × ℝ, UpperHalfSpace3)), IsUnit ε ∧ IsUnit j ∧
      (∀ v, R < (w v).height) ∧
      (∀ s t, w (s + 1, t) = toGroup (cuspShift 0 j) • w (s, t) ∧
        w (s, t + 1) = toGroup (cuspShift ε 0) • w (s, t)) ∧
      (∀ v, orbit (w v) = φ ⟨c (Gaussian.torusExp v, ⟨η, mem_Ici.2 hη.le⟩),
        CuspCollar.collar_mem (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0
          hτ.manifoldInterior_knotExterior _ _ hη⟩) ∧
      ∀ z (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ)), (t : ℝ) ≤ η →
        ∃ p : UpperHalfSpace3, R < p.height ∧ orbit p = φ ⟨c (z, t),
          CuspCollar.collar_mem (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0
            hτ.manifoldInterior_knotExterior z t ht⟩ := by
  have := isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have h1 := isOneCuspGroup_figureEightGroup
  have hΓ := h1.isUniformizingGroup
  have hU := hτ.manifoldInterior_knotExterior
  obtain ⟨m, l, hp, hm, hl, hgen⟩ := h1.exists_isPeripheralPair (φ := φ)
    (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU
  obtain ⟨ε, k, rfl⟩ := exists_cuspShift_of_isTranslation hm
  obtain ⟨n, j, rfl⟩ := exists_cuspShift_of_isTranslation hl
  obtain ⟨hε, rfl⟩ := isUnit_and_eq_zero_of_forall_hom fun G _ ψ hψ =>
    hτ.eq_one_of_isPeripheralPair hΓ hp ψ hψ
  have hmem : ∀ z, c (z, ⟨1, mem_Ici.2 zero_le_one⟩) ∈ manifoldInterior 3 ↥(knotExterior τ) :=
    fun z => CuspCollar.collar_mem (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU z _
      one_pos
  obtain ⟨w₁, hw₁⟩ := CuspCollar.exists_isTorusLift (e := fun _ : Unit => ⇑hτ.exteriorTorusMap)
    hc hc0 hU hΓ hp hmem
  obtain rfl : n = 0 := eq_zero_of_isSeifertFramed hτ hS φ hp
  obtain ⟨a, b, hab⟩ := hgen _ ⟨_, toGroup_cuspShift_smul 0 1⟩
  have hj : IsUnit j := by
    have hz : ∀ k n' j' : ℤ,
        toGroup (cuspShift n' j') ^ k = toGroup (cuspShift (k * n') (k * j')) :=
      fun k n' j' => by
        have h := map_zpow (toGroup.comp cuspShiftHom) (Multiplicative.ofAdd (n', j')) k
        rw [← ofAdd_zsmul] at h
        simpa [cuspShiftHom] using h.symm
    have e : toGroup (cuspShift 0 1) = toGroup (cuspShift (a * ε) (b * j)) := by
      rw [hab, hz, hz, mul_zero, mul_zero, ← map_mul, ← cuspShift_add, zero_add, add_zero]
    exact isUnit_of_mul_isUnit_right (by rw [← (cuspShift_inj e).2]; exact isUnit_one)
  obtain ⟨η, hη, hdeep⟩ := h1.exists_depth (φ := φ) (e := fun _ : Unit => ⇑hτ.exteriorTorusMap)
    hc hc0 hU R
  -- the torus at depth one moves to depth `η`
  let f : C(Torus, OrbitSpace) :=
    (φ : C(manifoldInterior 3 ↥(knotExterior τ), OrbitSpace)).comp
      ⟨fun z => ⟨c (z, ⟨η, mem_Ici.2 hη.le⟩), CuspCollar.collar_mem
        (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU z _ hη⟩,
        (c.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hd : ∀ u : I, 0 < (1 - (u : ℝ)) + u * η := fun u => by
    rcases u.2.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 u.2.2) (mul_pos h hη)
  have hhom : (CuspCollar.torus (φ := φ) hmem).Homotopic f := ⟨{
    toFun := fun x => φ ⟨c (x.2, ⟨(1 - (x.1 : ℝ)) + x.1 * η, mem_Ici.2 (hd x.1).le⟩),
      CuspCollar.collar_mem (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU _ _ (hd x.1)⟩
    continuous_toFun :=
      φ.continuous.comp ((c.continuous.comp (by fun_prop)).subtype_mk _)
    map_zero_left := fun z => congrArg φ (Subtype.ext (congrArg c (Prod.ext rfl
      (Subtype.ext (by simp)))))
    map_one_left := fun z => congrArg φ (Subtype.ext (congrArg c (Prod.ext rfl
      (Subtype.ext (by simp))))) }⟩
  obtain ⟨w₂, hw₂, hw₂f⟩ := hw₁.exists_of_homotopic hΓ hhom
  have hhigh : ∀ v, ∃ δ : figureEightGroup, R < (δ • w₂ v).height := fun v => by
    obtain ⟨p, hp2, hpf⟩ := hdeep (Gaussian.torusExp v) ⟨η, mem_Ici.2 hη.le⟩ hη le_rfl
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' (hpf.trans (hw₂f v).symm))
    exact ⟨δ, by rw [show δ • w₂ v = p from hδ]; exact hp2⟩
  obtain ⟨γ, hγ⟩ := hhigh 0
  have hγw : ∀ v, 1 < (γ • w₂ v).height := h1.forall_one_lt_height
    (w₂.continuous.const_smul γ) (fun v => by
      obtain ⟨δ, hδ⟩ := hhigh v
      exact ⟨δ * γ⁻¹, by rw [mul_smul, inv_smul_smul]; linarith⟩) (hR.trans_lt hγ)
  have hγw2 : ∀ v, R < (γ • w₂ v).height := fun v => by
    obtain ⟨δ, hδ⟩ := hhigh v
    have h := height_smul_of_high (γ := δ * γ⁻¹) (hγw v)
      (by rw [mul_smul, inv_smul_smul]; linarith) (γ • w₂ v)
    rw [mul_smul, inv_smul_smul] at h
    rwa [← h]
  have hγT : IsTranslation γ := by
    refine isTranslation_of_conj hε.ne_zero (h1.isTranslation _ (γ • w₂ (0, 0)) (hγw _) ?_)
    rw [mul_smul, mul_smul, inv_smul_smul, ← (hw₂ 0 0).2]
    exact hγw _
  refine ⟨η, hη, ε, j, ⟨fun v => γ • w₂ v, w₂.continuous.const_smul γ⟩, hε, hj, hγw2,
    fun s t => ⟨?_, ?_⟩, fun v => ?_, hdeep⟩
  · show γ • w₂ (s + 1, t) = _ • γ • w₂ (s, t)
    rw [(hw₂ s t).1, smul_smul, smul_smul, hγT.mul_comm h1 hl]
  · show γ • w₂ (s, t + 1) = _ • γ • w₂ (s, t)
    rw [(hw₂ s t).2, smul_smul, smul_smul, hγT.mul_comm h1 hm]
  · refine Eq.trans ?_ (hw₂f v)
    exact orbit_eq_orbit.2 ⟨γ, rfl⟩

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
