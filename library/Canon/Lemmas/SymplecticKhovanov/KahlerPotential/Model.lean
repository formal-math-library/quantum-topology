/-
Diffeomorphisms that carry the form of one potential to that of another.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Isotopy

/-!
# Change of the potential

A diffeomorphism of a submanifold that carries the primitive `-dᶜΨ` to `-dᶜΦ`, up to a differential,
carries the symplectic geometry for the potential `Ψ` to that for `Φ`.

## Main definition and results

* `KahlerPotential.IsModel Φ Ψ Y g g'`: such a diffeomorphism `g` with its inverse `g'`.
* `KahlerPotential.IsModel.kahlerForm_map`: it carries the form of `Ψ` to that of `Φ`.
* `KahlerPotential.IsModel.isExactSymplectomorphism_iff`,
  `KahlerPotential.IsModel.areHamiltonianIsotopicMaps_iff`,
  `KahlerPotential.IsModel.areHamiltonianIsotopic_iff`,
  `KahlerPotential.IsModel.isCompactExactLagrangian_iff`: **the notions correspond.**
-/

open EmbeddedKahler Function Set SeidelSmith FurtherTheory.SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ Ψ : E → ℝ} {Y : Set E}
  {g g' : E → E}

/-- **Exact maps are symplectic**, for the forms of two potentials. -/
theorem kahlerForm_eq_of_exact [FiniteDimensional ℂ E] {d : ℕ} (hY : HigherBord.IsSubmanifold d Y)
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hg : ContDiff ℝ ∞ g) {κ : E → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (h : ∀ y ∈ Y, ∀ v ∈ tangent Y y,
      liouvilleForm Φ (g y) (fderiv ℝ g y v) = liouvilleForm Ψ y v + fderiv ℝ κ y v) {y v w : E}
    (hy : y ∈ Y) (hv : v ∈ tangent Y y) (hw : w ∈ tangent Y y) :
    kahlerForm Φ (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) = kahlerForm Ψ y v w := by
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hdΦ : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdΨ : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  let α : E → E →L[ℝ] ℝ := fun y =>
    (fderiv ℝ Ψ y).comp J - (fderiv ℝ Φ (g y)).comp (J.comp (fderiv ℝ g y))
  have hα : Differentiable ℝ α := by fun_prop
  have h1 : ∀ a b, fderiv ℝ α y a b = fderiv ℝ (fderiv ℝ Ψ) y a (Complex.I • b) -
      (fderiv ℝ (fderiv ℝ Φ) (g y) (fderiv ℝ g y a) (Complex.I • fderiv ℝ g y b) +
        fderiv ℝ Φ (g y) (Complex.I • fderiv ℝ (fderiv ℝ g) y a b)) := fun a b => by
    have h2 : HasFDerivAt (fun y => α y b) _ y :=
      ((hdΨ y).hasFDerivAt.clm_apply (hasFDerivAt_const (J b) y)).sub
        (((hdΦ _).hasFDerivAt.comp y (hgd y).hasFDerivAt).clm_apply
          (J.hasFDerivAt.comp y ((hdg y).hasFDerivAt.clm_apply (hasFDerivAt_const b y))))
    have h3 : fderiv ℝ α y a b = fderiv ℝ (fun y => α y b) y a := by
      rw [fderiv_clm_apply (hα y) (differentiableAt_const _)]
      simp
    rw [h3, h2.fderiv]
    simp [J]
    ring
  have h2 := fderiv_symm_of_isSubmanifold hY contDiff_id hα hκ (fun y hy v hv => ?_) hy hv hw
  · have h3 : fderiv ℝ (fderiv ℝ g) y v w = fderiv ℝ (fderiv ℝ g) y w v :=
      (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (n := 2) (by simp) v w
    rw [fderiv_id, id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, h1, h1, h3] at h2
    rw [kahlerForm_eq (contDiff_infty.1 hΦ 2), kahlerForm_eq (contDiff_infty.1 hΨ 2)]
    linarith
  · rw [fderiv_id, ← sub_eq_iff_eq_add'.2 (h y hy v hv)]
    simp [α, J, liouvilleForm]
    ring

/-- The map `g`, with the inverse `g'`, is a diffeomorphism of the vector space that maps the subset
`Y` onto itself and carries the primitive `-dᶜΨ` on `Y` to `-dᶜΦ`, up to a differential. -/
structure IsModel (Φ Ψ : E → ℝ) (Y : Set E) (g g' : E → E) : Prop where
  contDiff : ContDiff ℝ ∞ g
  contDiff_inverse : ContDiff ℝ ∞ g'
  left_inverse : ∀ y, g' (g y) = y
  right_inverse : ∀ y, g (g' y) = y
  mapsTo : MapsTo g Y Y
  mapsTo_inverse : MapsTo g' Y Y
  exact : ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ ∀ y ∈ Y, ∀ v ∈ tangent Y y,
    liouvilleForm Φ (g y) (fderiv ℝ g y v) = liouvilleForm Ψ y v + fderiv ℝ κ y v

namespace IsModel

variable (h : IsModel Φ Ψ Y g g')
include h

/-- The derivatives are inverse to each other. -/
theorem fderiv_fderiv_inverse (y v : E) : fderiv ℝ g (g' y) (fderiv ℝ g' y v) = v :=
  fderiv_fderiv_of_leftInverse (h.contDiff.differentiable (by simp))
    (h.contDiff_inverse.differentiable (by simp)) h.right_inverse y v

theorem fderiv_mem {y v : E} (hv : v ∈ tangent Y y) : fderiv ℝ g y v ∈ tangent Y (g y) :=
  fderiv_mem_tangent (h.contDiff.differentiable (by simp) y) h.mapsTo hv

theorem bijOn : BijOn g Y Y :=
  InvOn.bijOn ⟨fun y _ => h.left_inverse y, fun y _ => h.right_inverse y⟩ h.mapsTo h.mapsTo_inverse

/-- The inverse carries the forms back. -/
theorem symm : IsModel Ψ Φ Y g' g := by
  obtain ⟨κ, hκ, he⟩ := h.exact
  have hgd' := h.contDiff_inverse.differentiable (by simp)
  refine ⟨h.contDiff_inverse, h.contDiff, h.right_inverse, h.left_inverse, h.mapsTo_inverse,
    h.mapsTo, fun y => -κ (g' y), (hκ.comp h.contDiff_inverse).neg, fun y hy v hv => ?_⟩
  have h1 := he _ (h.mapsTo_inverse hy) _ (fderiv_mem_tangent (hgd' y) h.mapsTo_inverse hv)
  rw [h.fderiv_fderiv_inverse, h.right_inverse] at h1
  have h2 : HasFDerivAt (fun y => -κ (g' y)) _ y :=
    ((hκ.differentiable (by simp) _).hasFDerivAt.comp y (hgd' y).hasFDerivAt).neg
  rw [h2.fderiv, neg_apply, ContinuousLinearMap.comp_apply, h1]
  ring

theorem bijOn_conj {f : E → E} (hf : BijOn f Y Y) : BijOn (fun y => g' (f (g y))) Y Y :=
  h.symm.bijOn.comp (hf.comp h.bijOn)

/-- The tangent spaces are carried to such. -/
theorem tangent_eq_map (y : E) :
    tangent Y (g y) = (tangent Y y).map (fderiv ℝ g y : E →ₗ[ℝ] E) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.map_le_iff_le_comap.2 fun v => h.fderiv_mem)
  have h1 := h.symm.fderiv_mem hv
  have h2 := h.fderiv_fderiv_inverse (g y) v
  rw [h.left_inverse] at h1 h2
  exact ⟨_, h1, h2⟩

/-- **The form of `Ψ` is carried to that of `Φ`.** -/
theorem kahlerForm_map (hΦ : ContDiff ℝ ∞ Φ) (hY : KahlerPotential.IsSymplecticSubmanifold Ψ Y)
    {y v w : E} (hy : y ∈ Y) (hv : v ∈ tangent Y y) (hw : w ∈ tangent Y y) :
    kahlerForm Φ (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) = kahlerForm Ψ y v w := by
  obtain ⟨κ, hκ, he⟩ := h.exact
  obtain ⟨d, hd⟩ := hY.exists_isSubmanifold
  have := hY.finiteDimensional
  exact kahlerForm_eq_of_exact hd hΦ hY.contDiff h.contDiff hκ he hy hv hw

/-- A symplectic submanifold for one potential is one for the other. -/
theorem isSymplecticSubmanifold (hΦ : ContDiff ℝ ∞ Φ)
    (hY : KahlerPotential.IsSymplecticSubmanifold Ψ Y) :
    KahlerPotential.IsSymplecticSubmanifold Φ Y := by
  refine ⟨hY.finiteDimensional, hΦ, hY.exists_isSubmanifold, fun y hy v hv h0 => ?_⟩
  have hy' := h.mapsTo_inverse hy
  have hv' := h.symm.fderiv_mem hv
  rw [← h.fderiv_fderiv_inverse y v, hY.nondegenerate _ hy' _ hv' fun w hw => ?_, map_zero]
  have hw' := h.fderiv_mem hw
  rw [← h.kahlerForm_map hΦ hY hy' hv' hw, h.fderiv_fderiv_inverse, h.right_inverse]
  exact h0 _ (by rwa [h.right_inverse] at hw')

/-- An exact symplectomorphism for one potential gives one for the other. -/
theorem isExactSymplectomorphism (hΨ : ContDiff ℝ ∞ Ψ) {f : E → E}
    (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    KahlerPotential.IsExactSymplectomorphism Ψ Y fun y => g' (f (g y)) := by
  have hY := h.symm.isSymplecticSubmanifold hΨ hf.isSymplecticSubmanifold
  have hΦ := hf.isSymplecticSubmanifold.contDiff
  obtain ⟨f', hf', hinv, hfs'⟩ := hf.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  obtain ⟨κ, hκ, he⟩ := h.exact
  obtain ⟨κ', hκ', he'⟩ := h.symm.exact
  have hgd := h.contDiff.differentiable (by simp)
  have hgd' := h.contDiff_inverse.differentiable (by simp)
  have hfY := hf.bijOn.mapsTo
  have hfd := hf.contDiffOn.differentiableOn (by simp)
  have hgf : ContDiffOn ℝ ∞ (fun y => f (g y)) Y :=
    hf.contDiffOn.comp h.contDiff.contDiffOn h.mapsTo
  have hft : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ f Y y v ∈ tangent Y (f y) :=
    fun y hy v => fderivWithin_mem_tangent (hfd y hy) hfY
  have hgfd : ∀ y ∈ Y, HasFDerivWithinAt (fun y => f (g y))
      ((fderivWithin ℝ f Y (g y)).comp (fderiv ℝ g y)) Y y := fun y hy =>
    (hfd _ (h.mapsTo hy)).hasFDerivWithinAt.comp y (hgd y).hasFDerivAt.hasFDerivWithinAt h.mapsTo
  have hd : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ (fun y => g' (f (g y))) Y y v =
      fderiv ℝ g' (f (g y)) (fderivWithin ℝ f Y (g y) (fderiv ℝ g y v)) := fun y hy v hv =>
    fderivWithin_eq_of_mem_tangent ((hgd' _).hasFDerivAt.comp_hasFDerivWithinAt y (hgfd y hy)) hv
  refine ⟨hY, h.contDiff_inverse.comp_contDiffOn hgf, ⟨fun y => g' (f' (g y)),
    ⟨fun y hy => ?_, fun y hy => ?_⟩, h.contDiff_inverse.comp_contDiffOn
      (hfs'.comp h.contDiff.contDiffOn h.mapsTo)⟩, fun y hy v hv w hw => ?_,
    ⟨fun y => κ' (f (g y)) + k (g y) + κ y, ?_, fun y hy v hv => ?_⟩, ?_⟩
  · simp only [h.right_inverse, hinv.1 (h.mapsTo hy), h.left_inverse]
  · simp only [h.right_inverse, hinv.2 (h.mapsTo hy), h.left_inverse]
  · have hv' := h.fderiv_mem hv
    have hw' := h.fderiv_mem hw
    have hy' := h.mapsTo hy
    rw [hd y hy v hv, hd y hy w hw, h.symm.kahlerForm_map hΨ hf.isSymplecticSubmanifold (hfY hy')
      (hft _ hy' _ hv') (hft _ hy' _ hw'), hf.kahlerForm_map _ hy' _ hv' _ hw',
      h.kahlerForm_map hΦ hY hy hv hw]
  · exact ((hκ'.comp_contDiffOn hgf).add (hk.comp h.contDiff.contDiffOn h.mapsTo)).add hκ.contDiffOn
  · have hv' := h.fderiv_mem hv
    have hy' := h.mapsTo hy
    have h1 := fderivWithin_eq_of_mem_tangent
      ((((hκ'.differentiable (by simp) _).hasFDerivAt.comp_hasFDerivWithinAt y (hgfd y hy)).add
        ((hk.differentiableOn (by simp) _ hy').hasFDerivWithinAt.comp y
          (hgd y).hasFDerivAt.hasFDerivWithinAt h.mapsTo)).add
            (hκ.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt) hv
    refine Eq.trans ?_ h1.symm
    have h2 := he' _ (hfY hy') _ (hft _ hy' _ hv')
    have h3 := hkf _ hy' _ hv'
    have h4 := he y hy v hv
    rw [hd y hy v hv, h2]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    linarith
  · exact h.bijOn_conj hf.bijOn

/-- **Exact symplectomorphisms correspond.** -/
theorem isExactSymplectomorphism_iff (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {f : E → E} :
    KahlerPotential.IsExactSymplectomorphism Φ Y f ↔
      KahlerPotential.IsExactSymplectomorphism Ψ Y fun y => g' (f (g y)) :=
  ⟨h.isExactSymplectomorphism hΨ, fun hf => by
    simpa only [h.right_inverse] using h.symm.isExactSymplectomorphism hΦ hf⟩

/-- The flow of a time dependent function for one potential gives one for the other. -/
theorem isExactHamiltonianIsotopy (hΨ : ContDiff ℝ ∞ Ψ) {H : ℝ → E → ℝ} {Θ : ℝ → E → E}
    (hΘ : KahlerPotential.IsExactHamiltonianIsotopy Φ Y H Θ) :
    KahlerPotential.IsExactHamiltonianIsotopy Ψ Y (fun s y => H s (g y))
      fun s y => g' (Θ s (g y)) := by
  have hgd := h.contDiff.differentiable (by simp)
  have hgd' := h.contDiff_inverse.differentiable (by simp)
  refine ⟨h.symm.isSymplecticSubmanifold hΨ hΘ.isSymplecticSubmanifold,
    hΘ.contDiffOn.comp (contDiff_fst.prodMk (h.contDiff.comp contDiff_snd)).contDiffOn
      fun q hq => ⟨trivial, h.mapsTo hq.2⟩, fun y hy => ?_,
    fun s hs => h.bijOn_conj (hΘ.bijOn s hs), fun y hy s hs => ?_⟩
  · rw [hΘ.map_zero _ (h.mapsTo hy), h.left_inverse]
  · obtain ⟨V, hV, hd, hw⟩ := hΘ.exists_velocity _ (h.mapsTo hy) s hs
    have hz := (hΘ.bijOn s hs).mapsTo (h.mapsTo hy)
    refine ⟨fderiv ℝ g' (Θ s (g y)) V, h.symm.fderiv_mem hV,
      (hgd' _).hasFDerivAt.comp_hasDerivWithinAt s hd, fun w hw' => ?_⟩
    have h1 := h.fderiv_mem hw'
    rw [h.right_inverse] at h1
    have h2 := h.symm.fderiv_fderiv_inverse (g' (Θ s (g y))) w
    have h3 := hΘ.hasFDerivWithinAt s hz
    rw [h.right_inverse] at h2
    rw [← h.right_inverse (Θ s (g y))] at h3
    refine Eq.trans ?_ (fderivWithin_eq_of_mem_tangent (h3.comp _
      (hgd _).hasFDerivAt.hasFDerivWithinAt h.mapsTo) hw').symm
    rw [ContinuousLinearMap.comp_apply, h.right_inverse, ← hw _ h1,
      ← h.symm.kahlerForm_map hΨ hΘ.isSymplecticSubmanifold hz hV h1, h2]

/-- A time dependent function of compact support keeps one under the change of the potential. -/
theorem hasCompactlySupportedPath {H : ℝ → E → ℝ} (hH : HasCompactlySupportedPath Y H) :
    HasCompactlySupportedPath Y fun s y => H s (g y) := by
  obtain ⟨K, hKY, hK, h0⟩ := hH
  exact ⟨g' '' K, (image_mono hKY).trans h.mapsTo_inverse.image_subset,
    hK.image h.contDiff_inverse.continuous, fun s hs y hy hyK =>
      h0 s hs _ (h.mapsTo hy) fun hg => hyK ⟨_, hg, h.left_inverse y⟩⟩

/-- A Hamiltonian isotopy for one potential gives one for the other. -/
theorem isHamiltonianFlow (hΨ : ContDiff ℝ ∞ Ψ) {H : ℝ → E → ℝ} {Θ : ℝ → E → E}
    (hΘ : KahlerPotential.IsHamiltonianFlow Φ Y H Θ) :
    KahlerPotential.IsHamiltonianFlow Ψ Y (fun s y => H s (g y)) fun s y => g' (Θ s (g y)) :=
  ⟨h.isExactHamiltonianIsotopy hΨ hΘ.1, h.hasCompactlySupportedPath hΘ.2⟩

/-- Hamiltonian isotopic subsets for one potential give such for the other. -/
theorem areHamiltonianIsotopic (hΨ : ContDiff ℝ ∞ Ψ) {L L' : Set E}
    (hL : KahlerPotential.AreHamiltonianIsotopic Φ Y L L') :
    KahlerPotential.AreHamiltonianIsotopic Ψ Y (g' '' L) (g' '' L') := by
  obtain ⟨hL, H, Θ, hΘ, rfl⟩ := hL
  refine ⟨(image_mono hL).trans h.mapsTo_inverse.image_subset, _, _, h.isHamiltonianFlow hΨ hΘ, ?_⟩
  simp only [image_image, h.right_inverse]

/-- **Hamiltonian isotopic subsets correspond.** -/
theorem areHamiltonianIsotopic_iff (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {L L' : Set E} :
    KahlerPotential.AreHamiltonianIsotopic Φ Y L L' ↔
      KahlerPotential.AreHamiltonianIsotopic Ψ Y (g' '' L) (g' '' L') :=
  ⟨h.areHamiltonianIsotopic hΨ, fun hL => by
    simpa only [image_image, h.right_inverse, image_id'] using h.symm.areHamiltonianIsotopic hΦ hL⟩

/-- Isotopic maps for one potential give such for the other. -/
theorem areHamiltonianIsotopicMaps (hΨ : ContDiff ℝ ∞ Ψ) {f f' : E → E}
    (hf : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f') :
    KahlerPotential.AreHamiltonianIsotopicMaps Ψ Y (fun y => g' (f (g y)))
      fun y => g' (f' (g y)) := by
  obtain ⟨hf, H, Θ, hΘ, h1⟩ := hf
  exact ⟨h.isExactSymplectomorphism hΨ hf, _, _, h.isExactHamiltonianIsotopy hΨ hΘ, fun y hy => by
    simp only [h.right_inverse, h1 _ (h.mapsTo hy)]⟩

/-- **Isotopic maps correspond.** -/
theorem areHamiltonianIsotopicMaps_iff (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    {f f' : E → E} : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f' ↔
      KahlerPotential.AreHamiltonianIsotopicMaps Ψ Y (fun y => g' (f (g y)))
        fun y => g' (f' (g y)) :=
  ⟨h.areHamiltonianIsotopicMaps hΨ, fun hf => by
    simpa only [h.right_inverse] using h.symm.areHamiltonianIsotopicMaps hΦ hf⟩

/-- A compact exact Lagrangian for one potential gives one for the other. -/
theorem isCompactExactLagrangian (hΨ : ContDiff ℝ ∞ Ψ) {L : Set E}
    (hL : KahlerPotential.IsCompactExactLagrangian Φ Y L) :
    KahlerPotential.IsCompactExactLagrangian Ψ Y (g' '' L) := by
  have := hL.isSymplecticSubmanifold.finiteDimensional
  have hgd := h.contDiff.differentiable (by simp)
  have hgd' := h.contDiff_inverse.differentiable (by simp)
  obtain ⟨d, hd, hdim⟩ := hL.exists_isSubmanifold
  obtain ⟨k, hk, hkL⟩ := hL.exists_primitive
  obtain ⟨κ', hκ', he'⟩ := h.symm.exact
  have hinj : ∀ y, Injective (fderiv ℝ g' y) := fun y =>
    LeftInverse.injective (h.fderiv_fderiv_inverse y)
  have hLY : ∀ y, tangent L y ≤ tangent Y y := fun y =>
    Submodule.span_mono (tangentConeAt_mono hL.subset)
  obtain ⟨hS, hT⟩ := isSubmanifold_image hL.isCompact hd h.contDiff_inverse
    (LeftInverse.injective h.right_inverse).injOn fun y _ v _ hv =>
      hinj y (hv.trans (map_zero _).symm)
  refine ⟨h.symm.isSymplecticSubmanifold hΨ hL.isSymplecticSubmanifold,
    (image_mono hL.subset).trans h.mapsTo_inverse.image_subset,
    hL.isCompact.image h.contDiff_inverse.continuous, ⟨d, hS, ?_⟩, ?_,
    ⟨fun y => k (g y) + κ' (g y), (hk.comp h.contDiff).add (hκ'.comp h.contDiff), ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [h.symm.tangent_eq_map y, ← hdim y hy]
    exact (Submodule.equivMapOfInjective _ (hinj y) _).finrank_eq.symm
  · rintro _ ⟨y, hy, rfl⟩ v hv w hw
    rw [hT y hy] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    exact (h.symm.kahlerForm_map hΨ hL.isSymplecticSubmanifold (hL.subset hy) (hLY y hv)
      (hLY y hw)).trans (hL.kahlerForm_eq_zero y hy v hv w hw)
  · rintro _ ⟨y, hy, rfl⟩ v hv
    rw [hT y hy] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    have h1 : HasFDerivAt (fun y => k (g y) + κ' (g y)) _ (g' y) :=
      ((hk.differentiable (by simp) _).hasFDerivAt.comp (g' y) (hgd _).hasFDerivAt).add
        ((hκ'.differentiable (by simp) _).hasFDerivAt.comp (g' y) (hgd _).hasFDerivAt)
    have h2 := h.fderiv_fderiv_inverse y v
    refine Eq.trans ?_ (he' y (hL.subset hy) v (hLY y hv)).symm
    rw [h1.fderiv, ← hkL y hy v hv]
    simp [h2, h.right_inverse]

/-- **Compact exact Lagrangians correspond.** -/
theorem isCompactExactLagrangian_iff (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {L : Set E} :
    KahlerPotential.IsCompactExactLagrangian Φ Y L ↔
      KahlerPotential.IsCompactExactLagrangian Ψ Y (g' '' L) :=
  ⟨h.isCompactExactLagrangian hΨ, fun hL => by
    simpa only [image_image, h.right_inverse, image_id'] using
      h.symm.isCompactExactLagrangian hΦ hL⟩

end IsModel

end KahlerPotential
