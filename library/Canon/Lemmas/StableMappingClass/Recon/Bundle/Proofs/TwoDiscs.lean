/-
A surface with two boundary circles inside a capped surface with one.
-/
import Canon.Lemmas.StableMappingClass.Closing.Proofs.DiscComplement
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingExistence
import Canon.Lemmas.StableMappingClass.Holed.Proofs.MarkingExistence
import Canon.Lemmas.StableMappingClass.Recon.Structures.DiscModel

/-!
# Two discs in a closed surface

A capped surface of genus `g` with one boundary circle contains a surface of genus `g` with two
boundary circles, the complement of a disc in its interior, and the latter is capped in the same
closed surface by two discs.  The planes about the two discs are made disjoint by squashing each
of them into a slightly larger disc, which keeps the unit disc and the unit circle.

## Main results

* `StableMappingClass.Recon.exists_twoDiscs`: the surface with two circles.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- For `1 < R` the plane squashes into the disc of radius `R` fixing the centre and carrying the
unit disc and the unit circle onto themselves. -/
theorem exists_squash_fixing_unitDisc {R : ℝ} (hR : 1 < R) :
    ∃ q : Plane → Plane, ContDiff ℝ ∞ q ∧ Injective q ∧
      (∀ z, Injective (fderiv ℝ q z)) ∧ q 0 = 0 ∧ (∀ z, ‖q z‖ < R) ∧
      q '' ball 0 1 = ball 0 1 ∧ q '' sphere 0 1 = sphere 0 1 := by
  have hR0 : 0 < R := one_pos.trans hR
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  set c := √(R ^ 2 - 1) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 hR2
  have hc2 : c ^ 2 = R ^ 2 - 1 := Real.sq_sqrt hR2.le
  let q : Plane → Plane := fun z => discSquash R ((R / c) • z)
  have hq : ∀ z, q z = R • OpenPartialHomeomorph.univUnitBall (c⁻¹ • z) := fun z => by
    simp only [q, discSquash, smul_smul]
    rw [show R⁻¹ * (R / c) = c⁻¹ by field_simp]
  have hnorm : ∀ z, ‖q z‖ ^ 2 * (c ^ 2 + ‖z‖ ^ 2) = R ^ 2 * ‖z‖ ^ 2 := fun z => by
    have hp : 0 < 1 + ‖c⁻¹ • z‖ ^ 2 := by positivity
    rw [hq, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg hR0.le, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hc0.le)]
    field_simp
  have hkey : ∀ z, (‖q z‖ ^ 2 - 1) * (c ^ 2 + ‖z‖ ^ 2) = c ^ 2 * (‖z‖ ^ 2 - 1) := fun z => by
    linear_combination hnorm z - ‖z‖ ^ 2 * hc2
  have hsq : ∀ z, (‖q z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖q z‖ = 1 ↔ ‖z‖ = 1) := fun z => by
    have hp : 0 < c ^ 2 + ‖z‖ ^ 2 := by positivity
    have h1 := norm_nonneg (q z)
    have h2 := norm_nonneg z
    have h := hkey z
    refine ⟨⟨fun hlt => ?_, fun hlt => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩⟩
    · refine (sq_lt_one_iff₀ h2).1 (sub_neg.1 (neg_of_mul_neg_right ?_ (sq_nonneg c)))
      rw [← h]
      exact mul_neg_of_neg_of_pos (sub_neg.2 ((sq_lt_one_iff₀ h1).2 hlt)) hp
    · refine (sq_lt_one_iff₀ h1).1 (sub_neg.1 (neg_of_mul_neg_left ?_ hp.le))
      rw [h]
      exact mul_neg_of_pos_of_neg (pow_pos hc0 2) (sub_neg.2 ((sq_lt_one_iff₀ h2).2 hlt))
    · have h' : c ^ 2 * (‖z‖ ^ 2 - 1) = 0 := by rw [← h, he]; simp
      exact (pow_eq_one_iff_of_nonneg h2 two_ne_zero).1
        (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (pow_pos hc0 2).ne'))
    · have h' : (‖q z‖ ^ 2 - 1) * (c ^ 2 + ‖z‖ ^ 2) = 0 := by rw [h, he]; simp
      exact (pow_eq_one_iff_of_nonneg h1 two_ne_zero).1
        (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hp.ne'))
  have hsurj : ∀ w : Plane, ‖w‖ < R → ∃ z, q z = w := fun w hw => by
    refine ⟨c • OpenPartialHomeomorph.univUnitBall.symm (R⁻¹ • w), ?_⟩
    rw [hq, inv_smul_smul₀ hc0.ne', OpenPartialHomeomorph.univUnitBall.right_inv ?_,
      smul_inv_smul₀ hR0.ne']
    show R⁻¹ • w ∈ ball (0 : Plane) 1
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le,
      ← div_eq_inv_mul, div_lt_one hR0]
    exact hw
  refine ⟨q, (contDiff_discSquash R).comp (contDiff_const_smul _),
    (injective_discSquash hR0).comp (smul_right_injective Plane (div_ne_zero hR0.ne' hc0.ne')),
    fun z => ?_, by simp [q], fun z => norm_discSquash_lt hR0 _, ?_, ?_⟩
  · have hd : HasFDerivAt q ((fderiv ℝ (discSquash R) ((R / c) • z)).comp
        ((R / c) • ContinuousLinearMap.id ℝ Plane)) z :=
      ((contDiff_discSquash R).differentiable (by simp) _).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul (R / c))
    rw [hd.fderiv]
    exact (injective_fderiv_discSquash hR0 _).comp
      (smul_right_injective Plane (div_ne_zero hR0.ne' hc0.ne'))
  · ext w
    rw [mem_image, mem_ball_zero_iff]
    refine ⟨fun ⟨z, hz, hzw⟩ => hzw ▸ (hsq z).1.2 (mem_ball_zero_iff.1 hz), fun hw => ?_⟩
    obtain ⟨z, rfl⟩ := hsurj w (hw.trans hR)
    exact ⟨z, mem_ball_zero_iff.2 ((hsq z).1.1 hw), rfl⟩
  · ext w
    rw [mem_image, mem_sphere_zero_iff_norm]
    refine ⟨fun ⟨z, hz, hzw⟩ => hzw ▸ (hsq z).2.2 (mem_sphere_zero_iff_norm.1 hz), fun hw => ?_⟩
    obtain ⟨z, rfl⟩ := hsurj w (hw.trans_lt hR)
    exact ⟨z, mem_sphere_zero_iff_norm.2 ((hsq z).2.1 hw), rfl⟩

/-- Two continuous maps of the plane with disjoint images of the closed unit disc have disjoint
images of a larger disc. -/
theorem exists_radius_disjoint_image {X : Type*} [TopologicalSpace X] [T2Space X]
    {f₁ f₂ : Plane → X} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hd : Disjoint (f₁ '' closedBall 0 1) (f₂ '' closedBall 0 1)) :
    ∃ R > 1, Disjoint (f₁ '' ball 0 R) (f₂ '' ball 0 R) := by
  have hB := isCompact_closedBall (0 : Plane) 1
  obtain ⟨U, V, hU, hV, hBU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hB.image h₁) (hB.image h₂) hd
  obtain ⟨δ, hδ, hsub⟩ := hB.exists_thickening_subset_open
    ((hU.preimage h₁).inter (hV.preimage h₂))
    (subset_inter (image_subset_iff.1 hBU) (image_subset_iff.1 hBV))
  rw [thickening_closedBall hδ zero_le_one] at hsub
  exact ⟨δ + 1, by linarith, hUV.mono (image_subset_iff.2 (hsub.trans inter_subset_left))
    (image_subset_iff.2 (hsub.trans inter_subset_right))⟩

/-- In every genus there is a smooth oriented surface with two boundary circles. -/
theorem exists_twoBoundarySurface (g : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : Manifold.Orientation (𝓡∂ 2) S),
      Surface.IsOfType S g 2 0 := by
  have := Closing.infinite_closedModel g
  let p : Fin 2 → Canon.HandlebodyProfile.Surface g := fun i => Infinite.natEmbedding _ (i : ℕ)
  obtain ⟨P, hP, hd⟩ := Manifold.exists_smallDiscs (p := p)
    ((Infinite.natEmbedding _).injective.comp Fin.val_injective) (U := fun _ => univ)
    fun i => ⟨isOpen_univ, mem_univ _⟩
  have hsrc := fun i => (hP i).1
  have hemb := fun i => Manifold.isOpenEmbedding_of_source_eq_univ (hsrc i)
  have hL := Closing.isOfType_compl_discs hemb hd
  obtain ⟨cs, hm, hval, hder, -⟩ := Manifold.exists_isManifold_compl_discs hsrc hd
    (nonempty_coe_sort.1 hL.connectedSpace.toNonempty)
  exact ⟨↥(⋃ i, P i '' ball 0 1)ᶜ, inferInstance, cs, hm,
    (QuantumRep.closedModelOrientation g).comap Subtype.val (hval.of_le (by simp)) hder, hL⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A second disc.**  A capped surface of genus `g` with one circle is the filling of a surface
of genus `g` with two circles, which is capped in the same closed surface. -/
theorem exists_twoDiscs (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] (κ : QuantumRep.Capping S X 1) :
    ∃ (S₂ : Type) (_ : TopologicalSpace S₂) (_ : ChartedSpace (EuclideanHalfSpace 2) S₂)
      (_ : IsManifold (𝓡∂ 2) ∞ S₂) (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (Φ : DiscFilling o₂ o)
      (κ₂ : QuantumRep.Capping S₂ X 2),
      Surface.IsOfType S₂ g 2 0 ∧ κ₂.map = κ.map ∘ Φ.map := by
  obtain ⟨S₂, _, _, _, o₂, hS₂⟩ := exists_twoBoundarySurface g
  obtain ⟨γ, hγi, -, hγc⟩ := HoledMarking.exists_circles o₂ hS₂
  obtain ⟨S', _, _, _, o', Φ', hS', -, -⟩ := DiscFilling.exists_filling o₂ (n := 1) hS₂
    (γ 0) (hγi 0) (hγc ▸ subset_iUnion (fun j => range (γ j)) 0)
  obtain ⟨Ψ, hΨ⟩ := Surface.exists_diffeomorph_of_isOfType_bordered o' o hS' hS
  have hΨd : ∀ y, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Ψ y) := fun y =>
    (Ψ.isLocalDiffeomorph y).bijective_mfderiv (by simp)
  have hΨb := Ψ.image_boundary (by simp)
  let Φ : DiscFilling o₂ o :=
    { map := Ψ ∘ Φ'.map
      disc := Ψ ∘ Φ'.disc
      contMDiff_map := Ψ.contMDiff.comp Φ'.contMDiff_map
      injective_map := Ψ.injective.comp Φ'.injective_map
      preserves := fun x => Manifold.Orientation.PreservesAt.comp (hΨ (Φ'.map x)) (Φ'.preserves x)
        (Ψ.mdifferentiable (by simp) _) (Φ'.contMDiff_map.mdifferentiable (by simp) x)
      contMDiff_disc := Ψ.contMDiff.comp Φ'.contMDiff_disc
      injective_disc := Ψ.injective.comp Φ'.injective_disc
      bijective_mfderiv_disc := fun z => by
        rw [mfderiv_comp z (Ψ.mdifferentiable (by simp) _)
          (Φ'.contMDiff_disc.mdifferentiable (by simp) z)]
        exact (hΨd _).comp (Φ'.bijective_mfderiv_disc z)
      interior_disc := fun z => by
        rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
        intro hb
        have hb' : Ψ (Φ'.disc z) ∈ (𝓡∂ 2).boundary S := hb
        rw [← hΨb] at hb'
        obtain ⟨y, hy, hyz⟩ := hb'
        obtain rfl := Ψ.injective hyz
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (Φ'.interior_disc z) hy
      range_map := by
        rw [range_comp, Φ'.range_map, image_comp]
        exact image_compl_eq Ψ.bijective
      image_boundary := by
        rw [image_comp, Φ'.image_boundary, image_union, hΨb, ← image_comp] }
  -- the closed unit discs about the two centres are disjoint
  have hd : Disjoint (κ.disc 0 '' closedBall 0 1) ((κ.map ∘ Φ.disc) '' closedBall 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, -, hw⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · have h : κ.map (Φ.disc w) ∈ range κ.map := mem_range_self _
      rw [κ.range_map] at h
      exact h (mem_iUnion.2 ⟨0, z, mem_ball_zero_iff.2 hlt, hw.symm⟩)
    · have h : κ.disc 0 z ∈ κ.map '' (𝓡∂ 2).boundary S :=
        κ.image_boundary ▸ mem_iUnion.2 ⟨0, z, mem_sphere_zero_iff_norm.2 heq, rfl⟩
      rw [← show κ.map (Φ.disc w) = κ.disc 0 z from hw, κ.injective_map.mem_set_image] at h
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (Φ.interior_disc w) h
  obtain ⟨R, hR, hRd⟩ := exists_radius_disjoint_image (κ.contMDiff_disc 0).continuous
    (κ.contMDiff_map.continuous.comp Φ.contMDiff_disc.continuous) hd
  obtain ⟨q, hq, hqi, hqd, -, hqR, hqb, hqs⟩ := exists_squash_fixing_unitDisc hR
  have hqm : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) q z) := fun z => by
    rw [mfderiv_eq_fderiv]
    exact ⟨hqd z, (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ q z : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane))).1 (hqd z)⟩
  let e : Fin 2 → Plane → X := ![κ.disc 0 ∘ q, (κ.map ∘ Φ.disc) ∘ q]
  have hes : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (e i) := by
    intro i
    fin_cases i
    · exact (κ.contMDiff_disc 0).comp hq.contMDiff
    · exact (κ.contMDiff_map.comp Φ.contMDiff_disc).comp hq.contMDiff
  have himage : ∀ s, q '' s = s →
      ⋃ i, e i '' s = κ.disc 0 '' s ∪ κ.map '' (Φ.disc '' s) := fun s hs => by
    have h0 : e 0 '' s = κ.disc 0 '' s := by
      rw [show e 0 = κ.disc 0 ∘ q from rfl, image_comp, hs]
    have h1 : e 1 '' s = κ.map '' (Φ.disc '' s) := by
      rw [show e 1 = (κ.map ∘ Φ.disc) ∘ q from rfl, image_comp, hs, image_comp]
    ext y
    rw [mem_iUnion, Fin.exists_fin_two, h0, h1, mem_union]
  have hone : ∀ f : Fin 1 → Set X, ⋃ i, f i = f 0 := fun f => iSup_unique f
  refine ⟨S₂, inferInstance, inferInstance, inferInstance, o₂, Φ,
    { map := κ.map ∘ Φ.map
      disc := e
      contMDiff_map := κ.contMDiff_map.comp Φ.contMDiff_map
      injective_map := κ.injective_map.comp Φ.injective_map
      bijective_mfderiv_map := fun x => by
        rw [mfderiv_comp x (κ.contMDiff_map.mdifferentiable (by simp) _)
          (Φ.contMDiff_map.mdifferentiable (by simp) x)]
        exact (κ.bijective_mfderiv_map _).comp (Φ.bijective_mfderiv_map x)
      contMDiff_disc := hes
      injective_disc := fun i => by
        fin_cases i
        · exact (κ.injective_disc 0).comp hqi
        · exact (κ.injective_map.comp Φ.injective_disc).comp hqi
      bijective_mfderiv_disc := fun i z => by
        fin_cases i
        · show Bijective (mfderiv (𝓡 2) (𝓡 2) (κ.disc 0 ∘ q) z)
          rw [mfderiv_comp z ((κ.contMDiff_disc 0).mdifferentiable (by simp) _)
            (hq.contMDiff.mdifferentiable (by simp) z)]
          exact (κ.bijective_mfderiv_disc 0 _).comp (hqm z)
        · show Bijective (mfderiv (𝓡 2) (𝓡 2) ((κ.map ∘ Φ.disc) ∘ q) z)
          rw [mfderiv_comp z
            ((κ.contMDiff_map.comp Φ.contMDiff_disc).mdifferentiable (by simp) _)
            (hq.contMDiff.mdifferentiable (by simp) z),
            mfderiv_comp (q z) (κ.contMDiff_map.mdifferentiable (by simp) _)
              (Φ.contMDiff_disc.mdifferentiable (by simp) _)]
          exact ((κ.bijective_mfderiv_map _).comp (Φ.bijective_mfderiv_disc _)).comp (hqm z)
      disjoint := ?_
      range_map := ?_
      image_boundary := ?_ }, hS₂, rfl⟩
  · have h01 : Disjoint (range (e 0)) (range (e 1)) := hRd.mono
      (range_subset_iff.2 fun z =>
        (mem_image _ _ _).2 ⟨q z, mem_ball_zero_iff.2 (hqR z), rfl⟩)
      (range_subset_iff.2 fun z =>
        (mem_image _ _ _).2 ⟨q z, mem_ball_zero_iff.2 (hqR z), rfl⟩)
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h01, h01.symm, (hij rfl).elim]
  · rw [range_comp, Φ.range_map, himage _ hqb, compl_eq_univ_sdiff,
      image_sdiff κ.injective_map, image_univ, κ.range_map, compl_union, hone]
    rfl
  · rw [image_comp, Φ.image_boundary, image_union, κ.image_boundary, hone,
      himage _ hqs]

end StableMappingClass.Recon
