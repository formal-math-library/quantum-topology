/-
Diffeomorphisms of a Heegaard surface realised on the space of the splitting.
-/
import Canon.Lemmas.WRT.CollarKernel
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.QuantumRep.TorusMatrixModel

/-!
# Intertwiners of the operators of a Heegaard surface

The operators on the space of a Heegaard splitting factor through the quotient of the skein algebra
of the surface by its radical, as skeins which vanish in `ℝ³` act by zero through the collar.  An
element of the quotient which conjugates classes as a diffeomorphism moves them therefore gives an
endomorphism of the space intertwining the operators of a link and of its image.  For the torus at
a primitive twelfth root of unity the matrix model supplies such an element for the Dehn twist.

* `WRT.HeegaardSplitting.exists_algHom_radicalQuotient`: the factorisation.
* `WRT.HeegaardSplitting.apply_comp_skeinOperator`: the intertwiner of a conjugating element.
* `WRT.HeegaardSplitting.exists_twist_intertwiner`: the case of the Dehn twist of the torus.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace WRT

namespace HeegaardSplitting

open Skein QuantumRep

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F] [T2Space F]
  [Nonempty F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) (A : ℂˣ)

omit [FiniteDimensional ℝ E₀] [T2Space F] [Nonempty F] in
/-- The inclusion of the points outside no marked points preserves orientation. -/
theorem preserves_val_punctured_empty :
    (oF.restrictOpens (punctured (∅ : Set F))).Preserves oF Subtype.val :=
  Manifold.Orientation.restrictOpens_preserves _ _

/-- The homomorphism of skein algebras induced by the inclusion of the points outside no marked
points. -/
def puncturedAlgHom :
    SkeinAlgebra (oF.restrictOpens (punctured (∅ : Set F))) ℂ A →ₐ[ℂ] SkeinAlgebra oF ℂ A :=
  SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective
    preserves_val_punctured_empty

/-- **The operators factor through the quotient by the radical.** -/
theorem exists_algHom_radicalQuotient :
    ∃ Ψ : (radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient →ₐ[ℂ]
        Module.End ℂ (BHMVSpace s ℂ A),
      ∀ x, Ψ (radicalQuotientMk _ A x) = skeinOperator s ℂ A (puncturedAlgHom A x) := by
  have := s.compactSpace
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  let φ := ρ.comp (puncturedAlgHom (oF := oF) A)
  have hker : ∀ x ∈ radical (thickenedOrientation (oF.restrictOpens (punctured (∅ : Set F)))) A,
      φ x = 0 := by
    intro x hx
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) v
    change ρ (puncturedAlgHom A x) (BHMVSpace.mk s ℂ A u) = 0
    rw [hρ, s.skeinOperator_mk ℂ A]
    refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_))
    exact s.isSplittingCollar.pairing_action_eq_zero s.preserves_lower s.preserves_upper
      s.coe_collar (s.isCollarAction_collarAction ℂ A) (s.isUnionPairing_hopfPairing ℂ A)
      (SkeinModule.unionRight_map_eq_zero
        (contMDiff_subtype_val.prodMap contMDiff_id)
        (Subtype.val_injective.prodMap injective_id)
        (preserves_prodMap_id_of_contMDiff contMDiff_subtype_val preserves_val_punctured_empty)
        (mem_radical_iff.1 hx)) u w
  refine ⟨RingCon.liftₐ _ φ ?_, fun x => (RingCon.liftₐ_mk _ _ _ x).trans (hρ _)⟩
  intro x y h
  rw [TwoSidedIdeal.rel_iff, mem_radicalIdeal] at h
  have := hker _ h
  rwa [map_sub, sub_eq_zero] at this

omit [Nonempty F] in
/-- A framed link of the thickened surface comes from the thickened surface with no points
removed. -/
theorem exists_lift (K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ K₀ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set F) × ℝ),
      shadow K₀ = (K : Set (F × ℝ)) ∧
      puncturedAlgHom A
          (SkeinModule.mk (thickenedOrientation (oF.restrictOpens (punctured ∅))) ℂ A K₀) =
        SkeinModule.mk (thickenedOrientation oF) ℂ A K := by
  let e := (puncturedEmptyDiffeomorph J F).symm
  have hm : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map e (id : ℝ → ℝ)) :=
    e.contMDiff.prodMap contMDiff_id
  have hi : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  have ho : oF.Preserves (oF.restrictOpens (punctured (∅ : Set F))) e :=
    preserves_val_punctured_empty.of_inverse (fun _ => rfl)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) (e.contMDiff.mdifferentiable (by simp))
  have hK := FramedLink.coe_map hm hi
    (preserves_prodMap_id_of_contMDiff e.contMDiff ho) K
  have hs : shadow (K.map (Prod.map e id) :
      FramedLink (J.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set F) × ℝ)) = (K : Set (F × ℝ)) := by
    rw [shadow, hK, image_image]
    exact image_id' _
  exact ⟨_, hs, SkeinModule.map_mk_of_coe_eq (contMDiff_subtype_val.prodMap contMDiff_id)
    (Subtype.val_injective.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff contMDiff_subtype_val preserves_val_punctured_empty) hs.symm⟩

omit [Nonempty F] in
/-- **The intertwiner of a conjugating element.**  If `D` conjugates the quotient algebra as the
diffeomorphism `f` moves it, its image in the endomorphisms of the space intertwines the operator
of every framed link with the operator of its image under `f × id`. -/
theorem apply_comp_skeinOperator [IsEmpty (J.boundary F)]
    {Ψ : (radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient →ₐ[ℂ]
      Module.End ℂ (BHMVSpace s ℂ A)}
    (hΨ : ∀ x, Ψ (radicalQuotientMk _ A x) = skeinOperator s ℂ A (puncturedAlgHom A x))
    (f : Surface.diffeoGroup oF (∅ : Set F))
    {D : (radicalIdeal (oF.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient}
    (hD : ∀ y, D * y = radicalQuotientAlgHom f.2 A y * D)
    (L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ))) :
    Ψ D ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ Ψ D := by
  obtain ⟨K, hK, hKc⟩ := exists_lift (A := A) L
  obtain ⟨K', hK', hKc'⟩ := exists_lift (A := A) L'
  have h : shadow K' = Prod.map (f : F ≃ₜ F) id '' shadow K := by rw [hK, hK', hL]
  have := congrArg Ψ (hD (radicalQuotientMk _ A
    (SkeinModule.mk (thickenedOrientation (oF.restrictOpens (punctured ∅))) ℂ A K)))
  rw [map_mul, map_mul, radicalQuotientAlgHom_mk, skeinAlgHom_apply, skeinMap_mk f.2 A h, hΨ, hΨ,
    hKc, hKc'] at this
  exact this

end General

/-- An algebra endomorphism which is conjugation by `diag(1, -z³)` in a matrix model where `c`
is `diag(-1, 1)` is conjugation by the unit `((1 - z³) / 2) + (-(1 + z³) / 2) c`. -/
theorem exists_conjugator {K : Type*} [Ring K] [Algebra ℂ K]
    (Θ : K ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) {c : K} (hc : Θ c = !![-1, 0; 0, 1]) {z : ℂ}
    (hz : z ≠ 0) (Φ : K →ₐ[ℂ] K)
    (h : ∀ y, Θ (Φ y) = !![1, 0; 0, -z ^ 3] * Θ y * !![1, 0; 0, -z ^ 3]⁻¹) :
    ∃ D D' : K, D = ((1 - z ^ 3) / 2) • (1 : K) + (-(1 + z ^ 3) / 2) • c ∧ D * D' = 1 ∧
      D' * D = 1 ∧ ∀ y, D * y = Φ y * D := by
  have hu : -z ^ 3 ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ hz)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -z ^ 3]
  let M' : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (-z ^ 3)⁻¹]
  have hMM : M * M' = 1 ∧ M' * M = 1 := by
    refine ⟨?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, M', Matrix.mul_apply, Fin.sum_univ_two, hz]
  let D := ((1 - z ^ 3) / 2) • (1 : K) + (-(1 + z ^ 3) / 2) • c
  have hD : Θ D = M := by
    rw [map_add, map_smul, map_smul, map_one, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> ring
  refine ⟨D, Θ.symm M', rfl, ?_, ?_, fun y => ?_⟩
  · exact Θ.injective (by simp [hD, hMM.1])
  · exact Θ.injective (by simp [hD, hMM.2])
  · apply Θ.injective
    rw [map_mul, map_mul, hD, h, Matrix.inv_eq_right_inv hMM.1, mul_assoc, hMM.2, mul_one]

/-- Two elements anticommuting in a matrix model, each squaring to one, have a product that no
nonzero homomorphism kills; so their images do not commute. -/
theorem map_mul_ne_map_mul {K V : Type*} [Ring K] [Algebra ℂ K] [Ring V] [Algebra ℂ V]
    [Nontrivial V] (Θ : K ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) {c a : K}
    (hc : Θ c = !![-1, 0; 0, 1]) (ha : Θ a = !![0, 1; 1, 0]) (Ψ : K →ₐ[ℂ] V) :
    Ψ c * Ψ a ≠ Ψ a * Ψ c := by
  intro h
  have hac : a * c = -(c * a) := by
    apply Θ.injective
    rw [map_mul, map_neg, map_mul, hc, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : (c * a) * (a * c) = 1 := by
    apply Θ.injective
    rw [map_mul, map_mul, map_mul, map_one, hc, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← map_mul, ← map_mul, hac, map_neg] at h
  have h2 : (2 : ℂ) • Ψ (c * a) = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  have h3 := congrArg Ψ h1
  rw [map_mul, (smul_eq_zero.1 h2).resolve_left two_ne_zero, zero_mul, map_one] at h3
  exact zero_ne_one h3

set_option maxHeartbeats 1000000 in
/-- **The Dehn twist of the torus at a primitive twelfth root of unity.**  For a Heegaard
splitting along the torus there is an automorphism intertwining the operator of every link with
that of its image under the twist `(z, w) ↦ (z w, w)`; it is `a + b c` for the operator `c` of a
band over the curve of slope `(1, 0)`, with `a = (1 - A³) / 2` and `b = -(1 + A³) / 2`; this `c`
squares to one and does not commute with all operators. -/
theorem exists_twist_intertwiner (s : HeegaardSplitting Surface.torusOrientation 1) {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    ∃ (C : SkeinAlgebra Surface.torusOrientation ℂ A)
      (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      C = puncturedAlgHom A (puncturedSlopeClass A 1 0) ∧
      skeinOperator s ℂ A C * skeinOperator s ℂ A C = 1 ∧
      (∃ L, skeinOperator s ℂ A C *
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L) ≠
        skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L) *
          skeinOperator s ℂ A C) ∧
      T.toLinearMap = ((1 - (A : ℂ) ^ 3) / 2) • (1 : Module.End ℂ (BHMVSpace s ℂ A)) +
        (-(1 + (A : ℂ) ^ 3) / 2) • skeinOperator s ℂ A C ∧
      ∀ L L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        (L' : Set ((Circle × Circle) × ℝ)) =
            Prod.map (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :
              Circle × Circle ≃ₜ Circle × Circle) id '' (L : Set ((Circle × Circle) × ℝ)) →
          T.toLinearMap ∘ₗ skeinOperator s ℂ A
              (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L) =
            skeinOperator s ℂ A
              (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L') ∘ₗ
              T.toLinearMap := by
  obtain ⟨Ψ, hΨ⟩ := s.exists_algHom_radicalQuotient A
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hfam := isInvolutiveFamily_puncturedSlopeClass A hA
  have := nontrivial_radicalQuotient_torus A (pow_six_eq_neg_one_of_sq_add_sq A hA)
  obtain ⟨Θ, hc, ha, hT, -⟩ :=
    hfam.exists_algEquiv_matrix hAA hA (span_radicalQuotientMk_torus A hA)
  let f := Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix
  obtain ⟨D, D', hDdef, hDD, hDD', hconj⟩ := exists_conjugator Θ hc A.ne_zero
    (radicalQuotientAlgHom f.2 A)
    (hT _ (radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.twistMatrix
        isCoprime_one_left (by simp [Torus.twistMatrix]) (by simp [Torus.twistMatrix]))
      (radicalQuotientAlgHom_slDiffeo_puncturedSlopeClass A Torus.twistMatrix
        isCoprime_one_right (by simp [Torus.twistMatrix]) (by simp [Torus.twistMatrix])))
  let T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A :=
    LinearEquiv.ofLinearMap (Ψ D) (Ψ D')
      (show Ψ D * Ψ D' = 1 by rw [← map_mul, hDD, map_one])
      (show Ψ D' * Ψ D = 1 by rw [← map_mul, hDD', map_one])
  refine ⟨_, T, rfl, ?_, ?_, ?_, fun L L' hL => s.apply_comp_skeinOperator A hΨ f hconj L L' hL⟩
  · rw [← hΨ, ← map_mul, ← map_one Ψ]
    exact congrArg Ψ (hfam.2.2 (1, 0) isCoprime_one_left)
  · obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
      (isCoprime_one_right : IsCoprime (0 : ℤ) 1) (show (-1 : ℝ) < 1 by norm_num)
    refine ⟨K.map (Prod.map Subtype.val id), ?_⟩
    have hp := preserves_prodMap_id_of_contMDiff contMDiff_subtype_val
      (preserves_val_punctured_empty (oF := Surface.torusOrientation))
    have hm : puncturedAlgHom A (SkeinModule.mk (thickenedOrientation
          (Surface.torusOrientation.restrictOpens (punctured ∅))) ℂ A K) =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A
          (K.map (Prod.map Subtype.val id)) :=
      SkeinModule.map_mk_of_coe_eq (contMDiff_subtype_val.prodMap contMDiff_id)
        (Subtype.val_injective.prodMap injective_id) hp
        (FramedLink.coe_map (contMDiff_subtype_val.prodMap contMDiff_id)
          (Subtype.val_injective.prodMap injective_id) hp K)
    have : Nontrivial (Module.End ℂ (BHMVSpace s ℂ A)) :=
      ⟨⟨1, 0, fun h => s.mk_mk_empty_ne_zero ℂ A (LinearMap.congr_fun h _)⟩⟩
    rw [← hm, mk_eq_puncturedSlopeClass A hK, ← hΨ, ← hΨ]
    exact map_mul_ne_map_mul Θ hc ha Ψ
  · change Ψ D = _
    rw [hDdef, map_add, map_smul, map_smul, map_one, hΨ]

end HeegaardSplitting

end WRT
