/-
The first Chern class of an almost complex pair as the first Chern class of its family of planes.
-/
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.TangentPlanes
import Canon.Lemmas.NegativeDefiniteFilling.PlaneFamily.DeterminantClass
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.EulerClassModTwo

/-!
# The first Chern class of a pair through its planes

A rational class of `X` is the first Chern class of `(J, P)` exactly when it restricts on `X ∖ P`
to the first Chern class of the family of planes of the pair under any immersion of `X`.

## Main results

* `FloerAnalysis.AlmostComplexPair.isChernClass_iff`.
-/

open scoped Manifold ContDiff Bundle
open Set Module AlgebraicTopology OpenCochains

noncomputable section

namespace FloerAnalysis.AlmostComplexPair

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  (S : AlmostComplexPair oX) {n : ℕ} {ι : X → EuclideanSpace ℝ (Fin n)}
  (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
  (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))

/-- Coordinates of a tangent space on pairs of vectors. -/
def frameCoords (x : X) (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) :
    C(TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x, (ℂ × ℂ) × (ℂ × ℂ)) :=
  ⟨fun p => (φ p.1, φ p.2), by fun_prop⟩

/-- In every complex frame the determinant pulls the generator back to the pull-back of the class
of the determinant of coordinates. -/
theorem map_determinant_eq (x : X) (hx : x ∉ S.punctures)
    (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v)
    (h : MapsTo (frameCoords x φ) (S.pairsAt x hx ⁻¹' S.independentPairs) coordIndependent) :
    relativeCohomology.map ℤ ℤ 2 (determinant x φ) (S.mapsTo_determinant x hx φ hφ)
        (relativeCohomology.complexGenerator 1) =
      relativeCohomology.map ℤ ℤ 2 (frameCoords x φ) h
        (relativeCohomology.map ℤ ℤ 2 coordDet mapsTo_coordDet (complexClass ℤ)) := by
  have h1 : MapsTo (coordDet.comp (frameCoords x φ)) (S.pairsAt x hx ⁻¹' S.independentPairs)
      ({0}ᶜ : Set ℂ) := mapsTo_coordDet.comp h
  rw [relativeCohomology.map_map ℤ ℤ 2 coordDet (frameCoords x φ) mapsTo_coordDet h _ h1]
  exact (congrArg _ complexGenerator_one).trans (relativeCohomology.map_map ℤ ℤ 2 oneCoord
    (determinant x φ) mapsTo_oneCoord (S.mapsTo_determinant x hx φ hφ) _ h1)

/-- A complex linear map into coordinates commutes with complex combinations. -/
theorem map_complexComb {x : X} {φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ}
    (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v) (v w : TangentSpace (𝓡∂ 4) x) (z : ℂ × ℂ) :
    φ (S.complexComb v w z) = z.1 • φ v + z.2 • φ w := by
  have e : ∀ (a : ℂ) (u : ℂ × ℂ), a.re • u + a.im • (Complex.I • u) = a • u := fun a u => by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
        smul_eq_mul]
    · linear_combination u.1 * Complex.re_add_im a
    · linear_combination u.2 * Complex.re_add_im a
  simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hφ]
  rw [add_assoc _ (z.2.re • φ w), e, e]

/-- Independent pairs have independent coordinates in every complex frame. -/
theorem mapsTo_frameCoords (x : X) (hx : x ∉ S.punctures)
    (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v) :
    MapsTo (frameCoords x φ) (S.pairsAt x hx ⁻¹' S.independentPairs) coordIndependent :=
  fun _ hp h0 => S.mapsTo_determinant x hx φ hφ hp (funext fun _ => h0)

/-- The class of the determinant of coordinates does not depend on the complex frame. -/
theorem map_frameCoords_eq (x : X) (hx : x ∉ S.punctures)
    (φ ψ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v)
    (hψ : ∀ v, ψ (S.J x v) = Complex.I • ψ v) :
    relativeCohomology.map ℤ ℤ 2 (frameCoords x ψ) (S.mapsTo_frameCoords x hx ψ hψ)
        (relativeCohomology.map ℤ ℤ 2 coordDet mapsTo_coordDet (complexClass ℤ)) =
      relativeCohomology.map ℤ ℤ 2 (frameCoords x φ) (S.mapsTo_frameCoords x hx φ hφ)
        (relativeCohomology.map ℤ ℤ 2 coordDet mapsTo_coordDet (complexClass ℤ)) := by
  let L : C((ℂ × ℂ) × (ℂ × ℂ), (ℂ × ℂ) × (ℂ × ℂ)) :=
    ⟨fun p => (ψ (φ.symm p.1), ψ (φ.symm p.2)), by fun_prop⟩
  set g := coordDet (ψ (φ.symm (1, 0)), ψ (φ.symm (0, 1))) with hgdef
  have hlin : ∀ z : ℂ × ℂ, ψ (φ.symm z) =
      z.1 • ψ (φ.symm (1, 0)) + z.2 • ψ (φ.symm (0, 1)) := fun z => by
    rw [← S.map_complexComb hψ]
    congr 1
    apply φ.injective
    rw [φ.apply_symm_apply, S.map_complexComb hφ, φ.apply_symm_apply, φ.apply_symm_apply]
    ext <;> simp
  have hdet : coordDet.comp L = (scalarMap g).comp coordDet := by
    refine ContinuousMap.ext fun p => ?_
    show coordDet (ψ (φ.symm p.1), ψ (φ.symm p.2)) = g * coordDet p
    rw [hlin p.1, hlin p.2, hgdef]
    simp only [coordDet, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hg : g ≠ 0 := by
    obtain ⟨a, ha⟩ := (φ.symm.trans ψ).surjective (1, 0)
    obtain ⟨c, hc⟩ := (φ.symm.trans ψ).surjective (0, 1)
    intro h0
    have := ContinuousMap.congr_fun hdet (a, c)
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      show L (a, c) = (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))) from Prod.ext ha hc] at this
    simp [coordDet, scalarMap, h0] at this
  have hL : MapsTo L coordIndependent coordIndependent := fun p hp => by
    change coordDet (L p) ∈ ({0}ᶜ : Set ℂ)
    rw [show coordDet (L p) = g * coordDet p from ContinuousMap.congr_fun hdet p]
    exact mul_ne_zero hg hp
  have e : frameCoords x ψ = L.comp (frameCoords x φ) :=
    ContinuousMap.ext fun p => by
      show (ψ p.1, ψ p.2) = (ψ (φ.symm (φ p.1)), ψ (φ.symm (φ p.2)))
      rw [φ.symm_apply_apply, φ.symm_apply_apply]
  have h2 : MapsTo (L.comp (frameCoords x φ)) (S.pairsAt x hx ⁻¹' S.independentPairs)
      coordIndependent := hL.comp (S.mapsTo_frameCoords x hx φ hφ)
  conv_rhs => rw [← PlaneFamily.map_coordDet_of_comp_eq hg hdet hL]
  rw [LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 _ h2 e) _,
    ← relativeCohomology.map_map ℤ ℤ 2 L (frameCoords x φ) hL
      (S.mapsTo_frameCoords x hx φ hφ) _ h2]

/-- The frames of the family are complex frames of the tangent spaces. -/
theorem exists_frame_eq (F : (S.planeFamily ι hι hinj).Frame) (x : X) (hx : x ∉ S.punctures)
    (hF : (⟨x, hx⟩ : ↥(S.punctures : Set X)ᶜ) ∈ F.dom) :
    ∃ ψ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ, (∀ v, ψ (S.J x v) = Complex.I • ψ v) ∧
      ∀ u, S.complexDiff ι x u = (ψ u).1 • F.fst ⟨x, hx⟩ + (ψ u).2 • F.snd ⟨x, hx⟩ := by
  obtain ⟨v, hv⟩ : F.fst ⟨x, hx⟩ ∈ range (S.complexDiff ι x) := by
    have h := F.mem_plane ⟨⟨x, hx⟩, hF⟩ (1, 0)
    simp only [one_smul, zero_smul, add_zero] at h
    exact h
  obtain ⟨w, hw⟩ : F.snd ⟨x, hx⟩ ∈ range (S.complexDiff ι x) := by
    have h := F.mem_plane ⟨⟨x, hx⟩, hF⟩ (0, 1)
    simp only [one_smul, zero_smul, zero_add] at h
    exact h
  have hne : plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0 := fun h =>
    F.entry_ne ⟨_, hF⟩ (by
      show plucker (F.fst ⟨x, hx⟩) (F.snd ⟨x, hx⟩) _ _ = 0
      rw [← hv, ← hw, h]; rfl)
  refine ⟨S.complexFrame hx hne, S.complexFrame_J hx hne, fun u => ?_⟩
  rw [← hv, ← hw, ← S.complexDiff_complexComb hx, ← S.complexFrame_symm_apply hx hne,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A determinant class of the family gives a class as in the definition of the Chern class. -/
theorem map_pairsAt_pairsToPlanes
    {τ : relativeCohomology ℤ (S.planeFamily ι hι hinj).Pairs ℤ
      (S.planeFamily ι hι hinj).independent 2}
    (hτ : (S.planeFamily ι hι hinj).IsDeterminantClass τ) (x : X) (hx : x ∉ S.punctures)
    (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v) :
    relativeCohomology.map ℤ ℤ 2 (S.pairsAt x hx) (mapsTo_preimage _ _)
        (relativeCohomology.map ℤ ℤ 2 (S.pairsToPlanes hι hinj)
          (S.mapsTo_pairsToPlanes hι hinj) τ) =
      relativeCohomology.map ℤ ℤ 2 (determinant x φ) (S.mapsTo_determinant x hx φ hφ)
        (relativeCohomology.complexGenerator 1) := by
  obtain ⟨F, hF⟩ := (S.planeFamily ι hι hinj).exists_mem_frame ⟨x, hx⟩
  obtain ⟨ψ, hψ, hu⟩ := S.exists_frame_eq hι hinj F x hx hF
  have e : (S.pairsToPlanes hι hinj).comp (S.pairsAt x hx) =
      (F.pairs ⟨_, hF⟩).comp (frameCoords x ψ) := by
    refine ContinuousMap.ext fun p => ?_
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · exact hu p.1
    · exact hu p.2
  have h2 : MapsTo ((S.pairsToPlanes hι hinj).comp (S.pairsAt x hx))
      (S.pairsAt x hx ⁻¹' S.independentPairs) (S.planeFamily ι hι hinj).independent :=
    (S.mapsTo_pairsToPlanes hι hinj).comp (mapsTo_preimage _ _)
  have h3 : MapsTo ((F.pairs ⟨_, hF⟩).comp (frameCoords x ψ))
      (S.pairsAt x hx ⁻¹' S.independentPairs) (S.planeFamily ι hι hinj).independent :=
    (F.mapsTo_pairs _).comp (S.mapsTo_frameCoords x hx ψ hψ)
  rw [S.map_determinant_eq x hx φ hφ (S.mapsTo_frameCoords x hx φ hφ),
    ← S.map_frameCoords_eq x hx φ ψ hφ hψ, ← hτ F ⟨_, hF⟩,
    relativeCohomology.map_map ℤ ℤ 2 _ _ (S.mapsTo_pairsToPlanes hι hinj) (mapsTo_preimage _ _)
      τ h2,
    LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 h2 h3 e) τ,
    ← relativeCohomology.map_map ℤ ℤ 2 _ _ (F.mapsTo_pairs ⟨_, hF⟩)
      (S.mapsTo_frameCoords x hx ψ hψ) τ h3]

/-- A class as in the definition of the Chern class gives a determinant class of the family. -/
theorem isDeterminantClass_pairsOfPlanes
    {τ : relativeCohomology ℤ S.Pairs ℤ S.independentPairs 2}
    (hτ : ∀ (x : X) (hx : x ∉ S.punctures) (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ)
      (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v),
      relativeCohomology.map ℤ ℤ 2 (S.pairsAt x hx) (mapsTo_preimage _ _) τ =
        relativeCohomology.map ℤ ℤ 2 (determinant x φ) (S.mapsTo_determinant x hx φ hφ)
          (relativeCohomology.complexGenerator 1)) :
    (S.planeFamily ι hι hinj).IsDeterminantClass
      (relativeCohomology.map ℤ ℤ 2 (S.pairsOfPlanes hι hinj)
        (S.mapsTo_pairsOfPlanes hι hinj) τ) := by
  rintro F ⟨⟨x, hx⟩, hF⟩
  obtain ⟨ψ, hψ, hu⟩ := S.exists_frame_eq hι hinj F x hx hF
  let c : C((ℂ × ℂ) × (ℂ × ℂ), TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x) :=
    ⟨fun p => (ψ.symm p.1, ψ.symm p.2), by fun_prop⟩
  have e : (S.pairsOfPlanes hι hinj).comp (F.pairs ⟨_, hF⟩) = (S.pairsAt x hx).comp c := by
    refine ContinuousMap.ext fun p => ?_
    have h : S.pairsToPlanes hι hinj (S.pairsAt x hx (c p)) = F.pairs ⟨_, hF⟩ p := by
      apply Subtype.ext
      rw [S.pairsToPlanes_pairsAt hι hinj hx]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rfl
      · show S.complexDiff ι x (ψ.symm p.1) = _
        rw [hu, ψ.apply_symm_apply]
        rfl
      · show S.complexDiff ι x (ψ.symm p.2) = _
        rw [hu, ψ.apply_symm_apply]
        rfl
    show S.pairsOfPlanes hι hinj (F.pairs ⟨_, hF⟩ p) = _
    rw [← h, pairsOfPlanes_pairsToPlanes]
    rfl
  have hc : MapsTo c coordIndependent (S.pairsAt x hx ⁻¹' S.independentPairs) := fun p hp => by
    show ((S.pairsAt x hx).comp c) p ∈ S.independentPairs
    rw [← e]
    exact S.mapsTo_pairsOfPlanes hι hinj (F.mapsTo_pairs ⟨_, hF⟩ hp)
  have hid : (frameCoords x ψ).comp c = ContinuousMap.id _ :=
    ContinuousMap.ext fun p => Prod.ext (ψ.apply_symm_apply p.1) (ψ.apply_symm_apply p.2)
  have h1 : MapsTo ((S.pairsOfPlanes hι hinj).comp (F.pairs ⟨_, hF⟩)) coordIndependent
      S.independentPairs := (S.mapsTo_pairsOfPlanes hι hinj).comp (F.mapsTo_pairs _)
  have h2 : MapsTo ((S.pairsAt x hx).comp c) coordIndependent S.independentPairs :=
    (mapsTo_preimage _ _).comp hc
  have h3 : MapsTo ((frameCoords x ψ).comp c) coordIndependent coordIndependent :=
    (S.mapsTo_frameCoords x hx ψ hψ).comp hc
  rw [relativeCohomology.map_map ℤ ℤ 2 _ _ (S.mapsTo_pairsOfPlanes hι hinj)
      (F.mapsTo_pairs ⟨_, hF⟩) τ h1,
    LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 h1 h2 e) τ,
    ← relativeCohomology.map_map ℤ ℤ 2 (S.pairsAt x hx) c (mapsTo_preimage _ _) hc τ h2,
    hτ x hx ψ hψ, S.map_determinant_eq x hx ψ hψ (S.mapsTo_frameCoords x hx ψ hψ),
    relativeCohomology.map_map ℤ ℤ 2 (frameCoords x ψ) c (S.mapsTo_frameCoords x hx ψ hψ) hc _ h3,
    LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ 2 h3 (mapsTo_id coordIndependent) hid) _]
  exact LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ coordIndependent 2 (mapsTo_id _)) _

/-- The zero sections correspond. -/
theorem pairsToPlanes_comp_zeroPair :
    (S.pairsToPlanes hι hinj).comp S.zeroPair = (S.planeFamily ι hι hinj).zeroPairs := by
  refine ContinuousMap.ext fun x => ?_
  rw [ContinuousMap.comp_apply, pairsToPlanes_zeroPair]
  rfl

/-- The zero sections correspond backwards. -/
theorem pairsOfPlanes_comp_zeroPairs :
    (S.pairsOfPlanes hι hinj).comp (S.planeFamily ι hι hinj).zeroPairs = S.zeroPair := by
  refine ContinuousMap.ext fun x => ?_
  rw [← pairsToPlanes_comp_zeroPair, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    pairsOfPlanes_pairsToPlanes]

variable [SecondCountableTopology X]

/-- **A class is the first Chern class of a pair exactly when it restricts to that of its
planes.** -/
theorem isChernClass_iff (c : relativeCohomology ℤ X ℤ (∅ : Set X) 2) :
    S.IsChernClass c ↔
      singularCohomologyB.map ℤ ℤ 2
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S.punctures : Set X)ᶜ, X))
          (relativeCohomology.forget ℤ X ℤ ∅ 2 c) =
        (S.planeFamily ι hι hinj).chernClass ℤ := by
  rw [← relativeCohomology.forget_map ℤ ℤ 2 _ (mapsTo_empty _ (∅ : Set X))]
  constructor
  · rintro ⟨τ, hτ, hc⟩
    rw [hc, relativeCohomology.forget_map,
      ← PlaneFamily.chernClass_eq _ (S.isDeterminantClass_pairsOfPlanes hι hinj hτ),
      relativeCohomology.forget_map, ← S.pairsOfPlanes_comp_zeroPairs hι hinj]
    exact LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 2 (S.pairsOfPlanes hι hinj)
      (S.planeFamily ι hι hinj).zeroPairs) _
  · intro hc
    obtain ⟨τ, hτ⟩ := (S.planeFamily ι hι hinj).exists_isDeterminantClass (R := ℤ)
    refine ⟨_, fun x hx φ hφ => S.map_pairsAt_pairsToPlanes hι hinj hτ x hx φ hφ, ?_⟩
    apply relativeCohomology.forget_injective_of_eq_empty ℤ ℤ rfl 2
    rw [hc, relativeCohomology.forget_map, relativeCohomology.forget_map,
      ← PlaneFamily.chernClass_eq _ hτ, ← S.pairsToPlanes_comp_zeroPair hι hinj]
    exact LinearMap.congr_fun (singularCohomologyB.map_comp ℤ ℤ 2 (S.pairsToPlanes hι hinj)
      S.zeroPair) _

end FloerAnalysis.AlmostComplexPair

end
