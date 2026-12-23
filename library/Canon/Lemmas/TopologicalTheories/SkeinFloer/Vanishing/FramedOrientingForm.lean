/-
The orienting forms of the intersection of the framed Lagrangians.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.Stabiliser
import Canon.Lemmas.TopologicalTheories.SkeinFloer.OrbitDecomposition
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.CleanIntersection
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedTangents
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.OrbitRoot
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Orienting forms of the intersection of the framed Lagrangians

Under Neithalath's hypotheses on the group of a space with a marked splitting the conjugation
orbits are clopen in the intersection of the framed Lagrangians and the common tangents along
each are the first-order conjugations.  So each orbit carries an orienting form, and so does every
set of points with the same dimension of orbit.

## Main results

* `FarTopology.SkeinFloer.range_wordFrame_inter`: the common tangents.
* `FarTopology.SkeinFloer.finrank_range_commutatorMap_le`: their dimension is at most `3 g`.
* `FarTopology.SkeinFloer.exists_isOrientingForm_framedPair`: the orienting form.
-/

open Matrix CharacterVariety Filter Topology Set Manifold3

open scoped MatrixGroups DualNumber

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)

/-- The tuple of a representation of the group of the space. -/
def SplittingMarking.repTuple (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) : SurfaceTuple g :=
  tupleArray fun s => η (μ.spaceGenerator s)

/-- The first-order conjugations of the tuple of a representation. -/
def SplittingMarking.conjTangent (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] SurfaceTuple g :=
  { toFun := conjVector (μ.repTuple η)
    map_add' := fun A B => funext fun s => Matrix.of.injective <|
      (congrFun (map_add (commutatorMap η) A B) (μ.spaceGenerator s) :)
    map_smul' := fun c A => funext fun s => Matrix.of.injective <|
      (congrFun (map_smul (commutatorMap η) c A) (μ.spaceGenerator s) :) }

omit [T2Space Y] in
/-- The value of a first-order conjugation. -/
theorem SplittingMarking.matrixAt_conjTangent (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
    (X : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin g ⊕ Fin g) :
    matrixAt (μ.conjTangent η X) s = commutatorMap η X (μ.spaceGenerator s) := rfl

include h in
/-- A first-order conjugation vanishes on the generators only if it vanishes. -/
theorem SplittingMarking.ker_conjTangent (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) :
    LinearMap.ker (μ.conjTangent η) = LinearMap.ker (commutatorMap η) := by
  ext X
  rw [mem_ker_commutatorMap, LinearMap.mem_ker]
  refine ⟨fun hX => commute_of_forall_generator (μ.closure_range_spaceGenerator h) η fun s =>
    sub_eq_zero.1 ?_, fun hX => funext fun s => Matrix.of.injective ?_⟩
  · rw [← commutatorMap_apply, ← μ.matrixAt_conjTangent, hX]
    rfl
  · exact (μ.matrixAt_conjTangent η X s).trans (sub_eq_zero.2 (hX _))

include h in
/-- The first-order conjugations have the dimension of the coboundaries. -/
theorem SplittingMarking.finrank_range_conjTangent
    (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) :
    Module.finrank ℂ (LinearMap.range (μ.conjTangent η)) =
      Module.finrank ℂ (LinearMap.range (commutatorMap η)) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (μ.conjTangent η)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (commutatorMap η)
  rw [μ.ker_conjTangent h] at h₁
  omega

variable (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
  (hrig : ∀ σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]),
    (∀ γ, (σ γ).1.map TrivSqZeroExt.fst = (η γ).1) →
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∀ γ, (σ γ).1.map TrivSqZeroExt.snd = A * (η γ).1 - (η γ).1 * A)

include h hrig in
/-- **The common tangents at a rigid representation are the first-order conjugations.** -/
theorem range_wordFrame_inter :
    range (wordFrame μ.fstImage μ.fstWord (μ.repTuple η)) ∩
        range (wordFrame μ.sndImage μ.sndWord (μ.repTuple η)) =
      range (μ.conjTangent η) := by
  have hx : ∀ s, matrixAt (μ.repTuple η) s = (η (μ.spaceGenerator s)).1 := fun _ => rfl
  obtain ⟨hxf, hxs⟩ := mem_inter_of_rep h μ η hx
  rw [μ.fst_eq_wordImage] at hxf
  rw [μ.snd_eq_wordImage] at hxs
  rw [← tangentConeAt_wordImage μ.lift_fstImage_fstWord hxf,
    ← tangentConeAt_wordImage μ.lift_sndImage_sndWord hxs, ← μ.fst_eq_wordImage,
    ← μ.snd_eq_wordImage]
  have hsub : tangentConeAt ℂ μ.framedPair.fst (μ.repTuple η) ∩
      tangentConeAt ℂ μ.framedPair.snd (μ.repTuple η) ⊆ range (μ.conjTangent η) := by
    rintro δ ⟨h₀, h₁⟩
    obtain ⟨A, hA⟩ := exists_commutator_eq_of_mem_tangentCones h μ η hrig hx h₀ h₁
    exact ⟨A, funext fun s => Matrix.of.injective <| by
      exact (μ.matrixAt_conjTangent η A s).trans (hA s).symm⟩
  refine hsub.antisymm ?_
  obtain ⟨-, φ, hφ, hφ0, hinj, hmem, -⟩ := isCleanAt_framedPair h μ η hrig hx
  let D := fderiv ℂ φ 0
  have hD : ∀ b, D b ∈ tangentConeAt ℂ μ.framedPair.fst (μ.repTuple η) ∩
      tangentConeAt ℂ μ.framedPair.snd (μ.repTuple η) := fun b => by
    have hline : HasDerivAt (fun t : ℂ => t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
    have hd' : HasFDerivAt φ D ((0 : ℂ) • b) :=
      (zero_smul ℂ b).symm ▸ hφ.differentiableAt.hasFDerivAt
    have hg := hd'.comp_hasDerivAt (f := fun t : ℂ => t • b) (0 : ℂ) hline
    have hev := hline.continuousAt.tendsto.eventually ((zero_smul ℂ b).symm ▸ hmem)
    exact ⟨by simpa [hφ0] using mem_tangentConeAt_of_curve hg (hev.mono fun t ht => ht.1),
      by simpa [hφ0] using mem_tangentConeAt_of_curve hg (hev.mono fun t ht => ht.2)⟩
  have heq : LinearMap.range D.toLinearMap = LinearMap.range (μ.conjTangent η) :=
    Submodule.eq_of_le_of_finrank_le
      (by rintro _ ⟨b, rfl⟩; exact hsub (hD b))
      (by rw [μ.finrank_range_conjTangent h, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_fin_fun])
  intro δ hδ
  obtain ⟨b, rfl⟩ : δ ∈ LinearMap.range D.toLinearMap := heq ▸ hδ
  exact hD b

include h hrig in
/-- The dimension of the orbit of a rigid representation is at most `3 g`. -/
theorem finrank_range_commutatorMap_le :
    Module.finrank ℂ (LinearMap.range (commutatorMap η)) ≤ g * 3 := by
  rw [← μ.finrank_range_conjTangent h]
  have hle : LinearMap.range (μ.conjTangent η) ≤
      LinearMap.range (wordFrame μ.fstImage μ.fstWord (μ.repTuple η)).toLinearMap := fun δ hδ =>
    ((range_wordFrame_inter h μ η hrig).symm ▸ hδ :
      δ ∈ range (wordFrame μ.fstImage μ.fstWord (μ.repTuple η)) ∩
        range (wordFrame μ.sndImage μ.sndWord (μ.repTuple η))).1
  exact ((Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)).trans_eq
    (Module.finrank_fin_fun ℂ)

variable
  (hd : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
    ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0)
  [Finite (CharRing ℂ (FundamentalGroup Y μ.base.1) →ₐ[ℂ] ℂ)]

include h hd in
/-- **An orbit is closed, and open in the intersection.** -/
theorem exists_isOpen_inter_eq_range_repTuple :
    IsClosed (range fun P => μ.repTuple (conjRep P η)) ∧
      ∃ O, IsOpen O ∧ O ∩ (μ.framedPair.fst ∩ μ.framedPair.snd) =
        range fun P => μ.repTuple (conjRep P η) := by
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨hclosed, E, hE⟩ := exists_homeomorph_intersection μ h
  have hrange : (range fun P => μ.repTuple (conjRep P η)) =
      Subtype.val '' (E '' conjOrbit η) := by
    rw [image_image]
    ext x
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨_, ⟨P, rfl⟩, funext fun s => Matrix.of.injective (hE _ s)⟩
    · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
      exact ⟨P, funext fun s => Matrix.of.injective (hE (conjRep P η) s).symm⟩
  have hcl := isClopen_conjOrbit_of_diagonalisable hd η
  rw [hrange]
  refine ⟨hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ (E.isClosed_image.2 hcl.1), ?_⟩
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (E.isOpen_image.2 hcl.2)
  refine ⟨O, hO, ?_⟩
  rw [← hO', inter_comm]
  exact (Subtype.image_preimage_coe _ O).symm

omit hrig in
include h hd in
/-- **The orienting form along an orbit** of infinitesimally rigid representations. -/
theorem exists_isOrientingForm_range_repTuple {k m : ℕ}
    (hk : Module.finrank ℂ (LinearMap.range (commutatorMap η)) = k)
    (e : Fin μ.framedPair.halfDim ≃ Fin m ⊕ Fin k)
    (hrig' : ∀ P, ∀ σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]),
      (∀ γ, (σ γ).1.map TrivSqZeroExt.fst = (conjRep P η γ).1) →
      ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        ∀ γ, (σ γ).1.map TrivSqZeroExt.snd = A * (conjRep P η γ).1 - (conjRep P η γ).1 * A) :
    ∃ ν, IsOrientingForm μ.framedPair e (range fun P => μ.repTuple (conjRep P η)) ν := by
  subst hk
  obtain ⟨A, ξ, R, hH, hR, -, hξ, hact⟩ := exists_orbit_frame hd η
  set σ := conjRep A η with hσ
  set X := range fun P => μ.repTuple (conjRep P η) with hX
  have hXσ : ∀ P, μ.repTuple (conjRep P σ) ∈ X := fun P => ⟨P * A, by
    dsimp only
    rw [hσ, conjRep_mul_eq]⟩
  let q : SL(2, ℂ) → X := fun P => ⟨_, hXσ P⟩
  have hXL : X ⊆ μ.framedPair.fst ∩ μ.framedPair.snd := by
    rintro _ ⟨P, rfl⟩
    exact mem_inter_of_rep h μ (conjRep P η) fun _ => rfl
  have hw₀ : ∀ x ∈ X, x ∈ wordImage μ.fstImage := fun x hx => μ.fst_eq_wordImage ▸ (hXL hx).1
  have hw₁ : ∀ x ∈ X, x ∈ wordImage μ.sndImage := fun x hx => μ.snd_eq_wordImage ▸ (hXL hx).2
  -- the orbit map is open, by the open mapping theorem for group actions
  have hqc : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi fun s => continuous_pi fun i =>
      continuous_pi fun j => ?_) _
    change Continuous fun P : SL(2, ℂ) => (P.1 * (σ (μ.spaceGenerator s)).1 * P.1.adjugate) i j
    exact ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      (Continuous.matrix_adjugate continuous_subtype_val)).matrix_elem i j
  have hqsurj : Function.Surjective q := by
    rintro ⟨_, P, rfl⟩
    refine ⟨P * A⁻¹, Subtype.ext ?_⟩
    change μ.repTuple (conjRep (P * A⁻¹) σ) = _
    rw [conjRep_mul_eq, hσ, conjRep_conjRep_inv]
  have hq : IsOpenQuotientMap q := by
    let conjTuple : SL(2, ℂ) → SurfaceTuple g → SurfaceTuple g := fun P x s =>
      Matrix.of.symm (P.1 * Matrix.of (x s) * (P⁻¹).1)
    have hconj : ∀ P Q, conjTuple P (q Q).1 = (q (P * Q)).1 := fun P Q =>
      funext fun s => Matrix.of.injective <| by
        change P.1 * (conjRep Q σ (μ.spaceGenerator s)).1 * (P⁻¹).1 =
          (conjRep (P * Q) σ (μ.spaceGenerator s)).1
        rw [conjRep_mul_eq, conjRep_apply_eq P]
        exact ((Matrix.SpecialLinearGroup.coe_mul _ _).trans
          (congrArg (· * (P⁻¹).1) (Matrix.SpecialLinearGroup.coe_mul _ _))).symm
    have hmem : ∀ P (x : X), conjTuple P x.1 ∈ X := fun P x => by
      obtain ⟨Q, rfl⟩ := hqsurj x
      exact hconj P Q ▸ (q (P * Q)).2
    let _ : MulAction SL(2, ℂ) X :=
      { smul := fun P x => ⟨_, hmem P x⟩
        one_smul := fun x => by
          obtain ⟨Q, rfl⟩ := hqsurj x
          exact Subtype.ext ((hconj 1 Q).trans (by rw [one_mul]))
        mul_smul := fun P P' x => by
          obtain ⟨Q, rfl⟩ := hqsurj x
          refine Subtype.ext ?_
          change conjTuple (P * P') (q Q).1 = conjTuple P (conjTuple P' (q Q).1)
          rw [hconj, hconj, hconj, mul_assoc] }
    have hsmul : ∀ P Q, P • q Q = q (P * Q) := fun P Q => Subtype.ext (hconj P Q)
    have : MulAction.IsPretransitive SL(2, ℂ) X := ⟨fun x y => by
      obtain ⟨P, rfl⟩ := hqsurj x
      obtain ⟨Q, rfl⟩ := hqsurj y
      exact ⟨Q * P⁻¹, by rw [hsmul, inv_mul_cancel_right]⟩⟩
    have : ContinuousSMul SL(2, ℂ) X := ⟨by
      refine Continuous.subtype_mk (continuous_pi fun s => continuous_pi fun i =>
        continuous_pi fun j => ?_) _
      change Continuous fun p : SL(2, ℂ) × X =>
        (p.1.1 * Matrix.of (p.2.1 s) * p.1.1.adjugate) i j
      exact (((continuous_subtype_val.comp continuous_fst).matrix_mul
        ((continuous_apply s).comp (continuous_subtype_val.comp continuous_snd))).matrix_mul
          (continuous_subtype_val.comp continuous_fst).matrix_adjugate).matrix_elem i j⟩
    have hXc : IsClosed X := (exists_isOpen_inter_eq_range_repTuple h μ η hd).1
    have : LocallyCompactSpace X := hXc.isClosedEmbedding_subtypeVal.locallyCompactSpace
    have : SigmaCompactSpace SL(2, ℂ) :=
      have : SigmaCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
        inferInstanceAs (SigmaCompactSpace (Fin 2 → Fin 2 → ℂ))
      (isClosed_eq continuous_id.matrix_det continuous_const :
        IsClosed {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 1}
        ).isClosedEmbedding_subtypeVal.sigmaCompactSpace
    refine ⟨hqsurj, hqc, ?_⟩
    rw [show q = fun P => P • q 1 from funext fun P => by rw [hsmul, mul_one]]
    exact isOpenMap_smul_of_sigmaCompact _
  -- the frame of the orbit
  let C : SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := fun P =>
    LinearMap.mulRight ℂ (P⁻¹).1 ∘ₗ LinearMap.mulLeft ℂ P.1
  let Λ := Fintype.linearCombination ℂ ξ
  let F : SL(2, ℂ) → (Fin (Module.finrank ℂ (LinearMap.range (commutatorMap η))) → ℂ) →L[ℂ]
      SurfaceTuple g := fun P =>
    LinearMap.toContinuousLinearMap (μ.conjTangent (conjRep P σ) ∘ₗ C P ∘ₗ Λ)
  have hFval : ∀ P c s, matrixAt (F P c) s =
      P.1 * commutatorMap σ (Λ c) (μ.spaceGenerator s) * (P⁻¹).1 := fun P c s =>
    (μ.matrixAt_conjTangent _ _ s).trans (commutatorMap_conjRep P σ (Λ c) _)
  have hFinj : ∀ P, Function.Injective (F P) := fun P =>
    (injective_iff_map_eq_zero _).2 fun c hc => by
      have h0 : ∀ s, commutatorMap σ (Λ c) (μ.spaceGenerator s) = 0 := fun s => by
        have h' := congrArg (fun M => (P⁻¹).1 * M * P.1) (hFval P c s)
        have h1 : (P⁻¹).1 * P.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [hc, show matrixAt (0 : SurfaceTuple g) s = 0 from rfl] at h'
        simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul] at h'
        rw [Matrix.mul_assoc, h1, Matrix.mul_one] at h'
        exact h'.symm
      have h1 : commutatorMap σ (Λ c) = 0 := funext fun γ => sub_eq_zero.2
        (commute_of_forall_generator (μ.closure_range_spaceGenerator h) σ
          (fun s => sub_eq_zero.1 (h0 s)) γ)
      refine funext (Fintype.linearIndependent_iff.1 hξ c ?_)
      simpa [Λ, Fintype.linearCombination_apply, map_sum, map_smul] using h1
  have hrange : ∀ P, range (F P) = range (μ.conjTangent (conjRep P σ)) := fun P => by
    have heq : LinearMap.range (F P).toLinearMap = LinearMap.range (μ.conjTangent (conjRep P σ)) :=
      Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨c, rfl⟩; exact LinearMap.mem_range_self _ _)
        (by rw [μ.finrank_range_conjTangent h, LinearMap.finrank_range_of_inj (hFinj P),
          Module.finrank_fin_fun, finrank_range_commutatorMap_conjRep, hσ,
          finrank_range_commutatorMap_conjRep])
    exact congrArg SetLike.coe heq
  have hinter : ∀ P, range (wordFrame μ.fstImage μ.fstWord (q P)) ∩
      range (wordFrame μ.sndImage μ.sndWord (q P)) = range (F P) := fun P => by
    have hr := hrig' (P * A)
    rw [conjRep_mul_eq, ← hσ] at hr
    exact (range_wordFrame_inter h μ _ hr).trans (hrange P).symm
  have hFc : Continuous F := continuous_clm_apply.2 fun c => continuous_pi fun s =>
    continuous_pi fun i => continuous_pi fun j => by
      refine Continuous.congr ?_ fun P => (congrFun (congrFun (hFval P c s) i) j).symm
      exact ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
        (continuous_subtype_val.matrix_adjugate.congr fun P =>
          (Matrix.SpecialLinearGroup.coe_inv P).symm)).matrix_elem i j
  refine exists_isOrientingForm_orbit e hq hXL
    (T₀ := wordFrame μ.fstImage μ.fstWord) (T₁ := wordFrame μ.sndImage μ.sndWord)
    (continuous_wordFrame _ _).continuousOn (continuous_wordFrame _ _).continuousOn
    (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => wordVolume_wordFrame_ne_zero μ.lift_fstImage_fstWord (hw₀ x hx))
    (fun x hx => wordVolume_wordFrame_ne_zero μ.lift_sndImage_sndWord (hw₁ x hx))
    (fun i j x hx => (continuousAt_twistedSurfaceForm continuousAt_id
      ((continuous_wordFrame _ _).clm_apply continuous_const).continuousAt
      ((continuous_wordFrame _ _).clm_apply continuous_const).continuousAt
      (μ.framedPair.fst_subset (hXL hx).1).2).continuousWithinAt)
    (fun x hx a b => twistedSurfaceForm_wordFrame μ.lift_fstImage_surfaceRelator
      μ.lift_fstImage_fstWord (hw₀ x hx) a b)
    (fun x hx a b => twistedSurfaceForm_wordFrame μ.lift_sndImage_surfaceRelator
      μ.lift_sndImage_sndWord (hw₁ x hx) a b)
    (fun x hx b hb => leftTangent_mem_range_wordFrame μ.lift_fstImage_surfaceRelator
      μ.lift_fstImage_fstWord (hw₀ x hx) hb)
    hFc hFinj (fun P c => (hinter P).symm ▸ mem_range_self c) (fun P => (hinter P).subset)
    (H := {h | conjRep h σ = σ}) (hH.imp (fun hc => ⟨hc, conjRep_one_eq σ⟩) id)
    (fun P P' => ?_) hR (fun P h' hh c => ?_)
  · rw [μ.fst_eq_wordImage]
    exact (tangentConeAt_wordImage μ.lift_fstImage_fstWord (hw₀ x hx)).subset
  · rw [μ.snd_eq_wordImage]
    exact (tangentConeAt_wordImage μ.lift_sndImage_sndWord (hw₁ x hx)).subset
  · -- the fibres
    change q P = q P' ↔ conjRep (P⁻¹ * P') σ = σ
    rw [conjRep_mul_eq]
    refine ⟨fun hPP => ?_, fun hPP => Subtype.ext ?_⟩
    · have : conjRep P σ = conjRep P' σ :=
        MonoidHom.eq_of_eqOn_dense (μ.closure_range_spaceGenerator h) <| by
          rintro _ ⟨s, rfl⟩
          exact Subtype.ext (congrArg (fun x : X => matrixAt x.1 s) hPP)
      rw [← this, conjRep_conjRep_inv]
    · have := congrArg (conjRep P) hPP
      rw [← conjRep_mul_eq P P⁻¹, mul_inv_cancel, conjRep_one_eq] at this
      exact (congrArg μ.repTuple this).symm
  · -- the stabiliser changes the frame by `R`
    refine funext fun s => Matrix.of.injective ?_
    change matrixAt (F (P * h') c) s = matrixAt (F P (R h' *ᵥ c)) s
    have hc : h'.1 * commutatorMap σ (Λ c) (μ.spaceGenerator s) * (h'⁻¹).1 =
        commutatorMap σ (Λ (R h' *ᵥ c)) (μ.spaceGenerator s) := by
      have e1 : ∀ M, commutatorMap σ (h'.1 * M * (h'⁻¹).1) (μ.spaceGenerator s) =
          h'.1 * commutatorMap σ M (μ.spaceGenerator s) * (h'⁻¹).1 := fun M => by
        rw [← commutatorMap_conjRep, show conjRep h' σ = σ from hh]
      rw [← e1]
      refine congrFun ?_ _
      simp only [Λ, Fintype.linearCombination_apply, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, mulVec, dotProduct, Finset.sum_smul,
        mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hact h' hh, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [hFval, hFval, ← hc, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]

omit η hrig in
include h hd in
/-- **The orienting form** of a set of points of the intersection with orbits of one dimension,
when every representation is infinitesimally rigid. -/
theorem exists_isOrientingForm_framedPair
    (hrig : ∀ (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε])),
      (∀ γ, (σ γ).1.map TrivSqZeroExt.fst = (ρ γ).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map TrivSqZeroExt.snd = A * (ρ γ).1 - (ρ γ).1 * A)
    {k m : ℕ} (e : Fin μ.framedPair.halfDim ≃ Fin m ⊕ Fin k) {X : Set (SurfaceTuple g)}
    (hX : X ⊆ μ.framedPair.fst ∩ μ.framedPair.snd)
    (hk : ∀ x ∈ X, ∀ ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x s = (ρ (μ.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = k) :
    ∃ ν, IsOrientingForm μ.framedPair e X ν := by
  classical
  have hrig' := fun ρ σ hσ => (hrig ρ σ hσ).imp fun A hA => hA.2
  choose ρ hρ using exists_charPoint_eq (G := FundamentalGroup Y μ.base.1)
  have hν : ∀ χ, ∃ ν, Module.finrank ℂ (LinearMap.range (commutatorMap (ρ χ))) = k →
      IsOrientingForm μ.framedPair e (range fun P => μ.repTuple (conjRep P (ρ χ))) ν := fun χ => by
    by_cases hc : Module.finrank ℂ (LinearMap.range (commutatorMap (ρ χ))) = k
    · exact (exists_isOrientingForm_range_repTuple h μ (ρ χ) hd hc e
        fun P => hrig' _).imp fun ν hν _ => hν
    · exact ⟨0, fun hc' => absurd hc' hc⟩
  choose ν hν using hν
  -- the representation of a point and its character
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨-, E, hE⟩ := exists_homeomorph_intersection μ h
  let χ : ∀ x : SurfaceTuple g, x ∈ μ.framedPair.fst ∩ μ.framedPair.snd →
      CharRing ℂ (FundamentalGroup Y μ.base.1) →ₐ[ℂ] ℂ := fun x hx => charPoint (E.symm ⟨x, hx⟩)
  let ν' : SurfaceTuple g → SurfaceTuple g [⋀^Fin k]→ₗ[ℂ] ℂ := fun x =>
    if hx : x ∈ μ.framedPair.fst ∩ μ.framedPair.snd then ν (χ x hx) x else 0
  have hmem : ∀ x (hx : x ∈ X), x ∈ range (fun P => μ.repTuple (conjRep P (ρ (χ x (hX hx))))) ∧
      Module.finrank ℂ (LinearMap.range (commutatorMap (ρ (χ x (hX hx))))) = k := by
    intro x hx
    have hxE : ∀ s, matrixAt x s = (E.symm ⟨x, hX hx⟩ (μ.spaceGenerator s)).1 := fun s => by
      have := hE (E.symm ⟨x, hX hx⟩) s
      rwa [E.apply_symm_apply] at this
    obtain ⟨P, hP⟩ : E.symm ⟨x, hX hx⟩ ∈ conjOrbit (ρ (χ x (hX hx))) := by
      rw [conjOrbit_eq_fibre hd]
      exact (hρ _).symm
    have hxP : μ.repTuple (conjRep P (ρ (χ x (hX hx)))) = x := by
      rw [show conjRep P (ρ (χ x (hX hx))) = _ from hP]
      exact funext fun s => Matrix.of.injective (hxE s).symm
    refine ⟨⟨P, hxP⟩, ?_⟩
    rw [← hk x hx _ hxE, ← hP, finrank_range_commutatorMap_conjRep]
  have hconst : ∀ x (hx : x ∈ X) y (hy : y ∈ μ.framedPair.fst ∩ μ.framedPair.snd),
      y ∈ range (fun P => μ.repTuple (conjRep P (ρ (χ x (hX hx))))) →
        ν' y = ν (χ x (hX hx)) y := by
    rintro x hx _ hy ⟨P, rfl⟩
    simp only [ν', dif_pos hy]
    have hEy : E.symm ⟨_, hy⟩ = conjRep P (ρ (χ x (hX hx))) := E.symm_apply_eq.2 <|
      Subtype.ext (funext fun s => Matrix.of.injective <| by
        exact (hE (conjRep P (ρ (χ x (hX hx)))) s).symm)
    refine congrArg (fun c => ν c _) ?_
    change charPoint (E.symm ⟨_, hy⟩) = _
    rw [hEy, show charPoint (conjRep P (ρ (χ x (hX hx)))) = charPoint (ρ (χ x (hX hx))) from
      (charPoint_eq_iff _ _).2 (character_conjRep P _), hρ]
  refine ⟨ν', ?_, fun x hx v u w hv hu hw => ?_⟩
  · rintro ⟨x, v⟩ ⟨hx, -⟩
    obtain ⟨hxr, hxk⟩ := hmem x hx
    obtain ⟨-, O, hO, hOeq⟩ :=
      exists_isOpen_inter_eq_range_repTuple h μ (ρ (χ x (hX hx))) hd
    have hc : ContinuousWithinAt (fun p : SurfaceTuple g × (Fin k → SurfaceTuple g) => ν' p.1 p.2)
        ((range fun P => μ.repTuple (conjRep P (ρ (χ x (hX hx))))) ×ˢ univ) (x, v) :=
      ((hν _ hxk).continuousOn (x, v) ⟨hxr, trivial⟩).congr
        (fun p hp => by rw [hconst x hx p.1 (hOeq ▸ hp.1 : p.1 ∈ O ∩ _).2 hp.1])
        (by rw [hconst x hx x (hX hx) hxr])
    refine hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨(hOeq ▸ hxr : x ∈ O ∩ _).1, trivial⟩, fun p hp => ?_⟩)
    exact ⟨hOeq ▸ ⟨hp.1.1, hX hp.2.1⟩, trivial⟩
  · obtain ⟨hxr, hxk⟩ := hmem x hx
    rw [hconst x hx x (hX hx) hxr]
    exact (hν _ hxk).sq_mul_det x hxr v u w hv hu hw

end FarTopology.SkeinFloer

end
