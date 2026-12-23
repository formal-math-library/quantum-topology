import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.HeegaardTorus

/-!
# The product of the circle and the sphere as two solid tori

Zero surgery on the unknot gives the product of the circle and the two-sphere. The new solid torus
of the surgery, turned to be positive, and its mate about the opposite pole are two positive solid
tori covering the product, glued by `(z, w) ↦ (z, w⁻¹)`.

## Main definitions

* `Canon.CircleSurgery.nearTube`, `Canon.CircleSurgery.farTube`: the two solid tori;
* `Canon.CircleSurgery.fromLens`: the product as the lens space of the gluing `(1 0; 0 -1)`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.CircleSurgery

attribute [local instance] finrank_real_complex_fact'

/-- The gluing of two solid tori that keeps the longitude and reverses the meridian. -/
def zeroGluing : LensGluing := ⟨1, 0, 0, -1, rfl⟩

/-- The gluing inverts the disc factor. -/
lemma torusChange_zeroGluing (x : Circle × ℂ) : zeroGluing.torusChange x = (x.1, x.2⁻¹) := by
  rcases eq_or_ne x.2 0 with h | h
  · simp [LensGluing.torusChange, zeroGluing, h]
  · refine Prod.ext (by simp [LensGluing.torusChange, zeroGluing]) ?_
    show (‖x.2‖⁻¹ : ℝ) *
      ((x.1 ^ (0 : ℤ) * LensGluing.phase x.2 ^ (-1 : ℤ) : Circle) : ℂ) = x.2⁻¹
    conv_rhs => rw [← LensGluing.phase_mul_norm x.2]
    simp [mul_comm]

/-- The only component of the unknot. -/
def unknotIndex : Fin (Link.unlink 1).numComponents := ⟨0, Nat.zero_lt_one⟩

/-- The new solid torus of zero surgery on the unknot, turned to be positive. -/
def nearTube : Circle × ℂ → CircleTimesSphere := isSurgeryGluing_flat.cores.τ unknotIndex

/-- The disc reflection that makes the new solid torus positive. -/
def discSign : ℂ ≃L[ℝ] ℂ :=
  open Classical in
  if ∀ p, PreservesOrientationAt SolidTorus.coverManifoldOrientation (standardOrientation 3)
      (circleTube 0) p then Complex.conjCLE else .refl ℝ ℂ

lemma solidReflection_circleTube :
    Link.IsSurgeryGluing.solidReflection (circleTube 0) =
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr discSign := by
  unfold discSign Link.IsSurgeryGluing.solidReflection
  split_ifs
  · rfl
  · exact ContinuousLinearEquiv.ext (funext fun p => rfl)

lemma discSign_inv (w : ℂ) : discSign w⁻¹ = (discSign w)⁻¹ := by
  unfold discSign
  split_ifs <;> simp [map_inv₀]

/-- The positive new solid torus in coordinates. -/
lemma nearTube_eq (z : Circle) (w : ℂ) : nearTube (z, w) = (z, spherePt 1 (discSign w)) := by
  obtain ⟨⟨t, u⟩, h⟩ := Link.surjective_tubeCover (z, w)
  rw [← h]
  refine (Link.onSolidTorus_tubeCover
    (f := stereoProd 1 ∘ Link.IsSurgeryGluing.solidReflection (circleTube 0))
    (fun s v => isSurgeryGluing_flat.isTubeSystem_positive_solid.periodic unknotIndex s v)
    (t, u)).trans ?_
  rw [Function.comp_apply, solidReflection_circleTube, stereoProd_eq]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  rfl

lemma isLocalDiffeomorph_nearTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ nearTube :=
  isSurgeryGluing_flat.cores.isLocalDiffeomorph_τ unknotIndex

lemma nearTube_injective : Injective nearTube :=
  isSurgeryGluing_flat.cores.injective_τ unknotIndex

lemma isOrientationPreserving_nearTube :
    IsOrientationPreserving SolidTorus.orientation flatOrientation nearTube :=
  isSurgeryGluing_flat.cores.isOrientationPreserving_τ unknotIndex

/-- The solid torus about the opposite pole. -/
def farTube (x : Circle × ℂ) : CircleTimesSphere := (x.1, spherePt (-1) (conj (discSign x.2)))

/-- Off the cores the second solid torus is the first with the disc inverted. -/
lemma farTube_eq_nearTube_inv (z : Circle) {w : ℂ} (hw : w ≠ 0) :
    farTube (z, w) = nearTube (z, w⁻¹) := by
  have hv : (discSign w)⁻¹ ≠ 0 := inv_ne_zero fun h => hw (discSign.map_eq_zero_iff.1 h)
  rw [nearTube_eq, discSign_inv, ← spherePt_inv hv]
  refine Prod.ext rfl (congrArg (spherePt (-1)) ?_)
  rw [Complex.real_smul, ← inv_inv (conj (discSign w)), ← map_inv₀, Complex.inv_def,
    Complex.conj_conj, Complex.normSq_conj, mul_comm]

lemma farTube_injective : Injective farTube := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (discSign.injective
    ((starRingEnd ℂ).injective (spherePt_injective (-1) (congrArg Prod.snd h :))))

lemma isLocalDiffeomorph_farTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ farTube := fun q => by
  obtain ⟨p, rfl⟩ := Link.surjective_tubeCover q
  refine (isLocalDiffeomorph_tubeCover p).of_comp_right ?_
  let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (discSign.trans Complex.conjCLE)
  rw [show farTube ∘ Link.tubeCover = stereoProd (-1) ∘ A from
    funext fun x => (stereoProd_eq (-1) (A x)).symm]
  exact (A.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := CircleTimesSphere)
    (isLocalDiffeomorphAt_stereoProd (-1) (A p))

/-- The two solid tori cover the product. -/
lemma range_nearTube_union_range_farTube : range nearTube ∪ range farTube = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨z, P⟩ := x
  have hP : ‖(P : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 P.2
  have key : ∀ ε : ℤˣ, 0 < 1 + ((ε : ℤ) : ℝ) * P.1 2 →
      spherePt ε (polarVecInv ε P.1).2 = P := fun ε hε => Subtype.ext <| by
    have h := polarVec_polarVecInv ε (x := P.1) (by rwa [hP])
    rwa [polarVec, show (polarVecInv ε P.1).1 = 0 by simp [polarVecInv, hP], mul_zero,
      Real.exp_zero, one_smul] at h
  rcases lt_or_ge (-1) (P.1 2) with h | h
  · refine .inl ⟨(z, discSign.symm (polarVecInv 1 P.1).2), ?_⟩
    rw [nearTube_eq, discSign.apply_symm_apply, key 1 (by simp; linarith)]
  · refine .inr ⟨(z, discSign.symm (conj (polarVecInv (-1) P.1).2)), ?_⟩
    rw [farTube, discSign.apply_symm_apply, Complex.conj_conj, key (-1) (by simp; linarith)]

/-- The two solid tori meet only off their cores. -/
lemma farTube_eq_nearTube_iff {x y : Circle × ℂ} :
    farTube x = nearTube y ↔ x.2 ≠ 0 ∧ (x.1, x.2⁻¹) = y := by
  refine ⟨fun h => ?_, fun ⟨hx, h⟩ => h ▸ farTube_eq_nearTube_inv x.1 hx⟩
  have hx : x.2 ≠ 0 := fun h0 => by
    rw [nearTube_eq] at h
    have h2 := congrArg (fun q : CircleTimesSphere => q.2.1 2) h
    simp [farTube, h0, spherePt, sphereVec] at h2
    have hv : 0 < 1 + Complex.normSq (discSign y.2) := by
      linarith [Complex.normSq_nonneg (discSign y.2)]
    field_simp at h2
    linarith
  exact ⟨hx, nearTube_injective ((farTube_eq_nearTube_inv x.1 hx).symm.trans h)⟩

/-- The product of the circle and the sphere as the lens space glued from the two solid tori. -/
def fromLens : LensSpace zeroGluing → CircleTimesSphere :=
  Quot.lift (Sum.elim farTube nearTube) fun _ _ ⟨x, hx, hu, hv⟩ => by
    subst hu hv
    exact farTube_eq_nearTube_iff.2 ⟨hx, (torusChange_zeroGluing x).symm⟩

lemma fromLens_injective : Injective fromLens := by
  intro u v h
  obtain ⟨x | x, rfl⟩ := LensSpace.surjective_proj u <;>
    obtain ⟨y | y, rfl⟩ := LensSpace.surjective_proj v
  · exact congrArg (LensSpace.left zeroGluing) (farTube_injective h)
  · obtain ⟨hx, e⟩ := farTube_eq_nearTube_iff.1 h
    exact LensSpace.left_eq_right_iff.2 ⟨hx, (torusChange_zeroGluing x).trans e⟩
  · obtain ⟨hy, e⟩ := farTube_eq_nearTube_iff.1 (Eq.symm h)
    exact (LensSpace.left_eq_right_iff.2 ⟨hy, (torusChange_zeroGluing y).trans e⟩).symm
  · exact congrArg (LensSpace.right zeroGluing) (nearTube_injective h)

lemma isLocalDiffeomorph_fromLens :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fromLens := fun u => by
  obtain ⟨x | x, rfl⟩ := LensSpace.surjective_proj u
  · exact ((isLocalDiffeomorph_inl x).comp (K := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := LensSpace zeroGluing)
      (LensSpace.isLocalDiffeomorph_proj _)).of_comp_right
      (isLocalDiffeomorph_farTube x)
  · exact ((isLocalDiffeomorph_inr x).comp (K := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := LensSpace zeroGluing)
      (LensSpace.isLocalDiffeomorph_proj _)).of_comp_right
      (isLocalDiffeomorph_nearTube x)

lemma contMDiff_fromLens : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fromLens :=
  isLocalDiffeomorph_fromLens.contMDiff

lemma isOrientationPreserving_fromLens :
    IsOrientationPreserving (LensSpace.orientation zeroGluing) flatOrientation fromLens := by
  have hR : ∀ x, PreservesOrientationAt (LensSpace.orientation zeroGluing) flatOrientation
      fromLens (LensSpace.right zeroGluing x) := fun x =>
    PreservesOrientationAt.of_comp_right (f := LensSpace.right zeroGluing) (x := x)
      (LensSpace.isOrientationPreserving_right x) (isOrientationPreserving_nearTube x)
      (contMDiff_fromLens.mdifferentiableAt (by simp))
      (LensSpace.contMDiff_right.mdifferentiableAt (by simp))
  intro u
  obtain ⟨x | x, rfl⟩ := LensSpace.surjective_proj u
  · refine PreservesOrientationAt.of_isPreconnected
      (s := range (LensSpace.left zeroGluing)) (isPreconnected_range
        LensSpace.contMDiff_left.continuous)
      (fun y _ => contMDiff_fromLens.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (isLocalDiffeomorph_fromLens y) (by simp))
      (x := LensSpace.left zeroGluing (1, 1)) (mem_range_self _) ?_ (mem_range_self x)
    rw [LensSpace.left_eq_right_torusChange (one_ne_zero : ((1 : Circle), (1 : ℂ)).2 ≠ 0)]
    exact hR _
  · exact hR x

lemma isOrientationPreserving_farTube :
    IsOrientationPreserving SolidTorus.orientation flatOrientation farTube := fun x =>
  PreservesOrientationAt.comp (g := fromLens) (f := LensSpace.left zeroGluing)
    (isOrientationPreserving_fromLens _) (LensSpace.isOrientationPreserving_left x)
    (contMDiff_fromLens.mdifferentiableAt (by simp))
    (LensSpace.contMDiff_left.mdifferentiableAt (by simp))

end Canon.CircleSurgery

end
