/-
The mirror image of the skein algebra of a surface in the plane of height zero.
-/
import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Canon.Skein.Threading
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Mirror

/-!
# The mirror image in the height

The reflection `(x, h) ↦ (x, -h)` of a thickened surface `F × ℝ` reverses the orientation.  By
`Canon.Lemmas.Skein.Mirror` the skein module of the reversed manifold at `A` is the skein module
of the manifold at `A⁻¹`, so the reflection induces a linear map from the skein algebra of `F` at
`A` to the skein algebra of `F` at `A⁻¹`, the mirror map: the class of a framed link goes to the
class of its mirror image.  The mirror map reverses the order of products, and it carries the
threading of polynomials along bands to the threading of the same polynomials along the mirror
images of the bands.

## Main definitions and results

* `Skein.heightMirror`: the reflection `(x, h) ↦ (x, -h)`.
* `Skein.preserves_heightMirror`: it maps the orientation of the thickened surface to the
  opposite one.
* `Skein.SkeinAlgebra.mirror o R A`: the mirror map.
* `Skein.SkeinAlgebra.mirror_mk`, `Skein.SkeinAlgebra.mirror_mk_of_coe_eq`: its values on the
  classes of framed links.
* `Skein.SkeinAlgebra.mirror_mul`: it reverses the order of products.
* `Skein.SkeinAlgebra.mirror_thread_of_reflect`: its values on threadings.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

section Reflection

variable {F : Type*}

/-- The reflection of the thickened surface `F × ℝ` in the surface of height zero:
`(x, h) ↦ (x, -h)`. -/
def heightMirror : F × ℝ → F × ℝ :=
  Prod.map id Neg.neg

/-- The reflection in the height changes the sign of the height. -/
theorem heightMirror_apply (p : F × ℝ) : heightMirror p = (p.1, -p.2) :=
  rfl

/-- The reflection in the height is an involution. -/
theorem heightMirror_heightMirror (p : F × ℝ) : heightMirror (heightMirror p) = p := by
  simp [heightMirror_apply]

/-- The reflection in the height is injective. -/
theorem injective_heightMirror : Injective (heightMirror (F := F)) :=
  fun p q h => by
    rw [← heightMirror_heightMirror p, h, heightMirror_heightMirror]

/-- The reflection in the height followed by the push to negative heights is the push to
positive heights followed by the reflection. -/
theorem heightMirror_prodMap_up (p : F × ℝ) :
    heightMirror (Prod.map id Height.up p) = Prod.map id Height.down (heightMirror p) := by
  simp [heightMirror_apply, Height.up, Height.down]

/-- The reflection in the height followed by the push to positive heights is the push to
negative heights followed by the reflection. -/
theorem heightMirror_prodMap_down (p : F × ℝ) :
    heightMirror (Prod.map id Height.down p) = Prod.map id Height.up (heightMirror p) := by
  simp [heightMirror_apply, Height.up, Height.down]

end Reflection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The reflection in the height is smooth. -/
theorem contMDiff_heightMirror :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (heightMirror (F := F)) :=
  contMDiff_id.prodMap contDiff_neg.contMDiff

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The reflection in the height reverses the orientation of the thickened surface: it maps the
product orientation to its opposite. -/
theorem preserves_heightMirror (o : Manifold.Orientation I F) :
    (thickenedOrientation o).Preserves (-thickenedOrientation o) (heightMirror (F := F)) := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  have h2 := Manifold.Orientation.Preserves.prodMap
    (fun x => Manifold.Orientation.preservesAt_id o x) h1 mdifferentiable_id
    differentiable_neg.mdifferentiable
  rw [Manifold.Orientation.prod_neg] at h2
  exact h2

namespace SkeinAlgebra

variable (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The mirror map of the skein algebra of a surface: the linear map from the skein algebra at
`A` to the skein algebra at `A⁻¹` induced by the reflection `(x, h) ↦ (x, -h)` of the thickened
surface, which reverses the orientation.  It sends the class of a framed link to the class of its
mirror image. -/
def mirror [T2Space F] : SkeinModule (thickenedOrientation o) R A →ₗ[R]
    SkeinModule (thickenedOrientation o) R A⁻¹ :=
  (SkeinModule.negEquiv (thickenedOrientation o) R A).toLinearMap ∘ₗ
    SkeinModule.map (thickenedOrientation o) (-thickenedOrientation o) R A heightMirror

/-- The mirror map sends the class of a framed link to the class of its image under the
reflection in the height. -/
theorem mirror_mk [T2Space F] (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    mirror o R A (SkeinModule.mk (thickenedOrientation o) R A L) =
      SkeinModule.mk (thickenedOrientation o) R A⁻¹ (L.map heightMirror) := by
  change SkeinModule.negEquiv (thickenedOrientation o) R A
    (SkeinModule.map (thickenedOrientation o) (-thickenedOrientation o) R A heightMirror
      (SkeinModule.mk (thickenedOrientation o) R A L)) = _
  rw [SkeinModule.map_mk contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o),
    SkeinModule.negEquiv_mk]

include o in
/-- The underlying set of the mirror image of a framed link is the image of its underlying set
under the reflection in the height. -/
theorem coe_map_heightMirror [T2Space F] (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((L.map heightMirror : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      heightMirror '' (L : Set (F × ℝ)) :=
  FramedLink.coe_map contMDiff_heightMirror injective_heightMirror (preserves_heightMirror o) L

/-- Relational form of `Skein.SkeinAlgebra.mirror_mk`: the mirror map sends the class of a framed
link `L` to the class of any framed link whose underlying set is the mirror image of `L`. -/
theorem mirror_mk_of_coe_eq [T2Space F] {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL' : (L' : Set (F × ℝ)) = heightMirror '' (L : Set (F × ℝ))) :
    mirror o R A (SkeinModule.mk (thickenedOrientation o) R A L) =
      SkeinModule.mk (thickenedOrientation o) R A⁻¹ L' := by
  rw [mirror_mk]
  exact congrArg _ (FramedLink.ext ((coe_map_heightMirror o L).trans hL'.symm))

include o in
/-- The mirror image of a stack of two framed links is the stack of the mirror images in the
opposite order. -/
theorem map_heightMirror_stack [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((L₁.stack L₂).map heightMirror : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) =
      (L₂.map heightMirror).stack (L₁.map heightMirror) := by
  refine FramedLink.ext ?_
  rw [coe_map_heightMirror o, FramedLink.coe_stack, FramedLink.coe_stack,
    coe_map_heightMirror o, coe_map_heightMirror o, image_union, image_image, image_image,
    image_image, image_image, union_comm]
  congr 1
  · exact image_congr fun p _ => heightMirror_prodMap_down p
  · exact image_congr fun p _ => heightMirror_prodMap_up p

/-- The mirror map reverses the order of products. -/
theorem mirror_mul [T2Space F] (x y : SkeinModule (thickenedOrientation o) R A) :
    mirror o R A (x * y) = mirror o R A y * mirror o R A x := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [mk_mul_mk, mirror_mk, mirror_mk, mirror_mk, mk_mul_mk, map_heightMirror_stack o]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
    | hsmul r y h => rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, h]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, h₁, h₂]
  | hsmul r x h => rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, h]

variable {o R}

/-- The mirror map sends a threading along bands `b` to the threading of the same polynomials
along bands `b'`, when the reflection in the height carries each band `b i` to the band `b' i`
with the direction across the band reversed, up to a change of the parameter along the band. -/
theorem mirror_thread_of_reflect [T2Space F] {n : ℕ} (P : Fin n → Polynomial R)
    {b b' : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') {τ : ℝ → ℝ} (hτ : Surjective τ)
    (h : ∀ i s t, heightMirror (b i (s, t)) = b' i (τ s, -t)) :
    mirror o R A (threadFamily (thickenedOrientation o) A P b) =
      threadFamily (thickenedOrientation o) A⁻¹ P b' := by
  unfold threadFamily
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  congr 1
  refine mirror_mk_of_coe_eq o R A ?_
  rw [coe_cable hb' k, coe_cable hb k]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨s₀, rfl⟩ := hτ s
    exact ⟨b i (s₀, -t), ⟨i, s₀, -t, neg_mem_parallelStrip_iff.mpr ht, rfl⟩, by
      rw [h i s₀ (-t), neg_neg]⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, τ s, -t, neg_mem_parallelStrip_iff.mpr ht, (h i s t).symm⟩

end SkeinAlgebra

end Skein
